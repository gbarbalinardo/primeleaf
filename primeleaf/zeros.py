"""Tree zeros: census and the Jessen-Tornehave density check.

Implements the numerics behind the paper's sections 5.2-5.3 and Appendix
A.3-A.4: a grid scan of |P(s) - 1/4| for Newton seeds, high-precision
polishing on ``mpmath.primezeta``, and the Monte Carlo estimate of the
mode-dominance probabilities q_p of Theorem 5.3(iii), whose weighted sum
(1/2pi) sum_p log(p) q_p is the predicted zero density.

Requires ``numpy`` and ``mpmath``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np

from primeleaf.primes import primes_up_to

#: Recurrence period of the lightest mode (energy log 2), 2 pi / log 2.
LIGHTEST_MODE_PERIOD = 2 * math.pi / math.log(2)


def _prime_arrays(prime_limit: int) -> Tuple[np.ndarray, np.ndarray]:
    primes = np.array(primes_up_to(prime_limit), dtype=float)
    return primes, np.log(primes)


def scan_seeds(
    sigma_range: Tuple[float, float] = (1.30, 2.72),
    t_range: Tuple[float, float] = (0.3, 500.0),
    *,
    sigma_step: float = 0.02,
    t_step: float = 0.05,
    prime_limit: int = 100_000,
    threshold: float = 0.06,
    block: int = 2000,
) -> List[Tuple[float, float]]:
    """Grid local minima of |P_truncated(s) - 1/4|: Newton seeds for ``polish``.

    Pads ``sigma_range`` by one step on each side (clipped above 1.0) so that
    local minima near the requested ``sigma_range`` boundaries are still
    detected as interior grid points.
    """
    primes, log_primes = _prime_arrays(prime_limit)
    sigma_lo = max(1.001, sigma_range[0] - sigma_step)
    sigma_hi = sigma_range[1] + sigma_step
    sigma_grid = np.arange(sigma_lo, sigma_hi + 0.5 * sigma_step, sigma_step)
    t_grid = np.arange(t_range[0] - t_step, t_range[1] + 1.5 * t_step, t_step)
    weights = np.array([primes ** (-s) for s in sigma_grid])
    residual = np.empty((len(sigma_grid), len(t_grid)), dtype=np.float32)
    for start in range(0, len(t_grid), block):
        t_block = t_grid[start : start + block]
        angles = np.outer(t_block, log_primes)
        # Guard against Apple Accelerate BLAS raising spurious FPE flags on finite matmul
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            re_vals = np.cos(angles) @ weights.T
            im_vals = -np.sin(angles) @ weights.T
        residual[:, start : start + len(t_block)] = np.hypot(
            re_vals.T - 0.25, im_vals.T
        ).astype(np.float32)
    seeds: List[Tuple[float, float]] = []
    for i in range(1, len(sigma_grid) - 1):
        row = residual[i]
        for j in range(1, len(t_grid) - 1):
            v = row[j]
            if v < threshold and v <= residual[i - 1 : i + 2, j - 1 : j + 2].min():
                seeds.append((float(sigma_grid[i]), float(t_grid[j])))
    return seeds


def polish(
    seeds: Sequence[Tuple[float, float]],
    *,
    dps: int = 18,
    residual: str = "1e-14",
    sigma_box: Tuple[float, float] = (1.0, 2.72),
    t_box: Tuple[float, float] = (0.3, 500.5),
) -> List[mp.mpc]:
    """Newton-polish seeds on the full prime zeta; dedupe, sort by ordinate."""
    zeros: List[mp.mpc] = []
    with mp.workdps(dps):
        tolerance = mp.mpf(residual)

        def f(z):
            return mp.primezeta(z) - mp.mpf(1) / 4

        for sigma, t in seeds:
            try:
                root = mp.findroot(f, mp.mpc(sigma, t), maxsteps=60)
            except Exception:  # findroot: no convergence / division by zero
                continue
            if not abs(f(root)) < tolerance:
                continue
            if not (
                sigma_box[0] < root.real < sigma_box[1]
                and t_box[0] < root.imag < t_box[1]
            ):
                continue
            if any(abs(root - known) < 1e-6 for known in zeros):
                continue
            zeros.append(root)
    zeros.sort(key=lambda z: float(z.imag))
    return zeros


@dataclass
class Census:
    """Result of a tree-zero census (section 5.3, Appendix A.4)."""

    zeros: List[mp.mpc]

    @property
    def real_parts(self) -> List[float]:
        return [float(z.real) for z in self.zeros]

    @property
    def ordinates(self) -> List[float]:
        return [float(z.imag) for z in self.zeros]

    @property
    def spacings(self) -> List[float]:
        t = self.ordinates
        return [b - a for a, b in zip(t, t[1:])]

    def counting(self, height: float) -> int:
        """N(T): number of zeros with ordinate below ``height``."""
        return sum(1 for t in self.ordinates if t < height)

    def save(self, path) -> None:
        lines = (
            f"{mp.nstr(z.real, 15)} {mp.nstr(z.imag, 15)}\n" for z in self.zeros
        )
        Path(path).write_text("".join(lines))

    @staticmethod
    def load(path) -> "Census":
        zeros = []
        for line in Path(path).read_text().splitlines():
            re_part, im_part = line.split()
            zeros.append(mp.mpc(mp.mpf(re_part), mp.mpf(im_part)))
        return Census(zeros)


def census(
    t_max: float = 500.0,
    sigma_range: Tuple[float, float] = (1.30, 2.72),
    *,
    prime_limit: int = 100_000,
    sigma_step: float = 0.02,
    t_step: float = 0.05,
    threshold: float = 0.06,
    dps: int = 18,
    strict_box: bool = True,
) -> Census:
    """Scan and polish all branch points P(s) = 1/4 in the given box.

    When ``strict_box`` is True (default), polished roots are restricted to
    ``sigma_range[0] < Re s < sigma_range[1]`` and ``0.3 < Im s < t_max`` so
    the returned count matches the exact box specified.
    """
    seeds = scan_seeds(
        sigma_range,
        (0.3, t_max),
        sigma_step=sigma_step,
        t_step=t_step,
        prime_limit=prime_limit,
        threshold=threshold,
    )
    sigma_box = sigma_range if strict_box else (1.0, sigma_range[1])
    t_box = (0.3, t_max) if strict_box else (0.3, t_max + 0.5)
    zeros = polish(
        seeds,
        dps=dps,
        sigma_box=sigma_box,
        t_box=t_box,
    )
    return Census(zeros)


def argument_principle_count(
    sigma_min: float,
    sigma_max: float,
    t_min: float,
    t_max: float,
    *,
    dt: float = 0.1,
    dsigma: float = 0.05,
    dps: int = 15,
    max_step_angle: float = 0.4,
) -> float:
    """Estimate zero count of P(s) - 1/4 in [sigma_min, sigma_max] x [t_min, t_max].

    Computes (1 / 2pi) Delta arg(P(s) - 1/4) around the positively oriented
    rectangle boundary, adaptively bisecting any segment whose phase jump
    exceeds ``max_step_angle`` radians. Since P(s) - 1/4 is holomorphic on
    Re s > 1, a result close to an integer N certifies N zeros (with
    multiplicity) inside the rectangle.
    """
    with mp.workdps(dps):
        quarter = mp.mpf(1) / 4

        def eval_f(z: complex) -> complex:
            val = mp.primezeta(mp.mpc(z.real, z.imag)) - quarter
            return complex(float(val.real), float(val.imag))

        def segment_winding(z0: complex, z1: complex, f0: complex, f1: complex, depth: int = 0) -> float:
            dphi = math.atan2(
                f0.real * f1.imag - f0.imag * f1.real,
                f0.real * f1.real + f0.imag * f1.imag,
            )
            if abs(dphi) <= max_step_angle or depth >= 16:
                return dphi
            zm = 0.5 * (z0 + z1)
            fm = eval_f(zm)
            return segment_winding(z0, zm, f0, fm, depth + 1) + segment_winding(
                zm, z1, fm, f1, depth + 1
            )

        def edge_points(z0: complex, z1: complex, step: float) -> List[complex]:
            n = max(2, int(math.ceil(abs(z1 - z0) / step)))
            return [z0 + (z1 - z0) * (k / n) for k in range(n)]

        corners = [
            complex(sigma_min, t_min),
            complex(sigma_max, t_min),
            complex(sigma_max, t_max),
            complex(sigma_min, t_max),
        ]
        pts: List[complex] = []
        pts.extend(edge_points(corners[0], corners[1], dsigma))
        pts.extend(edge_points(corners[1], corners[2], dt))
        pts.extend(edge_points(corners[2], corners[3], dsigma))
        pts.extend(edge_points(corners[3], corners[0], dt))
        pts.append(corners[0])

        vals = [eval_f(z) for z in pts]
        total = 0.0
        for i in range(len(pts) - 1):
            total += segment_winding(pts[i], pts[i + 1], vals[i], vals[i + 1])
        return total / (2.0 * math.pi)


def gue_number_variance(L: float, steps: int = 4000) -> float:
    """Exact GUE number variance Sigma^2_GUE(L) = L - 2 int_0^L (L-r) sinc(r)^2 dr."""
    h = float(L) / steps
    total = 0.0
    for k in range(steps + 1):
        r = k * h
        w = 0.5 if k in (0, steps) else 1.0
        sinc = 1.0 if r == 0.0 else math.sin(math.pi * r) / (math.pi * r)
        total += w * (L - r) * (sinc * sinc)
    return float(L) - 2.0 * h * total


def spacing_statistics(
    zeros: Sequence[complex],
    *,
    L_values: Sequence[float] = (1, 2, 5, 10, 20),
) -> Dict[str, object]:
    """Reproduce the ordinate spacing and number-variance statistics of Section 5.4."""
    ordered = sorted(zeros, key=lambda z: float(z.imag))
    t = np.array([float(z.imag) for z in ordered], dtype=float)
    gaps = np.diff(t)
    mean_gap = float(gaps.mean())
    std_gap = float(gaps.std())
    norm = gaps / mean_gap
    min_idx = int(np.argmin(norm))
    unfolded = (t - t[0]) / mean_gap

    sigma2: Dict[float, float] = {}
    gue_s2: Dict[float, float] = {}
    for L in L_values:
        step = L / 4.0
        starts = np.arange(0.0, unfolded[-1] - L + 1e-12, step)
        right = np.searchsorted(unfolded, starts + L, side="left")
        left = np.searchsorted(unfolded, starts, side="left")
        counts = right - left
        sigma2[L] = float(np.var(counts))
        gue_s2[L] = gue_number_variance(L)

    return {
        "count": len(ordered),
        "re_min": float(min(float(z.real) for z in ordered)),
        "re_max": float(max(float(z.real) for z in ordered)),
        "t_max": float(t[-1]),
        "mean_gap": mean_gap,
        "std_gap": std_gap,
        "cv": std_gap / mean_gap,
        "min_norm_gap": float(norm[min_idx]),
        "min_gap_pair": (
            (float(ordered[min_idx].real), float(ordered[min_idx].imag)),
            (float(ordered[min_idx + 1].real), float(ordered[min_idx + 1].imag)),
        ),
        "frac_below_half": float(np.mean(norm < 0.5)),
        "frac_within_20pct_period2": float(
            np.mean(np.abs(gaps - LIGHTEST_MODE_PERIOD) <= 0.2 * LIGHTEST_MODE_PERIOD)
        ),
        "number_variance": sigma2,
        "gue_number_variance": gue_s2,
    }


def low_band_zeros(
    sigma_range: Tuple[float, float] = (1.05, 1.30),
    t_max: float = 500.0,
    *,
    sigma_step: float = 0.05,
    t_step: float = 0.25,
    scan_dps: int = 8,
    polish_dps: int = 18,
    threshold: float = 0.05,
    max_polish: int = 40,
) -> List[mp.mpc]:
    """Coarse sweep below the main strip (Appendix A.4).  Not exhaustive."""
    seeds: List[Tuple[float, float]] = []
    with mp.workdps(scan_dps):
        quarter = mp.mpf(1) / 4
        sigma = sigma_range[0]
        while sigma < sigma_range[1] - 1e-9:
            t = 0.5
            while t < t_max:
                if abs(mp.primezeta(mp.mpc(sigma, t)) - quarter) < threshold:
                    seeds.append((sigma, t))
                t += t_step
            sigma += sigma_step
    return polish(
        seeds[:max_polish],
        dps=polish_dps,
        sigma_box=(1.0, sigma_range[1] + 0.01),
        t_box=(0.3, t_max + 0.5),
    )


def density_prediction(
    sigma: float = 1.30,
    *,
    prime_limit: int = 20_000,
    samples: int = 400_000,
    track: int = 200,
    block: int = 5_000,
    seed: int = 20260706,
) -> Dict[str, float]:
    """Predicted zero density right of ``sigma``, with an analytic tail.

    Monte Carlo estimate of the dominance probabilities q_p for the first
    ``track`` primes (Theorem 5.3(iii)), a pooled estimate of the local
    density of the random model near 1/4 from the mid-range tracked primes,
    and the analytic tail  sum log(p) pi p^(-2 sigma) f_local  over the
    untracked primes.  Valid down to sigma = 1: the random series converges
    in L^2 for sigma > 1/2 and the density is continuous, so the value at
    sigma = 1 is the total density of tree zeros in Re s > 1.
    """
    rng = np.random.default_rng(seed)
    primes, log_primes = _prime_arrays(prime_limit)
    amplitudes = primes ** (-float(sigma))
    track = min(track, len(primes))
    hits = np.zeros(track)
    done = 0
    while done < samples:
        batch = min(block, samples - done)
        theta = rng.uniform(0.0, 2.0 * np.pi, size=(batch, len(primes)))
        terms = amplitudes * np.exp(1j * theta)
        total = terms.sum(axis=1)
        for k in range(track):
            rest = total - terms[:, k]
            hits[k] += np.count_nonzero(np.abs(rest - 0.25) < amplitudes[k])
        done += batch
    q = hits / samples
    direct = float((log_primes[:track] * q).sum()) / (2 * math.pi)
    window = slice(track // 4, track)
    disk_areas = math.pi * amplitudes[window] ** 2
    f_local = float(q[window].sum() / disk_areas.sum())
    tail_weight = float(
        (log_primes[track:] * math.pi * amplitudes[track:] ** 2).sum()
    )
    # Include the continuous PNT tail for p > prime_limit:
    # sum_{p > X} (log p) pi p^(-2 sigma) ~ pi * int_X^inf x^(-2 sigma) dx
    # = pi * X^(1 - 2 sigma) / (2 sigma - 1).
    tail_beyond = math.pi * (float(prime_limit) ** (1.0 - 2.0 * float(sigma))) / (
        2.0 * float(sigma) - 1.0
    )
    tail = f_local * (tail_weight + tail_beyond) / (2 * math.pi)
    return {
        "sigma": float(sigma),
        "direct": direct,
        "local_density": f_local,
        "tail": tail,
        "density": direct + tail,
        "q2": float(q[0]),
        "q3": float(q[1]),
    }


def dominance_probabilities(
    sigma: float = 1.30,
    *,
    prime_limit: int = 10_000,
    samples: int = 400_000,
    track: int = 60,
    block: int = 20_000,
    seed: int = 20260706,
) -> Tuple[Dict[int, float], float]:
    """Monte Carlo q_p of Theorem 5.3(iii) and the predicted zero density.

    q_p is the probability that the p-th mode dominates the coherent rest of
    the random-phase model at height sigma; the predicted density of tree
    zeros to the right of the line Re s = sigma is (1/2pi) sum_p log(p) q_p.
    Returns ``(q, density)``.
    """
    rng = np.random.default_rng(seed)
    primes, _ = _prime_arrays(prime_limit)
    amplitudes = primes ** (-sigma)
    track = min(track, len(primes))
    hits = np.zeros(track)
    done = 0
    while done < samples:
        batch = min(block, samples - done)
        theta = rng.uniform(0.0, 2.0 * np.pi, size=(batch, len(primes)))
        terms = amplitudes * np.exp(1j * theta)
        total = terms.sum(axis=1)
        for k in range(track):
            rest = total - terms[:, k]
            hits[k] += np.count_nonzero(np.abs(rest - 0.25) < amplitudes[k])
        done += batch
    q = {int(primes[k]): float(hits[k] / samples) for k in range(track)}
    density = sum(math.log(p) * v for p, v in q.items()) / (2 * math.pi)
    return q, density


def structure_factor(
    ordinates: Sequence[float],
    k_grid: np.ndarray,
    *,
    block: int = 1000,
) -> np.ndarray:
    """1D static structure factor S(k) = (1/N) |sum_j exp(i k t_j)|^2.

    For an uncorrelated Poisson process, E[S(k)] = 1; for GUE, S(k) ramps
    linearly from 0 to 1 at k = 2*pi*rho_bar. For the branch points of
    P(s) = 1/4, S(k) exhibits Bragg peaks scaling linearly with N at k = log n
    for smooth integers n (nonlinear harmonic mixing of prime frequencies) over
    a strongly suppressed small-k background.
    """
    t = np.asarray(ordinates, dtype=np.float64)
    k = np.asarray(k_grid, dtype=np.float64)
    n = len(t)
    if n == 0:
        return np.zeros_like(k)
    out = np.empty_like(k)
    for start in range(0, len(k), block):
        kb = k[start : start + block]
        ph = np.outer(kb, t)
        re_s = np.cos(ph).sum(axis=1)
        im_s = np.sin(ph).sum(axis=1)
        out[start : start + len(kb)] = (re_s ** 2 + im_s ** 2) / n
    return out


def bragg_peaks(
    ordinates: Sequence[float],
    integers: Sequence[int] = (2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 36, 48),
) -> List[Dict[str, float]]:
    """Evaluate S(log n) and complex phase coherence at smooth integer wavenumbers."""
    t = np.asarray(ordinates, dtype=np.float64)
    n_pts = len(t)
    rows: List[Dict[str, float]] = []
    for m in integers:
        k = math.log(m)
        z = np.mean(np.exp(1j * t * k))
        rows.append(
            {
                "n": int(m),
                "k": k,
                "S": float(n_pts * (abs(z) ** 2)),
                "coherence": float(abs(z)),
                "phase_deg": float(math.degrees(np.angle(z))),
            }
        )
    return rows


def _mobius_sieve(limit: int) -> List[int]:
    mu = [1] * (limit + 1)
    is_p = [True] * (limit + 1)
    for i in range(2, limit + 1):
        if is_p[i]:
            for j in range(i, limit + 1, i):
                is_p[j] = False
                mu[j] = -mu[j]
            for j in range(i * i, limit + 1, i * i):
                mu[j] = 0
    return mu


def prime_zeta_continued(
    s: mp.mpc,
    *,
    K: int = 55,
    n_steps: int = 30,
    sigma_start: float = 3.0,
) -> mp.mpc:
    """Holomorphic Mobius continuation of P(s) from Re s = sigma_start to Re s > 1/2.

    Tracks the continuous branch of log zeta(k s) horizontally at fixed Im s > 0
    for small k so no artificial principal-value branch cut appears inside
    (1/2, infinity) x (0, infinity) (below the first off-line zero, if any).
    """
    mu = _mobius_sieve(K)
    s = mp.mpc(s)
    t = s.imag
    sig_target = s.real
    if sig_target >= sigma_start:
        return mp.primezeta(s)
    sigs = [
        mp.mpf(sigma_start) + (sig_target - mp.mpf(sigma_start)) * j / n_steps
        for j in range(n_steps + 1)
    ]

    def _cont_log_zeta(mult: int) -> mp.mpc:
        pv = mp.log(mp.zeta(mult * mp.mpc(sigs[0], t)))
        for sig in sigs[1:]:
            raw = mp.log(mp.zeta(mult * mp.mpc(sig, t)))
            k_turn = round(float((pv.imag - raw.imag) / (2 * mp.pi)))
            pv = raw + 2j * mp.pi * k_turn
        return pv

    total = _cont_log_zeta(1)
    for k in range(2, K + 1):
        if mu[k] == 0:
            continue
        if k <= 4:
            total += (mp.mpf(mu[k]) / k) * _cont_log_zeta(k)
        else:
            total += (mp.mpf(mu[k]) / k) * mp.log(mp.zeta(k * s))
    return total
