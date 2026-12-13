"""Generate the two new publication figures into paper/figures/ (vector PDF):
  1. paper/figures/loop_laguerre.pdf  -- 1/N Laguerre pole condensation + depth-redshift UV cure
  2. paper/figures/fiber_chaos.pdf    -- Desymmetrized quantum chaos P(r) on H_{2^9} + 1/k gap scaling
"""
from __future__ import annotations

import math
import pathlib
from functools import lru_cache

import matplotlib as mpl
import numpy as np

mpl.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import mpmath as mp  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIGS = ROOT / "paper" / "figures"
FIGS.mkdir(parents=True, exist_ok=True)

SIGMA_STAR = 2.5973851271346716
SIGMA_WORD = 1.3994333287263303
AIRY_A1 = 2.338107410459767  # |a_1|, magnitude of first Airy Ai zero

plt.rcParams.update(
    {
        "font.size": 8.5,
        "axes.linewidth": 0.6,
        "figure.dpi": 150,
        "savefig.bbox": "tight",
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linewidth": 0.5,
    }
)
BLUE = "#2b4b8c"
RED = "#b0303a"
TEAL = "#1f7a6e"
GOLD = "#b87a14"
INK = "#1a1a1a"


def laguerre_leading_P_pole(N: int) -> float:
    """Smallest positive pole P_min = N / z_max of Z_N(P), where z_max is the largest
    root of L_{N-1}^{(1)}(z) (largest eigenvalue of the symmetric Laguerre Jacobi matrix)."""
    m = N - 1
    diag = np.array([2 * i + 2 for i in range(m)], dtype=float)
    off = np.array([math.sqrt((i + 1) * (i + 2)) for i in range(m - 1)], dtype=float)
    J = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
    z_max = float(np.linalg.eigvalsh(J)[-1])
    return N / z_max


def G_shift(s: float, z: float, depth: int = 80) -> float:
    val = float(mp.primezeta(s + depth * z))
    for k in range(depth - 1, -1, -1):
        val = float(mp.primezeta(s + k * z)) + val * val
    return val


def make_fig_loop_laguerre():
    mp.mp.dps = 20
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.95), gridspec_kw={"wspace": 0.28})

    # Panel (a): Real-axis Laguerre pole condensation sigma_pole(N) -> sigma_*
    Ns = [2, 3, 4, 5, 6, 8, 10, 14, 20, 30, 45, 70, 100]
    P_mins = [laguerre_leading_P_pole(N) for N in Ns]
    sigmas = [
        float(mp.findroot(lambda s: mp.primezeta(s) - P, (mp.mpf("1.001"), mp.mpf("2.6")), solver="bisect"))
        for P in P_mins
    ]

    ax1.plot(Ns, sigmas, "o-", color=BLUE, ms=3.5, lw=1.1, label=r"leading pole $\sigma_{\mathrm{pole}}(N)$")
    ax1.axhline(SIGMA_STAR, color=RED, ls="--", lw=0.9, label=r"tree cusp $\sigma^{*}=2.5974$")
    ax1.axhline(SIGMA_WORD, color=TEAL, ls=":", lw=0.9, label=r"word pole $\sigma_{\mathcal{W}}=1.3994$ ($N=2$)")
    ax1.set_xscale("log")
    ax1.set_xlabel(r"Stack bound $N$ (coupling $h = -1/N$)")
    ax1.set_ylabel(r"Leading pole $\sigma_{\mathrm{pole}}(N)$")
    ax1.set_ylim(1.30, 2.95)
    ax1.set_title(r"(a) $1/N$ Laguerre pole condensation", fontsize=9)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.7)

    # Inset: Airy N^{-2/3} edge scaling of P_min(N) - 1/4
    ax_in = ax1.inset_axes([0.50, 0.14, 0.46, 0.42])
    Ns_in = np.array([5, 10, 20, 40, 80, 160], dtype=float)
    dP_in = np.array([laguerre_leading_P_pole(int(N)) - 0.25 for N in Ns_in])
    airy_pred = (AIRY_A1 / (4.0 * (2.0 ** (2.0 / 3.0)))) * (Ns_in ** (-2.0 / 3.0))
    ax_in.loglog(Ns_in, dP_in, "o", color=BLUE, ms=2.8, label="exact")
    ax_in.loglog(Ns_in, airy_pred, "--", color=RED, lw=0.9, label=r"Airy $N^{-2/3}$")
    ax_in.set_xlabel(r"$N$", fontsize=6.5, labelpad=1)
    ax_in.set_ylabel(r"$P_{\min}-\frac{1}{4}$", fontsize=6.5, labelpad=1)
    ax_in.tick_params(labelsize=6)
    ax_in.legend(loc="lower left", frameon=False, fontsize=6.0)

    # Panel (b): Depth-redshift UV cure G(sigma, z) = P(sigma) + G(sigma + z, z)^2
    s_tree = np.linspace(SIGMA_STAR + 1e-4, 3.2, 200)
    z_tree_vals = [(1.0 - math.sqrt(max(0.0, 1.0 - 4.0 * float(mp.primezeta(s))))) / 2.0 for s in s_tree]
    ax2.plot(s_tree, z_tree_vals, color=RED, lw=1.4, label=r"$z=0$ (tree cusp at $\sigma^{*}$)")
    ax2.axvline(SIGMA_STAR, color=RED, ls="--", lw=0.7, alpha=0.6)
    ax2.axvline(1.0, color="gray", ls=":", lw=0.8)

    s_grid = np.linspace(1.08, 3.2, 160)
    for z_val, col, ls in [(0.3, GOLD, "-."), (0.5, BLUE, "-"), (1.0, TEAL, "--")]:
        g_vals = [G_shift(float(s), z_val, depth=70) for s in s_grid]
        ax2.plot(s_grid, g_vals, color=col, ls=ls, lw=1.1, label=rf"$z={z_val:g}$")

    ax2.set_xlim(0.98, 3.2)
    ax2.set_ylim(0.0, 4.2)
    ax2.set_xlabel(r"Inverse temperature $\sigma$")
    ax2.set_ylabel(r"Partition function $G(\sigma, z)$")
    ax2.set_title(r"(b) Depth-redshift cure $G(s,z)=P(s)+G(s+z,z)^2$", fontsize=9)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=7.2)

    fig.savefig(FIGS / "loop_laguerre.pdf")
    plt.close(fig)


# =============================================================================
# FIGURE 2: Quantum Fiber Chaos P(r) on H_{2^9} & 1/k Spectral Gap Scaling
# =============================================================================

@lru_cache(maxsize=None)
def unlabeled_trees(k: int):
    """All planar binary trees with k indistinguishable leaves (represents 2^k)."""
    if k == 1:
        return (1,)
    res = []
    for i in range(1, k):
        for L in unlabeled_trees(i):
            for R in unlabeled_trees(k - i):
                res.append((L, R))
    return tuple(res)


@lru_cache(maxsize=None)
def planar_trees_n(n: int):
    from primeleaf.primes import is_prime, divisors
    if is_prime(n):
        return (n,)
    res = []
    for d in divisors(n):
        if 1 < d < n:
            for L in planar_trees_n(d):
                for R in planar_trees_n(n // d):
                    res.append((L, R))
    return tuple(res)


def directed_rot_neighbors(t):
    if isinstance(t, int):
        return [], []
    L, R = t
    rr, lr = [], []
    if isinstance(L, tuple):
        rr.append((L[0], (L[1], R)))
    if isinstance(R, tuple):
        lr.append(((L, R[0]), R[1]))
    rL, lL = directed_rot_neighbors(L)
    rR, lR = directed_rot_neighbors(R)
    rr.extend([(x, R) for x in rL] + [(L, x) for x in rR])
    lr.extend([(x, R) for x in lL] + [(L, x) for x in lR])
    return rr, lr


def swap_neighbors(t):
    if isinstance(t, int):
        return []
    L, R = t
    nbrs = [(R, L)]
    for x in swap_neighbors(L):
        nbrs.append((x, R))
    for x in swap_neighbors(R):
        nbrs.append((L, x))
    return nbrs


def mirror(t):
    if isinstance(t, int):
        return t
    return (mirror(t[1]), mirror(t[0]))


def build_H_from_trees(trees, theta: float = 0.0):
    idx = {t: i for i, t in enumerate(trees)}
    m = len(trees)
    H = np.zeros((m, m), dtype=complex if theta != 0.0 else float)
    for i, t in enumerate(trees):
        rr, lr = directed_rot_neighbors(t)
        H[i, i] += len(rr) + len(lr)
        if theta == 0.0:
            for nb in rr + lr:
                H[i, idx[nb]] -= 1.0
        else:
            e_p = np.exp(1j * theta)
            e_m = np.exp(-1j * theta)
            for nb in rr:
                H[i, idx[nb]] -= e_p
            for nb in lr:
                H[i, idx[nb]] -= e_m
        for nb in swap_neighbors(t):
            j = idx[nb]
            if i != j:
                H[i, i] += 1.0
                H[i, j] -= 1.0
    return H, idx


def consecutive_ratios(eigs, trim_frac=0.10):
    e = np.sort(eigs)
    n = len(e)
    lo, hi = int(n * trim_frac), n - int(n * trim_frac)
    diffs = np.diff(e[lo:hi])
    pos = diffs[diffs > 1e-9]
    return np.minimum(pos[:-1], pos[1:]) / np.maximum(pos[:-1], pos[1:])


def make_fig_fiber_chaos():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.95), gridspec_kw={"wspace": 0.28})

    # Panel (a): Desymmetrized P(r) on H_{2^9} (dim = 1430)
    trees9 = unlabeled_trees(9)
    H0, idx9 = build_H_from_trees(trees9, theta=0.0)
    m9 = len(trees9)
    P_mat = np.zeros((m9, m9))
    for i, t in enumerate(trees9):
        P_mat[i, idx9[mirror(t)]] = 1.0
    evP, vecP = np.linalg.eigh(P_mat)
    U_even = vecP[:, evP > 0]
    U_odd = vecP[:, evP < 0]
    ev_even = np.linalg.eigvalsh(U_even.T @ H0 @ U_even)
    ev_odd = np.linalg.eigvalsh(U_odd.T @ H0 @ U_odd)
    r_trs = np.concatenate([consecutive_ratios(ev_even), consecutive_ratios(ev_odd)])

    H_ch, _ = build_H_from_trees(trees9, theta=math.pi / 3)
    ev_ch = np.linalg.eigvalsh(H_ch)
    r_ch = consecutive_ratios(ev_ch)

    r_grid = np.linspace(0.0, 1.0, 300)
    P_pois = 2.0 / ((1.0 + r_grid) ** 2)
    P_goe = (27.0 / 4.0) * (r_grid + r_grid ** 2) / ((1.0 + r_grid + r_grid ** 2) ** 2.5)
    P_gue = (81.0 * math.sqrt(3.0) / (2.0 * math.pi)) * ((r_grid + r_grid ** 2) ** 2) / ((1.0 + r_grid + r_grid ** 2) ** 4)

    bins = np.linspace(0.0, 1.0, 17)
    ax1.hist(r_trs, bins=bins, density=True, alpha=0.35, color=BLUE, edgecolor=BLUE, lw=0.7,
             label=rf"$H_{{2^9}}$ parity-resolved ($\langle r\rangle={r_trs.mean():.3f}$)")
    ax1.hist(r_ch, bins=bins, density=True, histtype="step", color=RED, lw=1.3,
             label=rf"chiral $\theta=\pi/3$ ($\langle r\rangle={r_ch.mean():.3f}$)")
    ax1.plot(r_grid, P_pois, ":", color="gray", lw=1.1, label="Poisson (0.386)")
    ax1.plot(r_grid, P_goe, "--", color=BLUE, lw=1.0, label="GOE (0.531)")
    ax1.plot(r_grid, P_gue, "-.", color=RED, lw=1.0, label="GUE (0.600)")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 2.2)
    ax1.set_xlabel(r"Consecutive spacing ratio $r_i = \min(\delta_i,\delta_{i+1})/\max(\delta_i,\delta_{i+1})$")
    ax1.set_ylabel(r"Density $P(r)$")
    ax1.set_title(r"(a) Quantum chaos on fiber $\mathcal{H}_{2^9}$ ($\dim=1430$)", fontsize=9)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=6.4)

    # Panel (b): Spectral gap scaling Delta(k) vs k for 2^k (k=3..9) and 2^(k-1)*3 (k=2..6)
    ks_pow = list(range(3, 10))
    gaps_pow = []
    for k in ks_pow:
        if k == 9:
            ev = np.sort(np.concatenate([ev_even, ev_odd]))
        else:
            H_k, _ = build_H_from_trees(unlabeled_trees(k), theta=0.0)
            ev = np.linalg.eigvalsh(H_k)
        gaps_pow.append(float(ev[1] - ev[0]))

    ks_std = list(range(2, 7))
    gaps_std = []
    for k in ks_std:
        n = (2 ** (k - 1)) * 3
        H_k, _ = build_H_from_trees(planar_trees_n(n), theta=0.0)
        ev = np.linalg.eigvalsh(H_k)
        gaps_std.append(float(ev[1] - ev[0]))

    ax2.loglog(ks_pow, gaps_pow, "o-", color=BLUE, ms=4.0, lw=1.1, label=r"bosonic $2^k$ ($\Delta \sim 8.3/k$)")
    ax2.loglog(ks_std, gaps_std, "s-", color=RED, ms=4.0, lw=1.1, label=r"mixed $2^{k-1}\!\cdot\!3$ ($\Delta \sim 3.1/k$)")
    k_ref = np.linspace(2.0, 9.5, 50)
    ax2.loglog(k_ref, 8.3 / k_ref, "--", color=BLUE, lw=0.7, alpha=0.6)
    ax2.loglog(k_ref, 3.1 / k_ref, "--", color=RED, lw=0.7, alpha=0.6)
    ax2.set_xlabel(r"Leaf count $k = \Omega(n)$")
    ax2.set_ylabel(r"Spectral gap $\Delta(k)$")
    ax2.set_xticks([2, 3, 4, 5, 6, 8, 9])
    ax2.get_xaxis().set_major_formatter(mpl.ticker.ScalarFormatter())
    ax2.xaxis.set_minor_formatter(mpl.ticker.NullFormatter())
    ax2.set_yticks([0.5, 1.0, 2.0, 4.0])
    ax2.get_yaxis().set_major_formatter(mpl.ticker.ScalarFormatter())
    ax2.yaxis.set_minor_formatter(mpl.ticker.NullFormatter())
    ax2.set_title(r"(b) Gapless $1/k$ critical scaling of $H_n$", fontsize=9)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.9, fontsize=7.0)

    fig.savefig(FIGS / "fiber_chaos.pdf")
    plt.close(fig)
    print(f"H_{{2^9}} gaps_pow: {[round(x, 4) for x in gaps_pow]}")
    print(f"H_{{2^(k-1)*3}} gaps_std: {[round(x, 4) for x in gaps_std]}")
    print(f"H_{{2^9}} <r> parity-resolved = {r_trs.mean():.4f} (N={len(r_trs)}), chiral = {r_ch.mean():.4f} (N={len(r_ch)})")


if __name__ == "__main__":
    make_fig_loop_laguerre()
    make_fig_fiber_chaos()
    print("Generated paper/figures/loop_laguerre.pdf and paper/figures/fiber_chaos.pdf")
