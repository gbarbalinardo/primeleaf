"""Generate the paper's figures into paper/figures/ (PDF, vector).

Reads the census (data/zeros_t5000.txt) and the density curve
(data/density_curve.txt); the phase diagram is self-contained.  Run after
`python -m primeleaf census --t-max 5000 ... --out data/zeros_t5000.txt`.

    python scripts/make_figures.py

Requires matplotlib, numpy, mpmath (and the primeleaf package on the path).
"""

from __future__ import annotations

import math
import pathlib

import matplotlib as mpl
import numpy as np

mpl.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import mpmath as mp  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
FIGS = ROOT / "paper" / "figures"
FIGS.mkdir(parents=True, exist_ok=True)

SIGMA_STAR = 2.5973851271346716
PERIOD = 2 * math.pi / math.log(2)

plt.rcParams.update(
    {
        "font.size": 9,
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
INK = "#1a1a1a"


def load_census(path: pathlib.Path):
    re_parts, im_parts = [], []
    for line in path.read_text().splitlines():
        a, b = line.split()
        re_parts.append(float(a))
        im_parts.append(float(b))
    order = np.argsort(im_parts)
    return np.array(re_parts)[order], np.array(im_parts)[order]


def load_density_curve(path: pathlib.Path):
    rows = {}
    for line in path.read_text().splitlines():
        if line.strip():
            parts = line.split()
            rows[float(parts[0])] = float(parts[1])
    return rows


def fig_zeros(re_parts, im_parts, sigma_min=1.26):
    fig, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.axvspan(1.0, sigma_min, color="gray", alpha=0.08, label=rf"outside box ($\mathrm{{Re}}\,s < {sigma_min:.2f}$)")
    ax.scatter(re_parts, im_parts, s=7, color=BLUE, alpha=0.8, edgecolors="none")
    ax.axvline(SIGMA_STAR, color=RED, lw=0.8, ls="--",
               label=r"$\sigma^{*}=2.5974$")
    ax.axvline(1.0, color="gray", lw=0.8, ls=":", label=r"$\mathrm{Re}\,s=1$")
    ax.set_xlabel(r"$\mathrm{Re}\,s$")
    ax.set_ylabel(r"$\mathrm{Im}\,s$")
    ax.set_xlim(0.98, 2.64)
    ax.legend(
        loc="lower center",
        bbox_to_anchor=(0.5, 1.02),
        ncol=3,
        frameon=False,
        fontsize=7.5,
        columnspacing=1.2,
    )
    fig.savefig(FIGS / "zeros.pdf")
    plt.close(fig)


def fig_staircase(im_parts, density_window, density_at_1, sigma_min=1.26):
    fig, ax = plt.subplots(figsize=(5.2, 3.2))
    t = np.sort(im_parts)
    counts = np.arange(1, len(t) + 1)
    tmax = t[-1]
    grid = np.linspace(0, tmax, 200)
    ax.plot(grid, density_at_1 * grid, color="gray", lw=0.9, ls="--",
            label=rf"full strip $D(1)\,T$, $D(1)={density_at_1:.4f}$")
    ax.plot(grid, density_window * grid, color=RED, lw=1.2,
            label=rf"box prediction $D({sigma_min:.2f})\,T = {density_window:.4f}\,T$")
    ax.step(t, counts, where="post", color=BLUE, lw=1.1, label="census $N(T)$")
    ax.plot(grid, grid / PERIOD, color="gray", lw=0.9, ls=":",
            label=r"one per $2\pi/\log 2$")
    ax.set_xlabel(r"$T$")
    ax.set_ylabel(r"number of branch points up to height $T$")
    ax.set_xlim(0, tmax)
    ax.set_ylim(0, max(len(t), density_at_1 * tmax) * 1.05)
    ax.legend(loc="upper left", framealpha=0.92, fontsize=7.5)
    fig.savefig(FIGS / "staircase.pdf")
    plt.close(fig)


def fig_spacings(im_parts):
    t = np.sort(im_parts)
    gaps = np.diff(t)
    s = gaps / gaps.mean()  # unfolded to mean 1
    fig, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.hist(s, bins=np.linspace(0, s.max() + 0.2, 26), density=True,
            color=BLUE, alpha=0.7, edgecolor="white", linewidth=0.4,
            label="ordinate spacings")
    x = np.linspace(0, max(3.0, s.max()), 300)
    ax.plot(x, np.exp(-x), color="gray", lw=1.0, ls=":", label="Poisson $e^{-s}$")
    # True GUE (beta = 2) Wigner surmise: (32 / pi^2) s^2 exp(-4 s^2 / pi)
    ax.plot(x, (32.0 / np.pi**2) * x**2 * np.exp(-4.0 / np.pi * x**2), color=RED, lw=1.1,
            label=r"GUE (Wigner, $\beta=2$)")
    ax.set_xlabel(r"normalized spacing $s$")
    ax.set_ylabel("density")
    ax.set_xlim(0, max(3.0, s.max()))
    ax.legend(loc="upper right", framealpha=0.92, fontsize=8)
    fig.savefig(FIGS / "spacings.pdf")
    plt.close(fig)
    return gaps


def fig_phase():
    """Critical line z P(beta) = 1/4 in the (beta, z) quarter-plane."""
    betas = np.linspace(1.02, 4.0, 200)
    zc = np.array([float(1 / (4 * mp.primezeta(b))) for b in betas])
    fig, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(betas, zc, color=BLUE, lw=1.3)
    ax.fill_between(betas, zc, 1e3, color=BLUE, alpha=0.08)
    ax.scatter([SIGMA_STAR], [1.0], color=RED, zorder=5, s=25)
    ax.annotate(r"$(\sigma^{*},1)$", (SIGMA_STAR, 1.0),
                textcoords="offset points", xytext=(9, -12), fontsize=8, color=RED)
    ax.text(3.2, 0.25, "convergent\n(subcritical)", fontsize=8, color=BLUE, ha="center")
    ax.text(1.35, 2.2, "divergent", fontsize=8, color="gray", ha="center")
    ax.set_xlabel(r"inverse temperature $\beta$")
    ax.set_ylabel(r"fugacity $z$")
    ax.set_xlim(1.0, 4.0)
    ax.set_ylim(0, 3.0)
    ax.set_title(r"critical line $z\,P(\beta)=\frac{1}{4}$", fontsize=9)
    fig.savefig(FIGS / "phase.pdf")
    plt.close(fig)


def fig_thermodynamics():
    """Internal energy U(beta) and heat capacity C(beta) across all four gases."""
    from primeleaf import zeta as pz

    exps = pz.critical_exponents(dps=20)
    models = [
        ("multiset", 1.0, r"$\mathcal{M}$ (Bose $\zeta$, pole)", "#555555", ":"),
        ("word", float(exps["sigma_word"]), r"$\mathcal{W}$ (words, pole)", "#2E6E3A", "--"),
        ("bush", float(exps["sigma_bush"]), r"$\mathcal{B}$ (unordered trees, cusp)", BLUE, "-."),
        ("tree", float(exps["sigma_tree"]), r"$\mathcal{T}$ (planar trees, cusp)", RED, "-"),
    ]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.2), sharex=True)
    for key, bc, label, col, ls in models:
        deltas = np.geomspace(1.5e-3, 4.0 - bc, 65)
        betas = bc + deltas
        Us, Cs = [], []
        for b in betas:
            res = pz.thermodynamics(float(b), model=key, dps=18)
            Us.append(res["U"])
            Cs.append(res["C"])
        ax1.plot(betas, Us, color=col, lw=1.3, ls=ls, label=label)
        ax2.plot(betas, Cs, color=col, lw=1.3, ls=ls, label=label)
        ax1.axvline(bc, color=col, lw=0.6, ls=":", alpha=0.55)
        ax2.axvline(bc, color=col, lw=0.6, ls=":", alpha=0.55)

    ax1.set_yscale("log")
    ax2.set_yscale("log")
    ax1.set_xlim(0.95, 4.0)
    ax1.set_ylim(0.5, 2e3)
    ax2.set_ylim(0.5, 5e6)
    ax1.set_xlabel(r"inverse temperature $\beta$")
    ax2.set_xlabel(r"inverse temperature $\beta$")
    ax1.set_ylabel(r"internal energy $U(\beta) = -\partial_\beta \log Z$")
    ax2.set_ylabel(r"heat capacity $C(\beta) = \beta^2 \partial_\beta^2 \log Z$")
    ax1.set_title(r"mean energy ($U \sim \Delta\beta^{-1}$ vs. $\Delta\beta^{-1/2}$)", fontsize=8.5)
    ax2.set_title(r"heat capacity ($C \sim \Delta\beta^{-2}$ vs. $\Delta\beta^{-3/2}$)", fontsize=8.5)
    ax2.legend(loc="upper right", fontsize=6.8, framealpha=0.92)
    fig.subplots_adjust(wspace=0.28)
    fig.savefig(FIGS / "thermodynamics.pdf")
    plt.close(fig)


def fig_diffraction(im_parts):
    """1D static structure factor S(k) of the 595 branch-point ordinates."""
    from primeleaf import zeros as pz

    t = np.sort(im_parts)
    n = len(t)
    rho_bar = n / (t[-1] - t[0])
    k_grid = np.linspace(0.02, 4.10, 12000)
    Sk = pz.structure_factor(t, k_grid)

    fig, (ax, ax_in) = plt.subplots(
        2, 1, figsize=(6.4, 4.4), gridspec_kw={"height_ratios": [2.2, 1.0], "hspace": 0.38}
    )
    ax.plot(k_grid, Sk, color=BLUE, lw=0.75)
    ax.axhline(1.0, color="gray", lw=0.8, ls=":", label="Poisson $S(k) = 1$")

    labeled = [
        (2, (6, 2)),
        (3, (5, 4)),
        (4, (-26, 4)),
        (5, (5, 5)),
        (6, (5, 4)),
        (8, (-16, 6)),
        (10, (-22, 6)),
        (12, (5, 2)),
        (20, (5, 5)),
        (24, (5, 2)),
        (36, (-22, 6)),
        (48, (-24, 5)),
    ]
    for m, (dx, dy) in labeled:
        km = math.log(m)
        sm = float(n * abs(np.mean(np.exp(1j * t * km))) ** 2)
        col = RED if m in (2, 4, 6, 12, 24, 48) else INK
        ax.scatter([km], [sm], s=14, color=col, zorder=5)
        ax.annotate(
            rf"$\log {m}$",
            (km, sm),
            textcoords="offset points",
            xytext=(dx, dy),
            fontsize=7.2,
            color=col,
        )

    ax.set_xlim(0.0, 4.10)
    ax.set_ylim(0, 525)
    ax.set_xlabel(r"wavenumber $k$")
    ax.set_ylabel(r"structure factor $S(k)$")
    ax.set_title(
        r"quasicrystal Bragg diffraction of tree-zero ordinates ($N = 595$; $S(k)=\frac{1}{N}|\sum_j e^{ikt_j}|^2$)",
        fontsize=8.5,
    )

    mask = k_grid <= 0.65
    ax_in.plot(k_grid[mask], Sk[mask], color=BLUE, lw=0.85, label="tree zeros (mean $0.082$ on $[0.02, 0.25]$)")
    ax_in.axhline(1.0, color="gray", lw=0.9, ls=":", label="Poisson ($S = 1$)")
    gue_ramp = np.minimum(k_grid[mask] / (2.0 * math.pi * rho_bar), 1.0)
    ax_in.plot(k_grid[mask], gue_ramp, color=RED, lw=1.0, ls="--", label="GUE ramp")
    ax_in.set_xlim(0, 0.65)
    ax_in.set_ylim(0, 1.25)
    ax_in.set_xlabel(r"small wavenumber $k < \log 2$")
    ax_in.set_ylabel(r"$S(k)$")
    ax_in.legend(loc="upper left", ncol=3, fontsize=6.6, framealpha=0.92)

    fig.savefig(FIGS / "diffraction.pdf")
    plt.close(fig)


def fig_critical_strip(re_parts, im_parts):
    """Certified branch points across Re s = 1 into the critical strip (t < 100)."""
    cs_path = DATA / "critical_strip_t100.txt"
    if not cs_path.exists():
        return
    cs_re, cs_im = load_census(cs_path)
    mask = im_parts <= 100.0
    m_re, m_im = re_parts[mask], im_parts[mask]

    rz_im = [float(mp.im(mp.zetazero(k))) for k in range(1, 30)]
    rz_im = [g for g in rz_im if g <= 100.0]

    fig, ax = plt.subplots(figsize=(6.2, 4.0))
    ax.axvspan(0.5, 1.0, color=RED, alpha=0.055, label=r"critical strip ($\frac{1}{2} < \mathrm{Re}\,s < 1$)")
    ax.axvline(0.5, color="#444444", lw=0.9, ls="-", alpha=0.6)
    ax.axvline(1.0, color="gray", lw=1.0, ls=":", label=r"$\mathrm{Re}\,s = 1$ (series boundary)")
    ax.axvline(SIGMA_STAR, color=RED, lw=0.9, ls="--", label=r"$\sigma^{*} = 2.5974$")

    ax.scatter([0.5] * len(rz_im), rz_im, marker="x", s=22, color="#555555", lw=0.9,
               label=r"Riemann zeros $\rho$ on $\mathrm{Re}\,s = \frac{1}{2}$", zorder=4)
    ax.scatter(m_re, m_im, s=26, color=BLUE, zorder=5,
               label=r"$P(s)=\frac{1}{4}$ in census box ($\mathrm{Re}\,s \geq 1.26$)")

    in_band = cs_re >= 1.0
    in_strip = cs_re < 1.0
    ax.scatter(cs_re[in_band], cs_im[in_band], s=30, color="#2E6E3A", marker="s", zorder=6,
               label=r"$P(s)=\frac{1}{4}$ in $(1, 1.26)$")
    ax.scatter(cs_re[in_strip], cs_im[in_strip], s=36, color=RED, marker="D", zorder=7,
               label=r"$P(s)=\frac{1}{4}$ in critical strip ($\mathrm{Re}\,s < 1$)")

    ax.annotate(
        r"$0.754 + 7.77i$",
        (cs_re[0], cs_im[0]),
        textcoords="offset points",
        xytext=(8, -3),
        fontsize=7.4,
        color=RED,
    )

    ax.set_xlim(0.42, 2.68)
    ax.set_ylim(0, 102)
    ax.set_xlabel(r"$\mathrm{Re}\,s$")
    ax.set_ylabel(r"$\mathrm{Im}\,s$")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.5, -0.15),
        ncol=2,
        fontsize=6.8,
        frameon=False,
        columnspacing=1.4,
    )
    ax.set_title(
        r"Crossing $\mathrm{Re}\,s = 1$: all certified roots of $P(s)=\frac{1}{4}$ in $[0.55, 2.72]\times[0.3, 100]$",
        fontsize=8.5,
    )
    fig.savefig(FIGS / "critical_strip.pdf")
    plt.close(fig)


def main():
    # Phase diagram and thermodynamic response curves need no census data.
    fig_phase()
    print("wrote phase.pdf")
    fig_thermodynamics()
    print("wrote thermodynamics.pdf")

    census_path = DATA / "zeros_t5000.txt"
    if not census_path.exists() or census_path.stat().st_size == 0:
        print("census file missing/empty; skipping data-driven figures")
        return
    re_parts, im_parts = load_census(census_path)

    density_curve = DATA / "density_curve.txt"
    curve = load_density_curve(density_curve) if density_curve.exists() else {}
    # 4-seed cross-check gives D(1) = 0.14356 +/- 0.00010 (Appendix A.4);
    # single-run density_curve.txt gives 0.14346 (consistent within MC error).
    d1 = 0.1436
    # Window edge Re s >= 1.26: linear interpolation between 1.20 and 1.30 if 1.26 absent
    if 1.26 in curve:
        d_win = curve[1.26]
    elif 1.20 in curve and 1.30 in curve:
        d_win = curve[1.20] + 0.6 * (curve[1.30] - curve[1.20])
    else:
        d_win = 0.1188

    fig_zeros(re_parts, im_parts, sigma_min=1.26)
    print("wrote zeros.pdf")
    fig_staircase(im_parts, d_win, d1, sigma_min=1.26)
    print("wrote staircase.pdf")
    gaps = fig_spacings(im_parts)
    print("wrote spacings.pdf")
    fig_diffraction(im_parts)
    print("wrote diffraction.pdf")
    fig_critical_strip(re_parts, im_parts)
    print("wrote critical_strip.pdf")

    n = len(im_parts)
    print(f"\ncensus summary: {n} branch points, "
          f"Re in ({re_parts.min():.4f}, {re_parts.max():.4f}), "
          f"Im up to {im_parts.max():.1f}")
    print(f"mean spacing {gaps.mean():.4f} (2pi/log2 = {PERIOD:.4f}), "
          f"std {gaps.std():.4f}, CV {gaps.std()/gaps.mean():.4f}")
    print(f"D(1.26)={d_win:.4f} -> {d_win*im_parts.max():.1f} predicted; "
          f"D(1)={d1:.4f} -> {d1*im_parts.max():.1f} full strip")


if __name__ == "__main__":
    main()
