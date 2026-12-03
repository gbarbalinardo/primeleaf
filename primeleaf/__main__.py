"""Command-line entry points reproducing the paper's Appendix A.

Subcommands
-----------
verify-combinatorics   Appendix A.1: brute-force checks of the degeneracy formulas.
verify-zeta            Appendix A.2: partition-function identities and constants.
constants              Print the critical constants, bootstrap, and Delange constants.
census                 Appendix A.4: branch-point census (writes an optional zeros file).
verify-box             Argument-principle winding count in a rectangle.
spacings               Section 5.4 / Appendix A.4: spacing & number-variance statistics.
low-band               Coarse sweep below the main strip.
dominance              Appendix A.4: dominance Monte Carlo and predicted density.
density                Density curve D(sigma) with tail correction and multi-seed support.
"""

from __future__ import annotations

import argparse
import sys
from typing import Dict, Optional, Sequence


def _print_report(report: Dict[str, object]) -> int:
    for name, ok in report["checks"].items():  # type: ignore[union-attr]
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
    print("OK" if report["ok"] else "FAILED")
    return 0 if report["ok"] else 1


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="primeleaf",
        description="Reproduce the computations of the Prime-Leaf Tree Theory paper.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser(
        "verify-combinatorics",
        help="Appendix A.1: degeneracy formulas against the defining recursions",
    )
    p.add_argument("--limit", type=int, default=20000)

    p = sub.add_parser(
        "verify-zeta",
        help="Appendix A.2: partition-function identities and constants",
    )
    p.add_argument("--limit", type=int, default=20000)
    p.add_argument("--dps", type=int, default=25)

    p = sub.add_parser("constants", help="print the paper's critical constants")
    p.add_argument("--dps", type=int, default=25)

    p = sub.add_parser("census", help="Appendix A.4: tree-zero census")
    p.add_argument("--t-max", type=float, default=500.0)
    p.add_argument("--sigma-min", type=float, default=1.30)
    p.add_argument("--sigma-max", type=float, default=2.72)
    p.add_argument("--prime-limit", type=int, default=100_000)
    p.add_argument("--threshold", type=float, default=0.06,
                   help="seed threshold for the grid scan")
    p.add_argument("--out", type=str, default=None, help="write zeros to this file")

    p = sub.add_parser(
        "dominance",
        help="Appendix A.4: Monte Carlo dominance probabilities and density",
    )
    p.add_argument("--sigma", type=float, default=1.30)
    p.add_argument("--samples", type=int, default=400_000)
    p.add_argument("--prime-limit", type=int, default=10_000)

    p = sub.add_parser(
        "density",
        help="predicted zero density right of each sigma, with tail correction",
    )
    p.add_argument("--sigma", type=float, nargs="+", default=[1.30])
    p.add_argument("--samples", type=int, default=400_000)
    p.add_argument("--prime-limit", type=int, default=20_000)
    p.add_argument("--track", type=int, default=200)
    p.add_argument("--seed", type=int, nargs="+", default=[20260706])
    p.add_argument("--out", type=str, default=None, help="write results to this file")

    p = sub.add_parser(
        "spacings",
        help="Section 5.4 / Appendix A.4: spacing and number-variance statistics",
    )
    p.add_argument(
        "--file",
        type=str,
        default="data/zeros_t5000.txt",
        help="census zeros file (re im per line)",
    )

    p = sub.add_parser(
        "verify-box",
        help="argument-principle count of P(s) = 1/4 inside [sigma_min, sigma_max] x [t_min, t_max]",
    )
    p.add_argument("--sigma-min", type=float, default=1.26)
    p.add_argument("--sigma-max", type=float, default=2.72)
    p.add_argument("--t-min", type=float, default=0.3)
    p.add_argument("--t-max", type=float, default=50.0)
    p.add_argument("--dt", type=float, default=0.1)

    p = sub.add_parser(
        "low-band",
        help="coarse sweep for P(s) = 1/4 below the main strip",
    )
    p.add_argument("--sigma-min", type=float, default=1.05)
    p.add_argument("--sigma-max", type=float, default=1.30)
    p.add_argument("--t-max", type=float, default=500.0)

    p = sub.add_parser(
        "diffraction",
        help="compute 1D static structure factor S(k) and smooth-integer Bragg peaks",
    )
    p.add_argument("--file", default="data/zeros_t5000.txt")

    p = sub.add_parser(
        "slicing",
        help="enumerate involutive 2D slicing-tree degeneracies g_slice(n)",
    )
    p.add_argument("--max-n", type=int, default=16)

    p = sub.add_parser(
        "thermodynamics",
        help="evaluate equilibrium U(beta), S(beta), C(beta) for all four gases",
    )
    p.add_argument("--offset", type=float, default=0.01)

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = _build_parser().parse_args(argv)

    if args.command == "verify-combinatorics":
        from primeleaf import degeneracy

        return _print_report(degeneracy.verify(args.limit))

    if args.command == "verify-zeta":
        import mpmath as mp

        from primeleaf import zeta

        rows = zeta.partial_sum_table(args.limit, args.dps)
        for label, row in rows.items():
            print(
                f"  {label:7s} partial={mp.nstr(row['partial'], 12)}  "
                f"closed={mp.nstr(row['closed'], 12)}  diff={mp.nstr(row['diff'], 3)}"
            )
        return _print_report(zeta.verify(args.limit, args.dps))

    if args.command == "constants":
        import mpmath as mp

        from primeleaf import zeta

        exponents = zeta.critical_exponents(args.dps)
        bootstrap = zeta.bootstrap_criticality(max(args.dps, 30))
        delange = zeta.delange_asymptotics(args.dps)
        for name in ("sigma_tree", "sigma_bush", "sigma_word", "kalmar_rho"):
            print(f"{name:16s} = {mp.nstr(exponents[name], 18)}")
        print(f"{'cusp_amplitude':16s} = {mp.nstr(exponents['cusp_amplitude'], 12)}")
        temperatures = ", ".join(
            mp.nstr(t, 10) for t in exponents["hagedorn_temperatures"]
        )
        print(f"{'hagedorn_T':16s} = {temperatures}")
        for name in ("beta_boltzmann", "beta_bose"):
            print(f"{name:16s} = {mp.nstr(bootstrap[name], 18)}")
        for name in ("c_tree", "c_bush", "c_word"):
            print(f"{name:16s} = {mp.nstr(delange[name], 12)}")
        return 0

    if args.command == "census":
        import statistics

        import mpmath as mp

        from primeleaf import zeros as zeros_module

        result = zeros_module.census(
            args.t_max,
            (args.sigma_min, args.sigma_max),
            prime_limit=args.prime_limit,
            threshold=args.threshold,
        )
        count = len(result.zeros)
        print(f"{count} zeros with 0 < t < {args.t_max}")
        for z in result.zeros[:10]:
            print(" ", mp.nstr(z, 12))
        if count > 10:
            print(f"  ... ({count - 10} more)")
        if result.spacings:
            print(
                f"mean spacing {statistics.mean(result.spacings):.4f}"
                f"  (2*pi/log 2 = {zeros_module.LIGHTEST_MODE_PERIOD:.4f})"
            )
        if args.out:
            result.save(args.out)
            print(f"wrote {args.out}")
        return 0

    if args.command == "dominance":
        from primeleaf import zeros as zeros_module

        q, density = zeros_module.dominance_probabilities(
            args.sigma, prime_limit=args.prime_limit, samples=args.samples
        )
        first = {p: round(v, 4) for p, v in list(q.items())[:6]}
        print(f"q_p at sigma = {args.sigma}: {first}")
        print(f"predicted density: {density:.5f} zeros per unit height")
        print(f"  -> {density * 500:.1f} zeros to height 500")
        return 0

    if args.command == "density":
        import statistics

        from primeleaf import zeros as zeros_module

        lines = []
        for sigma in args.sigma:
            runs = [
                zeros_module.density_prediction(
                    sigma,
                    prime_limit=args.prime_limit,
                    samples=args.samples,
                    track=args.track,
                    seed=seed,
                )
                for seed in args.seed
            ]
            densities = [r["density"] for r in runs]
            mean_d = statistics.mean(densities)
            r0 = runs[0]
            extra = (
                f"  (mean={mean_d:.5f}, sd={statistics.stdev(densities):.5f} over {len(runs)} seeds)"
                if len(runs) > 1
                else ""
            )
            line = (
                f"sigma={sigma:.3f}  D={mean_d:.5f}"
                f"  (direct {r0['direct']:.5f} + tail {r0['tail']:.5f})"
                f"  q2={r0['q2']:.4f} q3={r0['q3']:.4f}"
                f"  f_local={r0['local_density']:.3f}{extra}"
            )
            print(line, flush=True)
            lines.append(
                f"{sigma:.4f} {mean_d:.6f} {r0['direct']:.6f} "
                f"{r0['tail']:.6f} {r0['q2']:.5f} {r0['q3']:.5f}\n"
            )
        if args.out:
            with open(args.out, "w") as fh:
                fh.writelines(lines)
            print(f"wrote {args.out}")
        return 0

    if args.command == "spacings":
        from primeleaf import zeros as zeros_module

        loaded = zeros_module.Census.load(args.file)
        stats = zeros_module.spacing_statistics(loaded.zeros)
        print(
            f"count={stats['count']}  Re in ({stats['re_min']:.4f}, {stats['re_max']:.4f})  "
            f"t_max={stats['t_max']:.2f}"
        )
        print(
            f"mean_gap={stats['mean_gap']:.4f} (2pi/log2={zeros_module.LIGHTEST_MODE_PERIOD:.4f})  "
            f"std={stats['std_gap']:.4f}  CV={stats['cv']:.4f}"
        )
        p0, p1 = stats["min_gap_pair"]
        print(
            f"min_norm_gap={stats['min_norm_gap']:.4f}  "
            f"pair=({p0[0]:.3f}+{p0[1]:.2f}i, {p1[0]:.3f}+{p1[1]:.2f}i)"
        )
        print(
            f"frac<0.5={stats['frac_below_half']:.4f}  "
            f"within_20pct_period2={stats['frac_within_20pct_period2']:.4f}"
        )
        for L, v in stats["number_variance"].items():
            gue_v = stats["gue_number_variance"][L]
            print(f"  L={L:2g}: Sigma^2={v:.3f}  (GUE={gue_v:.3f}, Poisson={L:g})")
        return 0

    if args.command == "verify-box":
        from primeleaf import zeros as zeros_module

        winding = zeros_module.argument_principle_count(
            args.sigma_min, args.sigma_max, args.t_min, args.t_max, dt=args.dt
        )
        print(
            f"box [{args.sigma_min}, {args.sigma_max}] x [{args.t_min}, {args.t_max}]: "
            f"winding={winding:.4f} (nearest int {round(winding)})"
        )
        return 0

    if args.command == "low-band":
        import mpmath as mp

        from primeleaf import zeros as zeros_module

        found = zeros_module.low_band_zeros(
            (args.sigma_min, args.sigma_max), args.t_max
        )
        print(f"{len(found)} low-band zeros found:")
        for z in found:
            print(" ", mp.nstr(z, 12))
        return 0

    if args.command == "diffraction":
        from primeleaf import zeros as zeros_module

        loaded = zeros_module.Census.load(args.file)
        ords = sorted(float(z.imag) for z in loaded.zeros)
        for row in zeros_module.bragg_peaks(ords):
            print(
                f"  n={row['n']:2d}  k=log({row['n']})={row['k']:.4f}  "
                f"S(k)={row['S']:6.2f}  |mean|={row['coherence']:.4f}  phase={row['phase_deg']:+6.1f} deg"
            )
        return 0

    if args.command == "slicing":
        from primeleaf import slicing

        g_u, _ = slicing.slicing_counts_unit(args.max_n)
        g_p, _ = slicing.slicing_counts_prime_bars(args.max_n)
        print("unit-square g_slice(1..N):", g_u[1:])
        print("prime-bar   g_slice(2..N):", g_p[2:])
        print("primality criterion verified:", slicing.verify_slicing_primality(args.max_n))
        return 0

    if args.command == "thermodynamics":
        from primeleaf import zeta as zeta_module

        exps = zeta_module.critical_exponents(dps=20)
        targets = [
            ("multiset", 1.0),
            ("word", float(exps["sigma_word"])),
            ("bush", float(exps["sigma_bush"])),
            ("tree", float(exps["sigma_tree"])),
        ]
        for name, bc in targets:
            res = zeta_module.thermodynamics(bc + args.offset, model=name, dps=20)
            print(
                f"  {name:8s}  beta={res['beta']:.4f}  Z={res['Z']:9.4f}  "
                f"U={res['U']:9.3f}  C={res['C']:11.2f}"
            )
        return 0

    return 2


if __name__ == "__main__":
    sys.exit(main())
