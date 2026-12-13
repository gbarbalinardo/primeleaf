# Prime-Leaf Tree Theory

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-2612.10941-b31b1b.svg)](https://arxiv.org/abs/2612.10941)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21252898.svg)](https://doi.org/10.5281/zenodo.21252898)

Equilibrium statistical mechanics on the logarithmic energy spectrum of primes
(`epsilon_p = log p`), resolved before Bose symmetrization and before cubic-vertex
interaction histories are integrated out. At the harmonic Fock level, the Riemann
zeta function is the free-boson partition function (identical in form to photons or
harmonic crystal phonons); at the interacting tree level, each microstate is a binary
coalescence tree conserving energy `E = log N`, carrying configurational entropy
`S(n) = log g(n)`, whose partition function obeys the tree-level Dyson-Schwinger /
Hagedorn bootstrap equation `Z = P + Z^2`. Critical exponents are inverse Hagedorn
temperatures, `P(sigma + it)/P(sigma)` is the thermal survival amplitude, and the
Fundamental Theorem of Arithmetic is the statement that the harmonic Fock description
has zero residual configurational entropy.

**Paper:** [`paper/prime-leaf-tree-theory.pdf`](paper/prime-leaf-tree-theory.pdf)
(source: [`paper/prime-leaf-tree-theory.tex`](paper/prime-leaf-tree-theory.tex))

## Layout

```
paper/            the paper (LaTeX + PDF), its figures, and notes
  figures/        generated vector PDF figures
  notes/          the original informal recap and earlier drafts
primeleaf/        Python package (v0.4.0): every computation in Appendix A
lean/             self-contained zero-sorry Lean 4 formalization (172 theorems/lemmas, Appendix D)
scripts/          make_figures.py and make_new_figures.py (regenerates all paper figures)
tests/            fast pytest suite (35 tests; full census is marked slow)
data/             computed artifacts (595 branch points to t = 5000, 10 certified critical-strip roots to t = 100, density curve)
```

## Quickstart

```sh
pip install -e ".[dev]"

python -m primeleaf verify-combinatorics   # Appendix A.1  (~30 s)
python -m primeleaf verify-zeta            # Appendix A.2  (~1 min)
python -m primeleaf constants              # critical exponents & Delange constants
python -m primeleaf verify-box --sigma-min 1.26 --sigma-max 2.72 --t-min 0.3 --t-max 50
python -m primeleaf spacings               # spacing & number-variance stats vs GUE/Poisson
pytest                                     # fast test suite
```

## Reproducing the paper

| command | reproduces | runtime |
|---|---|---|
| `python -m primeleaf verify-combinatorics` | degeneracy formulas vs brute force, `n <= 20000` | ~30 s |
| `python -m primeleaf verify-zeta` | partition-function identities, partial sums, bootstrap constants | ~1 min |
| `python -m primeleaf constants` | Hagedorn ladder, bootstrap betas, Delange leading constants (`c_T, c_B, c_W`) | ~5 s |
| `python -m primeleaf verify-box` | argument-principle winding check certifying Table 3 (5.0000) | ~10 s |
| `python -m primeleaf census --t-max 5000 --sigma-min 1.26 --prime-limit 200000 --threshold 0.09 --out data/zeros_t5000.txt` | the 595 branch points in `[1.26, 2.72] x [0.3, 5000]` | ~1 h |
| `python -m primeleaf density --sigma 1.30 1.26 1.20 1.10 1.05 1.02 1.01 1.00 --out data/density_curve.txt` | the density curve `D(sigma)` and total density `D(1)` | ~5 min |
| `python -m primeleaf dominance` | Monte Carlo `q_p` and the predicted branch-point density | ~1 min |
| `python -m primeleaf spacings` | ordinate spacing stats and exact GUE / Poisson comparison | ~2 s |
| `python -m primeleaf diffraction` | 1D static structure factor `S(k)` and smooth-integer Bragg peaks | ~2 s |
| `python -m primeleaf thermodynamics` | equilibrium `U(beta)` and `C(beta)` across all four gases | ~5 s |
| `python -m primeleaf slicing` | 2D involutive slicing-tree degeneracies `g_slice(n)` and primality check | ~1 s |
| `python scripts/make_figures.py` | the paper's seven figures into `paper/figures/` | ~45 s |
| `pytest -m slow` | full census as a test | ~10 min |

## Key results

| gas | states | inverse limiting temperature | transition | Delange constant |
|---|---|---|---|---|
| multisets | classical zeta | `1` (pole) | pole | `1` |
| words | ordered prime factorizations | `1.3994333287263303` (`P = 1`) | pole | `0.412773` |
| bushes | unordered binary trees | `1.9884768518009081` (Otter condition) | cusp, `Z = 1` | `0.151802` |
| trees | planar binary trees | `2.5973851271346716` (`P = 1/4`) | cusp, `Z = 1/2` | `0.052092` |

Complex-temperature branch points of the tree gas (solutions of `P(s) = 1/4`, zeros of
the discriminant `1 - 4P`):
- Their real parts are proved dense in `[1, sigma*]` (Proposition 5.3), so no vertical
  critical line exists.
- Their asymptotic density in every substrip of `Re s > 1` is given by the exact
  mode-dominance rate formula (Theorem 5.4), with total density `D(1) = 0.1436` (4-seed
  Monte Carlo cross-check) and box density `D(1.26) = 0.1188`.
- The census in the interior-certified box `[1.26, 2.72] x [0.3, 5000]` finds `595`
  branch points (against `594.2` predicted by `5000 * D(1.26)`, `0.14%` agreement;
  for `Re s >= 1.30`, `583` found against `581.2` predicted).
- Short-range ordinate spacings are much narrower than both Poisson and GUE (`CV = 0.259`,
  `8.1%` below half the mean spacing vs `11.2%` GUE and `39.3%` Poisson), while
  long-range number variance (`Sigma^2(1, 2, 5, 10, 20) = 0.20, 0.27, 0.57, 0.70, 1.06`)
  is tighter than GUE at `L = 1, 2` and crosses mildly above GUE (`0.34, 0.42, 0.51, 0.58, 0.65`)
  for `L >= 5` due to truncation at the left edge `Re s = 1.26`.

The classical Hagedorn-Frautschi-Nahm bootstrap transplanted onto the prime
spectrum has `beta_H = 2.14875116590273` (Boltzmann counting) and
`beta_H = 2.30723145510135` (Bose counting, integer degeneracies restricting to
OEIS A000669 on prime powers).

The unordered-tree degeneracy sequence (`1, 1, 1, ..., 2` at `n = 12`, ..., `41` at
`n = 144`) is OEIS entry [A375120](https://oeis.org/A375120). Its original formula and
program counted the equal-factor split as an ordered pair (`42` at `n = 144` instead of
`41`); the verification here exposed the error, and the entry was corrected in July
2026 with a b-file to `n = 10000`.

## Building the paper

```sh
make paper        # or: cd paper && latexmk -pdf prime-leaf-tree-theory.tex
```

## Citing

See [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button uses it).

- **Preprint:** G. Barbalinardo, *Prime-Leaf Tree Theory: Statistical mechanics, quantum fiber dynamics, and loop quantization of prime constructions*, [arXiv:2612.10941](https://arxiv.org/abs/2612.10941) (2026).
- **Code, data & Lean 4 archive:** Zenodo DOI [10.5281/zenodo.21252898](https://doi.org/10.5281/zenodo.21252898) (all versions).
