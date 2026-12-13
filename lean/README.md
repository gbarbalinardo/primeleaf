# PrimeLeafLean

Self-contained, zero-`sorry` Lean 4 formalization of the algebraic, geometric, Hopf-algebraic, and loop-analytic structures of **Prime-Leaf Tree Theory** ("integers with memory").

## Modules

- [`PrimeLeafLean/Basic.lean`](PrimeLeafLean/Basic.lean): Planar binary prime-leaf trees (`PTree`), coarse-graining (`val`, `leafWord`), Euler relation (`internals + 1 = leaves`), Catalan Segner recurrence, and exact word-fiber cardinality `|π_W⁻¹(w)| = C_{|w|-1}`.
- [`PrimeLeafLean/Bridge1_Geometry.lean`](PrimeLeafLean/Bridge1_Geometry.lean):
  - **Quotient Diamond & Full Fiber Connectivity**: 2-2 Pachner rotations (`RotEquiv ↔ leafWord =`), internal node-swaps (`SwapEquiv ↔ canonBush =`), and combined connectivity (`RotSwapEquiv ↔ List.Perm`).
  - **Groupoid Cardinality / Feynman Symmetry-Factor Theorem**: `|Emb(b)| * 2^(symNodes b) = 2^(Ω(n) - 1)` for every bush `b`, plus free gauge action (`symNodes = 0`) on squarefree integers.
  - **Chirality Laplacian Exact Even-Integer Spectrum**: Swap commutation `swapOp_commutes_subLaplacian`, asymmetric tensor-sum eigenpairs (`asymNode_even_eigenpair`), and symmetric Bose–Fermi `+2` exchange splitting (`symNode_bose_fermi_splitting`).
  - **Exact Root-Cut Entanglement Decomposition**: `rootCut_entanglement_decomposition`.
- [`PrimeLeafLean/Bridge2_Hopf.lean`](PrimeLeafLean/Bridge2_Hopf.lean):
  - **Binary-Contraction Connes–Kreimer Hopf Algebra `H_PL`**: Exact energy conservation, leaf-count conservation, counit laws, 3-color exact coassociativity (`binCut_coassociative`), non-cocommutativity (`binCut_distinguishes_parenthesization`), and exact Liouville-antipode convolution cancellation (`liouville_antipode_convolution_zero`).
  - **Vertical-Slice (Cut-Path) Coalgebra `(T, Δ_split)`**: Exact word-deconcatenation homomorphism (`splitTree_word_homomorphism`), energy conservation (`splitTree_energy_conservation`), and exact coassociativity (`splitTree_coassociative`).
  - **Depth-Redshift / Internal-Propagator Identity**: Exact proof that the product of all internal-node shadows equals the depth-weighted product of prime leaves (`PTree.internalValProd_eq_leafDepthProd`, `PTree.propagator_shift_factorization`), underlying the UV-cured shifted DSE `G(s, z) = P(s) + G(s + z, z)²`.
- [`PrimeLeafLean/Bridge3_Loops.lean`](PrimeLeafLean/Bridge3_Loops.lean):
  - **Loop Dyson–Schwinger Recurrence `Z = P + Z² + h P² Z'`**: 0-loop Catalan recovery, above-diagonal vanishing, maximal-loop Gevrey-1 factorial divergence `loopCoeff (k+1) k = k!`, and exact **1-loop branch-cut cancellation** `loopCoeff (k+2) 1 = 4^k` (`Z₁(P) = P² / (1 - 4P)`).
  - **Quantized-Coupling Rational Collapse**: Exact all-order cancellation `Z = P` at `h = -1` (`N = 1`) and exact word-gas pole `Z₂(P) = P + P²/(2(1 - P))` at `h = -1/2` (`N = 2`).
  - **Coulomb–Whittaker Linearization & Associated Laguerre Ladder**: Exact differential-ring equivalence between the prime Riccati loop DSE and the 1D radial Coulomb/Whittaker Schrödinger equation (`turning point P = 1/4`), plus the exact Associated-Laguerre `L_{N-1}^{(1)}` ladder for all `N`.
  - **Universal Pauli-Stack Stieltjes S-Fraction Theorem**: Exact derivative identities (`pauliQR_derivs`) and Riccati Wronskian (`laguerre_sfraction_riccati_wronskian`) proving for every `N = m + 1 ≥ 1` that the finite Pauli-excluding stack S-fraction (`s_{2j-1} = s_{2j} = 1 - j/N`) solves `Z_N = P + Z_N² - (1/N) P² Z_N'`.

## Building

Requires Lean 4 (`v4.36.0`, specified in [`lean-toolchain`](lean-toolchain)):

```sh
cd lean
lake build
```
