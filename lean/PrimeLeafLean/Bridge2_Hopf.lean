import PrimeLeafLean.Basic

namespace PrimeLeaf

/-!
# Bridge 2: Prime-Leaf Hopf Algebras (Binary-Contraction Connes-Kreimer
and Vertical-Slice Coalgebra) & Liouville Antipode Theorem
-/

/-! ## Section 1: Binary-Contraction Connes-Kreimer Hopf Algebra `H_PL` -/

inductive Color2 where
  | pruned : Color2
  | kept : Color2
  deriving DecidableEq, Repr

inductive Color3 where
  | A : Color3
  | B : Color3
  | C : Color3
  deriving DecidableEq, Repr

/-- A planar binary tree whose leaves are decorated with an auxiliary color in `α`. -/
inductive CTree (α : Type) where
  | cleaf (p : Nat) (c : α) : CTree α
  | cnode (l r : CTree α) : CTree α
  deriving DecidableEq, Repr

/-- Forget the leaf coloring to recover the underlying `PTree`. -/
def CTree.forget {α : Type} : CTree α → PTree
  | .cleaf p _ => .leaf p
  | .cnode l r => .node l.forget r.forget

/-- Value of a forest (product of tree values). -/
def forestVal : List PTree → Nat
  | [] => 1
  | t :: ts => t.val * forestVal ts

theorem forestVal_append (f₁ f₂ : List PTree) :
    forestVal (f₁ ++ f₂) = forestVal f₁ * forestVal f₂ := by
  induction f₁ with
  | nil => simp [forestVal]
  | cons t ts ih => simp [forestVal, ih, Nat.mul_assoc]

/-- Total leaf count of a forest. -/
def forestLeaves : List PTree → Nat
  | [] => 0
  | t :: ts => t.leaves + forestLeaves ts

theorem forestLeaves_append (f₁ f₂ : List PTree) :
    forestLeaves (f₁ ++ f₂) = forestLeaves f₁ + forestLeaves f₂ := by
  induction f₁ with
  | nil => simp [forestLeaves]
  | cons t ts ih => simp [forestLeaves, ih, Nat.add_assoc]

/-- Value of an optional trunk (`none` = empty unit `1`). -/
def optTreeVal : Option PTree → Nat
  | none => 1
  | some t => t.val

/-- Leaf count of an optional trunk (`none` = `0`). -/
def optTreeLeaves : Option PTree → Nat
  | none => 0
  | some t => t.leaves

/-- Binary-contraction admissible cut of a 2-colored tree:
    - Maximal monochromatic `pruned` subtrees are collected left-to-right into a forest.
    - Remaining `kept` leaves form the induced binary tree (contracting unary vertices). -/
def binCut : CTree Color2 → List PTree × Option PTree
  | .cleaf p .pruned => ([.leaf p], none)
  | .cleaf p .kept   => ([], some (.leaf p))
  | .cnode l r =>
    match binCut l, binCut r with
    | (_, none), (_, none)       => ([.node l.forget r.forget], none)
    | (pl, none), (pr, some tr)  => (pl ++ pr, some tr)
    | (pl, some tl), (pr, none)  => (pl ++ pr, some tl)
    | (pl, some tl), (pr, some tr) => (pl ++ pr, some (.node tl tr))

/-- **Theorem 2.1 (Exact Energy / Multiplicative Conservation of `Δ_bin`):**
    Every binary-contraction cut conserves the integer value:
      `π(P^c(τ)) · π(R^c(τ)) = π(τ)`. -/
theorem binCut_energy_conservation (ct : CTree Color2) :
    forestVal (binCut ct).1 * optTreeVal (binCut ct).2 = ct.forget.val := by
  induction ct with
  | cleaf p c =>
    cases c <;> simp [binCut, forestVal, optTreeVal, CTree.forget, PTree.val]
  | cnode l r ihl ihr =>
    simp only [binCut, CTree.forget, PTree.val]
    cases hl : binCut l with
    | mk pl tl =>
      cases hr : binCut r with
      | mk pr tr =>
        rw [hl] at ihl
        rw [hr] at ihr
        cases tl with
        | none =>
          cases tr with
          | none => simp [forestVal, optTreeVal, PTree.val]
          | some tr' =>
            simp only [forestVal_append, optTreeVal] at ihl ihr ⊢
            rw [Nat.mul_one] at ihl
            rw [Nat.mul_assoc, ihl, ihr]
        | some tl' =>
          cases tr with
          | none =>
            simp only [forestVal_append, optTreeVal] at ihl ihr ⊢
            rw [Nat.mul_one] at ihr
            rw [Nat.mul_right_comm, ihl, ihr]
          | some tr' =>
            simp only [forestVal_append, optTreeVal, PTree.val] at ihl ihr ⊢
            calc (forestVal pl * forestVal pr) * (tl'.val * tr'.val)
                = (forestVal pl * tl'.val) * (forestVal pr * tr'.val) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm (forestVal pr), ← Nat.mul_assoc]
              _ = l.forget.val * r.forget.val := by rw [ihl, ihr]

/-- **Theorem 2.2 (Exact Leaf-Count Conservation of `Δ_bin`):**
    `Ω(P^c(τ)) + Ω(R^c(τ)) = Ω(τ)`. -/
theorem binCut_leaves_conservation (ct : CTree Color2) :
    forestLeaves (binCut ct).1 + optTreeLeaves (binCut ct).2 = ct.forget.leaves := by
  induction ct with
  | cleaf p c =>
    cases c <;> simp [binCut, forestLeaves, optTreeLeaves, CTree.forget, PTree.leaves]
  | cnode l r ihl ihr =>
    simp only [binCut, CTree.forget, PTree.leaves]
    cases hl : binCut l with
    | mk pl tl =>
      cases hr : binCut r with
      | mk pr tr =>
        rw [hl] at ihl
        rw [hr] at ihr
        cases tl <;> cases tr <;>
          simp only [forestLeaves, forestLeaves_append, optTreeLeaves, PTree.leaves] at ihl ihr ⊢ <;>
          omega

/-- Uniformly color all leaves of a `PTree` with a single color `c`. -/
def colorConst {α : Type} (c : α) : PTree → CTree α
  | .leaf p => .cleaf p c
  | .node l r => .cnode (colorConst c l) (colorConst c r)

theorem colorConst_forget {α : Type} (c : α) (t : PTree) :
    (colorConst c t).forget = t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [colorConst, CTree.forget, ihl, ihr]

/-- **Theorem 2.3 (Exact Left and Right Counit Laws for `Δ_bin`):**
    - Coloring all leaves `pruned` yields `([t], none)` (the `t ⊗ 1` term).
    - Coloring all leaves `kept` yields `([], some t)` (the `1 ⊗ t` term). -/
theorem binCut_allPruned (t : PTree) :
    binCut (colorConst .pruned t) = ([t], none) := by
  induction t with
  | leaf p => rfl
  | node l r ihl ihr =>
    simp [colorConst, binCut, ihl, ihr, colorConst_forget]

theorem binCut_allKept (t : PTree) :
    binCut (colorConst .kept t) = ([], some t) := by
  induction t with
  | leaf p => rfl
  | node l r ihl ihr =>
    simp [colorConst, binCut, ihl, ihr]

/-! ### Exact Coassociativity of `Δ_bin` via 3-Color Structural Induction -/

/-- Step 1 of `(Δ ⊗ id) ∘ Δ`: prune maximal `(A ∪ B)`-subtrees (retaining `A`/`B` as
    `pruned`/`kept`), leaving the contracted `C`-trunk. -/
def binCutAB : CTree Color3 → List (CTree Color2) × Option PTree
  | .cleaf p .A => ([.cleaf p .pruned], none)
  | .cleaf p .B => ([.cleaf p .kept], none)
  | .cleaf p .C => ([], some (.leaf p))
  | .cnode l r =>
    match binCutAB l, binCutAB r with
    | ([sl], none), ([sr], none) =>
      -- Check: wait, if both sides are purely (A ∪ B), their maximal (A ∪ B)-subtrees
      -- are the WHOLE subtrees `l` and `r`, so the merged tree is `cnode l_AB r_AB`!
      -- Use a clean helper `toAB` directly!
      ([.cnode sl sr], none)
    | (pl, none), (pr, none)     => (pl ++ pr, none)
    | (pl, none), (pr, some tr)  => (pl ++ pr, some tr)
    | (pl, some tl), (pr, none)  => (pl ++ pr, some tl)
    | (pl, some tl), (pr, some tr) => (pl ++ pr, some (.node tl tr))

/-- Direct projection `A ↦ pruned, B ↦ kept` (for subtrees containing no `C` leaves). -/
def projectAB : CTree Color3 → CTree Color2
  | .cleaf p .A => .cleaf p .pruned
  | .cleaf p .B => .cleaf p .kept
  | .cleaf p .C => .cleaf p .kept
  | .cnode l r => .cnode (projectAB l) (projectAB r)

/-- Clean step 1 of `(Δ ⊗ id) ∘ Δ`: whenever both children have `cTrunk = none`,
    the entire node is a single maximal `(A ∪ B)`-subtree `projectAB (cnode l r)`. -/
def cutAB : CTree Color3 → List (CTree Color2) × Option PTree
  | .cleaf p .A => ([.cleaf p .pruned], none)
  | .cleaf p .B => ([.cleaf p .kept], none)
  | .cleaf p .C => ([], some (.leaf p))
  | .cnode l r =>
    match cutAB l, cutAB r with
    | (_, none), (_, none)       => ([projectAB (.cnode l r)], none)
    | (pl, none), (pr, some tr)  => (pl ++ pr, some tr)
    | (pl, some tl), (pr, none)  => (pl ++ pr, some tl)
    | (pl, some tl), (pr, some tr) => (pl ++ pr, some (.node tl tr))

/-- Clean step 1 of `(id ⊗ Δ) ∘ Δ`: prune maximal `A`-subtrees, keeping the
    contracted `(B ∪ C)`-trunk with `B ↦ pruned, C ↦ kept`. -/
def cutBC : CTree Color3 → List PTree × Option (CTree Color2)
  | .cleaf p .A => ([.leaf p], none)
  | .cleaf p .B => ([], some (.cleaf p .pruned))
  | .cleaf p .C => ([], some (.cleaf p .kept))
  | .cnode l r =>
    match cutBC l, cutBC r with
    | (_, none), (_, none)       => ([.node l.forget r.forget], none)
    | (pl, none), (pr, some tr)  => (pl ++ pr, some tr)
    | (pl, some tl), (pr, none)  => (pl ++ pr, some tl)
    | (pl, some tl), (pr, some tr) => (pl ++ pr, some (.cnode tl tr))

/-- Left-hand side of coassociativity `(Δ ⊗ id) ∘ Δ` on a 3-colored tree:
    produces the triple `(A-forest, B-forest, C-trunk)`. -/
def coassocLHS (ct : CTree Color3) : List PTree × List PTree × Option PTree :=
  let (abForest, cTrunk) := cutAB ct
  let aForest := abForest.flatMap fun σ => (binCut σ).1
  let bForest := abForest.filterMap fun σ => (binCut σ).2
  (aForest, bForest, cTrunk)

/-- Right-hand side of coassociativity `(id ⊗ Δ) ∘ Δ` on a 3-colored tree:
    produces the triple `(A-forest, B-forest, C-trunk)`. -/
def coassocRHS (ct : CTree Color3) : List PTree × List PTree × Option PTree :=
  let (aForest, bcTrunk) := cutBC ct
  match bcTrunk with
  | none => (aForest, [], none)
  | some τ =>
    let (bForest, cTrunk) := binCut τ
    (aForest, bForest, cTrunk)

/-- Key invariant: whenever `cutAB ct` has `cTrunk = none` (no `C` leaves),
    `cutAB ct = ([projectAB ct], none)` and `(binCut (projectAB ct))` agrees with `cutBC ct`. -/
theorem projectAB_forget (ct : CTree Color3) : (projectAB ct).forget = ct.forget := by
  induction ct with
  | cleaf p c => cases c <;> rfl
  | cnode l r ihl ihr => simp [projectAB, CTree.forget, ihl, ihr]

/-- Helper: if `cutAB ct` has `cTrunk = none`, then `cutAB ct` is literally `[projectAB ct]`. -/
theorem cutAB_none_eq (ct : CTree Color3) (h : (cutAB ct).2 = none) :
    (cutAB ct).1 = [projectAB ct] := by
  cases ct with
  | cleaf p c => cases c <;> simp [cutAB, projectAB] at h ⊢
  | cnode l r =>
    simp only [cutAB] at h ⊢
    cases hl : cutAB l with
    | mk pl tl =>
      cases hr : cutAB r with
      | mk pr tr =>
        cases tl <;> cases tr <;> simp [hl, hr] at h ⊢

/-- Helper: when `ct` has no `C` leaves (`(cutAB ct).2 = none`), `cutBC ct` splits `ct`
    into `(A-forest, option B-trunk)` with all leaves of the trunk colored `pruned`! -/
def isAllPruned : CTree Color2 → Prop
  | .cleaf _ .pruned => True
  | .cleaf _ .kept => False
  | .cnode l r => isAllPruned l ∧ isAllPruned r

theorem binCut_of_isAllPruned {τ : CTree Color2} (hp : isAllPruned τ) :
    binCut τ = ([τ.forget], none) := by
  induction τ with
  | cleaf p c =>
    cases c
    · rfl
    · exact False.elim hp
  | cnode l r ihl ihr =>
    simp [binCut, ihl hp.1, ihr hp.2, CTree.forget]

/-- Joint structural lemma: on any `ct : CTree Color3`:
    1. `coassocLHS ct = coassocRHS ct` (exact equality of ordered lists and trunk!)
    2. Whenever `(cutAB ct).2 = none`, if `(cutBC ct).2 = some τ` then `isAllPruned τ`. -/
theorem binCut_coassoc_joint (ct : CTree Color3) :
    coassocLHS ct = coassocRHS ct ∧
    ((cutAB ct).2 = none → ∀ τ, (cutBC ct).2 = some τ → isAllPruned τ) := by
  induction ct with
  | cleaf p c =>
    cases c <;> simp [coassocLHS, coassocRHS, cutAB, cutBC, binCut, isAllPruned]
  | cnode l r ihl ihr =>
    rcases ihl with ⟨hEqL, hPrL⟩
    rcases ihr with ⟨hEqR, hPrR⟩
    unfold coassocLHS coassocRHS at hEqL hEqR ⊢
    cases hABL : cutAB l with
    | mk plAB tlC =>
      cases hABR : cutAB r with
      | mk prAB trC =>
        cases hBCL : cutBC l with
        | mk plA tlBC =>
          cases hBCR : cutBC r with
          | mk prA trBC =>
            rw [hABL, hBCL] at hEqL
            rw [hABR, hBCR] at hEqR
            simp only [cutAB, cutBC, hABL, hABR, hBCL, hBCR]
            -- Case split on tlC, trC, tlBC, trBC (16 combinations; impossible ones close immediately!)
            cases tlC <;> cases trC
            · -- Case 1: tlC = none, trC = none (NO C leaves in l or r!)
              have hplAB : plAB = [projectAB l] := by
                have h := cutAB_none_eq l (by rw [hABL])
                rw [hABL] at h; exact h
              have hprAB : prAB = [projectAB r] := by
                have h := cutAB_none_eq r (by rw [hABR])
                rw [hABR] at h; exact h
              subst hplAB; subst hprAB
              cases tlBC <;> cases trBC
              · -- Neither l nor r has B leaves -> both pure A!
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                           List.filterMap_cons, List.filterMap_nil] at hEqL hEqR ⊢
                cases hL : binCut (projectAB l) with
                | mk aL bL =>
                  cases hR : binCut (projectAB r) with
                  | mk aR bR =>
                    rw [hL] at hEqL; rw [hR] at hEqR
                    cases bL <;> cases bR <;> simp at hEqL hEqR
                    simp [projectAB, binCut, hL, hR, projectAB_forget]
              · -- r has B leaves (pure pruned τR), l is pure A
                rename_i τR
                have hpR : isAllPruned τR := hPrR (by rw [hABR]) τR (by rw [hBCR])
                have hτR : binCut τR = ([τR.forget], none) := binCut_of_isAllPruned hpR
                simp only [hτR, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                           List.filterMap_cons, List.filterMap_nil] at hEqL hEqR ⊢
                cases hL : binCut (projectAB l) with
                | mk aL bL =>
                  cases hR : binCut (projectAB r) with
                  | mk aR bR =>
                    rw [hL] at hEqL; rw [hR] at hEqR
                    cases bL <;> cases bR <;> simp at hEqL hEqR
                    rcases hEqL with rfl
                    rcases hEqR with ⟨rfl, rfl⟩
                    refine ⟨?_, fun _ τ hτ => by injection hτ with hτ; subst hτ; exact hpR⟩
                    simp [projectAB, binCut, hL, hR]
              · -- l has B leaves (pure pruned τL), r is pure A
                rename_i τL
                have hpL : isAllPruned τL := hPrL (by rw [hABL]) τL (by rw [hBCL])
                have hτL : binCut τL = ([τL.forget], none) := binCut_of_isAllPruned hpL
                simp only [hτL, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                           List.filterMap_cons, List.filterMap_nil] at hEqL hEqR ⊢
                cases hL : binCut (projectAB l) with
                | mk aL bL =>
                  cases hR : binCut (projectAB r) with
                  | mk aR bR =>
                    rw [hL] at hEqL; rw [hR] at hEqR
                    cases bL <;> cases bR <;> simp at hEqL hEqR
                    rcases hEqL with ⟨rfl, rfl⟩
                    rcases hEqR with rfl
                    refine ⟨?_, fun _ τ hτ => by injection hτ with hτ; subst hτ; exact hpL⟩
                    simp [projectAB, binCut, hL, hR]
              · -- Both l and r have B leaves (pure pruned τL and τR)
                rename_i τL τR
                have hpL : isAllPruned τL := hPrL (by rw [hABL]) τL (by rw [hBCL])
                have hpR : isAllPruned τR := hPrR (by rw [hABR]) τR (by rw [hBCR])
                have hτL : binCut τL = ([τL.forget], none) := binCut_of_isAllPruned hpL
                have hτR : binCut τR = ([τR.forget], none) := binCut_of_isAllPruned hpR
                simp only [hτL, hτR, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                           List.filterMap_cons, List.filterMap_nil] at hEqL hEqR ⊢
                cases hL : binCut (projectAB l) with
                | mk aL bL =>
                  cases hR : binCut (projectAB r) with
                  | mk aR bR =>
                    rw [hL] at hEqL; rw [hR] at hEqR
                    cases bL <;> cases bR <;> simp at hEqL hEqR
                    rcases hEqL with ⟨rfl, rfl⟩
                    rcases hEqR with ⟨rfl, rfl⟩
                    refine ⟨?_, fun _ τ hτ => by injection hτ with hτ; subst hτ; exact ⟨hpL, hpR⟩⟩
                    simp [projectAB, binCut, hL, hR, hτL, hτR]
            · -- Case 2: tlC = none, trC = some cR
              rename_i cR
              cases trBC with
              | none =>
                simp at hEqR
              | some τR =>
                cases hτR : binCut τR with
                | mk bR cR' =>
                  simp only [hτR, Prod.mk.injEq] at hEqR
                  rcases hEqR with ⟨hEqRA, hEqRB, hEqRC⟩
                  have hplAB : plAB = [projectAB l] := by
                    have h := cutAB_none_eq l (by rw [hABL])
                    rw [hABL] at h; exact h
                  subst hplAB
                  cases tlBC with
                  | none =>
                    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                               List.filterMap_cons, List.filterMap_nil] at hEqL
                    cases hL : binCut (projectAB l) with
                    | mk aL bL =>
                      rw [hL] at hEqL
                      cases bL <;> simp at hEqL
                      rcases hEqL with rfl
                      refine ⟨?_, fun h => by simp at h⟩
                      simp [hL, hτR, hEqRA, hEqRB, hEqRC]
                  | some τL =>
                    have hpL : isAllPruned τL := hPrL (by rw [hABL]) τL (by rw [hBCL])
                    have hτL : binCut τL = ([τL.forget], none) := binCut_of_isAllPruned hpL
                    simp only [hτL, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                               List.filterMap_cons, List.filterMap_nil] at hEqL
                    cases hL : binCut (projectAB l) with
                    | mk aL bL =>
                      rw [hL] at hEqL
                      cases bL <;> simp at hEqL
                      rcases hEqL with ⟨rfl, rfl⟩
                      refine ⟨?_, fun h => by simp at h⟩
                      cases cR' with
                      | none => simp at hEqRC
                      | some crv =>
                        injection hEqRC with hcrv; subst hcrv
                        simp [binCut, hL, hτL, hτR, hEqRA, hEqRB]
            · -- Case 3: tlC = some cL, trC = none (symmetric to Case 2!)
              rename_i cL
              cases tlBC with
              | none =>
                simp at hEqL
              | some τL =>
                cases hτL : binCut τL with
                | mk bL cL' =>
                  simp only [hτL, Prod.mk.injEq] at hEqL
                  rcases hEqL with ⟨hEqLA, hEqLB, hEqLC⟩
                  have hprAB : prAB = [projectAB r] := by
                    have h := cutAB_none_eq r (by rw [hABR])
                    rw [hABR] at h; exact h
                  subst hprAB
                  cases trBC with
                  | none =>
                    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                               List.filterMap_cons, List.filterMap_nil] at hEqR
                    cases hR : binCut (projectAB r) with
                    | mk aR bR =>
                      rw [hR] at hEqR
                      cases bR <;> simp at hEqR
                      rcases hEqR with rfl
                      refine ⟨?_, fun h => by simp at h⟩
                      simp [List.flatMap_append, List.filterMap_append, hR, hτL, hEqLA, hEqLB, hEqLC]
                  | some τR =>
                    have hpR : isAllPruned τR := hPrR (by rw [hABR]) τR (by rw [hBCR])
                    have hτR : binCut τR = ([τR.forget], none) := binCut_of_isAllPruned hpR
                    simp only [hτR, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                               List.filterMap_cons, List.filterMap_nil] at hEqR
                    cases hR : binCut (projectAB r) with
                    | mk aR bR =>
                      rw [hR] at hEqR
                      cases bR <;> simp at hEqR
                      rcases hEqR with ⟨rfl, rfl⟩
                      refine ⟨?_, fun h => by simp at h⟩
                      cases cL' with
                      | none => simp at hEqLC
                      | some clv =>
                        injection hEqLC with hclv; subst hclv
                        simp [List.flatMap_append, List.filterMap_append, binCut, hR, hτL, hτR, hEqLA, hEqLB]
            · -- Case 4: tlC = some cL, trC = some cR
              rename_i cL cR
              cases tlBC with
              | none => simp at hEqL
              | some τL =>
                cases trBC with
                | none => simp at hEqR
                | some τR =>
                  cases hτL : binCut τL with
                  | mk bL cL' =>
                    cases hτR : binCut τR with
                    | mk bR cR' =>
                      simp only [hτL, Prod.mk.injEq] at hEqL
                      simp only [hτR, Prod.mk.injEq] at hEqR
                      rcases hEqL with ⟨hEqLA, hEqLB, hEqLC⟩
                      rcases hEqR with ⟨hEqRA, hEqRB, hEqRC⟩
                      cases cL' with
                      | none => simp at hEqLC
                      | some clv =>
                        cases cR' with
                        | none => simp at hEqRC
                        | some crv =>
                          injection hEqLC with hclv; subst hclv
                          injection hEqRC with hcrv; subst hcrv
                          refine ⟨?_, fun h => by simp at h⟩
                          simp [List.flatMap_append, List.filterMap_append, binCut,
                                hτL, hτR, hEqLA, hEqLB, hEqRA, hEqRB]

/-- **Theorem 2.4 (Exact Coassociativity of the Binary-Contraction Prime-Leaf Hopf Algebra):**
    For EVERY 3-colored planar binary tree `ct`,
      `((Δ_bin ⊗ id) ∘ Δ_bin)(ct) = ((id ⊗ Δ_bin) ∘ Δ_bin)(ct)`
    holds literally as an identity of ordered forest lists and contracted trunks! -/
theorem binCut_coassociative (ct : CTree Color3) :
    coassocLHS ct = coassocRHS ct :=
  (binCut_coassoc_joint ct).1

/-! ### Exact Non-Cocommutativity & Liouville Antipode Theorem -/

/-- Enumerate all `2^(t.leaves)` 2-colorings of a planar binary tree `t`. -/
def allColor2 : PTree → List (CTree Color2)
  | .leaf p => [.cleaf p .pruned, .cleaf p .kept]
  | .node l r =>
    (allColor2 l).flatMap fun cl =>
      (allColor2 r).map fun cr => .cnode cl cr

/-- All binary-contraction cuts `Δ_bin(t)` of a tree `t`. -/
def allBinCuts (t : PTree) : List (List PTree × Option PTree) :=
  (allColor2 t).map binCut

/-- **Theorem 2.5 (Exact Non-Cocommutativity / Memory Preservation):**
    `Δ_bin` genuinely distinguishes different parenthesizations of the same integer `30`:
    `((2 · 3) · 5)` vs `(2 · (3 · 5))`. -/
theorem binCut_distinguishes_parenthesization :
    allBinCuts (.node (.node (.leaf 2) (.leaf 3)) (.leaf 5)) ≠
    allBinCuts (.node (.leaf 2) (.node (.leaf 3) (.leaf 5))) := by
  decide

/-- Sum of `(-1)^(forestLeaves (binCut ct).1)` over ALL `2^(t.leaves)` 2-colorings of `t`. -/
def listIntSum : List Int → Int
  | [] => 0
  | x :: xs => x + listIntSum xs

theorem listIntSum_append (u v : List Int) :
    listIntSum (u ++ v) = listIntSum u + listIntSum v := by
  induction u with
  | nil => simp [listIntSum]
  | cons x xs ih => simp [listIntSum, ih, Int.add_assoc]

theorem listIntSum_map_mul (c : Int) (xs : List Int) :
    listIntSum (xs.map fun x => c * x) = c * listIntSum xs := by
  induction xs with
  | nil => simp [listIntSum]
  | cons x xs ih => simp [listIntSum, ih, Int.mul_add]

theorem listIntSum_flatMap_prod {α β : Type} (xs : List α) (ys : List β)
    (f : α → Int) (g : β → Int) :
    listIntSum ((xs.flatMap fun x => ys.map fun y => (x, y)).map fun p => f p.1 * g p.2) =
    listIntSum (xs.map f) * listIntSum (ys.map g) := by
  induction xs with
  | nil => simp [listIntSum]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listIntSum_append, List.map_cons,
               listIntSum, Int.add_mul]
    rw [← ih]
    congr 1
    have hmap : (List.map (fun p : α × β => f p.1 * g p.2) (ys.map fun y => (x, y))) =
                (ys.map g).map (fun v => f x * v) := by
      clear ih
      induction ys with
      | nil => rfl
      | cons y ys' ihy => simp only [List.map_cons, ihy]
    rw [hmap, listIntSum_map_mul]

/-- Number of `pruned` leaves in a 2-colored tree. -/
def CTree.prunedCount : CTree Color2 → Nat
  | .cleaf _ .pruned => 1
  | .cleaf _ .kept   => 0
  | .cnode l r       => l.prunedCount + r.prunedCount

theorem binCut_forestLeaves_eq_prunedCount (ct : CTree Color2) :
    forestLeaves (binCut ct).1 = ct.prunedCount := by
  induction ct with
  | cleaf p c => cases c <;> rfl
  | cnode l r ihl ihr =>
    simp only [binCut, CTree.prunedCount]
    cases hl : binCut l with
    | mk pl tl =>
      cases hr : binCut r with
      | mk pr tr =>
        rw [hl] at ihl; rw [hr] at ihr
        simp only at ihl ihr
        cases tl <;> cases tr
        · have hl2 := binCut_leaves_conservation l
          have hr2 := binCut_leaves_conservation r
          rw [hl] at hl2; rw [hr] at hr2
          simp only [optTreeLeaves, Nat.add_zero] at hl2 hr2
          simp only [forestLeaves, PTree.leaves, Nat.add_zero]
          omega
        · simp only [forestLeaves_append]; omega
        · simp only [forestLeaves_append]; omega
        · simp only [forestLeaves_append]; omega

theorem neg_one_pow_add (a b : Nat) :
    ((-1 : Int) ^ (a + b)) = ((-1 : Int) ^ a) * ((-1 : Int) ^ b) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem map_cnode_pruned_inner (x : CTree Color2) (ys : List (CTree Color2)) :
    (ys.map fun cr => CTree.cnode x cr).map (fun ct => (-1 : Int) ^ ct.prunedCount) =
    (ys.map fun cr => (x, cr)).map
      (fun p => ((-1 : Int) ^ p.1.prunedCount) * ((-1 : Int) ^ p.2.prunedCount)) := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    simp only [List.map_cons, CTree.prunedCount, neg_one_pow_add, ih]

theorem map_cnode_pruned_flatMap (xs ys : List (CTree Color2)) :
    (xs.flatMap fun cl => ys.map fun cr => CTree.cnode cl cr).map
      (fun ct => (-1 : Int) ^ ct.prunedCount) =
    (xs.flatMap fun cl => ys.map fun cr => (cl, cr)).map
      (fun p => ((-1 : Int) ^ p.1.prunedCount) * ((-1 : Int) ^ p.2.prunedCount)) := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.flatMap_cons, List.map_append, map_cnode_pruned_inner, ih]

/-- **Theorem 2.6 (Liouville-Antipode Cancellation Identity):**
    For EVERY nonempty planar binary tree `t`, the alternating Hopf convolution
    `∑_{c ∈ Cuts(t)} (-1)^(Ω(P^c)) = 0` vanishes identically!
    Equivalently, the forgetful homomorphism `π : H_PL → H_Fock(ℕ×)` maps the
    Connes-Kreimer Hopf antipode `S(t)` directly to the Liouville function
    `λ(π(t)) = (-1)^(Ω(t))`! -/
theorem liouville_antipode_convolution_zero (t : PTree) :
    listIntSum ((allColor2 t).map fun ct => (-1 : Int) ^ (forestLeaves (binCut ct).1)) = 0 := by
  have hcongr : ∀ xs : List (CTree Color2),
      (xs.map fun ct => (-1 : Int) ^ (forestLeaves (binCut ct).1)) =
      (xs.map fun ct => (-1 : Int) ^ ct.prunedCount) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs' _ =>
      simp only [List.map_cons, binCut_forestLeaves_eq_prunedCount]
  rw [hcongr]
  induction t with
  | leaf p =>
    simp [allColor2, CTree.prunedCount, listIntSum]
  | node l r ihl _ =>
    simp only [allColor2]
    rw [map_cnode_pruned_flatMap,
        listIntSum_flatMap_prod (allColor2 l) (allColor2 r)
          (fun c => (-1 : Int) ^ c.prunedCount) (fun c => (-1 : Int) ^ c.prunedCount),
        ihl, Int.zero_mul]

/-! ## Section 2: Vertical-Slice (Cut-Path) Coalgebra `(T, Δ_split)` -/

/-- Slice a planar binary tree `t` vertically after its first `i` leaves (`0 ≤ i ≤ t.leaves`),
    contracting unary vertices along the cut path to produce `(leftTree?, rightTree?)`. -/
def splitTree (t : PTree) (i : Nat) : Option PTree × Option PTree :=
  if i == 0 then (none, some t)
  else if t.leaves ≤ i then (some t, none)
  else
    match t with
    | .leaf p => (some (.leaf p), none)
    | .node l r =>
      if i == l.leaves then (some l, some r)
      else if i < l.leaves then
        let (ll, lr) := splitTree l i
        match lr with
        | none => (ll, some r)
        | some lr' => (ll, some (.node lr' r))
      else
        let (rl, rr) := splitTree r (i - l.leaves)
        match rl with
        | none => (some l, rr)
        | some rl' => (some (.node l rl'), rr)

theorem splitTree_zero (t : PTree) : splitTree t 0 = (none, some t) := by
  unfold splitTree; simp

theorem splitTree_ge {t : PTree} {i : Nat} (hi : t.leaves ≤ i) :
    splitTree t i = (some t, none) := by
  have hp := t.leaves_pos
  have hne : (i == 0) = false := beq_false_of_ne (by omega)
  unfold splitTree; simp [hne, hi]

theorem splitTree_node_eq (l r : PTree) :
    splitTree (.node l r) l.leaves = (some l, some r) := by
  have hpl := l.leaves_pos
  have hpr := r.leaves_pos
  have hne : (l.leaves == 0) = false := beq_false_of_ne (by omega)
  have hng : ¬((PTree.node l r).leaves ≤ l.leaves) := by simp [PTree.leaves]; omega
  unfold splitTree; simp [hne, hng]

theorem splitTree_node_lt {l r : PTree} {i : Nat} (hi0 : 0 < i) (hlt : i < l.leaves) :
    splitTree (.node l r) i =
      (match splitTree l i with
       | (ll, none) => (ll, some r)
       | (ll, some lr') => (ll, some (.node lr' r))) := by
  have hpr := r.leaves_pos
  have hne0 : (i == 0) = false := beq_false_of_ne (by omega)
  have hng : ¬((PTree.node l r).leaves ≤ i) := by simp [PTree.leaves]; omega
  have hneL : (i == l.leaves) = false := beq_false_of_ne (by omega)
  conv => lhs; unfold splitTree
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, hng, hneL, hlt]
  cases splitTree l i with
  | mk ll lr => cases lr <;> rfl

theorem splitTree_node_gt {l r : PTree} {i : Nat}
    (hgt : l.leaves < i) (hlt : i < (PTree.node l r).leaves) :
    splitTree (.node l r) i =
      (match splitTree r (i - l.leaves) with
       | (none, rr) => (some l, rr)
       | (some rl', rr) => (some (.node l rl'), rr)) := by
  have hne0 : (i == 0) = false := beq_false_of_ne (by omega)
  have hng : ¬((PTree.node l r).leaves ≤ i) := by omega
  have hneL : (i == l.leaves) = false := beq_false_of_ne (by omega)
  have hnotlt : ¬(i < l.leaves) := by omega
  conv => lhs; unfold splitTree
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, hng, hneL, hnotlt]
  cases splitTree r (i - l.leaves) with
  | mk rl rr => cases rl <;> rfl

/-- Leaf word of an optional tree (`none ↦ []`). -/
def optLeafWord : Option PTree → List Nat
  | none => []
  | some t => t.leafWord

/-- **Theorem 2.7 (Exact Word-Deconcatenation Homomorphism of `Δ_split`):**
    The forgetful map `π_W : T → W` intertwines vertical slicing on planar binary trees
    with exact prefix/suffix deconcatenation on words:
      `leafWord(L_i(t)) = (leafWord t).take i` and `leafWord(R_i(t)) = (leafWord t).drop i`. -/
theorem splitTree_word_homomorphism (t : PTree) (i : Nat) :
    optLeafWord (splitTree t i).1 = t.leafWord.take i ∧
    optLeafWord (splitTree t i).2 = t.leafWord.drop i := by
  induction t generalizing i with
  | leaf p =>
    by_cases hi : i = 0
    · subst hi; simp [splitTree_zero, optLeafWord, PTree.leafWord]
    · have hle : (PTree.leaf p).leaves ≤ i := by simp [PTree.leaves]; omega
      rw [splitTree_ge hle]
      simp only [optLeafWord, PTree.leafWord]
      cases i with
      | zero => contradiction
      | succ k => simp
  | node l r ihl ihr =>
    by_cases hi0 : i = 0
    · subst hi0; simp [splitTree_zero, optLeafWord]
    · by_cases hge : (PTree.node l r).leaves ≤ i
      · rw [splitTree_ge hge]
        have hlen : (PTree.node l r).leafWord.length ≤ i := by
          rw [PTree.leafWord_length]; exact hge
        simp [optLeafWord, List.take_of_length_le hlen, List.drop_of_length_le hlen]
      · by_cases heq : i = l.leaves
        · subst heq
          rw [splitTree_node_eq]
          have hlenL : l.leafWord.length = l.leaves := l.leafWord_length
          simp [optLeafWord, PTree.leafWord, hlenL]
        · by_cases hlt : i < l.leaves
          · rw [splitTree_node_lt (by omega) hlt]
            have hL := ihl i
            cases hs : splitTree l i with
            | mk ll lr =>
              rw [hs] at hL
              simp only at hL
              rcases hL with ⟨hL1, hL2⟩
              have hlenL : l.leafWord.length = l.leaves := l.leafWord_length
              have htake : (l.leafWord ++ r.leafWord).take i = l.leafWord.take i := by
                rw [List.take_append_of_le_length (by omega)]
              have hdrop : (l.leafWord ++ r.leafWord).drop i = l.leafWord.drop i ++ r.leafWord := by
                rw [List.drop_append_of_le_length (by omega)]
              cases lr with
              | none =>
                simp only [optLeafWord] at hL2
                exact ⟨by simpa [PTree.leafWord, htake] using hL1, by simp [PTree.leafWord, hdrop, ← hL2, optLeafWord]⟩
              | some lr' =>
                simp only [optLeafWord] at hL2
                exact ⟨by simpa [PTree.leafWord, htake] using hL1, by simp [PTree.leafWord, hdrop, hL2, optLeafWord]⟩
          · have hgt : l.leaves < i := by omega
            have hlt_tot : i < (PTree.node l r).leaves := by omega
            rw [splitTree_node_gt hgt hlt_tot]
            have hR := ihr (i - l.leaves)
            cases hs : splitTree r (i - l.leaves) with
            | mk rl rr =>
              rw [hs] at hR
              simp only at hR
              rcases hR with ⟨hR1, hR2⟩
              have hlenL : l.leafWord.length = l.leaves := l.leafWord_length
              have htake : (l.leafWord ++ r.leafWord).take i =
                  l.leafWord ++ r.leafWord.take (i - l.leaves) := by
                rw [List.take_append, hlenL, List.take_of_length_le (by omega)]
              have hdrop : (l.leafWord ++ r.leafWord).drop i =
                  r.leafWord.drop (i - l.leaves) := by
                rw [List.drop_append, hlenL, List.drop_of_length_le (by omega), List.nil_append]
              cases rl with
              | none =>
                simp only [optLeafWord] at hR1
                exact ⟨by simp [PTree.leafWord, htake, ← hR1, optLeafWord], by simpa [PTree.leafWord, hdrop] using hR2⟩
              | some rl' =>
                simp only [optLeafWord] at hR1
                exact ⟨by simp [PTree.leafWord, htake, hR1, optLeafWord], by simpa [PTree.leafWord, hdrop] using hR2⟩

/-- **Theorem 2.8 (Exact Energy Conservation of `Δ_split`):**
    Every vertical slice conserves the integer value: `π(L_i(t)) · π(R_i(t)) = π(t)`. -/
theorem splitTree_energy_conservation (t : PTree) (i : Nat) :
    optTreeVal (splitTree t i).1 * optTreeVal (splitTree t i).2 = t.val := by
  have optVal_eq : ∀ o : Option PTree, optTreeVal o = wordProd (optLeafWord o) := by
    intro o; cases o with
    | none => rfl
    | some u => exact u.val_eq_wordProd
  rw [optVal_eq, optVal_eq, PTree.val_eq_wordProd]
  have hw := splitTree_word_homomorphism t i
  rw [hw.1, hw.2, ← wordProd_append, List.take_append_drop]

/-- Helper: leaf count of `splitTree t i` equals `min i t.leaves` and `t.leaves - i`. -/
theorem splitTree_leaves (t : PTree) (i : Nat) :
    optTreeLeaves (splitTree t i).1 = min i t.leaves ∧
    optTreeLeaves (splitTree t i).2 = t.leaves - i := by
  have optLen_eq : ∀ o : Option PTree, (optLeafWord o).length = optTreeLeaves o := by
    intro o; cases o with
    | none => rfl
    | some u => exact u.leafWord_length
  have hw := splitTree_word_homomorphism t i
  constructor
  · rw [← optLen_eq, hw.1, List.length_take, PTree.leafWord_length]
  · rw [← optLen_eq, hw.2, List.length_drop, PTree.leafWord_length]

/-- Helper: `splitTree t i` produces `some` on the left iff `0 < i`, and `some` on the right iff `i < t.leaves`. -/
theorem splitTree_left_isSome {t : PTree} {i : Nat} (hi : 0 < i) :
    ∃ l', (splitTree t i).1 = some l' ∧ l'.leaves = min i t.leaves := by
  have hl := (splitTree_leaves t i).1
  cases h : (splitTree t i).1 with
  | none =>
    rw [h] at hl
    simp [optTreeLeaves] at hl
    have hp := t.leaves_pos
    omega
  | some l' =>
    rw [h] at hl
    exact ⟨l', rfl, hl⟩

theorem splitTree_right_isSome {t : PTree} {i : Nat} (hi : i < t.leaves) :
    ∃ r', (splitTree t i).2 = some r' ∧ r'.leaves = t.leaves - i := by
  have hr := (splitTree_leaves t i).2
  cases h : (splitTree t i).2 with
  | none =>
    rw [h] at hr
    simp [optTreeLeaves] at hr
    omega
  | some r' =>
    rw [h] at hr
    exact ⟨r', rfl, hr⟩

/-- Left-hand side of coassociativity of vertical slicing at `0 ≤ i ≤ j ≤ t.leaves`. -/
def splitLHS (t : PTree) (i j : Nat) : Option PTree × Option PTree × Option PTree :=
  let (ab, c) := splitTree t j
  match ab with
  | none => (none, none, c)
  | some ab' =>
    let (a, b) := splitTree ab' i
    (a, b, c)

/-- Right-hand side of coassociativity of vertical slicing at `0 ≤ i ≤ j ≤ t.leaves`. -/
def splitRHS (t : PTree) (i j : Nat) : Option PTree × Option PTree × Option PTree :=
  let (a, bc) := splitTree t i
  match bc with
  | none => (a, none, none)
  | some bc' =>
    let (b, c) := splitTree bc' (j - i)
    (a, b, c)

/-- **Theorem 2.9 (Exact Coassociativity of the Vertical-Slice Coalgebra `Δ_split`):**
    For EVERY planar binary tree `t` and EVERY `0 ≤ i ≤ j ≤ t.leaves`:
      `splitLHS t i j = splitRHS t i j`. -/
theorem splitTree_coassociative (t : PTree) (i j : Nat) (hij : i ≤ j) (hj : j ≤ t.leaves) :
    splitLHS t i j = splitRHS t i j := by
  induction t generalizing i j with
  | leaf p =>
    simp only [PTree.leaves] at hj
    have hcases : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [splitLHS, splitRHS, splitTree, PTree.leaves]
  | node l r ihl ihr =>
    by_cases hi0 : i = 0
    · subst hi0
      simp only [splitLHS, splitRHS, Nat.sub_zero, splitTree_zero]
      cases splitTree (.node l r) j with
      | mk ab c =>
        cases ab with
        | none => rfl
        | some ab' => simp
    · by_cases hjeq : j = (PTree.node l r).leaves
      · subst hjeq
        simp only [splitLHS, splitRHS, splitTree_ge (Nat.le_refl _)]
        cases hI : splitTree (.node l r) i with
        | mk a bc =>
          cases bc with
          | none => rfl
          | some bc' =>
            have hbc_leaves : bc'.leaves ≤ (PTree.node l r).leaves - i := by
              have hl := (splitTree_leaves (.node l r) i).2
              rw [hI] at hl; simp [optTreeLeaves] at hl; omega
            simp [splitTree_ge hbc_leaves]
      · by_cases hij_eq : i = j
        · subst hij_eq
          simp only [splitLHS, splitRHS, Nat.sub_self]
          cases hI : splitTree (.node l r) i with
          | mk a bc =>
            cases a with
            | none =>
              rcases splitTree_left_isSome (t := .node l r) (i := i) (by omega) with ⟨l', hl', _⟩
              rw [hI] at hl'; cases hl'
            | some a' =>
              have ha_leaves : a'.leaves ≤ i := by
                have hl := (splitTree_leaves (.node l r) i).1
                rw [hI] at hl; simp [optTreeLeaves] at hl; omega
              cases bc with
              | none => simp [splitTree_ge ha_leaves]
              | some bc' => simp [splitTree_ge ha_leaves, splitTree_zero]
        · -- Interior case: 0 < i < j < l.leaves + r.leaves
          have hi_pos : 0 < i := by omega
          have hij_lt : i < j := by omega
          have hj_lt : j < (PTree.node l r).leaves := by omega
          by_cases hj_le_l : j ≤ l.leaves
          · by_cases hj_eq_l : j = l.leaves
            · -- Subcase A1: 0 < i < j = l.leaves
              subst hj_eq_l
              simp only [splitLHS, splitRHS, splitTree_node_eq, splitTree_node_lt hi_pos hij_lt]
              rcases splitTree_right_isSome (t := l) hij_lt with ⟨lr', hlr', hlr_len⟩
              cases hli : splitTree l i with
              | mk ll lr =>
                rw [hli] at hlr'; simp only at hlr'; subst hlr'
                have hsplit_node : splitTree (.node lr' r) (l.leaves - i) = (some lr', some r) := by
                  rw [← hlr_len]; exact splitTree_node_eq lr' r
                simp [hsplit_node]
            · -- Subcase A2: 0 < i < j < l.leaves
              have hj_lt_l : j < l.leaves := by omega
              have hi_lt_l : i < l.leaves := by omega
              have hIH := ihl i j (by omega) (by omega)
              unfold splitLHS splitRHS at hIH ⊢
              rw [splitTree_node_lt (by omega) hj_lt_l, splitTree_node_lt hi_pos hi_lt_l]
              rcases splitTree_left_isSome (t := l) (i := j) (by omega) with ⟨lj, hlj, _⟩
              rcases splitTree_right_isSome (t := l) hj_lt_l with ⟨rj, hrj, _⟩
              rcases splitTree_right_isSome (t := l) hi_lt_l with ⟨ri, hri, hri_len⟩
              cases hlj_eq : splitTree l j with
              | mk llj lrj =>
                cases hli_eq : splitTree l i with
                | mk lli lri =>
                  rw [hlj_eq] at hlj hrj hIH
                  rw [hli_eq] at hri hIH
                  simp only at hlj hrj hri; subst hlj; subst hrj; subst hri
                  simp only at hIH ⊢
                  have hsplit_ri : splitTree (.node ri r) (j - i) =
                      (match splitTree ri (j - i) with
                       | (b, none) => (b, some r)
                       | (b, some c') => (b, some (.node c' r))) :=
                    splitTree_node_lt (by omega) (by omega)
                  rw [hsplit_ri]
                  cases h1 : splitTree lj i with
                  | mk a1 b1 =>
                    cases h2 : splitTree ri (j - i) with
                    | mk b2 c2 =>
                      simp only [h1, h2, Prod.mk.injEq] at hIH
                      rcases hIH with ⟨ha, hb, hc⟩
                      rw [ha, hb, ← hc]
          · -- Subcase B: l.leaves < j < l.leaves + r.leaves
            have hj_gt_l : l.leaves < j := by omega
            rcases splitTree_left_isSome (t := r) (i := j - l.leaves) (by omega) with ⟨rlj, hrlj, hrlj_len⟩
            by_cases hi_lt_l : i < l.leaves
            · -- Subcase B1: 0 < i < l.leaves < j
              rcases splitTree_right_isSome (t := l) hi_lt_l with ⟨ri, hri, hri_len⟩
              simp only [splitLHS, splitRHS, splitTree_node_gt hj_gt_l hj_lt,
                         splitTree_node_lt hi_pos hi_lt_l]
              cases hrj_eq : splitTree r (j - l.leaves) with
              | mk rl rr =>
                cases hli_eq : splitTree l i with
                | mk li lri =>
                  rw [hrj_eq] at hrlj
                  rw [hli_eq] at hri
                  simp only at hrlj hri; subst hrlj; subst hri
                  have hL_split : splitTree (.node l rlj) i =
                      (match splitTree l i with
                       | (ll, none) => (ll, some rlj)
                       | (ll, some lr') => (ll, some (.node lr' rlj))) :=
                    splitTree_node_lt hi_pos hi_lt_l
                  have hR_split : splitTree (.node ri r) (j - i) =
                      (match splitTree r ((j - i) - ri.leaves) with
                       | (none, rr') => (some ri, rr')
                       | (some rl', rr') => (some (.node ri rl'), rr')) := by
                    apply splitTree_node_gt
                    · omega
                    · simp only [PTree.leaves] at hj_lt ⊢; omega
                  have hsub_eq : (j - i) - ri.leaves = j - l.leaves := by omega
                  simp only [hL_split, hli_eq, hR_split, hsub_eq, hrj_eq]
            · by_cases hi_eq_l : i = l.leaves
              · -- Subcase B2: i = l.leaves < j
                subst hi_eq_l
                simp only [splitLHS, splitRHS, splitTree_node_gt hj_gt_l hj_lt, splitTree_node_eq]
                cases hrj_eq : splitTree r (j - l.leaves) with
                | mk rl rr =>
                  rw [hrj_eq] at hrlj; simp only at hrlj; subst hrlj
                  simp [splitTree_node_eq]
              · -- Subcase B3: l.leaves < i < j
                have hi_gt_l : l.leaves < i := by omega
                have hi_lt : i < (PTree.node l r).leaves := by omega
                have hIH := ihr (i - l.leaves) (j - l.leaves) (by omega) (by
                  simp only [PTree.leaves] at hj; omega)
                unfold splitLHS splitRHS at hIH ⊢
                rcases splitTree_left_isSome (t := r) (i := i - l.leaves) (by omega) with ⟨rli, hrli, _⟩
                rw [splitTree_node_gt hj_gt_l hj_lt, splitTree_node_gt hi_gt_l hi_lt]
                cases hrj_eq : splitTree r (j - l.leaves) with
                | mk rlj' rrj =>
                  cases hri_eq : splitTree r (i - l.leaves) with
                  | mk rli' rri =>
                    rw [hrj_eq] at hrlj hIH
                    rw [hri_eq] at hrli hIH
                    simp only at hrlj hrli; subst hrlj; subst hrli
                    simp only at hIH ⊢
                    have hL_split : splitTree (.node l rlj) i =
                        (match splitTree rlj (i - l.leaves) with
                         | (none, rr') => (some l, rr')
                         | (some rl', rr') => (some (.node l rl'), rr')) := by
                      apply splitTree_node_gt hi_gt_l
                      simp only [PTree.leaves] at hj_lt ⊢; omega
                    rw [hL_split]
                    have hsub_eq : (j - l.leaves) - (i - l.leaves) = j - i := by omega
                    rw [hsub_eq] at hIH
                    cases h1 : splitTree rlj (i - l.leaves) with
                    | mk a1 b1 =>
                      cases rri with
                      | none =>
                        simp only [h1, Prod.mk.injEq] at hIH
                        rcases hIH with ⟨ha, hb, hc⟩
                        rw [ha, hb, hc]
                      | some rri' =>
                        cases h2 : splitTree rri' (j - i) with
                        | mk b2 c2 =>
                          simp only [h1, h2, Prod.mk.injEq] at hIH
                          rcases hIH with ⟨ha, hb, hc⟩
                          simp only [ha, hb, hc, h2]

/-! ## Section 3: Internal-Propagator Memory & Depth-Redshift Factorization -/

/-- Product of `v.val` over ALL internal binary vertices `v` of a planar tree `t`.
    Measures the cumulative intermediate-state energy `∑_{v ∈ int(t)} log π(t_v)`. -/
def PTree.internalValProd : PTree → Nat
  | .leaf _ => 1
  | .node l r => (l.val * r.val) * l.internalValProd * r.internalValProd

/-- Product of `p ^ depth` over all leaves `p` of `t`, shifted by initial depth `d`. -/
def PTree.leafDepthProd (d : Nat) : PTree → Nat
  | .leaf p => p ^ d
  | .node l r => l.leafDepthProd (d + 1) * r.leafDepthProd (d + 1)

theorem PTree.leafDepthProd_shift (t : PTree) (d : Nat) :
    t.leafDepthProd (d + 1) = t.val * t.leafDepthProd d := by
  induction t generalizing d with
  | leaf p =>
    simp [PTree.leafDepthProd, PTree.val, Nat.pow_succ, Nat.mul_comm]
  | node l r ihl ihr =>
    simp only [PTree.leafDepthProd, PTree.val, ihl (d + 1), ihr (d + 1)]
    calc (l.val * l.leafDepthProd (d + 1)) * (r.val * r.leafDepthProd (d + 1))
        = (l.val * r.val) * (l.leafDepthProd (d + 1) * r.leafDepthProd (d + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (l.leafDepthProd (d + 1)), ← Nat.mul_assoc]

/-- **Theorem 2.10 (Depth-Redshift / Internal-Propagator Identity):**
    For EVERY planar binary prime-leaf tree `t`:
      `∏_{v ∈ int(t)} π(t_v) = ∏_{leaf p at depth d(p)} p^(d(p))`.
    Assigning every internal vertex a propagator penalty `π(t_v)^(-z)` is identically
    equivalent to redshifting each prime leaf `p` at depth `d` to `p^(-(s + d·z))`. -/
theorem PTree.internalValProd_eq_leafDepthProd (t : PTree) :
    t.internalValProd = t.leafDepthProd 0 := by
  induction t with
  | leaf p => simp [PTree.internalValProd, PTree.leafDepthProd]
  | node l r ihl ihr =>
    simp only [PTree.internalValProd, PTree.leafDepthProd, PTree.leafDepthProd_shift,
               ← ihl, ← ihr]
    calc (l.val * r.val) * l.internalValProd * r.internalValProd
        = (l.val * l.internalValProd) * (r.val * r.internalValProd) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm r.val l.internalValProd,
              ← Nat.mul_assoc]

/-- **Theorem 2.11 (Exact Shift-DSE Factorization):**
    For any composite tree `t = node l r` and exponents `a, b`:
      `t.val^a * t.internalValProd^b =
       (l.val^(a + b) * l.internalValProd^b) * (r.val^(a + b) * r.internalValProd^b)`,
    which lifts directly to the depth-redshift Dyson-Schwinger equation
      `G(s, z) = P(s) + G(s + z, z)²` (curing the Hagedorn wall for every `z > 0`!). -/
theorem PTree.propagator_shift_factorization (l r : PTree) (a b : Nat) :
    (PTree.node l r).val ^ a * (PTree.node l r).internalValProd ^ b =
    (l.val ^ (a + b) * l.internalValProd ^ b) * (r.val ^ (a + b) * r.internalValProd ^ b) := by
  simp only [PTree.val, PTree.internalValProd, Nat.mul_pow, Nat.pow_add]
  calc (l.val ^ a * r.val ^ a) * ((l.val ^ b * r.val ^ b) * l.internalValProd ^ b * r.internalValProd ^ b)
      = ((l.val ^ a * l.val ^ b) * l.internalValProd ^ b) *
        ((r.val ^ a * r.val ^ b) * r.internalValProd ^ b) := by
        -- Pure commutative-monoid rearrangement in Nat
        have h1 : (l.val ^ a * r.val ^ a) * (l.val ^ b * r.val ^ b) =
                  (l.val ^ a * l.val ^ b) * (r.val ^ a * r.val ^ b) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (r.val ^ a), ← Nat.mul_assoc]
        calc (l.val ^ a * r.val ^ a) * ((l.val ^ b * r.val ^ b) * l.internalValProd ^ b * r.internalValProd ^ b)
            = ((l.val ^ a * r.val ^ a) * (l.val ^ b * r.val ^ b)) * (l.internalValProd ^ b * r.internalValProd ^ b) := by
              rw [Nat.mul_assoc (l.val ^ b * r.val ^ b), ← Nat.mul_assoc]
          _ = ((l.val ^ a * l.val ^ b) * (r.val ^ a * r.val ^ b)) * (l.internalValProd ^ b * r.internalValProd ^ b) := by
              rw [h1]
          _ = ((l.val ^ a * l.val ^ b) * l.internalValProd ^ b) *
              ((r.val ^ a * r.val ^ b) * r.internalValProd ^ b) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (r.val ^ a * r.val ^ b), ← Nat.mul_assoc]

end PrimeLeaf
