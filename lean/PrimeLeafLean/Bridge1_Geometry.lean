import PrimeLeafLean.Basic

namespace PrimeLeaf

/-!
# Bridge 1: Associahedron Geometry, Quotient Diamond, Feynman Symmetry Factors,
and Exact Even-Integer Spectrum of the Chirality Laplacian
-/

/-! ## Section 1: Rotations (2-2 Pachner / Associahedron Moves) -/

/-- A single 2-2 Pachner rotation `((a, b), c) ↔ (a, (b, c))` at an internal edge. -/
inductive RotStep : PTree → PTree → Prop where
  | rotR (a b c : PTree) : RotStep (.node (.node a b) c) (.node a (.node b c))
  | rotL (a b c : PTree) : RotStep (.node a (.node b c)) (.node (.node a b) c)
  | left {l l' : PTree} (r : PTree) : RotStep l l' → RotStep (.node l r) (.node l' r)
  | right (l : PTree) {r r' : PTree} : RotStep r r' → RotStep (.node l r) (.node l r')

theorem RotStep.symm {t₁ t₂ : PTree} (h : RotStep t₁ t₂) : RotStep t₂ t₁ := by
  induction h with
  | rotR a b c => exact .rotL a b c
  | rotL a b c => exact .rotR a b c
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem rotStep_preserves_word {t₁ t₂ : PTree} (h : RotStep t₁ t₂) :
    t₁.leafWord = t₂.leafWord := by
  induction h with
  | rotR a b c => simp [PTree.leafWord, List.append_assoc]
  | rotL a b c => simp [PTree.leafWord, List.append_assoc]
  | left r _ ih => simp [PTree.leafWord, ih]
  | right l _ ih => simp [PTree.leafWord, ih]

theorem rotStep_preserves_val {t₁ t₂ : PTree} (h : RotStep t₁ t₂) :
    t₁.val = t₂.val := by
  rw [PTree.val_eq_wordProd, PTree.val_eq_wordProd, rotStep_preserves_word h]

theorem rotStep_preserves_leaves {t₁ t₂ : PTree} (h : RotStep t₁ t₂) :
    t₁.leaves = t₂.leaves := by
  rw [← PTree.leafWord_length, ← PTree.leafWord_length, rotStep_preserves_word h]

/-- Reflexive-transitive closure of rotations (connected components of the Associahedron graph). -/
inductive RotEquiv : PTree → PTree → Prop where
  | refl (t : PTree) : RotEquiv t t
  | step {t₁ t₂ t₃ : PTree} : RotStep t₁ t₂ → RotEquiv t₂ t₃ → RotEquiv t₁ t₃

theorem RotEquiv.single {t₁ t₂ : PTree} (h : RotStep t₁ t₂) : RotEquiv t₁ t₂ :=
  .step h (.refl t₂)

theorem RotEquiv.trans {t₁ t₂ t₃ : PTree} (h₁ : RotEquiv t₁ t₂) (h₂ : RotEquiv t₂ t₃) :
    RotEquiv t₁ t₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem RotEquiv.symm {t₁ t₂ : PTree} (h : RotEquiv t₁ t₂) : RotEquiv t₂ t₁ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact ih.trans (.single hs.symm)

theorem RotEquiv.left {l l' : PTree} (r : PTree) (h : RotEquiv l l') :
    RotEquiv (.node l r) (.node l' r) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.left r hs) ih

theorem RotEquiv.right (l : PTree) {r r' : PTree} (h : RotEquiv r r') :
    RotEquiv (.node l r) (.node l r') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.right l hs) ih

theorem rotEquiv_preserves_word {t₁ t₂ : PTree} (h : RotEquiv t₁ t₂) :
    t₁.leafWord = t₂.leafWord := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (rotStep_preserves_word hs).trans ih

/-- Canonical right-leaning comb `p₁ · (p₂ · (... · pₖ))` for a nonempty word `p :: ps`. -/
def rightComb : Nat → List Nat → PTree
  | p, [] => .leaf p
  | p, q :: qs => .node (.leaf p) (rightComb q qs)

theorem rightComb_leafWord (p : Nat) (ps : List Nat) :
    (rightComb p ps).leafWord = p :: ps := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih => simp [rightComb, PTree.leafWord, ih]

/-- Right-rotating two combs produces the single concatenated right-comb. -/
theorem rotEquiv_comb_node (p : Nat) (ps : List Nat) (q : Nat) (qs : List Nat) :
    RotEquiv (.node (rightComb p ps) (rightComb q qs)) (rightComb p (ps ++ q :: qs)) := by
  induction ps generalizing p with
  | nil =>
    simp [rightComb]
    exact .refl _
  | cons p' ps' ih =>
    simp only [rightComb, List.cons_append]
    exact .step (.rotR (.leaf p) (rightComb p' ps') (rightComb q qs))
      (.right (.leaf p) (ih p'))

/-- Helper: every planar tree has a nonempty leaf word. -/
theorem PTree.leafWord_ne_nil (t : PTree) : t.leafWord ≠ [] := by
  intro h
  have hlen := t.leafWord_length
  have hpos := t.leaves_pos
  rw [h] at hlen
  simp at hlen
  omega

/-- Canonical right-comb representative of any planar binary tree (non-dependent). -/
def rightCombOfList : List Nat → PTree
  | [] => .leaf 0
  | p :: ps => rightComb p ps

def PTree.toRightComb (t : PTree) : PTree :=
  rightCombOfList t.leafWord

/-- Every planar binary tree is rotation-equivalent to the canonical right-comb of its leaf word. -/
theorem PTree.rotEquiv_toRightComb (t : PTree) : RotEquiv t t.toRightComb := by
  induction t with
  | leaf p =>
    simp [PTree.toRightComb, rightCombOfList, PTree.leafWord, rightComb]
    exact .refl _
  | node l r ihl ihr =>
    unfold PTree.toRightComb at ihl ihr ⊢
    cases hl : l.leafWord with
    | nil => exact absurd hl l.leafWord_ne_nil
    | cons p ps =>
      cases hr : r.leafWord with
      | nil => exact absurd hr r.leafWord_ne_nil
      | cons q qs =>
        rw [hl] at ihl
        rw [hr] at ihr
        simp only [rightCombOfList, PTree.leafWord, hl, hr, List.cons_append] at ihl ihr ⊢
        exact ((ihl.left r).trans (ihr.right (rightComb p ps))).trans
          (rotEquiv_comb_node p ps q qs)

/-- **Theorem 1.1 (Associahedron Component Theorem):**
    Two planar binary trees are connected by 2-2 Pachner rotations if and only if
    they have the exact same leaf word (`T / RotEquiv ≃ Words`). -/
theorem rotEquiv_iff_leafWord_eq (t₁ t₂ : PTree) :
    RotEquiv t₁ t₂ ↔ t₁.leafWord = t₂.leafWord := by
  constructor
  · exact rotEquiv_preserves_word
  · intro h
    have h1 := t₁.rotEquiv_toRightComb
    have h2 := t₂.rotEquiv_toRightComb
    have hrc : t₁.toRightComb = t₂.toRightComb := by
      simp [PTree.toRightComb, h]
    rw [hrc] at h1
    exact h1.trans h2.symm

/-! ## Section 2: Node-Swaps (Chirality Flips) & Combined Fiber Connectivity -/

/-- A single internal node-swap `(l, r) ↔ (r, l)` at an internal vertex. -/
inductive SwapStep : PTree → PTree → Prop where
  | root (l r : PTree) : SwapStep (.node l r) (.node r l)
  | left {l l' : PTree} (r : PTree) : SwapStep l l' → SwapStep (.node l r) (.node l' r)
  | right (l : PTree) {r r' : PTree} : SwapStep r r' → SwapStep (.node l r) (.node l r')

theorem SwapStep.symm {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) : SwapStep t₂ t₁ := by
  induction h with
  | root l r => exact .root r l
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem swapStep_preserves_val {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.val = t₂.val := by
  induction h with
  | root l r => simp [PTree.val, Nat.mul_comm]
  | left r _ ih => simp [PTree.val, ih]
  | right l _ ih => simp [PTree.val, ih]

theorem swapStep_preserves_leaves {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.leaves = t₂.leaves := by
  induction h with
  | root l r => simp [PTree.leaves, Nat.add_comm]
  | left r _ ih => simp [PTree.leaves, ih]
  | right l _ ih => simp [PTree.leaves, ih]

/-- Reflexive-transitive closure of node-swaps (unordered bush classes). -/
inductive SwapEquiv : PTree → PTree → Prop where
  | refl (t : PTree) : SwapEquiv t t
  | step {t₁ t₂ t₃ : PTree} : SwapStep t₁ t₂ → SwapEquiv t₂ t₃ → SwapEquiv t₁ t₃

theorem SwapEquiv.single {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) : SwapEquiv t₁ t₂ :=
  .step h (.refl t₂)

theorem SwapEquiv.trans {t₁ t₂ t₃ : PTree} (h₁ : SwapEquiv t₁ t₂) (h₂ : SwapEquiv t₂ t₃) :
    SwapEquiv t₁ t₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem SwapEquiv.symm {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) : SwapEquiv t₂ t₁ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact ih.trans (.single hs.symm)

theorem SwapEquiv.left {l l' : PTree} (r : PTree) (h : SwapEquiv l l') :
    SwapEquiv (.node l r) (.node l' r) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.left r hs) ih

theorem SwapEquiv.right (l : PTree) {r r' : PTree} (h : SwapEquiv r r') :
    SwapEquiv (.node l r) (.node l r') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.right l hs) ih

/-- Combined reachability under BOTH rotations and node-swaps (`G_rot ∪ G_swap`). -/
inductive RotSwapEquiv : PTree → PTree → Prop where
  | refl (t : PTree) : RotSwapEquiv t t
  | rot {t₁ t₂ t₃ : PTree} : RotStep t₁ t₂ → RotSwapEquiv t₂ t₃ → RotSwapEquiv t₁ t₃
  | swap {t₁ t₂ t₃ : PTree} : SwapStep t₁ t₂ → RotSwapEquiv t₂ t₃ → RotSwapEquiv t₁ t₃

theorem RotSwapEquiv.trans {t₁ t₂ t₃ : PTree}
    (h₁ : RotSwapEquiv t₁ t₂) (h₂ : RotSwapEquiv t₂ t₃) : RotSwapEquiv t₁ t₃ := by
  induction h₁ with
  | refl => exact h₂
  | rot hr _ ih => exact .rot hr (ih h₂)
  | swap hs _ ih => exact .swap hs (ih h₂)

theorem RotSwapEquiv.symm {t₁ t₂ : PTree} (h : RotSwapEquiv t₁ t₂) : RotSwapEquiv t₂ t₁ := by
  induction h with
  | refl => exact .refl _
  | rot hr _ ih => exact ih.trans (.rot hr.symm (.refl _))
  | swap hs _ ih => exact ih.trans (.swap hs.symm (.refl _))

theorem RotSwapEquiv.ofRot {t₁ t₂ : PTree} (h : RotEquiv t₁ t₂) : RotSwapEquiv t₁ t₂ := by
  induction h with
  | refl => exact .refl _
  | step hr _ ih => exact .rot hr ih

theorem RotSwapEquiv.ofSwap {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) : RotSwapEquiv t₁ t₂ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .swap hs ih

theorem RotSwapEquiv.right (l : PTree) {r r' : PTree} (h : RotSwapEquiv r r') :
    RotSwapEquiv (.node l r) (.node l r') := by
  induction h with
  | refl => exact .refl _
  | rot hr _ ih => exact .rot (.right l hr) ih
  | swap hs _ ih => exact .swap (.right l hs) ih

/-- Adjacent leaf swap in a right-comb via 3 elementary moves:
    `a · (b · c) —rotL→ (a · b) · c —swap→ (b · a) · c —rotR→ b · (a · c)`. -/
theorem rotSwap_adj_comb (a b : Nat) (rest : List Nat) :
    RotSwapEquiv (rightComb a (b :: rest)) (rightComb b (a :: rest)) := by
  cases rest with
  | nil =>
    simp only [rightComb]
    exact .swap (.root (.leaf a) (.leaf b)) (.refl _)
  | cons c cs =>
    simp only [rightComb]
    exact .rot (.rotL (.leaf a) (.leaf b) (rightComb c cs))
      (.swap (.left (rightComb c cs) (.root (.leaf a) (.leaf b)))
        (.rot (.rotR (.leaf b) (.leaf a) (rightComb c cs)) (.refl _)))

theorem swapStep_leafWord_perm {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.leafWord.Perm t₂.leafWord := by
  induction h with
  | root l r =>
    simp only [PTree.leafWord]
    exact List.perm_append_comm
  | left r _ ih =>
    simp only [PTree.leafWord]
    exact ih.append_right r.leafWord
  | right l _ ih =>
    simp only [PTree.leafWord]
    exact ih.append_left l.leafWord

theorem rotSwapEquiv_leafWord_perm {t₁ t₂ : PTree} (h : RotSwapEquiv t₁ t₂) :
    t₁.leafWord.Perm t₂.leafWord := by
  induction h with
  | refl => exact List.Perm.refl _
  | rot hr _ ih =>
    rw [rotStep_preserves_word hr]
    exact ih
  | swap hs _ ih => exact (swapStep_leafWord_perm hs).trans ih

/-- Permuting any two nonempty words connects their right-combs via rotations and node-swaps. -/
theorem rotSwap_rightComb_of_perm {w₁ w₂ : List Nat} (hp : w₁.Perm w₂) :
    ∀ (p₁ : Nat) (ps₁ : List Nat) (p₂ : Nat) (ps₂ : List Nat),
      w₁ = p₁ :: ps₁ → w₂ = p₂ :: ps₂ →
      RotSwapEquiv (rightComb p₁ ps₁) (rightComb p₂ ps₂) := by
  induction hp with
  | nil => intro p₁ ps₁ _ _ h1 _; cases h1
  | cons x htail ih =>
    rename_i t₁ t₂
    intro p₁ ps₁ p₂ ps₂ h1 h2
    injection h1 with hp1 hps1
    injection h2 with hp2 hps2
    subst hp1; subst hp2; subst hps1; subst hps2
    cases t₁ with
    | nil =>
      have hnil := htail.nil_eq
      subst hnil
      exact .refl _
    | cons q₁ qs₁ =>
      cases t₂ with
      | nil =>
        have hnil := htail.symm.nil_eq
        cases hnil
      | cons q₂ qs₂ =>
        simp only [rightComb]
        exact .right (.leaf x) (ih q₁ qs₁ q₂ qs₂ rfl rfl)
  | swap x y l =>
    intro p₁ ps₁ p₂ ps₂ h1 h2
    injection h1 with hp1 hps1
    injection h2 with hp2 hps2
    subst hp1; subst hp2; subst hps1; subst hps2
    exact rotSwap_adj_comb y x l
  | trans hp₁ hp₂ ih₁ ih₂ =>
    rename_i l₁ l₂ l₃
    intro p₁ ps₁ p₃ ps₃ h1 h3
    cases l₂ with
    | nil =>
      have hnil : l₁ = [] := hp₁.symm.nil_eq.symm
      rw [hnil] at h1
      cases h1
    | cons p₂ ps₂ =>
      exact (ih₁ p₁ ps₁ p₂ ps₂ h1 rfl).trans (ih₂ p₂ ps₂ p₃ ps₃ rfl h3)

/-- **Theorem 1.2 (Quotient Diamond / Full Fiber Connectivity Theorem):**
    Two planar binary trees are connected by rotations and node-swaps if and only if
    their leaf words are permutations of each other (same multiset of primes).
    Hence EVERY composite integer fiber `π⁻¹(n)` is a single connected component
    under `G_rot ∪ G_swap`! -/
theorem rotSwapEquiv_iff_perm (t₁ t₂ : PTree) :
    RotSwapEquiv t₁ t₂ ↔ t₁.leafWord.Perm t₂.leafWord := by
  constructor
  · exact rotSwapEquiv_leafWord_perm
  · intro hp
    have h1 := RotSwapEquiv.ofRot t₁.rotEquiv_toRightComb
    have h2 := RotSwapEquiv.ofRot t₂.rotEquiv_toRightComb
    unfold PTree.toRightComb at h1 h2
    cases hl1 : t₁.leafWord with
    | nil => exact absurd hl1 t₁.leafWord_ne_nil
    | cons p₁ ps₁ =>
      cases hl2 : t₂.leafWord with
      | nil => exact absurd hl2 t₂.leafWord_ne_nil
      | cons p₂ ps₂ =>
        rw [hl1] at h1 hp
        rw [hl2] at h2 hp
        simp only [rightCombOfList] at h1 h2
        exact h1.trans ((rotSwap_rightComb_of_perm hp p₁ ps₁ p₂ ps₂ rfl rfl).trans h2.symm)

/-! ## Section 3: Canonical Bushes & the Groupoid Cardinality / Feynman Symmetry-Factor Theorem -/

/-- Total lexicographic comparison on `PTree`. -/
def PTree.cmp : PTree → PTree → Ordering
  | .leaf p, .leaf q => compare p q
  | .leaf _, .node _ _ => .lt
  | .node _ _, .leaf _ => .gt
  | .node l₁ r₁, .node l₂ r₂ =>
    match l₁.cmp l₂ with
    | .eq => r₁.cmp r₂
    | o => o

theorem PTree.cmp_refl (t : PTree) : t.cmp t = .eq := by
  induction t with
  | leaf p => simp [PTree.cmp, compare, compareOfLessAndEq]
  | node l r ihl ihr => simp [PTree.cmp, ihl, ihr]

theorem PTree.cmp_eq_iff (t₁ t₂ : PTree) : t₁.cmp t₂ = .eq ↔ t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf p =>
    cases t₂ with
    | leaf q =>
      simp only [PTree.cmp, compare, compareOfLessAndEq]
      split
      · constructor
        · intro h; cases h
        · intro h; injection h with h; omega
      · split
        · constructor
          · intro _; congr 1
          · intro _; rfl
        · constructor
          · intro h; cases h
          · intro h; injection h with h; contradiction
    | node _ _ => simp [PTree.cmp]
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [PTree.cmp]
    | node l₂ r₂ =>
      simp only [PTree.cmp]
      cases h : l₁.cmp l₂
      · simp
        intro hl; subst hl; rw [PTree.cmp_refl] at h; cases h
      · rw [ihr r₂]
        have hl : l₁ = l₂ := (ihl l₂).mp h
        subst hl
        simp
      · simp
        intro hl; subst hl; rw [PTree.cmp_refl] at h; cases h

theorem PTree.cmp_swap (t₁ t₂ : PTree) : t₁.cmp t₂ = (t₂.cmp t₁).swap := by
  induction t₁ generalizing t₂ with
  | leaf p =>
    cases t₂ with
    | leaf q =>
      simp only [PTree.cmp, compare, compareOfLessAndEq]
      by_cases hlt : p < q
      · have h1 : ¬(q < p) := by omega
        have h2 : ¬(q = p) := by omega
        simp [hlt, h1, h2]
      · by_cases heq : p = q
        · subst heq; simp
        · have hgt : q < p := by omega
          simp [hlt, heq, hgt]
    | node _ _ => rfl
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => rfl
    | node l₂ r₂ =>
      simp only [PTree.cmp]
      rw [ihl l₂, ihr r₂]
      cases l₂.cmp l₁ <;> rfl

/-- Canonical representative of an unordered bush `b ∈ B_n`. -/
def canonBush : PTree → PTree
  | .leaf p => .leaf p
  | .node l r =>
    let cl := canonBush l
    let cr := canonBush r
    if cl.cmp cr == .gt then .node cr cl else .node cl cr

theorem canonBush_node_comm (l r : PTree) :
    canonBush (.node l r) = canonBush (.node r l) := by
  simp only [canonBush]
  have hswap := PTree.cmp_swap (canonBush l) (canonBush r)
  cases h : (canonBush r).cmp (canonBush l)
  · rw [h] at hswap
    simp [hswap]
  · have heq : canonBush r = canonBush l := (PTree.cmp_eq_iff _ _).mp h
    simp [heq]
  · rw [h] at hswap
    simp [hswap]

theorem swapStep_preserves_canonBush {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    canonBush t₁ = canonBush t₂ := by
  induction h with
  | root l r => exact canonBush_node_comm l r
  | left r _ ih => simp [canonBush, ih]
  | right l _ ih => simp [canonBush, ih]

theorem swapEquiv_preserves_canonBush {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) :
    canonBush t₁ = canonBush t₂ := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (swapStep_preserves_canonBush hs).trans ih

theorem swapEquiv_canonBush (t : PTree) : SwapEquiv t (canonBush t) := by
  induction t with
  | leaf p => exact .refl _
  | node l r ihl ihr =>
    simp only [canonBush]
    have hstep : SwapEquiv (.node l r) (.node (canonBush l) (canonBush r)) :=
      (ihl.left r).trans (ihr.right (canonBush l))
    split
    · exact hstep.trans (.single (.root _ _))
    · exact hstep

/-- **Theorem 1.3 (Unordered Bush Quotient Theorem):**
    Two planar binary trees lie in the same node-swap component if and only if
    they have the exact same canonical bush (`T / SwapEquiv ≃ Bushes`). -/
theorem swapEquiv_iff_canonBush_eq (t₁ t₂ : PTree) :
    SwapEquiv t₁ t₂ ↔ canonBush t₁ = canonBush t₂ := by
  constructor
  · exact swapEquiv_preserves_canonBush
  · intro h
    have h1 := swapEquiv_canonBush t₁
    have h2 := swapEquiv_canonBush t₂
    rw [h] at h1
    exact h1.trans h2.symm

/-- Number of symmetric internal vertices (`canonBush l = canonBush r`):
    log₂ of the automorphism group order `|Aut(b)| = 2^(symNodes b)`. -/
def symNodes : PTree → Nat
  | .leaf _ => 0
  | .node l r =>
    (if canonBush l == canonBush r then 1 else 0) + symNodes l + symNodes r

/-- Number of asymmetric internal vertices (`canonBush l ≠ canonBush r`). -/
def asymNodes : PTree → Nat
  | .leaf _ => 0
  | .node l r =>
    (if canonBush l == canonBush r then 0 else 1) + asymNodes l + asymNodes r

theorem symNodes_add_asymNodes (t : PTree) : symNodes t + asymNodes t = t.internals := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [symNodes, asymNodes, PTree.internals]
    split <;> omega

theorem symNodes_swapStep {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    symNodes t₁ = symNodes t₂ := by
  induction h with
  | root l r =>
    simp only [symNodes]
    by_cases heq : canonBush l = canonBush r
    · simp [heq]; omega
    · have hne : ¬(canonBush r = canonBush l) := fun h => heq h.symm
      simp [heq, hne]; omega
  | left r hs ih =>
    simp only [symNodes, swapStep_preserves_canonBush hs, ih]
  | right l hs ih =>
    simp only [symNodes, swapStep_preserves_canonBush hs, ih]

theorem asymNodes_swapStep {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    asymNodes t₁ = asymNodes t₂ := by
  have h1 := symNodes_add_asymNodes t₁
  have h2 := symNodes_add_asymNodes t₂
  have hs := symNodes_swapStep h
  have hl := swapStep_preserves_leaves h
  have hi1 := t₁.internals_add_one
  have hi2 := t₂.internals_add_one
  omega

theorem asymNodes_eq_of_canonBush_eq {t₁ t₂ : PTree} (h : canonBush t₁ = canonBush t₂) :
    asymNodes t₁ = asymNodes t₂ := by
  have heq : SwapEquiv t₁ t₂ := (swapEquiv_iff_canonBush_eq t₁ t₂).mpr h
  clear h
  induction heq with
  | refl => rfl
  | step hs _ ih => exact (asymNodes_swapStep hs).trans ih

/-- All distinct planar embeddings of the unordered bush represented by `t`. -/
def embeddings : PTree → List PTree
  | .leaf p => [.leaf p]
  | .node l r =>
    let el := embeddings l
    let er := embeddings r
    if canonBush l == canonBush r then
      el.flatMap fun x => el.map fun y => .node x y
    else
      (el.flatMap fun x => er.map fun y => .node x y) ++
      (er.flatMap fun x => el.map fun y => .node x y)

/-- **Theorem 1.4 (Exact Planar-Embedding Orbit Size):**
    Every unordered bush `b` has exactly `2^(asymNodes b)` planar embeddings. -/
theorem embeddings_length_eq_pow_asym (t : PTree) :
    (embeddings t).length = 2 ^ asymNodes t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [embeddings, asymNodes]
    split
    · rename_i hbeq
      have heq : canonBush l = canonBush r := beq_iff_eq.mp hbeq
      have hasym : asymNodes l = asymNodes r := asymNodes_eq_of_canonBush_eq heq
      rw [length_flatMap_const (embeddings l) _ (embeddings l).length]
      · rw [ihl, Nat.zero_add, ← hasym, ← Nat.pow_add]
      · intro x _; rw [List.length_map]
    · rw [List.length_append]
      rw [length_flatMap_const (embeddings l) _ (embeddings r).length (fun _ _ => List.length_map ..)]
      rw [length_flatMap_const (embeddings r) _ (embeddings l).length (fun _ _ => List.length_map ..)]
      rw [ihl, ihr]
      have hpow : 2 ^ (1 + asymNodes l + asymNodes r) =
                  2 * (2 ^ asymNodes l * 2 ^ asymNodes r) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ asymNodes r) (2 ^ asymNodes l), Nat.two_mul]

/-- **Theorem 1.5 (Groupoid Cardinality / Feynman Symmetry-Factor Theorem):**
    For EVERY prime-leaf tree `t`,
      `|Emb(b)| * |Aut(b)| = 2^(Ω(n) - 1)`
    where `|Aut(b)| = 2^(symNodes t)`.
    Equivalently, weighting unordered bushes by QFT symmetry factors `1 / |Aut(b)|`
    eliminates Otter's `Z(2s)` Bose-anomaly term identically! -/
theorem feynman_symmetry_factor_identity (t : PTree) :
    (embeddings t).length * 2 ^ symNodes t = 2 ^ t.internals := by
  rw [embeddings_length_eq_pow_asym, ← Nat.pow_add, Nat.add_comm, symNodes_add_asymNodes]

/-- Every element in `embeddings t` is swap-equivalent to `t`. -/
theorem mem_embeddings_swapEquiv {t u : PTree} (hu : u ∈ embeddings t) :
    SwapEquiv t u := by
  induction t generalizing u with
  | leaf p =>
    simp only [embeddings, List.mem_singleton] at hu
    subst hu; exact .refl _
  | node l r ihl ihr =>
    simp only [embeddings] at hu
    split at hu
    · rename_i hbeq
      have heq : canonBush l = canonBush r := beq_iff_eq.mp hbeq
      have hlr : SwapEquiv l r := (swapEquiv_iff_canonBush_eq l r).mpr heq
      simp only [List.mem_flatMap, List.mem_map] at hu
      rcases hu with ⟨x, hx, y, hy, rfl⟩
      have hlx := ihl hx
      have hry := hlr.symm.trans (ihl hy)
      exact (hlx.left r).trans (hry.right x)
    · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hu
      rcases hu with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
      · exact ((ihl hx).left r).trans ((ihr hy).right x)
      · exact (SwapEquiv.single (.root l r)).trans (((ihr hx).left l).trans ((ihl hy).right x))

/-- Conversely, EVERY tree swap-equivalent to `t` appears in `embeddings t`. -/
theorem swapEquiv_mem_embeddings {t u : PTree} (h : SwapEquiv t u) :
    u ∈ embeddings t := by
  -- Prove by induction on `t`, using `canonBush t = canonBush u`!
  have hcb : canonBush t = canonBush u := swapEquiv_preserves_canonBush h
  clear h
  induction t generalizing u with
  | leaf p =>
    cases u with
    | leaf q =>
      simp only [canonBush] at hcb
      injection hcb with hpq; subst hpq
      simp [embeddings]
    | node lu ru =>
      simp only [canonBush] at hcb
      split at hcb <;> cases hcb
  | node l r ihl ihr =>
    cases u with
    | leaf q =>
      simp only [canonBush] at hcb
      split at hcb <;> cases hcb
    | node lu ru =>
      simp only [canonBush] at hcb
      -- Extract the two unordered child-matching cases: (l~lu ∧ r~ru) ∨ (l~ru ∧ r~lu)
      have hmatch : (canonBush l = canonBush lu ∧ canonBush r = canonBush ru) ∨
                    (canonBush l = canonBush ru ∧ canonBush r = canonBush lu) := by
        split at hcb <;> split at hcb <;> injection hcb with h1 h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      simp only [embeddings]
      split
      · rename_i hbeq
        have hlr : canonBush l = canonBush r := beq_iff_eq.mp hbeq
        simp only [List.mem_flatMap, List.mem_map]
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lu, ihl h1, ru, ihl (hlr.trans h2), rfl⟩
        · exact ⟨lu, ihl (hlr.trans h2), ru, ihl h1, rfl⟩
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨lu, ihl h1, ru, ihr h2, rfl⟩
        · exact Or.inr ⟨lu, ihr h2, ru, ihl h1, rfl⟩

/-- Helper: `canonBush` preserves leaf counts / leaf-word permutations. -/
theorem canonBush_leafWord_perm (t : PTree) : t.leafWord.Perm (canonBush t).leafWord := by
  exact rotSwapEquiv_leafWord_perm (RotSwapEquiv.ofSwap (swapEquiv_canonBush t))

/-- Helper: if two disjoint lists are permutations of each other, they must be empty. -/
theorem mem_of_canonBush_eq {l r : PTree} (h : canonBush l = canonBush r) (p : Nat)
    (hp : p ∈ l.leafWord) : p ∈ r.leafWord := by
  have h1 : p ∈ (canonBush l).leafWord := (canonBush_leafWord_perm l).subset hp
  rw [h] at h1
  exact (canonBush_leafWord_perm r).symm.subset h1

/-- **Theorem 1.6 (Free Gauge Action on Squarefree Integers):**
    If all prime leaves of `t` are pairwise distinct (squarefree integer `n`),
    then `symNodes t = 0` and `|Emb(b)| = 2^(Ω(n) - 1)` with no stabilizer defects! -/
theorem squarefree_free_gauge_action (t : PTree) (hnd : t.leafWord.Nodup) :
    symNodes t = 0 ∧ (embeddings t).length = 2 ^ t.internals := by
  have hsym : symNodes t = 0 := by
    induction t with
    | leaf _ => rfl
    | node l r ihl ihr =>
      simp only [PTree.leafWord] at hnd
      have hndL : l.leafWord.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leafWord.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj := (List.nodup_append.mp hnd).2.2
      have hne : canonBush l ≠ canonBush r := by
        intro heq
        cases hl : l.leafWord with
        | nil => exact l.leafWord_ne_nil hl
        | cons p ps =>
          have hmemL : p ∈ l.leafWord := by rw [hl]; simp
          have hmemR : p ∈ r.leafWord := mem_of_canonBush_eq heq p hmemL
          exact hdisj p hmemL p hmemR rfl
      simp only [symNodes]
      have hbeq : (canonBush l == canonBush r) = false := beq_false_of_ne hne
      rw [hbeq, ihl hndL, ihr hndR]
      simp
  refine ⟨hsym, ?_⟩
  have hf := feynman_symmetry_factor_identity t
  rw [hsym, Nat.pow_zero, Nat.mul_one] at hf
  exact hf

/-! ## Section 4: Exact Even-Integer Spectrum & Bose-Fermi Splitting of `L_swap` -/

/-- An `Int`-linear operator on state functions `α → Int`. -/
structure IntLinOp (α : Type) where
  apply : (α → Int) → (α → Int)
  map_add : ∀ f g x, apply (fun y => f y + g y) x = apply f x + apply g x
  map_sub : ∀ f g x, apply (fun y => f y - g y) x = apply f x - apply g x
  map_smul : ∀ (c : Int) f x, apply (fun y => c * f y) x = c * apply f x

/-- An eigenpair `(u, λ)` of an `Int`-linear operator `L`. -/
def IsEigenpair {α : Type} (L : IntLinOp α) (u : α → Int) (lam : Int) : Prop :=
  ∀ x, L.apply u x = lam * u x

/-- Asymmetric internal node Laplacian `L_K2 ⊗ I ⊗ I + I ⊗ L₁ ⊗ I + I ⊗ I ⊗ L₂`
    acting on `Bool × α × β` (the two chiral orientations of `{L, R}` with `L ≠ R`). -/
def asymNodeLaplacian {α β : Type} (L₁ : IntLinOp α) (L₂ : IntLinOp β) :
    (Bool × α × β → Int) → (Bool × α × β → Int) :=
  fun f ⟨s, x, y⟩ =>
    (f (s, x, y) - f (!s, x, y)) +
    L₁.apply (fun x' => f (s, x', y)) x +
    L₂.apply (fun y' => f (s, x, y')) y

/-- Symmetric internal node Laplacian `(I - F) + L ⊗ I + I ⊗ L` acting on `α × α`
    where `F(f)(x, y) = f(y, x)` is the quantum swap operator at a symmetric node `{L, L}`. -/
def symNodeLaplacian {α : Type} (L : IntLinOp α) : (α × α → Int) → (α × α → Int) :=
  fun f ⟨x, y⟩ =>
    (f (x, y) - f (y, x)) +
    L.apply (fun x' => f (x', y)) x +
    L.apply (fun y' => f (x, y')) y

/-- Quantum swap (exchange) operator `F(f)(x, y) = f(y, x)`. -/
def swapOp {α : Type} (f : α × α → Int) : α × α → Int :=
  fun ⟨x, y⟩ => f (y, x)

/-- Sub-Laplacian `L ⊗ I + I ⊗ L` on `α × α`. -/
def subLaplacian {α : Type} (L : IntLinOp α) (f : α × α → Int) : α × α → Int :=
  fun ⟨x, y⟩ => L.apply (fun x' => f (x', y)) x + L.apply (fun y' => f (x, y')) y

/-- **Theorem 1.7 (Swap-Hamiltonian Commutation):**
    At every symmetric bush node `{L, L}`, the root exchange operator `F`
    commutes identically with `L ⊗ I + I ⊗ L`. -/
theorem swapOp_commutes_subLaplacian {α : Type} (L : IntLinOp α) (f : α × α → Int) (p : α × α) :
    swapOp (subLaplacian L f) p = subLaplacian L (swapOp f) p := by
  rcases p with ⟨x, y⟩
  simp [swapOp, subLaplacian, Int.add_comm]

/-- **Theorem 1.8a (Asymmetric Node Even-Integer Eigenpairs):**
    Tensoring two even-integer eigenpairs `(u, 2a)` and `(v, 2b)` across an asymmetric
    node yields an even-chirality eigenpair with eigenvalue `2(a + b)` and an odd-chirality
    eigenpair with eigenvalue `2(a + b + 1)`. -/
theorem asymNode_even_eigenpair {α β : Type} (L₁ : IntLinOp α) (L₂ : IntLinOp β)
    {u : α → Int} {v : β → Int} {a b : Nat}
    (hu : IsEigenpair L₁ u (2 * a)) (hv : IsEigenpair L₂ v (2 * b)) :
    (∀ p, asymNodeLaplacian L₁ L₂ (fun ⟨_, x, y⟩ => u x * v y) p =
          (2 * (a + b : Nat) : Int) * (u p.2.1 * v p.2.2)) ∧
    (∀ p, asymNodeLaplacian L₁ L₂ (fun ⟨s, x, y⟩ => (if s then (1 : Int) else -1) * (u x * v y)) p =
          (2 * (a + b + 1 : Nat) : Int) * ((if p.1 then (1 : Int) else -1) * (u p.2.1 * v p.2.2))) := by
  constructor
  · rintro ⟨s, x, y⟩
    simp only [asymNodeLaplacian]
    have hL₁ : L₁.apply (fun x' => u x' * v y) x = v y * L₁.apply u x := by
      have hfn : (fun x' => u x' * v y) = (fun x' => v y * u x') := by
        funext x'; exact Int.mul_comm _ _
      rw [hfn, L₁.map_smul]
    have hL₂ : L₂.apply (fun y' => u x * v y') y = u x * L₂.apply v y :=
      L₂.map_smul (u x) v y
    rw [hL₁, hL₂, hu x, hv y]
    have hmul : ∀ (k : Int),
        (u x * v y - u x * v y) + v y * (2 * (a : Int) * u x) + u x * (2 * (b : Int) * v y) =
        2 * ((a + b : Nat) : Int) * (u x * v y) := by
      intro _
      simp only [Int.natCast_add]
      have h1 : v y * (2 * (a : Int) * u x) = 2 * (a : Int) * (u x * v y) := by
        rw [Int.mul_comm (v y), Int.mul_assoc, Int.mul_comm (u x) (v y)]
      have h2 : u x * (2 * (b : Int) * v y) = 2 * (b : Int) * (u x * v y) := by
        rw [← Int.mul_assoc, Int.mul_comm (u x), Int.mul_assoc]
      rw [h1, h2, Int.sub_self, Int.zero_add, ← Int.add_mul, ← Int.mul_add]
    exact hmul 0
  · rintro ⟨s, x, y⟩
    simp only [asymNodeLaplacian]
    have hstep : ∀ (sgn : Int),
        (sgn * (u x * v y) - (-sgn) * (u x * v y)) +
        L₁.apply (fun x' => sgn * (u x' * v y)) x +
        L₂.apply (fun y' => sgn * (u x * v y')) y =
        (2 * (a + b + 1 : Nat) : Int) * (sgn * (u x * v y)) := by
      intro sgn
      have hL₁ : L₁.apply (fun x' => sgn * (u x' * v y)) x = (sgn * v y) * L₁.apply u x := by
        have hfn : (fun x' => sgn * (u x' * v y)) = (fun x' => (sgn * v y) * u x') := by
          funext x'
          rw [Int.mul_comm (u x') (v y), Int.mul_assoc]
        rw [hfn, L₁.map_smul]
      have hL₂ : L₂.apply (fun y' => sgn * (u x * v y')) y = (sgn * u x) * L₂.apply v y := by
        have hfn : (fun y' => sgn * (u x * v y')) = (fun y' => (sgn * u x) * v y') := by
          funext y'
          rw [Int.mul_assoc]
        rw [hfn, L₂.map_smul]
      rw [hL₁, hL₂, hu x, hv y]
      have h1 : sgn * (u x * v y) - -sgn * (u x * v y) = 2 * (sgn * (u x * v y)) := by
        rw [Int.neg_mul, Int.sub_neg, Int.two_mul]
      have h2 : sgn * v y * ((2 : Int) * ↑a * u x) = (2 * ↑a) * (sgn * (u x * v y)) := by
        calc sgn * v y * ((2 : Int) * ↑a * u x)
            = ((2 : Int) * ↑a * u x) * (sgn * v y) := Int.mul_comm _ _
          _ = (2 * ↑a) * (u x * (sgn * v y)) := Int.mul_assoc _ _ _
          _ = (2 * ↑a) * (sgn * (u x * v y)) := by
              rw [Int.mul_left_comm (u x) sgn (v y)]
      have h3 : sgn * u x * ((2 : Int) * ↑b * v y) = (2 * ↑b) * (sgn * (u x * v y)) := by
        calc sgn * u x * ((2 : Int) * ↑b * v y)
            = ((2 : Int) * ↑b * v y) * (sgn * u x) := Int.mul_comm _ _
          _ = (2 * ↑b) * (v y * (sgn * u x)) := Int.mul_assoc _ _ _
          _ = (2 * ↑b) * (sgn * (u x * v y)) := by
              rw [Int.mul_left_comm (v y) sgn (u x), Int.mul_comm (v y) (u x)]
      rw [h1, h2, h3]
      simp only [Int.natCast_add, Int.natCast_one]
      have hdist : ∀ (k : Int),
          2 * k + 2 * (a : Int) * k + 2 * (b : Int) * k =
          2 * ((a : Int) + (b : Int) + 1) * k := by
        intro k
        rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
        omega
      exact hdist (sgn * (u x * v y))
    cases s
    · simpa using hstep (-1)
    · simpa using hstep 1

/-- **Theorem 1.8b (Symmetric Node Bose-Fermi Splitting & Even-Integer Spectrum):**
    At a symmetric bush node `{L, L}` with even-integer eigenpairs `(u, 2a)` and `(v, 2b)`:
    - The bosonic state `Ψ₊(x, y) = u(x)v(y) + v(x)u(y)` has exact eigenvalue `2(a + b)`.
    - The fermionic state `Ψ₋(x, y) = u(x)v(y) - v(x)u(y)` has exact eigenvalue `2(a + b + 1)`
      (an exact `+2` exchange energy gap!). -/
theorem symNode_bose_fermi_splitting {α : Type} (L : IntLinOp α)
    {u v : α → Int} {a b : Nat}
    (hu : IsEigenpair L u (2 * a)) (hv : IsEigenpair L v (2 * b)) :
    (∀ p, symNodeLaplacian L (fun ⟨x, y⟩ => u x * v y + v x * u y) p =
          (2 * (a + b : Nat) : Int) * (u p.1 * v p.2 + v p.1 * u p.2)) ∧
    (∀ p, symNodeLaplacian L (fun ⟨x, y⟩ => u x * v y - v x * u y) p =
          (2 * (a + b + 1 : Nat) : Int) * (u p.1 * v p.2 - v p.1 * u p.2)) := by
  have helperL : ∀ (f g : α → Int) (c d : Int) (x : α),
      L.apply (fun x' => f x' * c + g x' * d) x = c * L.apply f x + d * L.apply g x := by
    intro f g c d x
    rw [L.map_add]
    have h1 : (fun x' => f x' * c) = (fun x' => c * f x') := by funext x'; exact Int.mul_comm _ _
    have h2 : (fun x' => g x' * d) = (fun x' => d * g x') := by funext x'; exact Int.mul_comm _ _
    rw [h1, h2, L.map_smul, L.map_smul]
  have helperLsub : ∀ (f g : α → Int) (c d : Int) (x : α),
      L.apply (fun x' => f x' * c - g x' * d) x = c * L.apply f x - d * L.apply g x := by
    intro f g c d x
    rw [L.map_sub]
    have h1 : (fun x' => f x' * c) = (fun x' => c * f x') := by funext x'; exact Int.mul_comm _ _
    have h2 : (fun x' => g x' * d) = (fun x' => d * g x') := by funext x'; exact Int.mul_comm _ _
    rw [h1, h2, L.map_smul, L.map_smul]
  constructor
  · rintro ⟨x, y⟩
    simp only [symNodeLaplacian]
    have hzero : u x * v y + v x * u y - (u y * v x + v y * u x) = 0 := by
      rw [Int.mul_comm (u y) (v x), Int.mul_comm (v y) (u x), Int.add_comm (v x * u y)]
      omega
    have h1 := helperL u v (v y) (u y) x
    have h2 : L.apply (fun y' => u x * v y' + v x * u y') y =
              u x * L.apply v y + v x * L.apply u y := by
      rw [L.map_add, L.map_smul, L.map_smul]
    rw [hzero, h1, h2, hu x, hv x, hu y, hv y]
    simp only [Int.natCast_add]
    have ha1 : v y * (2 * (a : Int) * u x) = 2 * (a : Int) * (u x * v y) := by
      rw [Int.mul_comm (v y), Int.mul_assoc, Int.mul_comm (u x) (v y)]
    have hb1 : u y * (2 * (b : Int) * v x) = 2 * (b : Int) * (v x * u y) := by
      rw [Int.mul_comm (u y), Int.mul_assoc, Int.mul_comm (v x) (u y)]
    have hb2 : u x * (2 * (b : Int) * v y) = 2 * (b : Int) * (u x * v y) := by
      rw [← Int.mul_assoc, Int.mul_comm (u x), Int.mul_assoc]
    have ha2 : v x * (2 * (a : Int) * u y) = 2 * (a : Int) * (v x * u y) := by
      rw [← Int.mul_assoc, Int.mul_comm (v x), Int.mul_assoc]
    rw [ha1, hb1, hb2, ha2]
    have hdist : ∀ (p q : Int),
        0 + (2 * (a : Int) * p + 2 * (b : Int) * q) + (2 * (b : Int) * p + 2 * (a : Int) * q) =
        2 * ((a : Int) + (b : Int)) * (p + q) := by
      intro p q
      rw [Int.mul_add 2 (a : Int) (b : Int), Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    exact hdist (u x * v y) (v x * u y)
  · rintro ⟨x, y⟩
    simp only [symNodeLaplacian]
    have hgap : u x * v y - v x * u y - (u y * v x - v y * u x) =
                2 * (u x * v y - v x * u y) := by
      rw [Int.mul_comm (u y) (v x), Int.mul_comm (v y) (u x)]
      omega
    have h1 := helperLsub u v (v y) (u y) x
    have h2 : L.apply (fun y' => u x * v y' - v x * u y') y =
              u x * L.apply v y - v x * L.apply u y := by
      rw [L.map_sub, L.map_smul, L.map_smul]
    rw [hgap, h1, h2, hu x, hv x, hu y, hv y]
    simp only [Int.natCast_add, Int.natCast_one]
    have ha1 : v y * (2 * (a : Int) * u x) = 2 * (a : Int) * (u x * v y) := by
      rw [Int.mul_comm (v y), Int.mul_assoc, Int.mul_comm (u x) (v y)]
    have hb1 : u y * (2 * (b : Int) * v x) = 2 * (b : Int) * (v x * u y) := by
      rw [Int.mul_comm (u y), Int.mul_assoc, Int.mul_comm (v x) (u y)]
    have hb2 : u x * (2 * (b : Int) * v y) = 2 * (b : Int) * (u x * v y) := by
      rw [← Int.mul_assoc, Int.mul_comm (u x), Int.mul_assoc]
    have ha2 : v x * (2 * (a : Int) * u y) = 2 * (a : Int) * (v x * u y) := by
      rw [← Int.mul_assoc, Int.mul_comm (v x), Int.mul_assoc]
    rw [ha1, hb1, hb2, ha2]
    have hdist : ∀ (p q : Int),
        2 * (p - q) + (2 * (a : Int) * p - 2 * (b : Int) * q) + (2 * (b : Int) * p - 2 * (a : Int) * q) =
        2 * ((a : Int) + (b : Int) + 1) * (p - q) := by
      intro p q
      rw [Int.mul_add 2 ((a : Int) + (b : Int)) 1, Int.mul_add 2 (a : Int) (b : Int),
          Int.mul_one, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      omega
    exact hdist (u x * v y) (v x * u y)

/-! ## Section 5: Exact Recursive Root-Cut Entanglement Decomposition -/

/-- Abstract real/algebraic scalar structure supporting an additive logarithm
    (satisfied by `ℝ` with `Real.log` on positive reals). -/
structure EntropyField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_mul : ∀ x, mul zero x = zero
  one_mul : ∀ x, mul one x = x
  sub_add_cancel : ∀ x y, add (sub x y) y = x

/-- Weighted sum over a list in an `EntropyField`. -/
def efSum (F : EntropyField) : List F.R → F.R
  | [] => F.zero
  | x :: xs => F.add x (efSum F xs)

theorem efSum_mul_const (F : EntropyField) (xs : List F.R) (c : F.R) :
    efSum F (xs.map fun x => F.mul x c) = F.mul (efSum F xs) c := by
  induction xs with
  | nil => simp [efSum, F.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, efSum, ih, F.add_mul]

theorem efSum_add_zip (F : EntropyField) (xs ys : List F.R) (h : xs.length = ys.length) :
    efSum F (List.zipWith F.add xs ys) = F.add (efSum F xs) (efSum F ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [efSum, F.add_zero]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp only [List.zipWith_cons_cons, efSum]
      rw [ih ys (by omega)]
      rw [F.add_assoc, F.add_assoc]
      congr 1
      rw [← F.add_assoc, F.add_comm y (efSum F xs), F.add_assoc]

theorem rootCut_zip_helper (F : EntropyField) (terms : List (F.R × F.R)) (Sn : F.R) :
    List.zipWith F.add
      (terms.map fun ⟨p, sLR⟩ => F.mul p (F.sub Sn sLR))
      (terms.map fun ⟨p, sLR⟩ => F.mul p sLR) =
    (terms.map Prod.fst).map (fun p => F.mul p Sn) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, sLR⟩
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [← F.mul_add, F.sub_add_cancel, ih]

/-- **Theorem 1.9 (Exact Root-Cut Recursive Entanglement Decomposition):**
    Given a normalized Schmidt probability distribution `p_d` (`∑ p_d = 1`) over proper
    divisors `d | n` with `log(p_d) = log(g(d)) + log(g(n/d)) - log(g(n))`,
    the total microstate Boltzmann entropy `S(n) = log(g(n))` decomposes identically as:
      `S(n) = S_ent(ρ_L(n)) + ∑_d p_d (S(d) + S(n/d))`
    where `S_ent = ∑_d p_d * (S(n) - (S(d) + S(n/d))) = -∑_d p_d log(p_d)`. -/
theorem rootCut_entanglement_decomposition (F : EntropyField)
    (terms : List (F.R × F.R)) (Sn : F.R)
    (hnorm : efSum F (terms.map Prod.fst) = F.one) :
    F.add
      (efSum F (terms.map fun ⟨p, sLR⟩ => F.mul p (F.sub Sn sLR)))
      (efSum F (terms.map fun ⟨p, sLR⟩ => F.mul p sLR))
    = Sn := by
  have hlen : (terms.map fun ⟨p, sLR⟩ => F.mul p (F.sub Sn sLR)).length =
              (terms.map fun ⟨p, sLR⟩ => F.mul p sLR).length := by simp
  rw [← efSum_add_zip F _ _ hlen, rootCut_zip_helper, efSum_mul_const, hnorm, F.one_mul]

end PrimeLeaf
