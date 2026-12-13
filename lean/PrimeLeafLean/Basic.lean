namespace PrimeLeaf

/-- A planar binary tree with natural-number (prime) leaves:
    an "integer with memory" preserving both leaf order and causal parenthesization. -/
inductive PTree where
  | leaf (p : Nat) : PTree
  | node (l r : PTree) : PTree
  deriving DecidableEq, Repr, Inhabited

/-- Coarse-graining map `π : T → ℕ` (multiplicative evaluation of leaves). -/
def PTree.val : PTree → Nat
  | .leaf p => p
  | .node l r => l.val * r.val

/-- Number of leaves `Ω(τ)` of a planar binary tree. -/
def PTree.leaves : PTree → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves

/-- Number of internal binary coalescence vertices of a planar binary tree. -/
def PTree.internals : PTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + l.internals + r.internals

/-- Forgetful map `π_W : T → W` reading leaves left-to-right (forgets parenthesization). -/
def PTree.leafWord : PTree → List Nat
  | .leaf p => [p]
  | .node l r => l.leafWord ++ r.leafWord

/-- Product of a word of natural numbers. -/
def wordProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * wordProd ps

theorem wordProd_append (u v : List Nat) :
    wordProd (u ++ v) = wordProd u * wordProd v := by
  induction u with
  | nil => simp [wordProd]
  | cons p ps ih =>
    simp [wordProd, ih, Nat.mul_assoc]

theorem PTree.leaves_pos (t : PTree) : 0 < t.leaves := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node l r ihl _ =>
    simp only [PTree.leaves]
    omega

/-- Euler relation for binary coalescence trees: `internals(τ) + 1 = leaves(τ)`. -/
theorem PTree.internals_add_one (t : PTree) : t.internals + 1 = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.internals, PTree.leaves]
    omega

/-- Left triangle of the coarse-graining square commutes: `val(τ) = wordProd(leafWord(τ))`. -/
theorem PTree.val_eq_wordProd (t : PTree) : t.val = wordProd t.leafWord := by
  induction t with
  | leaf p => simp [PTree.val, PTree.leafWord, wordProd]
  | node l r ihl ihr =>
    simp [PTree.val, PTree.leafWord, wordProd_append, ihl, ihr]

theorem PTree.leafWord_length (t : PTree) : t.leafWord.length = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [PTree.leafWord, PTree.leaves, ihl, ihr]

/-- Sum of a function over a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (u v : List Nat) :
    listSum (u ++ v) = listSum u + listSum v := by
  induction u with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem length_flatMap_eq_listSum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = listSum (xs.map fun x => (f x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, listSum, ih]

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (hc : ∀ x ∈ xs, (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hc x (by simp), ih (fun y hy => hc y (by simp [hy])), Nat.succ_mul, Nat.add_comm]

theorem listSum_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Catalan numbers defined via the Segner / Dyson-Schwinger convolution recurrence. -/
def catalan : Nat → Nat
  | 0 => 1
  | n + 1 =>
    listSum ((List.finRange (n + 1)).map fun i =>
      catalan i.val * catalan (n - i.val))
termination_by n => n
decreasing_by all_goals omega

theorem catalan_zero : catalan 0 = 1 := by simp [catalan]
theorem catalan_succ (n : Nat) :
    catalan (n + 1) = listSum ((List.finRange (n + 1)).map fun i =>
      catalan i.val * catalan (n - i.val)) := by
  rw [catalan]

theorem catalan_one : catalan 1 = 1 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_two : catalan 2 = 2 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_three : catalan 3 = 5 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_four : catalan 4 = 14 := by
  rw [catalan_succ]
  change catalan 0 * catalan 3 + (catalan 1 * catalan 2 + (catalan 2 * catalan 1 + (catalan 3 * catalan 0 + 0))) = 14
  rw [catalan_zero, catalan_one, catalan_two, catalan_three]

theorem catalan_five : catalan 5 = 42 := by
  rw [catalan_succ]
  change catalan 0 * catalan 4 + (catalan 1 * catalan 3 + (catalan 2 * catalan 2 + (catalan 3 * catalan 1 + (catalan 4 * catalan 0 + 0)))) = 42
  rw [catalan_zero, catalan_one, catalan_two, catalan_three, catalan_four]

/-- Unlabeled planar binary tree shapes. -/
inductive Shape where
  | sleaf : Shape
  | snode (l r : Shape) : Shape
  deriving DecidableEq, Repr, Inhabited

/-- Forget leaf labels to obtain the underlying planar binary tree shape. -/
def PTree.shape : PTree → Shape
  | .leaf _ => .sleaf
  | .node l r => .snode l.shape r.shape

/-- All planar binary tree shapes with `n` internal nodes (`n + 1` leaves). -/
def allShapes : Nat → List Shape
  | 0 => [.sleaf]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun i =>
      (allShapes i.val).flatMap fun l =>
        (allShapes (n - i.val)).map fun r => .snode l r
termination_by n => n
decreasing_by all_goals omega

/-- Exact Catalan count: there are `catalan n` planar binary tree shapes with `n + 1` leaves. -/
theorem allShapes_length (n : Nat) : (allShapes n).length = catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [allShapes, catalan]
    | succ k =>
      rw [allShapes, catalan, length_flatMap_eq_listSum]
      apply listSum_map_congr
      intro i _
      have h1 : i.val < k + 1 := i.isLt
      have h2 : k - i.val < k + 1 := by omega
      rw [length_flatMap_const (allShapes i.val) _ (catalan (k - i.val))]
      · rw [ih i.val h1]
      · intro l _
        rw [List.length_map, ih (k - i.val) h2]

/-- Construct all planar binary trees having a given nonempty leaf word `w`. -/
def treesForWord : (w : List Nat) → List PTree
  | [] => []
  | [p] => [.leaf p]
  | p :: q :: rest =>
    let w := p :: q :: rest
    (List.finRange (rest.length + 1)).flatMap fun i =>
      (treesForWord (w.take (i.val + 1))).flatMap fun l =>
        (treesForWord (w.drop (i.val + 1))).map fun r => .node l r
termination_by w => w.length
decreasing_by
  · simp; omega
  · simp

/-- Fiber cardinality over a fixed leaf word `w`: `|π_W⁻¹(w)| = C_{|w|-1}`. -/
theorem treesForWord_length (w : List Nat) (hw : 0 < w.length) :
    (treesForWord w).length = catalan (w.length - 1) := by
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind m ih =>
    cases w with
    | nil => simp at hw
    | cons p rest =>
      cases rest with
      | nil =>
        have hm : m = 1 := by simpa using hlen.symm
        subst hm
        simp [treesForWord, catalan]
      | cons q tail =>
        have hm : m = tail.length + 2 := by simpa using hlen.symm
        subst hm
        rw [treesForWord, length_flatMap_eq_listSum]
        have hsub : tail.length + 2 - 1 = tail.length + 1 := rfl
        rw [hsub, catalan_succ]
        apply listSum_map_congr
        intro i _
        have hi : i.val < tail.length + 1 := i.isLt
        have htake_len : ((p :: q :: tail).take (i.val + 1)).length = i.val + 1 := by
          rw [List.length_take]; simp only [List.length_cons]; omega
        have hdrop_len : ((p :: q :: tail).drop (i.val + 1)).length = tail.length + 1 - i.val := by
          rw [List.length_drop]; simp only [List.length_cons]; omega
        have hL := ih (i.val + 1) (by omega) _ (by omega) htake_len
        have hR := ih (tail.length + 1 - i.val) (by omega) _ (by omega) hdrop_len
        rw [length_flatMap_const _ _ (catalan (tail.length - i.val))]
        · rw [hL]; simp
        · intro l _
          rw [List.length_map, hR]
          congr 1; omega

/-- Every tree produced by `treesForWord w` has leaf word `w`. -/
theorem mem_treesForWord_leafWord {w : List Nat} {t : PTree}
    (ht : t ∈ treesForWord w) : t.leafWord = w := by
  induction hlen : w.length using Nat.strongRecOn generalizing w t with
  | ind m ih =>
    cases w with
    | nil => simp [treesForWord] at ht
    | cons p rest =>
      cases rest with
      | nil =>
        simp [treesForWord] at ht
        subst ht; rfl
      | cons q tail =>
        have hm : m = tail.length + 2 := by simpa using hlen.symm
        subst hm
        rw [treesForWord] at ht
        simp only [List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨i, _, l, hl, r, hr, rfl⟩
        have hi : i.val < tail.length + 1 := i.isLt
        have htake_len : ((p :: q :: tail).take (i.val + 1)).length = i.val + 1 := by
          rw [List.length_take]; simp only [List.length_cons]; omega
        have hdrop_len : ((p :: q :: tail).drop (i.val + 1)).length = tail.length + 1 - i.val := by
          rw [List.length_drop]; simp only [List.length_cons]; omega
        have hL := ih (i.val + 1) (by omega) hl htake_len
        have hR := ih (tail.length + 1 - i.val) (by omega) hr hdrop_len
        simp only [PTree.leafWord, hL, hR, List.take_append_drop]

end PrimeLeaf
