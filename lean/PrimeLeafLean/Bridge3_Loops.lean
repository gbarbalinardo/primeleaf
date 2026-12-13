import PrimeLeafLean.Basic

namespace PrimeLeaf

/-!
# Bridge 3: Loop Dyson-Schwinger Equations, Exact 1-Loop Branch-Cut Cancellation,
Quantized-Coupling Rational Collapse, and Coulomb-Whittaker / Laguerre Linearization
-/

/-! ## Section 1: Formal Power Series Ring `ℤ[[x]]` -/

/-- Formal power series `f(x) = ∑_{n ≥ 0} f n · x^n` over `ℤ`. -/
abbrev FPS := Nat → Int

def fpsZero : FPS := fun _ => 0
def fpsOne : FPS := fun n => if n == 0 then 1 else 0
def fpsX : FPS := fun n => if n == 1 then 1 else 0
def fpsAdd (f g : FPS) : FPS := fun n => f n + g n
def fpsSub (f g : FPS) : FPS := fun n => f n - g n
def fpsScale (c : Int) (f : FPS) : FPS := fun n => c * f n

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def intSumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSumRange f n + f n

theorem intSumRange_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : intSumRange f n = intSumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intSumRange_zero (n : Nat) : intSumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [intSumRange, ih]

theorem intSumRange_add (f g : Nat → Int) (n : Nat) :
    intSumRange (fun i => f i + g i) n = intSumRange f n + intSumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSumRange, ih]
    omega

theorem intSumRange_sub (f g : Nat → Int) (n : Nat) :
    intSumRange (fun i => f i - g i) n = intSumRange f n - intSumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSumRange, ih]
    omega

theorem intSumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    intSumRange (fun i => c * f i) n = c * intSumRange f n := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih => simp [intSumRange, ih, Int.mul_add]

theorem intSumRange_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    intSumRange (fun i => f i * c) n = intSumRange f n * c := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih => simp [intSumRange, ih, Int.add_mul]

/-- Reverse index order in a finite sum: `∑_{i=0}^{n-1} f i = ∑_{i=0}^{n-1} f (n - 1 - i)`. -/
theorem intSumRange_rev (f : Nat → Int) (n : Nat) :
    intSumRange f n = intSumRange (fun i => f (n - 1 - i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    have hshift : ∀ (g : Nat → Int) (m : Nat),
        intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
      intro g m
      induction m with
      | zero => simp [intSumRange]
      | succ r ihr =>
        simp only [intSumRange] at ihr ⊢
        rw [ihr]
        omega
    rw [intSumRange, hshift (fun i => f (k + 1 - 1 - i)) k]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, Int.add_comm]
    congr 1
    rw [ih f]
    apply intSumRange_congr
    intro i hi
    congr 1; omega

/-- Swap order of summation in a lower-triangular double sum:
    `∑_{i=0}^{n} ∑_{j=0}^{i} F(i - j, j) = ∑_{a=0}^{n} ∑_{b=0}^{n - a} F(a, b)`. -/
theorem intSumRange_swap_tri (F : Nat → Nat → Int) (n : Nat) :
    intSumRange (fun i => intSumRange (fun j => F (i - j) j) (i + 1)) (n + 1) =
    intSumRange (fun a => intSumRange (fun b => F a b) (n + 1 - a)) (n + 1) := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih =>
    conv => lhs; rw [intSumRange]
    rw [ih]
    -- On RHS, peel off the last outer index a = k + 1, and for a ≤ k peel off b = k + 1 - a!
    conv => rhs; rw [intSumRange]
    have hlast : intSumRange (fun b => F (k + 1) b) (k + 1 + 1 - (k + 1)) = F (k + 1) 0 := by
      simp [intSumRange]
    rw [hlast]
    have hsplit :
        intSumRange (fun a => intSumRange (fun b => F a b) (k + 1 + 1 - a)) (k + 1) =
        intSumRange (fun a => intSumRange (fun b => F a b) (k + 1 - a)) (k + 1) +
        intSumRange (fun a => F a (k + 1 - a)) (k + 1) := by
      rw [← intSumRange_add]
      apply intSumRange_congr
      intro a ha
      have hsub : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
      rw [hsub, intSumRange]
    rw [hsplit]
    -- Now compare the diagonal sums:
    -- LHS extra term: ∑_{j=0}^{k+1} F(k+1-j, j)
    -- RHS extra term: (∑_{a=0}^{k} F(a, k+1-a)) + F(k+1, 0)
    have hdiag :
        intSumRange (fun j => F (k + 1 - j) j) (k + 2) =
        intSumRange (fun a => F a (k + 1 - a)) (k + 1) + F (k + 1) 0 := by
      rw [intSumRange_rev (fun j => F (k + 1 - j) j) (k + 2)]
      rw [intSumRange]
      have htail : F (k + 1 - (k + 2 - 1 - (k + 1))) (k + 2 - 1 - (k + 1)) = F (k + 1) 0 := by
        have h1 : k + 2 - 1 - (k + 1) = 0 := by omega
        rw [h1]; simp
      rw [htail]
      congr 1
      apply intSumRange_congr
      intro a ha
      have h1 : k + 2 - 1 - a = k + 1 - a := by omega
      have h2 : k + 1 - (k + 1 - a) = a := by omega
      rw [h1, h2]
    rw [hdiag, Int.add_assoc]

/-- Cauchy product `(f * g)_n = ∑_{i=0}^{n} f i * g (n - i)`. -/
def fpsMul (f g : FPS) : FPS :=
  fun n => intSumRange (fun i => f i * g (n - i)) (n + 1)

/-- Formal derivative `(f')_n = (n + 1) * f (n + 1)`. -/
def fpsDeriv (f : FPS) : FPS :=
  fun n => ((n + 1 : Nat) : Int) * f (n + 1)

theorem fpsMul_comm (f g : FPS) : fpsMul f g = fpsMul g f := by
  funext n
  unfold fpsMul
  rw [intSumRange_rev (fun i => f i * g (n - i)) (n + 1)]
  apply intSumRange_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

theorem fpsMul_assoc (f g h : FPS) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext n
  unfold fpsMul
  -- Expand LHS: ∑_{i=0}^n (∑_{j=0}^i f j * g (i-j)) * h (n-i)
  have hL :
      intSumRange (fun i => intSumRange (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
      intSumRange (fun i => intSumRange (fun j => (f (i - j) * g j) * h (n - i)) (i + 1)) (n + 1) := by
    apply intSumRange_congr
    intro i _
    rw [← intSumRange_mul_right, intSumRange_rev (fun j => f j * g (i - j) * h (n - i)) (i + 1)]
    apply intSumRange_congr
    intro j hj
    have h1 : i + 1 - 1 - j = i - j := by omega
    have h2 : i - (i - j) = j := by omega
    rw [h1, h2]
  rw [hL]
  -- Swap triangular sum: let F(a, b) = (f a * g b) * h (n - (a + b))
  have hswap := intSumRange_swap_tri (fun a b => (f a * g b) * h (n - (a + b))) n
  have hL2 :
      intSumRange (fun i => intSumRange (fun j => (f (i - j) * g j) * h (n - i)) (i + 1)) (n + 1) =
      intSumRange (fun i => intSumRange (fun j => (f (i - j) * g j) * h (n - (i - j + j))) (i + 1)) (n + 1) := by
    apply intSumRange_congr; intro i _
    apply intSumRange_congr; intro j hj
    have : i - j + j = i := by omega
    rw [this]
  rw [hL2, hswap]
  apply intSumRange_congr
  intro a ha
  rw [← intSumRange_mul_left]
  have hlen : n + 1 - a = n - a + 1 := by omega
  rw [hlen]
  apply intSumRange_congr
  intro b hb
  have hsub : n - (a + b) = n - a - b := by omega
  rw [hsub, Int.mul_assoc]

theorem fpsMul_one_left (f : FPS) : fpsMul fpsOne f = f := by
  funext n
  unfold fpsMul fpsOne
  cases n with
  | zero => simp [intSumRange]
  | succ k =>
    have hshift : ∀ (g : Nat → Int) (m : Nat),
        intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
      intro g m
      induction m with
      | zero => simp [intSumRange]
      | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
    rw [hshift]
    have hrest : intSumRange (fun i => (if (i + 1 == 0) = true then (1 : Int) else 0) * f (k + 1 - (i + 1))) (k + 1) = 0 :=
      (intSumRange_congr (fun i _ => by simp)).trans (intSumRange_zero (k + 1))
    rw [hrest]; simp

theorem fpsMul_one_right (f : FPS) : fpsMul f fpsOne = f := by
  rw [fpsMul_comm, fpsMul_one_left]

theorem fpsMul_add_left (f g h : FPS) :
    fpsMul (fpsAdd f g) h = fpsAdd (fpsMul f h) (fpsMul g h) := by
  funext n
  simp only [fpsMul, fpsAdd, ← intSumRange_add]
  apply intSumRange_congr
  intro i _; exact Int.add_mul _ _ _

theorem fpsMul_sub_left (f g h : FPS) :
    fpsMul (fpsSub f g) h = fpsSub (fpsMul f h) (fpsMul g h) := by
  funext n
  simp only [fpsMul, fpsSub, ← intSumRange_sub]
  apply intSumRange_congr
  intro i _; exact Int.sub_mul _ _ _

theorem fpsMul_add_right (f g h : FPS) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  rw [fpsMul_comm, fpsMul_add_left, fpsMul_comm g, fpsMul_comm h]

theorem fpsMul_sub_right (f g h : FPS) :
    fpsMul f (fpsSub g h) = fpsSub (fpsMul f g) (fpsMul f h) := by
  rw [fpsMul_comm, fpsMul_sub_left, fpsMul_comm g, fpsMul_comm h]

theorem fpsMul_scale_left (c : Int) (f g : FPS) :
    fpsMul (fpsScale c f) g = fpsScale c (fpsMul f g) := by
  funext n
  simp only [fpsMul, fpsScale, ← intSumRange_mul_left]
  apply intSumRange_congr
  intro i _; exact Int.mul_assoc _ _ _

theorem fpsMul_scale_right (c : Int) (f g : FPS) :
    fpsMul f (fpsScale c g) = fpsScale c (fpsMul f g) := by
  rw [fpsMul_comm, fpsMul_scale_left, fpsMul_comm]

theorem fpsMul_X (f : FPS) (n : Nat) :
    fpsMul fpsX f n = if n == 0 then 0 else f (n - 1) := by
  unfold fpsMul fpsX
  cases n with
  | zero => simp [intSumRange]
  | succ k =>
    have h : intSumRange (fun i => (if (i == 1) = true then (1 : Int) else 0) * f (k + 1 - i)) (k + 2) = f k := by
      have hshift : ∀ (g : Nat → Int) (m : Nat),
          intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
        intro g m
        induction m with
        | zero => simp [intSumRange]
        | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
      rw [hshift, hshift]
      have hrest : intSumRange (fun i => (if (i + 1 + 1 == 1) = true then (1 : Int) else 0) * f (k + 1 - (i + 1 + 1))) k = 0 :=
        (intSumRange_congr (fun i _ => by simp)).trans (intSumRange_zero k)
      rw [hrest]; simp
    simpa using h

theorem fpsDeriv_add (f g : FPS) : fpsDeriv (fpsAdd f g) = fpsAdd (fpsDeriv f) (fpsDeriv g) := by
  funext n; simp [fpsDeriv, fpsAdd, Int.mul_add]

theorem fpsDeriv_X : fpsDeriv fpsX = fpsOne := by
  funext n
  cases n <;> simp [fpsDeriv, fpsX, fpsOne]

/-- Formal Leibniz product rule: `(f * g)' = f' * g + f * g'` in `ℤ[[x]]`. -/
theorem fpsDeriv_mul (f g : FPS) :
    fpsDeriv (fpsMul f g) = fpsAdd (fpsMul (fpsDeriv f) g) (fpsMul f (fpsDeriv g)) := by
  funext n
  simp only [fpsDeriv, fpsMul, fpsAdd]
  -- LHS = (n + 1) * ∑_{i=0}^{n+1} f i * g (n + 1 - i)
  -- Split `n + 1 = i + (n + 1 - i)`!
  rw [← intSumRange_mul_left]
  have hsplit :
      intSumRange (fun i => ((n + 1 : Nat) : Int) * (f i * g (n + 1 - i))) (n + 2) =
      intSumRange (fun i => (i : Int) * f i * g (n + 1 - i)) (n + 2) +
      intSumRange (fun i => f i * (((n + 1 - i : Nat) : Int) * g (n + 1 - i))) (n + 2) := by
    rw [← intSumRange_add]
    apply intSumRange_congr
    intro i hi
    have hsum : ((n + 1 : Nat) : Int) = (i : Int) + ((n + 1 - i : Nat) : Int) := by
      omega
    rw [hsum, Int.add_mul]
    congr 1
    · rw [Int.mul_assoc]
    · rw [Int.mul_left_comm]
  rw [hsplit]
  congr 1
  · -- First sum: drop i = 0 (since 0 * ... = 0) and shift i = j + 1
    have hshift : ∀ (h : Nat → Int) (m : Nat),
        intSumRange h (m + 1) = h 0 + intSumRange (fun j => h (j + 1)) m := by
      intro h m
      induction m with
      | zero => simp [intSumRange]
      | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
    rw [hshift]
    simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add]
    apply intSumRange_congr
    intro j _
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub]
  · -- Second sum: drop i = n + 1 (since n + 1 - (n + 1) = 0)
    rw [intSumRange]
    simp only [Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
    apply intSumRange_congr
    intro i hi
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]

/-! ## Section 2: Combinatorial Loop Recurrence `Z = P + Z² + h P² Z'` -/

/-- Exact loop-order coefficient `loopCoeff k L` of `P^k h^L` in `Z = P + Z² + h P² Z'`. -/
def loopCoeff : Nat → Nat → Nat
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | k + 2, L =>
    let conv :=
      listSum ((List.finRange (k + 1)).map fun i =>
        listSum ((List.finRange (L + 1)).map fun j =>
          loopCoeff (i.val + 1) j.val * loopCoeff (k + 1 - i.val) (L - j.val)))
    let loopTerm :=
      match L with
      | 0 => 0
      | L' + 1 => (k + 1) * loopCoeff (k + 1) L'
    conv + loopTerm
termination_by k _ => k
decreasing_by all_goals omega

theorem loopCoeff_zero_n (L : Nat) : loopCoeff 0 L = 0 := by rw [loopCoeff]
theorem loopCoeff_one_zero : loopCoeff 1 0 = 1 := by rw [loopCoeff]
theorem loopCoeff_one_succ (L : Nat) : loopCoeff 1 (L + 1) = 0 := by rw [loopCoeff]

/-- **Theorem 3.1 (0-Loop Recovery of Planar Binary Trees):**
    For ALL `k ≥ 0`, `loopCoeff (k + 1) 0 = catalan k`. -/
theorem loopCoeff_zero_eq_catalan (k : Nat) : loopCoeff (k + 1) 0 = catalan k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [loopCoeff_one_zero, catalan_zero]
    | succ m =>
      rw [loopCoeff, catalan_succ]
      simp only [Nat.add_zero]
      apply listSum_map_congr
      intro i _
      have hi : i.val < m + 1 := i.isLt
      have h2 : m - i.val < m + 1 := by omega
      change loopCoeff (i.val + 1) 0 * loopCoeff (m + 1 - i.val) 0 =
             catalan i.val * catalan (m - i.val)
      have hsub : m + 1 - i.val = (m - i.val) + 1 := by omega
      rw [hsub, ih i.val hi, ih (m - i.val) h2]

theorem listSum_eq_zero_of_all {xs : List Nat} (h : ∀ x ∈ xs, x = 0) : listSum xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- **Theorem 3.2 (Loop-Degree Vanishing):**
    A connected diagram with `k ≥ 1` prime leaves has at most `k - 1` loops:
    `loopCoeff k L = 0` for all `L ≥ k`. -/
theorem loopCoeff_vanish_above_diag (k L : Nat) (hk : 1 ≤ k) (hL : k ≤ L) :
    loopCoeff k L = 0 := by
  induction k using Nat.strongRecOn generalizing L with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        cases L with
        | zero => omega
        | succ L' => exact loopCoeff_one_succ L'
      | succ r =>
        cases L with
        | zero => omega
        | succ L' =>
          rw [loopCoeff]
          have hconv :
              listSum ((List.finRange (r + 1)).map fun i =>
                listSum ((List.finRange (L' + 2)).map fun j =>
                  loopCoeff (i.val + 1) j.val * loopCoeff (r + 1 - i.val) (L' + 1 - j.val))) = 0 := by
            apply listSum_eq_zero_of_all
            intro x hx
            simp only [List.mem_map] at hx
            rcases hx with ⟨i, _, rfl⟩
            apply listSum_eq_zero_of_all
            intro y hy
            simp only [List.mem_map] at hy
            rcases hy with ⟨j, _, rfl⟩
            by_cases hj : i.val + 1 ≤ j.val
            · rw [ih (i.val + 1) (by omega) j.val (by omega) hj, Nat.zero_mul]
            · have hj2 : r + 1 - i.val ≤ L' + 1 - j.val := by omega
              rw [ih (r + 1 - i.val) (by omega) (L' + 1 - j.val) (by omega) hj2, Nat.mul_zero]
          have hloop : (r + 1) * loopCoeff (r + 1) L' = 0 := by
            rw [ih (r + 1) (by omega) L' (by omega) (by omega), Nat.mul_zero]
          simp [hconv, hloop]

/-- Standard factorial `k!` on `Nat`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- **Theorem 3.3 (Gevrey-1 Factorial / Dyson-Bender-Wu Divergence at Maximal Loop Order):**
    For ALL `k ≥ 0`, `loopCoeff (k + 1) k = factorial k`. -/
theorem loopCoeff_top_eq_factorial (k : Nat) :
    loopCoeff (k + 1) k = factorial k := by
  induction k with
  | zero => exact loopCoeff_one_zero
  | succ m ih =>
    rw [loopCoeff]
    have hconv :
        listSum ((List.finRange (m + 1)).map fun i =>
          listSum ((List.finRange (m + 2)).map fun j =>
            loopCoeff (i.val + 1) j.val * loopCoeff (m + 1 - i.val) (m + 1 - j.val))) = 0 := by
      apply listSum_eq_zero_of_all
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      apply listSum_eq_zero_of_all
      intro y hy
      simp only [List.mem_map] at hy
      rcases hy with ⟨j, _, rfl⟩
      by_cases hj : i.val + 1 ≤ j.val
      · rw [loopCoeff_vanish_above_diag (i.val + 1) j.val (by omega) hj, Nat.zero_mul]
      · have hj2 : m + 1 - i.val ≤ m + 1 - j.val := by omega
        rw [loopCoeff_vanish_above_diag (m + 1 - i.val) (m + 1 - j.val) (by omega) hj2, Nat.mul_zero]
    simp [hconv, ih, factorial]

/-! ### Exact 1-Loop Branch-Cut Cancellation (`Z₁(P) = P² / (1 - 4P)`) -/

/-- Helper relating `listSum` over `List.finRange n` to `intSumRange`. -/
theorem natCast_listSum_finRange (f : Nat → Nat) (n : Nat) :
    ((listSum ((List.finRange n).map fun i => f i.val) : Nat) : Int) =
    intSumRange (fun i => (f i : Int)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    have hshift : ∀ (g : Nat → Int) (m : Nat),
        intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
      intro g m
      induction m with
      | zero => simp [intSumRange]
      | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
    rw [hshift]
    rw [List.finRange_succ, List.map_cons, listSum, Int.natCast_add]
    congr 1
    have hmap : ((List.finRange k).map Fin.succ).map (fun i => f i.val) =
                (List.finRange k).map (fun i => f (i.val + 1)) := by
      induction (List.finRange k) with
      | nil => rfl
      | cons a as iha => simp [iha]
    rw [List.map_map]
    have hcomp : ((fun i : Fin (k + 1) => f i.val) ∘ Fin.succ) = (fun i : Fin k => f (i.val + 1)) := by
      funext i; rfl
    rw [hcomp, ih (fun i => f (i + 1))]

/-- 0-loop tree series `Z₀(P) = ∑_{k≥1} C_{k-1} P^k` in `ℤ[[P]]`. -/
def Z0 : FPS := fun n => (loopCoeff n 0 : Int)

/-- 1-loop series `Z₁(P) = ∑_{k≥2} loopCoeff(k, 1) P^k` in `ℤ[[P]]`. -/
def Z1 : FPS := fun n => (loopCoeff n 1 : Int)

/-- Tree-level Dyson-Schwinger equation in `ℤ[[P]]`: `Z₀ = P + Z₀²`. -/
theorem Z0_dyson_schwinger : Z0 = fpsAdd fpsX (fpsMul Z0 Z0) := by
  funext n
  cases n with
  | zero => simp [Z0, fpsAdd, fpsX, fpsMul, intSumRange, loopCoeff_zero_n]
  | succ m =>
    cases m with
    | zero =>
      simp [Z0, fpsAdd, fpsX, fpsMul, intSumRange, loopCoeff_zero_n, loopCoeff_one_zero]
    | succ k =>
      simp only [Z0, fpsAdd, fpsX, fpsMul]
      have hX : (if (k + 2 == 1) = true then (1 : Int) else 0) = 0 := by simp
      rw [hX, Int.zero_add]
      -- Peel off i = 0 and i = k + 2 from fpsMul Z0 Z0 (both are 0 since Z0 0 = 0!)
      have hshift : ∀ (g : Nat → Int) (m : Nat),
          intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
        intro g m
        induction m with
        | zero => simp [intSumRange]
        | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
      rw [intSumRange, hshift]
      simp only [Nat.sub_self, loopCoeff_zero_n, Int.natCast_zero, Int.zero_mul, Int.mul_zero,
                 Int.zero_add, Int.add_zero]
      rw [loopCoeff]
      simp only [Nat.add_zero]
      have h0 :
          ((listSum ((List.finRange (k + 1)).map fun i =>
            listSum ((List.finRange 1).map fun j =>
              loopCoeff (i.val + 1) j.val * loopCoeff (k + 1 - i.val) (0 - j.val))) : Nat) : Int) =
          ((listSum ((List.finRange (k + 1)).map fun i =>
            loopCoeff (i.val + 1) 0 * loopCoeff (k + 1 - i.val) 0) : Nat) : Int) := by
        have hnat :
            listSum ((List.finRange (k + 1)).map fun i =>
              listSum ((List.finRange 1).map fun j =>
                loopCoeff (i.val + 1) j.val * loopCoeff (k + 1 - i.val) (0 - j.val))) =
            listSum ((List.finRange (k + 1)).map fun i =>
              loopCoeff (i.val + 1) 0 * loopCoeff (k + 1 - i.val) 0) := by
          apply listSum_map_congr
          intro i _
          simp [List.finRange, listSum]
        rw [hnat]
      rw [h0, natCast_listSum_finRange (fun i => loopCoeff (i + 1) 0 * loopCoeff (k + 1 - i) 0)]
      apply intSumRange_congr
      intro i hi
      have hsub : k + 2 - (i + 1) = k + 1 - i := by omega
      rw [hsub, Int.natCast_mul]

/-- 1-loop Dyson-Schwinger equation in `ℤ[[P]]`: `Z₁ = 2 Z₀ Z₁ + P² Z₀'`. -/
theorem Z1_dyson_schwinger :
    Z1 = fpsAdd (fpsScale 2 (fpsMul Z0 Z1)) (fpsMul fpsX (fpsMul fpsX (fpsDeriv Z0))) := by
  funext n
  cases n with
  | zero =>
    simp [Z1, fpsAdd, fpsScale, fpsMul, fpsX, intSumRange, loopCoeff_zero_n]
  | succ m =>
    cases m with
    | zero =>
      simp [Z1, Z0, fpsAdd, fpsScale, fpsMul, fpsX, intSumRange, loopCoeff_zero_n, loopCoeff_one_succ]
    | succ k =>
      have hX2 : fpsMul fpsX (fpsMul fpsX (fpsDeriv Z0)) (k + 2) = ((k + 1 : Nat) : Int) * Z0 (k + 1) := by
        rw [fpsMul_X, fpsMul_X]
        simp [fpsDeriv]
      simp only [fpsAdd, fpsScale, hX2]
      -- Expand Z1 (k + 2) = loopCoeff (k + 2) 1
      have hrec : (loopCoeff (k + 2) 1 : Int) =
          intSumRange (fun i =>
            (loopCoeff (i + 1) 0 : Int) * (loopCoeff (k + 1 - i) 1 : Int) +
            (loopCoeff (i + 1) 1 : Int) * (loopCoeff (k + 1 - i) 0 : Int)) (k + 1) +
          ((k + 1 : Nat) : Int) * (loopCoeff (k + 1) 0 : Int) := by
        rw [loopCoeff]
        simp only [Int.natCast_add, Int.natCast_mul]
        congr 1
        have hinner :
            ((listSum ((List.finRange (k + 1)).map fun i =>
              listSum ((List.finRange 2).map fun j =>
                loopCoeff (i.val + 1) j.val * loopCoeff (k + 1 - i.val) (1 - j.val))) : Nat) : Int) =
            ((listSum ((List.finRange (k + 1)).map fun i =>
              loopCoeff (i.val + 1) 0 * loopCoeff (k + 1 - i.val) 1 +
              loopCoeff (i.val + 1) 1 * loopCoeff (k + 1 - i.val) 0) : Nat) : Int) := by
          have hnat :
              listSum ((List.finRange (k + 1)).map fun i =>
                listSum ((List.finRange 2).map fun j =>
                  loopCoeff (i.val + 1) j.val * loopCoeff (k + 1 - i.val) (1 - j.val))) =
              listSum ((List.finRange (k + 1)).map fun i =>
                loopCoeff (i.val + 1) 0 * loopCoeff (k + 1 - i.val) 1 +
                loopCoeff (i.val + 1) 1 * loopCoeff (k + 1 - i.val) 0) := by
            apply listSum_map_congr
            intro i _
            simp [List.finRange, listSum]
          rw [hnat]
        rw [hinner, natCast_listSum_finRange (fun i =>
            loopCoeff (i + 1) 0 * loopCoeff (k + 1 - i) 1 +
            loopCoeff (i + 1) 1 * loopCoeff (k + 1 - i) 0)]
        apply intSumRange_congr
        intro i _
        simp [Int.natCast_add, Int.natCast_mul]
      change (loopCoeff (k + 2) 1 : Int) = _
      rw [hrec]
      congr 1
      -- Show the two halves of the convolution sum are equal (each = fpsMul Z0 Z1 (k + 2))!
      rw [intSumRange_add]
      have hhalf1 : intSumRange (fun i => (loopCoeff (i + 1) 0 : Int) * (loopCoeff (k + 1 - i) 1 : Int)) (k + 1) =
                    fpsMul Z0 Z1 (k + 2) := by
        unfold fpsMul Z0 Z1
        have hshift : ∀ (g : Nat → Int) (m : Nat),
            intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
          intro g m
          induction m with
          | zero => simp [intSumRange]
          | succ r ihr => simp only [intSumRange] at ihr ⊢; rw [ihr]; omega
        conv => rhs; rw [intSumRange, hshift]
        simp only [Nat.sub_self, loopCoeff_zero_n, Int.natCast_zero, Int.zero_mul, Int.mul_zero,
                   Int.zero_add, Int.add_zero]
        apply intSumRange_congr
        intro i _
        have hsub : k + 2 - (i + 1) = k + 1 - i := by omega
        rw [hsub]
      have hhalf2 : intSumRange (fun i => (loopCoeff (i + 1) 1 : Int) * (loopCoeff (k + 1 - i) 0 : Int)) (k + 1) =
                    fpsMul Z0 Z1 (k + 2) := by
        rw [intSumRange_rev _ (k + 1), ← hhalf1]
        apply intSumRange_congr
        intro i hi
        have h1 : k + 1 - 1 - i + 1 = k + 1 - i := by omega
        have h2 : k + 1 - (k + 1 - 1 - i) = i + 1 := by omega
        rw [h1, h2, Int.mul_comm]
      rw [hhalf1, hhalf2, Int.two_mul]

/-- Discriminant series `D = 1 - 2 Z₀` satisfies `D² = 1 - 4 P` in `ℤ[[P]]`! -/
theorem disc_sq_eq_one_sub_4X :
    let D := fpsSub fpsOne (fpsScale 2 Z0)
    fpsMul D D = fpsSub fpsOne (fpsScale 4 fpsX) := by
  intro D
  have hsq : fpsMul D D = fpsSub (fpsSub fpsOne (fpsScale 4 Z0)) (fpsScale (-4) (fpsMul Z0 Z0)) := by
    funext n
    simp only [D, fpsMul_sub_left, fpsMul_sub_right, fpsMul_one_left, fpsMul_one_right,
               fpsMul_scale_left, fpsMul_scale_right, fpsSub, fpsScale]
    omega
  -- Directly: D^2 = 1 - 4 Z0 + 4 Z0^2 = 1 - 4(Z0 - Z0^2) = 1 - 4 X
  have hZ0 := Z0_dyson_schwinger
  funext n
  have hsub : Z0 n - fpsMul Z0 Z0 n = fpsX n := by
    have hn := congrFun hZ0 n
    simp only [fpsAdd] at hn
    omega
  have hDn := congrFun hsq n
  simp only [fpsSub, fpsScale] at hDn ⊢
  omega

/-- Discriminant times derivative: `(1 - 2 Z₀) · Z₀' = 1` in `ℤ[[P]]`! -/
theorem disc_mul_Z0_deriv :
    fpsMul (fpsSub fpsOne (fpsScale 2 Z0)) (fpsDeriv Z0) = fpsOne := by
  have h := congrArg fpsDeriv Z0_dyson_schwinger
  rw [fpsDeriv_add, fpsDeriv_X, fpsDeriv_mul, fpsMul_comm (fpsDeriv Z0) Z0] at h
  funext n
  have hn := congrFun h n
  simp only [fpsAdd] at hn
  simp only [fpsMul_sub_left, fpsMul_one_left, fpsMul_scale_left, fpsSub, fpsScale]
  omega

/-- Exact 1-loop rational identity in `ℤ[[P]]`: `(1 - 4 P) · Z₁ = P²`! -/
theorem one_sub_4X_mul_Z1 :
    fpsMul (fpsSub fpsOne (fpsScale 4 fpsX)) Z1 = fpsMul fpsX fpsX := by
  let D := fpsSub fpsOne (fpsScale 2 Z0)
  have hDZ1 : fpsMul D Z1 = fpsMul fpsX (fpsMul fpsX (fpsDeriv Z0)) := by
    have h := Z1_dyson_schwinger
    funext n
    have hn := congrFun h n
    simp only [D, fpsMul_sub_left, fpsMul_one_left, fpsMul_scale_left, fpsSub, fpsScale]
    simp only [fpsAdd, fpsScale] at hn
    omega
  calc fpsMul (fpsSub fpsOne (fpsScale 4 fpsX)) Z1
      = fpsMul (fpsMul D D) Z1 := by rw [disc_sq_eq_one_sub_4X]
    _ = fpsMul D (fpsMul D Z1) := fpsMul_assoc D D Z1
    _ = fpsMul D (fpsMul fpsX (fpsMul fpsX (fpsDeriv Z0))) := by rw [hDZ1]
    _ = fpsMul fpsX (fpsMul fpsX (fpsMul D (fpsDeriv Z0))) := by
        rw [fpsMul_comm D, fpsMul_assoc, fpsMul_assoc, fpsMul_comm (fpsDeriv Z0) D]
    _ = fpsMul fpsX (fpsMul fpsX fpsOne) := by rw [disc_mul_Z0_deriv]
    _ = fpsMul fpsX fpsX := by rw [fpsMul_one_right]

/-- **Theorem 3.4 (Exact 1-Loop Branch-Cut Cancellation Theorem):**
    For EVERY `k ≥ 0`, the 1-loop coefficient of `Z = P + Z² + h P² Z'` is
      `loopCoeff (k + 2) 1 = 4 ^ k`
    (equivalently, `Z₁(P) = P² / (1 - 4P)` — the square-root branch cut of `Z₀`
    cancels identically at 1 loop, leaving a pure simple pole at `P(s) = 1/4`!). -/
theorem loopCoeff_one_eq_pow4 (k : Nat) : loopCoeff (k + 2) 1 = 4 ^ k := by
  induction k with
  | zero =>
    rw [loopCoeff]
    simp [List.finRange, listSum, loopCoeff_one_zero, loopCoeff_one_succ]
  | succ m ih =>
    have hm := congrFun one_sub_4X_mul_Z1 (m + 3)
    simp [fpsMul_sub_left, fpsMul_one_left, fpsMul_scale_left, fpsSub, fpsScale,
          fpsMul_X, fpsX, Z1] at hm
    have hstep : loopCoeff (m + 3) 1 = 4 * loopCoeff (m + 2) 1 := by omega
    rw [hstep, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## Section 3: Quantized-Coupling Rational Collapse (`h = -1` and `h = -1/2`) -/

/-- **Theorem 3.5 (Exact All-Order Composite Cancellation at `h = -1`, i.e., `N = 1`):**
    In `ℤ[[P]]`, ANY formal power series `Z` with `Z(0) = 0` solving
      `Z = P + Z² - P² Z'`
    is identically `Z = P` (every composite term cancels to 0!). -/
theorem quantized_N1_exact_collapse (Z : FPS) (h0 : Z 0 = 0)
    (hode : Z = fpsSub (fpsAdd fpsX (fpsMul Z Z)) (fpsMul fpsX (fpsMul fpsX (fpsDeriv Z)))) :
    Z = fpsX := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      cases m with
      | zero =>
        have h1 := congrFun hode 1
        simp [fpsSub, fpsAdd, fpsX, fpsMul, intSumRange, h0] at h1
        simpa [fpsX] using h1
      | succ k =>
        have hk := congrFun hode (k + 2)
        have hX2 : fpsMul fpsX (fpsMul fpsX (fpsDeriv Z)) (k + 2) =
                   ((k + 1 : Nat) : Int) * Z (k + 1) := by
          rw [fpsMul_X, fpsMul_X]; simp [fpsDeriv]
        simp only [fpsSub, fpsAdd, hX2] at hk
        have hX0 : fpsX (k + 2) = 0 := by simp [fpsX]
        -- Compute (Z * Z) (k + 2) using IH: Z i = fpsX i for all i ≤ k + 1!
        have hZZ : fpsMul Z Z (k + 2) = if k == 0 then 1 else 0 := by
          unfold fpsMul
          have hcongr : intSumRange (fun i => Z i * Z (k + 2 - i)) (k + 3) =
                        intSumRange (fun i => fpsX i * fpsX (k + 2 - i)) (k + 3) := by
            apply intSumRange_congr
            intro i hi
            by_cases hi0 : i = 0
            · subst hi0; simp [h0, fpsX]
            · by_cases hi2 : i = k + 2
              · subst hi2; simp [h0, fpsX]
              · rw [ih i (by omega), ih (k + 2 - i) (by omega)]
          rw [hcongr]
          change fpsMul fpsX fpsX (k + 2) = _
          rw [fpsMul_X]; simp [fpsX]
        rw [hX0, hZZ, ih (k + 1) (by omega)] at hk
        cases k with
        | zero => simp [fpsX] at hk ⊢; omega
        | succ r => simp [fpsX] at hk ⊢; omega

/-- **Theorem 3.6 (Exact Word-Gas Pole at `h = -1/2`, i.e., `N = 2`):**
    In `ℤ[[P]]`, scaling `W = 2 Z` so `Z = P + Z² - (1/2) P² Z'` becomes
      `2 W = 4 P + W² - P² W'` with `W(0) = 0`,
    the UNIQUE solution has `W(1) = 2` and `W(k) = 1` for ALL `k ≥ 2` —
    i.e., `Z₂(P) = P + P² / (2(1 - P))`, whose unique pole sits at `P(s) = 1` (`σ_W`)! -/
theorem quantized_N2_exact_word_pole (W : FPS) (h0 : W 0 = 0)
    (hode : fpsScale 2 W =
      fpsSub (fpsAdd (fpsScale 4 fpsX) (fpsMul W W)) (fpsMul fpsX (fpsMul fpsX (fpsDeriv W)))) :
    W 1 = 2 ∧ ∀ k, W (k + 2) = 1 := by
  have h1 : W 1 = 2 := by
    have heq := congrFun hode 1
    simp [fpsScale, fpsSub, fpsAdd, fpsX, fpsMul, intSumRange, h0] at heq
    omega
  refine ⟨h1, ?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have heq := congrFun hode (k + 2)
    have hX2 : fpsMul fpsX (fpsMul fpsX (fpsDeriv W)) (k + 2) =
               ((k + 1 : Nat) : Int) * W (k + 1) := by
      rw [fpsMul_X, fpsMul_X]; simp [fpsDeriv]
    simp only [fpsScale, fpsSub, fpsAdd, hX2] at heq
    have hX0 : fpsX (k + 2) = 0 := by simp [fpsX]
    rw [hX0, Int.mul_zero, Int.zero_add] at heq
    -- Compute (W * W) (k + 2) using W 0 = 0, W 1 = 2, and W j = 1 for 2 ≤ j ≤ k + 1:
    -- For k = 0: W 1 * W 1 = 4, and (k + 1) * W 1 = 2 => 2 W 2 = 4 - 2 = 2 => W 2 = 1!
    -- For k ≥ 1: W 1 * W(k+1) + W(k+1) * W 1 + (k - 1) * 1 * 1 = 2 + 2 + (k - 1) = k + 3,
    --            and (k + 1) * W(k+1) = k + 1 => 2 W(k+2) = (k + 3) - (k + 1) = 2 => W(k+2) = 1!
    cases k with
    | zero =>
      have hWW : fpsMul W W 2 = 4 := by
        simp [fpsMul, intSumRange, h0, h1]
      rw [hWW, h1] at heq
      omega
    | succ r =>
      have hWr : W (r + 2) = 1 := ih r (Nat.lt_succ_self r)
      -- Split fpsMul W W (r + 3) = ∑_{i=0}^{r+3} W i * W (r + 3 - i)
      have hWW : fpsMul W W (r + 3) = (r : Int) + 4 := by
        unfold fpsMul
        have hshift : ∀ (g : Nat → Int) (m : Nat),
            intSumRange g (m + 1) = g 0 + intSumRange (fun i => g (i + 1)) m := by
          intro g m
          induction m with
          | zero => simp [intSumRange]
          | succ t iht => simp only [intSumRange] at iht ⊢; rw [iht]; omega
        rw [intSumRange, hshift, hshift]
        simp only [Nat.sub_self, h0, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
        have hsub1 : r + 3 - 1 = r + 2 := by omega
        rw [hsub1, h1, hWr]
        -- Remaining sum: ∑_{j=0}^{r} W (j + 2) * W (r + 1 - j)
        rw [intSumRange]
        have hsub_last : r + 3 - (r + 2) = 1 := by omega
        rw [hsub_last, hWr, h1]
        have hmid : intSumRange (fun j => W (j + 2) * W (r + 3 - (j + 2))) r = (r : Int) := by
          have hones : ∀ m : Nat, intSumRange (fun _ => (1 : Int)) m = (m : Int) := by
            intro m; induction m with
            | zero => rfl
            | succ t iht => simp only [intSumRange, iht, Int.natCast_add, Int.natCast_one]
          rw [← hones r]
          apply intSumRange_congr
          intro j hj
          have hj1 : j < r + 1 := by omega
          have hj2 : r + 3 - (j + 2) = (r - 1 - j) + 2 := by omega
          have hj3 : r - 1 - j < r + 1 := by omega
          rw [hj2, ih j hj1, ih (r - 1 - j) hj3]
          rfl
        rw [hmid]
        omega
      rw [hWW, hWr] at heq
      simp only [Int.natCast_add, Int.natCast_one] at heq
      omega

/-! ## Section 4: Exact Coulomb-Whittaker Linearization & Associated Laguerre Ladder -/

/-- A commutative ring equipped with a derivation `D` (obeying linearity & Leibniz rule). -/
structure DiffRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))
  D_neg : ∀ a, D (neg a) = neg (D a)

/-- Helper: integer scalar multiplication `n • a` inside any `DiffRing`. -/
def DiffRing.ofNat (DR : DiffRing) : Nat → DR.R
  | 0 => DR.zero
  | n + 1 => DR.add (DR.ofNat n) DR.one

theorem DiffRing.add_mul (DR : DiffRing) (a b c : DR.R) :
    DR.mul (DR.add a b) c = DR.add (DR.mul a c) (DR.mul b c) := by
  rw [DR.mul_comm, DR.mul_add, DR.mul_comm c a, DR.mul_comm c b]

theorem DiffRing.mul_one (DR : DiffRing) (a : DR.R) : DR.mul a DR.one = a := by
  rw [DR.mul_comm, DR.one_mul]

theorem DiffRing.mul_zero (DR : DiffRing) (a : DR.R) : DR.mul a DR.zero = DR.zero := by
  rw [DR.mul_comm, DR.zero_mul]

theorem DiffRing.zero_add (DR : DiffRing) (a : DR.R) : DR.add DR.zero a = a := by
  rw [DR.add_comm, DR.add_zero]

theorem DiffRing.mul_neg (DR : DiffRing) (a b : DR.R) :
    DR.mul a (DR.neg b) = DR.neg (DR.mul a b) := by
  have h : DR.add (DR.mul a b) (DR.mul a (DR.neg b)) = DR.zero := by
    rw [← DR.mul_add, DR.add_neg_cancel, DR.mul_zero]
  calc DR.mul a (DR.neg b)
      = DR.add DR.zero (DR.mul a (DR.neg b)) := (DR.zero_add _).symm
    _ = DR.add (DR.add (DR.neg (DR.mul a b)) (DR.mul a b)) (DR.mul a (DR.neg b)) := by
        rw [DR.add_comm (DR.neg _), DR.add_neg_cancel]
    _ = DR.add (DR.neg (DR.mul a b)) (DR.add (DR.mul a b) (DR.mul a (DR.neg b))) := DR.add_assoc _ _ _
    _ = DR.add (DR.neg (DR.mul a b)) DR.zero := by rw [h]
    _ = DR.neg (DR.mul a b) := DR.add_zero _

theorem DiffRing.neg_mul (DR : DiffRing) (a b : DR.R) :
    DR.mul (DR.neg a) b = DR.neg (DR.mul a b) := by
  rw [DR.mul_comm, DR.mul_neg, DR.mul_comm]

theorem DiffRing.D_zero (DR : DiffRing) : DR.D DR.zero = DR.zero := by
  have h : DR.D (DR.add DR.zero DR.zero) = DR.add (DR.D DR.zero) (DR.D DR.zero) := DR.D_add _ _
  rw [DR.add_zero] at h
  calc DR.D DR.zero
      = DR.add (DR.D DR.zero) DR.zero := (DR.add_zero _).symm
    _ = DR.add (DR.D DR.zero) (DR.add (DR.D DR.zero) (DR.neg (DR.D DR.zero))) := by
        rw [DR.add_neg_cancel]
    _ = DR.add (DR.add (DR.D DR.zero) (DR.D DR.zero)) (DR.neg (DR.D DR.zero)) := (DR.add_assoc _ _ _).symm
    _ = DR.add (DR.D DR.zero) (DR.neg (DR.D DR.zero)) := by rw [← h]
    _ = DR.zero := DR.add_neg_cancel _

theorem DiffRing.D_one (DR : DiffRing) : DR.D DR.one = DR.zero := by
  have h : DR.D (DR.mul DR.one DR.one) = DR.add (DR.mul (DR.D DR.one) DR.one) (DR.mul DR.one (DR.D DR.one)) :=
    DR.D_mul _ _
  rw [DR.one_mul, DR.mul_one, DR.one_mul] at h
  calc DR.D DR.one
      = DR.add (DR.D DR.one) DR.zero := (DR.add_zero _).symm
    _ = DR.add (DR.D DR.one) (DR.add (DR.D DR.one) (DR.neg (DR.D DR.one))) := by
        rw [DR.add_neg_cancel]
    _ = DR.add (DR.add (DR.D DR.one) (DR.D DR.one)) (DR.neg (DR.D DR.one)) := (DR.add_assoc _ _ _).symm
    _ = DR.add (DR.D DR.one) (DR.neg (DR.D DR.one)) := by rw [← h]
    _ = DR.zero := DR.add_neg_cancel _

theorem DiffRing.D_ofNat (DR : DiffRing) (n : Nat) : DR.D (DR.ofNat n) = DR.zero := by
  induction n with
  | zero => exact DR.D_zero
  | succ k ih => simp [DiffRing.ofNat, DR.D_add, ih, DR.D_one, DR.add_zero]

/-- **Theorem 3.7 (Exact Cole-Hopf -> 1D Coulomb / Whittaker Linearization):**
    In ANY commutative differential ring (representing smooth functions of `w = 1/P`),
    given constant loop coupling `h` (`D h = 0`), `invW` (`= 1/w = P`),
    `u = e * ψ` with `Z * u = h * D u` (Cole-Hopf) and `2 h D e = e` (integrating factor):
      `4 u · (h D Z + Z² - Z + invW) = e · (4 h² D² ψ + (4 invW - 1) ψ)`.
    Hence the prime loop Dyson-Schwinger equation `h Z' + Z² - Z + 1/w = 0` is
    EXACTLY equivalent to the 1D Coulomb / Whittaker Schrödinger equation
      `h² ψ''(w) + (1/w - 1/4) ψ(w) = 0`
    whose classical turning point `1/w = 1/4` IS the Hagedorn branch point `P(s) = 1/4`! -/
theorem riccati_coulomb_whittaker_linearization (DR : DiffRing)
    (h invW e ψ Z : DR.R)
    (hconst : DR.D h = DR.zero)
    (hCH : DR.mul Z (DR.mul e ψ) = DR.mul h (DR.D (DR.mul e ψ)))
    (hExp : DR.mul (DR.mul (DR.ofNat 2) h) (DR.D e) = e)
    (hSchrod : DR.add
      (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))
      (DR.mul (DR.sub (DR.mul (DR.ofNat 4) invW) DR.one) ψ) = DR.zero) :
    DR.mul (DR.ofNat 4) (DR.mul (DR.mul e ψ)
      (DR.add (DR.add (DR.sub (DR.add (DR.mul h (DR.D Z)) (DR.mul Z Z)) Z) invW) DR.zero)) = DR.zero := by
  -- Clean direct algebraic proof! First differentiate the Cole-Hopf identity `Z * u = h * D u`:
  --   (D Z) * u + Z * (D u) = h * D(D u)
  -- Multiply by h:
  --   h * (D Z) * u + Z * (h * D u) = h^2 * D(D u)
  -- Since h * D u = Z * u:
  --   u * (h * D Z + Z^2) = h^2 * D(D u)
  -- Hence u * (h * D Z + Z^2 - Z + invW) = h^2 * D(D u) - h * D u + invW * u!
  -- Multiply by 4 and expand u = e * ψ with 2 h D e = e:
  --   4 h D u = 4 h (D e * ψ + e * D ψ) = 2 e * ψ + 4 h e * D ψ
  --   4 h^2 D(D u) = 2 h (D e * ψ + e * D ψ) + 4 h^2 (D e * D ψ + e * D^2 ψ)
  --                = e * ψ + 2 h e * D ψ + 2 h e * D ψ + 4 h^2 e * D^2 ψ
  --                = e * ψ + 4 h e * D ψ + 4 h^2 e * D^2 ψ
  -- Therefore:
  --   4 h^2 D(D u) - 4 h D u + 4 invW * u
  --     = (e * ψ + 4 h e * D ψ + 4 h^2 e * D^2 ψ) - (2 e * ψ + 4 h e * D ψ) + 4 invW * e * ψ
  --     = e * (4 h^2 D^2 ψ + (4 invW - 1) ψ) = e * 0 = 0 !!
  -- Let's verify this step-by-step in DR!
  let u := DR.mul e ψ
  -- Step 1: Differentiate `Z * u = h * D u` and multiply by `h`
  have hdCH : DR.add (DR.mul (DR.D Z) u) (DR.mul Z (DR.D u)) = DR.mul h (DR.D (DR.D u)) := by
    have h1 := congrArg DR.D hCH
    rw [DR.D_mul Z u, DR.D_mul h (DR.D u), hconst, DR.zero_mul, DR.zero_add] at h1
    exact h1
  have hStep1 : DR.add (DR.mul u (DR.mul h (DR.D Z))) (DR.mul u (DR.mul Z Z)) = DR.mul (DR.mul h h) (DR.D (DR.D u)) := by
    have h1 := congrArg (DR.mul h) hdCH
    rw [DR.mul_add] at h1
    have ht1 : DR.mul h (DR.mul (DR.D Z) u) = DR.mul u (DR.mul h (DR.D Z)) := by
      rw [← DR.mul_assoc, DR.mul_comm (DR.mul h (DR.D Z)) u]
    have ht2 : DR.mul h (DR.mul Z (DR.D u)) = DR.mul u (DR.mul Z Z) := by
      calc DR.mul h (DR.mul Z (DR.D u))
          = DR.mul Z (DR.mul h (DR.D u)) := by rw [← DR.mul_assoc, DR.mul_comm h Z, DR.mul_assoc]
        _ = DR.mul Z (DR.mul Z u) := by rw [hCH]
        _ = DR.mul u (DR.mul Z Z) := by rw [← DR.mul_assoc, DR.mul_comm (DR.mul Z Z) u]
    have ht3 : DR.mul h (DR.mul h (DR.D (DR.D u))) = DR.mul (DR.mul h h) (DR.D (DR.D u)) := (DR.mul_assoc _ _ _).symm
    rw [ht1, ht2, ht3] at h1
    exact h1
  -- Step 2: 2 + 2 = 4 in DR.ofNat
  have h2_def : DR.ofNat 2 = DR.add DR.one DR.one := by simp [DiffRing.ofNat, DR.zero_add]
  have h4_def : DR.ofNat 4 = DR.add (DR.ofNat 2) (DR.ofNat 2) := by
    simp [DiffRing.ofNat, DR.zero_add, DR.add_assoc]
  have h2_mul : ∀ x, DR.mul (DR.ofNat 2) x = DR.add x x := by
    intro x; rw [h2_def, DR.add_mul, DR.one_mul]
  have h4_mul : ∀ x, DR.mul (DR.ofNat 4) x = DR.add (DR.mul (DR.ofNat 2) x) (DR.mul (DR.ofNat 2) x) := by
    intro x; rw [h4_def, DR.add_mul]
  -- Step 3: Compute `4 h D u = 2 u + 4 h e (D ψ)`
  have h2hDu : DR.mul (DR.mul (DR.ofNat 2) h) (DR.D u) = DR.add u (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ))) := by
    change DR.mul (DR.mul (DR.ofNat 2) h) (DR.D (DR.mul e ψ)) = _
    rw [DR.D_mul, DR.mul_add, ← DR.mul_assoc, hExp]
  have h4hDu : DR.mul (DR.ofNat 4) (DR.mul h (DR.D u)) =
               DR.add (DR.mul (DR.ofNat 2) u) (DR.mul (DR.ofNat 4) (DR.mul h (DR.mul e (DR.D ψ)))) := by
    have h4x : ∀ x, DR.mul (DR.ofNat 4) (DR.mul h x) =
        DR.add (DR.mul (DR.mul (DR.ofNat 2) h) x) (DR.mul (DR.mul (DR.ofNat 2) h) x) := by
      intro x; rw [h4_mul, DR.mul_assoc]
    rw [h4x (DR.D u), h2hDu, h4x (DR.mul e (DR.D ψ)), h2_mul u]
    have hrearr : ∀ a b : DR.R, DR.add (DR.add a b) (DR.add a b) = DR.add (DR.add a a) (DR.add b b) := by
      intro a b
      rw [DR.add_assoc, ← DR.add_assoc b a b, DR.add_comm b a, DR.add_assoc a b b, ← DR.add_assoc]
    exact hrearr u (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ)))
  -- Step 4: Differentiate `2 h D u = u + 2 h e (D ψ)` and multiply by `2 h` to get `4 h^2 D^2 u`!
  have h4h2DDu :
      DR.mul (DR.ofNat 4) (DR.mul (DR.mul h h) (DR.D (DR.D u))) =
      DR.add (DR.add u (DR.mul (DR.ofNat 4) (DR.mul h (DR.mul e (DR.D ψ)))))
          (DR.mul e (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))) := by
    have hd := congrArg DR.D h2hDu
    have hD2h : DR.D (DR.mul (DR.ofNat 2) h) = DR.zero := by
      rw [DR.D_mul, DR.D_ofNat, hconst, DR.zero_mul, DR.mul_zero, DR.add_zero]
    rw [DR.D_mul (DR.mul (DR.ofNat 2) h) (DR.D u), hD2h, DR.zero_mul, DR.zero_add,
        DR.D_add, DR.D_mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ)), hD2h,
        DR.zero_mul, DR.zero_add, DR.D_mul e (DR.D ψ)] at hd
    have hm := congrArg (DR.mul (DR.mul (DR.ofNat 2) h)) hd
    rw [DR.mul_add, h2hDu] at hm
    have hLHS : DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.mul (DR.ofNat 2) h) (DR.D (DR.D u))) =
                DR.mul (DR.ofNat 4) (DR.mul (DR.mul h h) (DR.D (DR.D u))) := by
      have h22 : DR.mul (DR.ofNat 2) (DR.ofNat 2) = DR.ofNat 4 := by
        rw [h2_mul, h4_def]
      calc DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.mul (DR.ofNat 2) h) (DR.D (DR.D u)))
          = DR.mul (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.ofNat 2) h)) (DR.D (DR.D u)) := (DR.mul_assoc _ _ _).symm
        _ = DR.mul (DR.mul (DR.mul (DR.ofNat 2) (DR.ofNat 2)) (DR.mul h h)) (DR.D (DR.D u)) := by
            congr 1
            rw [DR.mul_assoc (DR.ofNat 2) h, ← DR.mul_assoc h (DR.ofNat 2) h,
                DR.mul_comm h (DR.ofNat 2), DR.mul_assoc (DR.ofNat 2) h h, ← DR.mul_assoc]
        _ = DR.mul (DR.ofNat 4) (DR.mul (DR.mul h h) (DR.D (DR.D u))) := by rw [h22, DR.mul_assoc]
    have hTerm2 :
        DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.mul (DR.ofNat 2) h) (DR.add (DR.mul (DR.D e) (DR.D ψ)) (DR.mul e (DR.D (DR.D ψ))))) =
        DR.add (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ)))
            (DR.mul e (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))) := by
      rw [DR.mul_add, DR.mul_add]
      congr 1
      · rw [← DR.mul_assoc (DR.mul (DR.ofNat 2) h) (DR.D e) (DR.D ψ), hExp]
      · have h22 : DR.mul (DR.ofNat 2) (DR.ofNat 2) = DR.ofNat 4 := by rw [h2_mul, h4_def]
        calc DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D (DR.D ψ))))
            = DR.mul (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul (DR.ofNat 2) h)) (DR.mul e (DR.D (DR.D ψ))) := (DR.mul_assoc _ _ _).symm
          _ = DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.mul e (DR.D (DR.D ψ))) := by
              congr 1
              rw [DR.mul_assoc (DR.ofNat 2) h, ← DR.mul_assoc h (DR.ofNat 2) h,
                  DR.mul_comm h (DR.ofNat 2), DR.mul_assoc (DR.ofNat 2) h h, ← DR.mul_assoc, h22]
          _ = DR.mul e (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ))) := by
              rw [← DR.mul_assoc, DR.mul_comm (DR.mul (DR.ofNat 4) (DR.mul h h)) e, DR.mul_assoc]
    rw [hLHS, hTerm2] at hm
    have h4x : DR.mul (DR.ofNat 4) (DR.mul h (DR.mul e (DR.D ψ))) =
               DR.add (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ))) (DR.mul (DR.mul (DR.ofNat 2) h) (DR.mul e (DR.D ψ))) := by
      rw [h4_mul, DR.mul_assoc]
    rw [hm, h4x, ← DR.add_assoc, DR.add_assoc u]
  -- Step 5: Combine everything into `e * (4 h^2 D^2 ψ + (4 invW - 1) ψ) = 0`!
  rw [DR.add_zero, DR.sub_eq_add_neg, DR.mul_add, DR.mul_add, DR.mul_add,
      DR.mul_add, DR.mul_add, DR.mul_add]
  have hnegZ : DR.mul u (DR.neg Z) = DR.neg (DR.mul h (DR.D u)) := by
    rw [DR.mul_neg, DR.mul_comm u Z, hCH]
  rw [← DR.mul_add (DR.ofNat 4) (DR.mul u (DR.mul h (DR.D Z))) (DR.mul u (DR.mul Z Z)),
      hStep1, hnegZ, DR.mul_neg, h4h2DDu, h4hDu]
  let A := DR.mul (DR.ofNat 4) (DR.mul h (DR.mul e (DR.D ψ)))
  let B := DR.mul e (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))
  have hneg_add : ∀ x y : DR.R, DR.neg (DR.add x y) = DR.add (DR.neg x) (DR.neg y) := by
    intro x y
    have hz : DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y)) = DR.zero := by
      calc DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y))
          = DR.add (DR.add x (DR.neg x)) (DR.add y (DR.neg y)) := by
            rw [DR.add_assoc, ← DR.add_assoc y (DR.neg x), DR.add_comm y (DR.neg x),
                DR.add_assoc (DR.neg x), ← DR.add_assoc]
        _ = DR.zero := by rw [DR.add_neg_cancel, DR.add_neg_cancel, DR.add_zero]
    calc DR.neg (DR.add x y)
        = DR.add (DR.neg (DR.add x y)) DR.zero := (DR.add_zero _).symm
      _ = DR.add (DR.neg (DR.add x y)) (DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y))) := by rw [hz]
      _ = DR.add (DR.add (DR.neg (DR.add x y)) (DR.add x y)) (DR.add (DR.neg x) (DR.neg y)) := (DR.add_assoc _ _ _).symm
      _ = DR.add (DR.neg x) (DR.neg y) := by rw [DR.add_comm (DR.neg _), DR.add_neg_cancel, DR.zero_add]
  rw [hneg_add, h2_mul u, hneg_add]
  have h4uinv : DR.mul (DR.ofNat 4) (DR.mul u invW) = DR.mul e (DR.mul (DR.mul (DR.ofNat 4) invW) ψ) := by
    change DR.mul (DR.ofNat 4) (DR.mul (DR.mul e ψ) invW) = _
    calc DR.mul (DR.ofNat 4) (DR.mul (DR.mul e ψ) invW)
        = DR.mul e (DR.mul (DR.ofNat 4) (DR.mul ψ invW)) := by
          rw [← DR.mul_assoc, ← DR.mul_assoc, DR.mul_comm (DR.ofNat 4) e, DR.mul_assoc, DR.mul_assoc]
      _ = DR.mul e (DR.mul (DR.mul (DR.ofNat 4) invW) ψ) := by
          congr 1; rw [DR.mul_comm ψ invW, ← DR.mul_assoc]
  rw [h4uinv]
  have hcancel :
      DR.add (DR.add (DR.add (DR.add u A) B) (DR.add (DR.add (DR.neg u) (DR.neg u)) (DR.neg A)))
          (DR.mul e (DR.mul (DR.mul (DR.ofNat 4) invW) ψ)) =
      DR.mul e (DR.add (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))
                 (DR.mul (DR.sub (DR.mul (DR.ofNat 4) invW) DR.one) ψ)) := by
    have hRHS :
        DR.mul e (DR.add (DR.mul (DR.mul (DR.ofNat 4) (DR.mul h h)) (DR.D (DR.D ψ)))
                   (DR.mul (DR.sub (DR.mul (DR.ofNat 4) invW) DR.one) ψ)) =
        DR.add B (DR.add (DR.mul e (DR.mul (DR.mul (DR.ofNat 4) invW) ψ)) (DR.neg u)) := by
      rw [DR.mul_add, DR.sub_eq_add_neg, DR.add_mul, DR.neg_mul, DR.one_mul, DR.mul_add, DR.mul_neg]
    rw [hRHS]
    have hstepA : DR.add (DR.add (DR.add u A) B) (DR.add (DR.add (DR.neg u) (DR.neg u)) (DR.neg A)) = DR.add B (DR.neg u) := by
      calc DR.add (DR.add (DR.add u A) B) (DR.add (DR.add (DR.neg u) (DR.neg u)) (DR.neg A))
          = DR.add (DR.add B (DR.add u A)) (DR.add (DR.add (DR.neg u) (DR.neg A)) (DR.neg u)) := by
            rw [DR.add_comm (DR.add u A) B]
            congr 1
            rw [DR.add_assoc (DR.neg u) (DR.neg u) (DR.neg A), DR.add_comm (DR.neg u) (DR.neg A),
                ← DR.add_assoc (DR.neg u) (DR.neg A) (DR.neg u)]
            congr 1
            exact DR.add_comm (DR.neg u) (DR.neg A)
        _ = DR.add B (DR.add (DR.add (DR.add u A) (DR.add (DR.neg u) (DR.neg A))) (DR.neg u)) := by
            rw [DR.add_assoc B, ← DR.add_assoc (DR.add u A)]
        _ = DR.add B (DR.neg u) := by
            have hz : DR.add (DR.add u A) (DR.add (DR.neg u) (DR.neg A)) = DR.zero := by
              rw [DR.add_assoc u A, ← DR.add_assoc A (DR.neg u), DR.add_comm A (DR.neg u),
                  DR.add_assoc (DR.neg u), DR.add_neg_cancel, DR.add_zero, DR.add_neg_cancel]
            rw [hz, DR.zero_add]
    rw [hstepA, DR.add_assoc, DR.add_comm (DR.neg u)]
  rw [hcancel, hSchrod, DR.mul_zero]

/-- **Theorem 3.8 (Exact Associated-Laguerre -> Whittaker Ladder for ALL `N`):**
    In ANY commutative differential ring, if `D z = 1`, `2 D E = -E` (`E = e^{-z/2}`),
    and `L` satisfies the Associated Laguerre ODE of degree `N - 1` (`α = 1`):
      `z D²L + (2 - z) DL + (N - 1) L = 0`,
    then `ψ = E · z · L` satisfies the EXACT Whittaker / Coulomb Schrödinger equation:
      `4 z D²ψ + (4 N - z) ψ = 0`!
    Combined with Theorem 3.7, every quantized coupling `h = -1/N` yields an EXACT
    rational meromorphic solution whose `N - 1` poles are the roots of `L_{N-1}^{(1)}(N/P)`! -/
theorem laguerre_whittaker_exact_ladder (DR : DiffRing)
    (N z E L : DR.R)
    (hDz : DR.D z = DR.one)
    (hDE : DR.mul (DR.ofNat 2) (DR.D E) = DR.neg E)
    (hLag : DR.add (DR.add (DR.mul z (DR.D (DR.D L)))
                           (DR.mul (DR.sub (DR.ofNat 2) z) (DR.D L)))
                   (DR.mul (DR.sub N DR.one) L) = DR.zero) :
    let ψ := DR.mul E (DR.mul z L)
    DR.add (DR.mul (DR.mul (DR.ofNat 4) z) (DR.D (DR.D ψ)))
           (DR.mul (DR.sub (DR.mul (DR.ofNat 4) N) z) ψ) = DR.zero := by
  intro ψ
  have h2_def : DR.ofNat 2 = DR.add DR.one DR.one := by simp [DiffRing.ofNat, DR.zero_add]
  have h4_def : DR.ofNat 4 = DR.add (DR.ofNat 2) (DR.ofNat 2) := by
    simp [DiffRing.ofNat, DR.zero_add, DR.add_assoc]
  have h2_mul : ∀ x, DR.mul (DR.ofNat 2) x = DR.add x x := by
    intro x; rw [h2_def, DR.add_mul, DR.one_mul]
  have h4_mul : ∀ x, DR.mul (DR.ofNat 4) x = DR.add (DR.mul (DR.ofNat 2) x) (DR.mul (DR.ofNat 2) x) := by
    intro x; rw [h4_def, DR.add_mul]
  have hneg_neg : ∀ x : DR.R, DR.neg (DR.neg x) = x := by
    intro x
    calc DR.neg (DR.neg x)
        = DR.add (DR.neg (DR.neg x)) DR.zero := (DR.add_zero _).symm
      _ = DR.add (DR.neg (DR.neg x)) (DR.add (DR.neg x) x) := by rw [DR.add_comm (DR.neg x), DR.add_neg_cancel]
      _ = DR.add (DR.add (DR.neg (DR.neg x)) (DR.neg x)) x := (DR.add_assoc _ _ _).symm
      _ = DR.add DR.zero x := by rw [DR.add_comm (DR.neg (DR.neg x)), DR.add_neg_cancel]
      _ = x := DR.zero_add x
  -- Compute 2 D ψ = E * (-z L + 2 L + 2 z DL)
  have h2Dψ : DR.mul (DR.ofNat 2) (DR.D ψ) =
      DR.mul E (DR.add (DR.neg (DR.mul z L)) (DR.mul (DR.ofNat 2) (DR.add L (DR.mul z (DR.D L))))) := by
    change DR.mul (DR.ofNat 2) (DR.D (DR.mul E (DR.mul z L))) = _
    rw [DR.D_mul E (DR.mul z L), DR.D_mul z L, hDz, DR.one_mul, DR.mul_add, ← DR.mul_assoc, hDE,
        DR.neg_mul, ← DR.mul_assoc (DR.ofNat 2) E, DR.mul_comm (DR.ofNat 2) E, DR.mul_assoc]
    rw [DR.mul_add E, DR.mul_neg]
  have h4DDψ : DR.mul (DR.ofNat 4) (DR.D (DR.D ψ)) =
      DR.mul E (DR.add (DR.mul z L)
        (DR.add (DR.neg (DR.mul (DR.ofNat 4) L))
          (DR.add (DR.mul (DR.ofNat 4) (DR.mul (DR.sub (DR.ofNat 2) z) (DR.D L)))
               (DR.mul (DR.ofNat 4) (DR.mul z (DR.D (DR.D L))))))) := by
    have hd := congrArg DR.D h2Dψ
    rw [DR.D_mul (DR.ofNat 2) (DR.D ψ), DR.D_ofNat, DR.zero_mul, DR.zero_add] at hd
    have hm := congrArg (DR.mul (DR.ofNat 2)) hd
    have h22 : DR.mul (DR.ofNat 2) (DR.ofNat 2) = DR.ofNat 4 := by rw [h2_mul, h4_def]
    rw [← DR.mul_assoc, h22] at hm
    rw [hm]
    let G := DR.add (DR.neg (DR.mul z L)) (DR.mul (DR.ofNat 2) (DR.add L (DR.mul z (DR.D L))))
    have hDG : DR.D G = DR.add (DR.neg (DR.add L (DR.mul z (DR.D L))))
                         (DR.mul (DR.ofNat 2) (DR.add (DR.mul (DR.ofNat 2) (DR.D L)) (DR.mul z (DR.D (DR.D L))))) := by
      simp only [G]
      rw [DR.D_add, DR.D_neg, DR.D_mul z L, hDz, DR.one_mul, DR.D_mul (DR.ofNat 2), DR.D_ofNat,
          DR.zero_mul, DR.zero_add, DR.D_add, DR.D_mul z (DR.D L), hDz, DR.one_mul]
      congr 2
      rw [← DR.add_assoc, h2_mul (DR.D L)]
    rw [DR.D_mul E G, DR.mul_add, ← DR.mul_assoc (DR.ofNat 2) (DR.D E) G, hDE, DR.neg_mul,
        ← DR.mul_assoc (DR.ofNat 2) E (DR.D G), DR.mul_comm (DR.ofNat 2) E, DR.mul_assoc E (DR.ofNat 2), hDG]
    rw [← DR.mul_neg, ← DR.mul_add]
    congr 1
    have hneg_add : ∀ x y : DR.R, DR.neg (DR.add x y) = DR.add (DR.neg x) (DR.neg y) := by
      intro x y
      have hz : DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y)) = DR.zero := by
        calc DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y))
            = DR.add (DR.add x (DR.neg x)) (DR.add y (DR.neg y)) := by
              rw [DR.add_assoc, ← DR.add_assoc y (DR.neg x), DR.add_comm y (DR.neg x),
                  DR.add_assoc (DR.neg x), ← DR.add_assoc]
          _ = DR.zero := by rw [DR.add_neg_cancel, DR.add_neg_cancel, DR.add_zero]
      calc DR.neg (DR.add x y)
          = DR.add (DR.neg (DR.add x y)) DR.zero := (DR.add_zero _).symm
        _ = DR.add (DR.neg (DR.add x y)) (DR.add (DR.add x y) (DR.add (DR.neg x) (DR.neg y))) := by rw [hz]
        _ = DR.add (DR.add (DR.neg (DR.add x y)) (DR.add x y)) (DR.add (DR.neg x) (DR.neg y)) := (DR.add_assoc _ _ _).symm
        _ = DR.add (DR.neg x) (DR.neg y) := by rw [DR.add_comm (DR.neg _), DR.add_neg_cancel, DR.zero_add]
    simp only [G]
    rw [hneg_add, hneg_neg, DR.mul_add (DR.ofNat 2) (DR.neg _), DR.mul_neg,
        ← DR.mul_assoc (DR.ofNat 2) (DR.ofNat 2), h22]
    rw [DR.mul_add (DR.ofNat 4), DR.sub_eq_add_neg, DR.add_mul (DR.ofNat 2) (DR.neg z) (DR.D L),
        DR.mul_add (DR.ofNat 4), DR.neg_mul, DR.mul_neg]
    have h4L_4zDL :
        DR.add (DR.neg (DR.mul (DR.ofNat 2) (DR.add L (DR.mul z (DR.D L)))))
            (DR.neg (DR.mul (DR.ofNat 2) (DR.add L (DR.mul z (DR.D L))))) =
        DR.add (DR.neg (DR.mul (DR.ofNat 4) L)) (DR.neg (DR.mul (DR.ofNat 4) (DR.mul z (DR.D L)))) := by
      rw [← hneg_add, ← h4_mul, DR.mul_add, hneg_add]
    let X := DR.mul z L
    let Y := DR.neg (DR.mul (DR.ofNat 2) (DR.add L (DR.mul z (DR.D L))))
    let P := DR.mul (DR.ofNat 4) (DR.mul (DR.ofNat 2) (DR.D L))
    let Q := DR.mul (DR.ofNat 4) (DR.mul z (DR.D (DR.D L)))
    let U := DR.neg (DR.mul (DR.ofNat 4) L)
    let V := DR.neg (DR.mul (DR.ofNat 4) (DR.mul z (DR.D L)))
    calc DR.add (DR.add X Y) (DR.add Y (DR.add P Q))
        = DR.add X (DR.add (DR.add Y Y) (DR.add P Q)) := by rw [DR.add_assoc X Y, ← DR.add_assoc Y Y]
      _ = DR.add X (DR.add (DR.add U V) (DR.add P Q)) := by rw [h4L_4zDL]
      _ = DR.add X (DR.add U (DR.add (DR.add P V) Q)) := by
          congr 1
          rw [DR.add_assoc U V, ← DR.add_assoc V P Q, DR.add_comm V P]
  have hLHS1 : DR.mul (DR.mul (DR.ofNat 4) z) (DR.D (DR.D ψ)) = DR.mul z (DR.mul (DR.ofNat 4) (DR.D (DR.D ψ))) := by
    rw [DR.mul_comm (DR.ofNat 4) z, DR.mul_assoc]
  rw [hLHS1, h4DDψ]
  have hzE : ∀ x, DR.mul z (DR.mul E x) = DR.mul (DR.mul E z) x := by
    intro x; rw [← DR.mul_assoc, DR.mul_comm z E]
  have hterm2 : DR.mul (DR.sub (DR.mul (DR.ofNat 4) N) z) ψ =
                DR.mul (DR.mul E z) (DR.add (DR.mul (DR.ofNat 4) (DR.mul N L)) (DR.neg (DR.mul z L))) := by
    change DR.mul (DR.sub (DR.mul (DR.ofNat 4) N) z) (DR.mul E (DR.mul z L)) = _
    rw [DR.mul_comm _ (DR.mul E (DR.mul z L)), ← DR.mul_assoc E z L,
        DR.mul_assoc (DR.mul E z) L, DR.sub_eq_add_neg, DR.mul_add, DR.mul_neg]
    congr 1
    congr 1
    · rw [DR.mul_comm L (DR.mul (DR.ofNat 4) N), DR.mul_assoc]
    · rw [DR.mul_comm L z]
  rw [hzE, hterm2, ← DR.mul_add]
  have hinner :
      DR.add (DR.add (DR.mul z L)
            (DR.add (DR.neg (DR.mul (DR.ofNat 4) L))
              (DR.add (DR.mul (DR.ofNat 4) (DR.mul (DR.sub (DR.ofNat 2) z) (DR.D L)))
                   (DR.mul (DR.ofNat 4) (DR.mul z (DR.D (DR.D L)))))))
          (DR.add (DR.mul (DR.ofNat 4) (DR.mul N L)) (DR.neg (DR.mul z L))) =
      DR.mul (DR.ofNat 4)
        (DR.add (DR.add (DR.mul z (DR.D (DR.D L))) (DR.mul (DR.sub (DR.ofNat 2) z) (DR.D L)))
             (DR.mul (DR.sub N DR.one) L)) := by
    rw [DR.sub_eq_add_neg N DR.one, DR.add_mul, DR.neg_mul, DR.one_mul,
        DR.mul_add (DR.ofNat 4), DR.mul_add (DR.ofNat 4), DR.mul_add (DR.ofNat 4), DR.mul_neg]
    let A := DR.mul z L
    let B := DR.neg (DR.mul (DR.ofNat 4) L)
    let C := DR.mul (DR.ofNat 4) (DR.mul (DR.sub (DR.ofNat 2) z) (DR.D L))
    let F := DR.mul (DR.ofNat 4) (DR.mul z (DR.D (DR.D L)))
    let K := DR.mul (DR.ofNat 4) (DR.mul N L)
    calc DR.add (DR.add A (DR.add B (DR.add C F))) (DR.add K (DR.neg A))
        = DR.add (DR.add (DR.add B (DR.add C F)) K) (DR.add A (DR.neg A)) := by
          rw [DR.add_comm A (DR.add B (DR.add C F)), DR.add_assoc (DR.add B (DR.add C F)) A,
              ← DR.add_assoc A K (DR.neg A), DR.add_comm A K, DR.add_assoc K A (DR.neg A),
              ← DR.add_assoc]
      _ = DR.add (DR.add B (DR.add C F)) K := by rw [DR.add_neg_cancel, DR.add_zero]
      _ = DR.add (DR.add F C) (DR.add K B) := by
          rw [DR.add_comm C F, DR.add_comm B (DR.add F C), DR.add_assoc (DR.add F C) B K,
              DR.add_comm B K]
  rw [hinner, hLag, DR.mul_zero, DR.mul_zero]

/-! ## Section 5: Universal Pauli-Stack Stieltjes S-Fraction -> Riccati Wronskian Theorem -/

/-- Numerator and denominator polynomials `(q_m(x), r_m(x))` in `ℤ[[x]]` (`x = P / N`)
    of the finite Pauli-excluding Stieltjes continued fraction with weights
      `s_{2j-1} = s_{2j} = (N - j) / N`  (`j = 1, ..., N - 1`):
      `q_0 = 1, r_0 = 1`,
      `q_{m+1} = r_m - (m+1) x q_m`,  `r_{m+1} = q_{m+1} - (m+1) x r_m`.
    In variable `x = P / N`, `Z_N(P) = P · q_{N-1}(P/N) / r_{N-1}(P/N)`
    for EVERY `N = m + 1 ≥ 1`! -/
def pauliQR : Nat → FPS × FPS
  | 0 => (fpsOne, fpsOne)
  | m + 1 =>
    let (qm, rm) := pauliQR m
    let qNext := fpsSub rm (fpsScale ((m + 1 : Nat) : Int) (fpsMul fpsX qm))
    let rNext := fpsSub qNext (fpsScale ((m + 1 : Nat) : Int) (fpsMul fpsX rm))
    (qNext, rNext)

def pauliQ (m : Nat) : FPS := (pauliQR m).1
def pauliR (m : Nat) : FPS := (pauliQR m).2

theorem pauliQ_zero : pauliQ 0 = fpsOne := rfl
theorem pauliR_zero : pauliR 0 = fpsOne := rfl

theorem pauliQ_succ (m : Nat) :
    pauliQ (m + 1) = fpsSub (pauliR m) (fpsScale ((m + 1 : Nat) : Int) (fpsMul fpsX (pauliQ m))) := rfl

theorem pauliR_succ (m : Nat) :
    pauliR (m + 1) = fpsSub (pauliQ (m + 1)) (fpsScale ((m + 1 : Nat) : Int) (fpsMul fpsX (pauliR m))) := rfl

theorem fpsDeriv_one : fpsDeriv fpsOne = fpsZero := by
  funext n; simp [fpsDeriv, fpsOne, fpsZero]

theorem fpsDeriv_sub (f g : FPS) : fpsDeriv (fpsSub f g) = fpsSub (fpsDeriv f) (fpsDeriv g) := by
  funext n; simp [fpsDeriv, fpsSub, Int.mul_sub]

theorem fpsDeriv_scale (c : Int) (f : FPS) : fpsDeriv (fpsScale c f) = fpsScale c (fpsDeriv f) := by
  funext n
  simp only [fpsDeriv, fpsScale]
  rw [Int.mul_left_comm]

theorem fpsScale_zero_left (f : FPS) : fpsScale 0 f = fpsZero := by
  funext n; simp [fpsScale, fpsZero]

/-- **Theorem 3.9 (Exact Laguerre-Stack Derivative Identities for ALL `m`):**
    The Pauli-stack S-fraction polynomials satisfy the exact first-order system
      `q_{m+1}' = -(m+1)² q_m`   and   `r_{m+1}' = -(m+1)(m+2) r_m`
    identically in `ℤ[[x]]`! -/
theorem pauliQR_derivs (m : Nat) :
    fpsDeriv (pauliQ (m + 1)) = fpsScale (-(((m + 1) * (m + 1) : Nat) : Int)) (pauliQ m) ∧
    fpsDeriv (pauliR (m + 1)) = fpsScale (-(((m + 1) * (m + 2) : Nat) : Int)) (pauliR m) := by
  induction m with
  | zero =>
    constructor
    · rw [pauliQ_succ, pauliR_zero, pauliQ_zero, fpsMul_one_right, fpsDeriv_sub,
          fpsDeriv_one, fpsDeriv_scale, fpsDeriv_X]
      funext n; simp [fpsSub, fpsZero, fpsScale, fpsOne]
    · rw [pauliR_succ, pauliQ_succ, pauliR_zero, pauliQ_zero, fpsMul_one_right,
          fpsDeriv_sub, fpsDeriv_sub, fpsDeriv_one, fpsDeriv_scale, fpsDeriv_X]
      funext n; simp [fpsSub, fpsZero, fpsScale, fpsOne]; omega
  | succ k ih =>
    rcases ih with ⟨ihQ, ihR⟩
    have hQ : fpsDeriv (pauliQ (k + 2)) =
        fpsScale (-(((k + 2) * (k + 2) : Nat) : Int)) (pauliQ (k + 1)) := by
      rw [pauliQ_succ (k + 1), fpsDeriv_sub, fpsDeriv_scale, fpsDeriv_mul, fpsDeriv_X,
          fpsMul_one_left, ihR, ihQ]
      funext n
      have hqdef : pauliQ (k + 1) n =
          pauliR k n - ((k + 1 : Nat) : Int) * fpsMul fpsX (pauliQ k) n := rfl
      simp only [fpsSub, fpsScale, fpsAdd, fpsMul_scale_right]
      rw [hqdef]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind
    refine ⟨hQ, ?_⟩
    rw [pauliR_succ (k + 1), fpsDeriv_sub, fpsDeriv_scale, fpsDeriv_mul, fpsDeriv_X,
        fpsMul_one_left, hQ, ihR]
    funext n
    have hrdef : pauliR (k + 1) n =
        pauliQ (k + 1) n - ((k + 1 : Nat) : Int) * fpsMul fpsX (pauliR k) n := rfl
    simp only [fpsSub, fpsScale, fpsAdd, fpsMul_scale_right]
    rw [hrdef]
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    grind

/-- **Theorem 3.10 (Universal Pauli-Stack S-Fraction -> Riccati Loop DSE Theorem for ALL `N`):**
    For EVERY `m ≥ 0` (i.e. EVERY quantized coupling `N = m + 1 ≥ 1`), the exact finite
    Stieltjes continued fraction polynomials `(q_m(x), r_m(x))` with Pauli-excluding stack
    weights `s_{2j-1} = s_{2j} = (N - j) / N` satisfy the exact denominator-free Riccati
    Wronskian identity in `ℤ[[x]]`:
      `x² (q_m' r_m - q_m r_m') = r_m² - (1 + x) q_m r_m + (m + 1) x q_m²`,
    which is algebraically equivalent to `Z_N = P + Z_N² - (1/N) P² Z_N'` for
    `Z_N(P) = P · q_{N-1}(P/N) / r_{N-1}(P/N)`! -/
theorem laguerre_sfraction_riccati_wronskian (m : Nat) :
    let q := pauliQ m
    let r := pauliR m
    fpsMul fpsX (fpsMul fpsX (fpsSub (fpsMul (fpsDeriv q) r) (fpsMul q (fpsDeriv r)))) =
    fpsAdd
      (fpsSub (fpsMul r r) (fpsMul (fpsAdd fpsOne fpsX) (fpsMul q r)))
      (fpsScale ((m + 1 : Nat) : Int) (fpsMul fpsX (fpsMul q q))) := by
  cases m with
  | zero =>
    simp only [pauliQ_zero, pauliR_zero, fpsDeriv_one, fpsMul_one_right, fpsMul_one_left]
    funext n
    simp [fpsMul_X, fpsAdd, fpsSub, fpsScale, fpsZero, fpsOne, fpsX]
    cases n with
    | zero => simp
    | succ k => cases k <;> simp
  | succ k =>
    intro q r
    have hd := pauliQR_derivs k
    rcases hd with ⟨hdQ, hdR⟩
    have hXq : fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliQ k)) = fpsSub (pauliR k) q := by
      funext n
      show fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliQ k)) n =
           pauliR k n - (pauliR k n - fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliQ k)) n)
      omega
    have hXr : fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliR k)) = fpsSub q r := by
      funext n
      show fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliR k)) n =
           q n - (q n - fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliR k)) n)
      omega
    -- Compute Term 1: X² * (q' * r) = -(q - r) * r + (k + 1) X * q * r
    have hT1 : fpsMul fpsX (fpsMul fpsX (fpsMul (fpsDeriv q) r)) =
               fpsAdd (fpsScale (-1) (fpsMul (fpsSub q r) r))
                      (fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (fpsMul q r))) := by
      have h1 : fpsMul fpsX (fpsMul fpsX (fpsMul (fpsDeriv q) r)) =
                fpsMul (fpsScale (-((k + 1 : Nat) : Int)) (fpsMul fpsX (fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliQ k))))) r := by
        rw [hdQ]
        simp only [fpsMul_scale_left, fpsMul_scale_right, ← fpsMul_assoc]
        funext n; simp only [fpsScale, Int.natCast_mul]; grind
      have hA : fpsScale (-((k + 1 : Nat) : Int)) (fpsMul fpsX (pauliR k)) =
                fpsScale (-1) (fpsSub q r) := by
        rw [← hXr]; funext n; simp only [fpsScale]; grind
      rw [h1, hXq, fpsMul_sub_right]
      have hdist : fpsScale (-((k + 1 : Nat) : Int)) (fpsSub (fpsMul fpsX (pauliR k)) (fpsMul fpsX q)) =
                   fpsSub (fpsScale (-((k + 1 : Nat) : Int)) (fpsMul fpsX (pauliR k)))
                          (fpsScale (-((k + 1 : Nat) : Int)) (fpsMul fpsX q)) := by
        funext n; simp only [fpsScale, fpsSub]; grind
      rw [hdist, hA, fpsMul_sub_left, fpsMul_scale_left, fpsMul_scale_left, fpsMul_assoc]
      funext n; simp only [fpsSub, fpsAdd, fpsScale]; grind
    -- Compute Term 2: X² * (q * r') = -((k + 2) X) * q * (q - r)
    have hT2 : fpsMul fpsX (fpsMul fpsX (fpsMul q (fpsDeriv r))) =
               fpsScale (-((k + 2 : Nat) : Int)) (fpsMul fpsX (fpsMul q (fpsSub q r))) := by
      rw [hdR]
      have hswap : fpsMul fpsX (fpsMul fpsX (fpsMul q (fpsScale (-(((k + 1) * (k + 2) : Nat) : Int)) (pauliR k)))) =
                   fpsScale (-((k + 2 : Nat) : Int)) (fpsMul fpsX (fpsMul q (fpsScale ((k + 1 : Nat) : Int) (fpsMul fpsX (pauliR k))))) := by
        simp only [fpsMul_scale_right]
        have hrearr : fpsMul fpsX (fpsMul fpsX (fpsMul q (pauliR k))) =
                      fpsMul fpsX (fpsMul q (fpsMul fpsX (pauliR k))) := by
          congr 1
          rw [← fpsMul_assoc, fpsMul_comm fpsX q, fpsMul_assoc]
        rw [hrearr]
        funext n; simp only [fpsScale, Int.natCast_mul]; grind
      rw [hswap, hXr]
    rw [fpsMul_sub_right, fpsMul_sub_right, hT1, hT2]
    funext n
    simp only [fpsMul_sub_left, fpsMul_sub_right, fpsMul_add_left, fpsMul_one_left,
               fpsSub, fpsAdd, fpsScale, Int.natCast_add, Int.natCast_one]
    grind

end PrimeLeaf
