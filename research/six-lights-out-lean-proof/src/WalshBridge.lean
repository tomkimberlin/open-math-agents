import KernelBridge

/-! Signed column imbalances connect a finite Walsh certificate to the square
Lights Out board. Averaging over the unused kernel coordinates removes the
columns outside the projected character space. -/

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

def spin (z : ZMod 2) : ℤ := if z = 0 then -1 else 1

def phase (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem spin_translate (a q : ZMod 2) : spin (a + q) = spin a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

theorem twice_weight {n : ℕ} (a : Board n) :
    2 * (weight a : ℤ) = (n:ℤ)^2 + ∑ c, spin (a c) := by
  rw [weight_eq_sum, Nat.cast_sum, Finset.mul_sum]
  have he : ∀ z : ZMod 2, 2 * (bitWeight z : ℤ) = 1 + spin z := by decide
  simp_rw [he]
  simp [Finset.sum_add_distrib, Cell, sq]

def fiber {n k : ℕ} (tag : Cell n → Option (Fin k)) (j : Fin k) : Finset (Cell n) :=
  Finset.univ.filter (fun c => tag c = some j)

def imbalance {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) : ℤ :=
  ∑ c ∈ fiber tag j, spin (a c)

theorem imbalance_bounds {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) :
    -((fiber tag j).card:ℤ) ≤ imbalance tag a j ∧
    imbalance tag a j ≤ (fiber tag j).card ∧
    imbalance tag a j % 2 = ((fiber tag j).card:ℤ) % 2 := by
  generalize hs : fiber tag j = s
  unfold imbalance
  rw [hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    simp only [Finset.sum_insert hc, Finset.card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one]
    have hz : spin (a c) = -1 ∨ spin (a c) = 1 := by by_cases h : a c = 0 <;> simp [spin,h]
    rcases hz with hz | hz <;> rw [hz] <;> omega

def selectedSign {r k : ℕ} (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    Option (Fin k) → ℤ
  | none => 0
  | some j => sig s j

theorem collect_signs {n r k : ℕ} (tag : Cell n → Option (Fin k))
    (a : Board n) (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    ∑ c, spin (a c) * selectedSign sig s (tag c) = ∑ j, sig s j * imbalance tag a j := by
  simp only [imbalance, fiber, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  cases tag c with
  | none => simp [selectedSign]
  | some j => simp [selectedSign, mul_ite, mul_comm]

theorem rows_of_weight {n r k t K : ℕ} (ht : 0 < t) (a : Board n)
    (q : Fin r → Fin t → Board n) (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (hq : ∀ s u, K < weight (a + q s u))
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0)) :
    ∀ s, -h ≤ ∑ j, sig s j * imbalance tag a j := by
  intro s
  have lower (u : Fin t) : 2*(K+1:ℤ) - (n:ℤ)^2 ≤ ∑ c, spin (a c) * phase (q s u c) := by
    have he := twice_weight (a + q s u)
    simp only [Pi.add_apply, spin_translate] at he
    have hb := hq s u
    omega
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) (fun u _ => lower u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  rw [Finset.sum_comm] at hl
  simp_rw [← Finset.mul_sum, htable, mul_left_comm (spin _) (t:ℤ),
    ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, collect_signs] at hl
  have hp : (0:ℤ) < t := by exact_mod_cast ht
  have hv := (mul_le_mul_iff_right₀ hp).mp hl
  have hfixed : ∑ c : Cell n, spin (a c) * (if c ∈ fixed then 1 else 0) ≤ (fixed.card:ℤ) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    calc
      _ ≤ ∑ _c ∈ fixed, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro c _
        simp only [spin]
        split <;> decide
      _ = _ := by simp
  linarith

theorem column_clip {r k : ℕ} (hr : 0 < r) (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (x : Fin k → ℤ) (rows : ∀ s, -h ≤ ∑ j, sig s j * x j)
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0) :
    ∀ j, -h ≤ x j ∧ x j ≤ h := by
  intro i
  have step (b : ℤ) (hb : b = 1 ∨ b = -1) : -h ≤ b * x i := by
    have hn (s : Fin r) : 0 ≤ 1 + b * sig s i := by
      rcases hb with rfl | rfl <;> rcases hsign s i with hs | hs <;> norm_num [hs]
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun s _ => mul_le_mul_of_nonneg_left (rows s) (hn s))
    have vleft : ∑ s, (1 + b * sig s i) * (-h) = (r:ℤ)*(-h) := by
      simp [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
    have dsum (j : Fin k) : ∑ s, (1 + b * sig s i) * sig s j =
        b * (if i = j then (r:ℤ) else 0) := by
      simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hmean, horth]
    have vright : ∑ s, (1 + b * sig s i) * (∑ j, sig s j * x j) = (r:ℤ)*(b*x i) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, dsum]
      simp [mul_ite, mul_comm, mul_left_comm]
    rw [vleft,vright] at hl
    exact (mul_le_mul_iff_right₀ (show (0:ℤ) < r by exact_mod_cast hr)).mp hl
  have hh := step 1 (Or.inl rfl)
  have hh' := step (-1) (Or.inr rfl)
  constructor <;> linarith

theorem quiet_add {n : ℕ} {a b : Board n} (ha : Quiet a) (hb : Quiet b) : Quiet (a+b) := by
  simpa [Quiet, Matrix.mulVec_add, ha, hb] using congrArg₂ (· + ·) ha hb

theorem normalize {n k g : ℕ} (tag : Cell n → Option (Fin k))
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (a : Board n) :
    ∃ q : Board n, Quiet q ∧ ∀ i, 0 ≤ imbalance tag (a + q) (pin i) := by
  let v : Fin g → ZMod 2 := fun i => if imbalance tag a (pin i) < 0 then 1 else 0
  let q : Board n := ∑ i, v i • G i
  refine ⟨q, ?_, ?_⟩
  · change (toggleMatrix n).mulVec (∑ i, v i • G i) = 0
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ i, (toggleMatrix n).mulVec (G i) = 0 from hG, smul_zero, Finset.sum_const_zero]
  · intro j
    have eqv {c : Cell n} (hc : c ∈ fiber tag (pin j)) : q c = v j := by
      have hpc : tag c = some (pin j) := (Finset.mem_filter.mp hc).2
      simp [q, Finset.sum_apply, hpin _ _ _ hpc, smul_eq_mul, mul_ite]
    have hi : imbalance tag (a+q) (pin j) = imbalance tag a (pin j) * phase (v j) := by
      unfold imbalance
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      simp [spin_translate, eqv hc]
    rw [hi]
    by_cases h : imbalance tag a (pin j) < 0
    · simpa [v,h,phase] using (le_of_lt h)
    · simpa [v,h,phase] using (le_of_not_gt h)

def roundedUpper (m h : ℤ) : ℤ := min m h - (min m h - m) % 2

def roundedLower (m h : ℤ) (pinned : Bool) : ℤ :=
  if pinned then max 1 (-roundedUpper m h) else -roundedUpper m h

theorem in_box {m h x : ℤ} {pinned : Bool} (hm : -m ≤ x ∧ x ≤ m)
    (hh : -h ≤ x ∧ x ≤ h) (hp : x % 2 = m % 2)
    (hpos : pinned = true → 0 < x) :
    roundedLower m h pinned ≤ x ∧ x ≤ roundedUpper m h := by
  simp only [roundedLower, roundedUpper]
  cases pinned <;> simp_all <;> omega

/-- If the normalized integer row system is infeasible, every solvable board
has a press pattern of weight at most K. The finite numerical hypotheses
describe only the chosen quiet generators, projected columns and sign table. -/
theorem worstCost_le {n r k t g K : ℕ} (hr : 0 < r) (ht : 0 < t)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (q : Fin r → Fin t → Board n) (hq : ∀ s u, Quiet (q s u))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0))
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0)
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (m : Fin k → ℤ) (hm : ∀ j, m j = (fiber tag j).card)
    (pinned : Fin k → Bool) (hmarked : ∀ j, pinned j = true → ∃ i, pin i = j)
    (hodd : ∀ j, pinned j = true → m j % 2 = 1)
    (infeasible : ∀ x : Fin k → ℤ,
      (∀ j, roundedLower (m j) h (pinned j) ≤ x j ∧ x j ≤ roundedUpper (m j) h) →
      (∀ j, x j % 2 = m j % 2) → ¬ ∀ s, -h ≤ ∑ j, sig s j * x j) :
    worstCost n ≤ K := by
  apply worstCost_le_of_quiet
  intro a
  by_contra! bad
  obtain ⟨u, hu, hpos⟩ := normalize tag pin G hG hpin a
  let x := imbalance tag (a+u)
  have rows : ∀ s, -h ≤ ∑ j, sig s j * x j := by
    apply rows_of_weight ht (a+u) q tag fixed sig h hsize _ htable
    intro s v
    simpa only [add_assoc] using bad (u + q s v) (quiet_add hu (hq s v))
  have bounds (j : Fin k) : -m j ≤ x j ∧ x j ≤ m j ∧ x j % 2 = m j % 2 := by
    rw [hm j]
    exact imbalance_bounds tag (a+u) j
  apply infeasible x _ (fun j => (bounds j).2.2) rows
  intro j
  apply in_box ⟨(bounds j).1,(bounds j).2.1⟩ (column_clip hr sig h x rows hsign hmean horth j)
    (bounds j).2.2
  intro hj
  obtain ⟨i, hi⟩ := hmarked j hj
  have hp : 0 ≤ x j := hi ▸ hpos i
  have h1 := hodd j hj
  have h2 := (bounds j).2.2
  omega

end LightsOutBridge.Walsh
