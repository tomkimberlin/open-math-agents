import OffsetCounting

/-! Finite weighted discrepancy from a uniform error bound on cumulative
counts. The specialization to prime offsets includes every index. -/
namespace PrimeShiftAggregate
noncomputable section

/-- Finite summation by parts for a cumulative discrepancy beginning at zero. -/
theorem abel_difference (H g : ℕ → ℝ) (h₀ : H 0 = 0) (A : ℕ) :
    ∑ i ∈ Finset.range A, (H (i+1) - H i) * g (i+1) =
      H A * g A - ∑ i ∈ Finset.range A, H i * (g (i+1) - g i) := by
  induction A with
  | zero => simp [h₀]
  | succ A ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

/-- Only monotonicity through the moving endpoint is required. -/
theorem abs_abel_difference (H g : ℕ → ℝ) {A : ℕ} {E : ℝ}
    (h₀ : H 0 = 0) (hE : ∀ i ≤ A, |H i| ≤ E)
    (hg : ∀ i ≤ A, 0 ≤ g i) (hmono : ∀ i < A, g i ≤ g (i+1)) :
    |∑ i ∈ Finset.range A, (H (i+1) - H i) * g (i+1)| ≤ 2 * E * g A := by
  rw [abel_difference H g h₀]
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE 0 (Nat.zero_le _))
  have htop : |H A * g A| ≤ E * g A := by
    rw [abs_mul,abs_of_nonneg (hg A le_rfl)]
    exact mul_le_mul_of_nonneg_right (hE A le_rfl) (hg A le_rfl)
  have hrest : |∑ i ∈ Finset.range A, H i * (g (i+1) - g i)| ≤ E*(g A-g 0) := by
    calc
      _ ≤ ∑ i ∈ Finset.range A, |H i * (g (i+1) - g i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range A, E*(g (i+1)-g i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have hstep := sub_nonneg.mpr (hmono i hlt)
        rw [abs_mul,abs_of_nonneg hstep]
        exact mul_le_mul_of_nonneg_right (hE i hlt.le) hstep
      _ = _ := by rw [←Finset.mul_sum,Finset.sum_range_sub]
  have h := (abs_sub _ _).trans (add_le_add htop hrest)
  nlinarith [mul_nonneg hE₀ (hg 0 (Nat.zero_le _))]

private theorem zero_offset_indices : offsetIndices 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht,hz⟩ := mem_offsetIndices.mp ht
  exact (offset_pos ht).not_ge hz

private theorem weighted_offset_levels (g : ℕ → ℝ) (A : ℕ) :
    ∑ t ∈ offsetIndices A, g (offset t) =
      ∑ i ∈ Finset.range A, ((F (i+1) : ℝ) - F i) * g (i+1) := by
  induction A with
  | zero => simp [zero_offset_indices]
  | succ A ih =>
    have hsub : offsetIndices A ⊆ offsetIndices (A+1) := by
      intro t ht
      obtain ⟨ht',hx⟩ := mem_offsetIndices.mp ht
      exact mem_offsetIndices.mpr ⟨ht',by omega⟩
    have hnew : ∀ t ∈ offsetIndices (A+1) \ offsetIndices A, offset t = A+1 := by
      intro t ht
      obtain ⟨hbig,hsmall⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨hp,hupper⟩ := mem_offsetIndices.mp hbig
      have hlow : ¬offset t≤A := fun h => hsmall (mem_offsetIndices.mpr ⟨hp,h⟩)
      omega
    have hsum : ∑ t ∈ offsetIndices (A+1) \ offsetIndices A, g (offset t) =
        ((F (A+1) : ℝ) - F A) * g (A+1) := by
      calc
        _ = ∑ _t ∈ offsetIndices (A+1) \ offsetIndices A, g (A+1) :=
          Finset.sum_congr rfl (fun t ht => congrArg g (hnew t ht))
        _ = _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hsub,
            Nat.cast_sub (Finset.card_le_card hsub), F]
    rw [Finset.sum_range_succ,←ih,←Finset.sum_sdiff hsub,hsum,add_comm]

private theorem sum_positive_levels (g : ℕ → ℝ) (A : ℕ) :
    ∑ i ∈ Finset.Icc 1 A, g i = ∑ i ∈ Finset.range A, g (i+1) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Finset.sum_Icc_succ_top (by omega),ih,Finset.sum_range_succ]

/-- Actual offset indices compared to a uniform reference of mass c per
integer. The same bound applies at every endpoint with the stated CDF error. -/
theorem offset_weighted_discrepancy (g : ℕ → ℝ) {c E : ℝ} {A : ℕ}
    (hE : ∀ u ≤ A, |(F u : ℝ)-c*u| ≤ E)
    (hg : ∀ u ≤ A, 0 ≤ g u) (hm : ∀ u < A, g u ≤ g (u+1)) :
    |(∑ t ∈ offsetIndices A, g (offset t)) - c * ∑ u ∈ Finset.Icc 1 A, g u| ≤
      2*E*g A := by
  let H : ℕ → ℝ := fun u => (F u : ℝ)-c*u
  have h₀ : H 0 = 0 := by simp [H,F,zero_offset_indices]
  have hi (i : ℕ) : ((F (i+1) : ℝ)-F i)*g (i+1) - c*g (i+1) =
      (H (i+1)-H i)*g (i+1) := by
    simp only [H,Nat.cast_add,Nat.cast_one]
    ring
  rw [weighted_offset_levels, sum_positive_levels, Finset.mul_sum, ←Finset.sum_sub_distrib]
  simp_rw [hi]
  exact abs_abel_difference H g h₀ hE hg hm

/-- The analytic argument uses the weight (p-u)⁻³. Up to 4p/5, a CDF error E
costs at most 250E/p³ in the weighted sum. -/
theorem inverse_cube_offset_discrepancy {p A : ℕ} (hp : 0<p) (hcut : 5*A≤4*p) {c E : ℝ}
    (hE : ∀ u ≤ A, |(F u : ℝ)-c*u| ≤ E) :
    |(∑ t ∈ offsetIndices A, 1 / ((p:ℝ)-offset t)^3) -
      c * ∑ u ∈ Finset.Icc 1 A, 1 / ((p:ℝ)-u)^3| ≤ 250*E/(p:ℝ)^3 := by
  let g := fun u : ℕ => 1 / ((p:ℝ)-u)^3
  have hLE : A<p := by omega
  have hpos {u : ℕ} (hu : u≤A) : 0 < (p:ℝ)-u := sub_pos.mpr (by exact_mod_cast hu.trans_lt hLE)
  have hg (u : ℕ) (hu : u≤A) : 0 ≤ g u := by
    have := hpos hu
    dsimp [g]
    positivity
  have hm (u : ℕ) (hu : u<A) : g u ≤ g (u+1) := by
    dsimp only [g]
    apply one_div_le_one_div_of_le (pow_pos (hpos (by omega)) 3)
    apply pow_le_pow_left₀ (hpos (by omega)).le
    push_cast
    linarith
  apply (offset_weighted_discrepancy g hE hg hm).trans
  have hcut' : (p:ℝ) ≤ 5*((p:ℝ)-A) := by
    have hs : 5*(A:ℝ) ≤ 4*p := by exact_mod_cast hcut
    linarith
  have hpow : (p:ℝ)^3 ≤ (5*((p:ℝ)-A))^3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcut' _
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE A le_rfl)
  have hfrac : g A ≤ 125 / (p:ℝ)^3 := by
    apply (div_le_div_iff₀ (pow_pos (hpos (u:=A) le_rfl) 3) (pow_pos (Nat.cast_pos.mpr hp) 3)).mpr
    nlinarith only [hpow]
  calc
    _ ≤ 2*E*(125/(p:ℝ)^3) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by ring

end
end PrimeShiftAggregate
