import OffsetCounting

/-! Transfer of the usual prime number theorem to the cumulative offset count.
The asymptotic for primes is an explicit input to this module. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

/-- The ordinary PNT in normalized form over real endpoints. -/
def PrimeNumberTheoremInput : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1)

private theorem log_scale {C : ℝ} (hc : 0<C) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (C*n)) atTop (𝓝 1) := by
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : Tendsto (fun n : ℕ => Real.log C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logtop
  have hlim := (hsmall.const_add 1).inv₀ (by norm_num)
  apply (show Tendsto (fun n : ℕ => (1 + Real.log C / Real.log n)⁻¹) atTop (𝓝 1) by
    simpa using hlim).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h₁ : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have h₂ : Real.log n ≠ 0 := (Real.log_pos h₁).ne'
  rw [Real.log_mul hc.ne' (by positivity),one_add_div h₂,inv_div,add_comm]

private theorem rescale {C : ℝ} (hc : 0<C) (f : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => f n * Real.log (C*n) / (C*n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => f n * Real.log n / n) atTop (𝓝 C) := by
  have hlim := (h.mul (log_scale hc)).const_mul C
  apply (show Tendsto (fun n : ℕ =>
      C*((f n*Real.log (C*n)/(C*n))*(Real.log n/Real.log (C*n)))) atTop (𝓝 C) by
    simpa using hlim).congr'
  have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [htop.eventually_gt_atTop 1,eventually_gt_atTop (0:ℕ)] with n hn hpos
  change 1 < C*n at hn
  have hl := (Real.log_pos hn).ne'
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

theorem F_asymptotic_of_PNT (pnt : PrimeNumberTheoremInput) :
    Tendsto (fun n : ℕ => (F n : ℝ)*Real.log n/n) atTop (𝓝 1) := by
  have scaled {C : ℝ} (hc : 0<C) :
      Tendsto (fun n : ℕ => (Nat.primeCounting ⌊C*n⌋₊ : ℝ)*Real.log n/n) atTop (𝓝 C) :=
    rescale hc _ (pnt.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have lim : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)*Real.log n/n) atTop (𝓝 1) := by
      simpa using scaled (C := 1) (by norm_num)
    filter_upwards [lim.eventually_const_lt hb,eventually_ge_atTop (1:ℕ)] with n hn h₁
    apply hn.trans_le
    have hn0 : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h₁)
    gcongr
    exact_mod_cast (Nat.monotone_primeCounting (show n≤n+1 by omega)).trans (primeCounting_le_F n)
  · intro b hb
    let C := (1+b)/2
    have hc : 1<C := by dsimp [C]; linarith
    have hcb : C<b := by dsimp [C]; linarith
    have lim := scaled (lt_trans zero_lt_one hc)
    filter_upwards [lim.eventually_lt_const hcb,F_eventually_le_primeCounting hc,
      eventually_ge_atTop (1:ℕ)] with n hn hF h₁
    apply lt_of_le_of_lt _ hn
    have hn0 : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h₁)
    gcongr

theorem D_asymptotic_of_PNT (pnt : PrimeNumberTheoremInput) :
    Tendsto (fun n : ℕ => ((D n).card : ℝ)*Real.log n/n) atTop (𝓝 4) := by
  have htop : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by change b ≤ 4*n; omega
  have hh := (F_asymptotic_of_PNT pnt).comp htop
  have hlim := rescale (C := 4) (by norm_num) (fun n => (F (4*n):ℝ))
    (by simpa [Function.comp_def] using hh)
  exact hlim.congr' (eventually_D_card.mono (fun n hn => by simp [hn]))

end
end PrimeShiftAggregate
