import Endpoint
import EndpointWeights

/-! Uniform control of the D factor and domination at each possible endpoint
of the H3 incidence sum. -/
namespace PrimeShiftAggregate.Endpoint
noncomputable section
open Filter
open scoped Topology

theorem D_window_of_asymptotic
    (lim : Tendsto (fun n : ℕ => ((D n).card:ℝ)*Real.log n/n) atTop (𝓝 4))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, p≤5*n → ((D n).card:ℝ)/n ≤ (4+ε)/Real.log p := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hdens : Tendsto (fun n : ℕ => ((D n).card:ℝ)/n) atTop (𝓝 0) := by
    apply (lim.div_atTop (Real.tendsto_log_atTop.comp hnat)).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hl := (Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))).ne'
    change ((D n).card:ℝ)*Real.log n/n/Real.log n = ((D n).card:ℝ)/n
    field_simp
  have hlim : Tendsto (fun n : ℕ => ((D n).card:ℝ)*Real.log (5*(n:ℝ))/n) atTop (𝓝 4) := by
    apply (show Tendsto (fun n : ℕ => ((D n).card:ℝ)*Real.log n/n + (((D n).card:ℝ)/n)*Real.log 5)
      atTop (𝓝 4) by simpa using lim.add (hdens.mul_const (Real.log 5))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')]
    ring
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 4<4+ε by linarith))
  filter_upwards [eventually_ge_atTop (5*K),eventually_ge_atTop (2:ℕ)] with p hpk hp n hn
  have hp' : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have hlog := Real.log_le_log hp' (show (p:ℝ)≤5*n by exact_mod_cast hn)
  apply (le_div_iff₀ hl).mpr
  calc
    ((D n).card:ℝ)/n*Real.log p = ((D n).card:ℝ)*Real.log p/n := by ring
    _ ≤ ((D n).card:ℝ)*Real.log (5*(n:ℝ))/n := by gcongr
    _ ≤ _ := (hK n (by omega)).le

/-- Uniform in all lower-tail cutoffs N<p and with no condition on p. -/
theorem eventually_dominance (pnt : PrimeNumberTheoremInput) {c : ℝ} (hc : 4<c) :
    ∀ᶠ p : ℕ in atTop, ∀ N : ℕ, N<p →
      (∑ u ∈ Finset.Icc 1 (cutoff N p),
        ((1:ℝ)/((p-u:ℕ):ℝ)^3)*((D (p-u)).card:ℝ)/((p-u:ℕ):ℝ)) ≤
      c * ∑ t ∈ offsetIndices (cutoff N p), (1:ℝ)/((p-offset t:ℕ):ℝ)^3 := by
  let η := (c-4)/(c+1)
  have hc₀ : 0<c := by linarith
  have hc₁ : 0<c+1 := by linarith
  have hη : 0<η := div_pos (sub_pos.mpr hc) hc₁
  have he : 4+η=c*(1-η) := by dsimp [η]; field_simp; ring
  filter_upwards [D_window_of_asymptotic (D_asymptotic_of_PNT pnt) hη,
    inverse_cube_endpoint_of_PNT pnt hη,eventually_ge_atTop (2:ℕ)] with p hD hW hp
  intro N hN
  let A := cutoff N p
  have ha : 1≤A := by dsimp [A,cutoff]; omega
  have hcap : 5*A≤4*p := by dsimp [A,cutoff]; omega
  have hap : A<p := by omega
  let I := ∑ u ∈ Finset.Icc 1 A, 1/((p:ℝ)-u)^3
  have le_row (u : ℕ) (hu : u ∈ Finset.Icc 1 A) :
      ((1:ℝ)/((p-u:ℕ):ℝ)^3)*((D (p-u)).card:ℝ)/((p-u:ℕ):ℝ) ≤
      ((4+η)/Real.log p)*(1/((p:ℝ)-u)^3) := by
    have hu' := (Finset.mem_Icc.mp hu).2
    have hd := hD (p-u) (by omega)
    rw [mul_div_assoc]
    have h₁ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (1:ℝ)/((p-u:ℕ):ℝ)^3)
    simpa only [Nat.cast_sub (show u≤p by omega),mul_comm ((4+η)/Real.log p)] using h₁
  have hg : (∑ u ∈ Finset.Icc 1 A, ((1:ℝ)/((p-u:ℕ):ℝ)^3)*((D (p-u)).card:ℝ)/((p-u:ℕ):ℝ))
      ≤ ((4+η)/Real.log p)*I := by
    simpa only [I,Finset.mul_sum] using Finset.sum_le_sum le_row
  have cast_sum : (∑ t ∈ offsetIndices A, 1/((p:ℝ)-offset t)^3) =
      ∑ t ∈ offsetIndices A, (1:ℝ)/((p-offset t:ℕ):ℝ)^3 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Nat.cast_sub ((mem_offsetIndices.mp ht).2.trans hap.le)]
  apply hg.trans
  calc
    _ = c*((1-η)/Real.log p*I) := by rw [he]; ring
    _ ≤ _ := by
      rw [←cast_sum]
      exact mul_le_mul_of_nonneg_left (hW A ha hcap) hc₀.le

end
end PrimeShiftAggregate.Endpoint
