import BeukersMoments
open MeasureTheory Set Filter Topology Real
open scoped BigOperators

namespace IntegralMethods.Beukers

/-- The rational offset in a diagonal monomial moment. The zero summand is zero. -/
def squaresBefore (r : ℕ) : ℚ := ∑ i ∈ Finset.range (r+1), 1 / (i : ℚ)^2

theorem diagonal (r : ℕ) : moment r r = π^2 / 6 - (squaresBefore r : ℝ) := by
  have hs := (hasSum_nat_add_iff' (r + 1)).2 hasSum_zeta_two
  apply (moment_hasSum r r).unique
  have hq : ((squaresBefore r : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (r+1), 1 / (i : ℝ)^2 := by simp [squaresBefore]
  rw [hq]
  apply hs.congr_fun
  intro j
  simp only [term, Nat.cast_add, Nat.cast_one, sq]
  ring_nf

/-- A moving finite harmonic sum. -/
private noncomputable def window (r d j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, 1 / ((j : ℝ) + r + i + 1)

private theorem window_step (r d j : ℕ) :
    window r d j - window r d (j+1) =
      1 / ((j : ℝ) + r + 1) - 1 / ((j : ℝ) + r + d + 1) := by
  induction d with
  | zero => simp [window]
  | succ d ih =>
    have hu (k : ℕ) : window r (d+1) k =
        window r d k + 1 / ((k : ℝ) + r + d + 1) := Finset.sum_range_succ _ _
    rw [hu, hu]
    push_cast
    have h : (j : ℝ) + 1 + r + d + 1 = j + r + (d + 1) + 1 := by ring
    rw [h]
    linarith

private theorem window_tends_zero (r d : ℕ) :
    Tendsto (window r d) atTop (𝓝 0) := by
  have ht (i : ℕ) : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + r + i + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, add_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (r+i))
  unfold window
  simpa using tendsto_finsetSum (Finset.range d) (fun i _ => ht i)

/-- Positive offset between the powers. -/
def harmonicBlock (r d : ℕ) : ℚ :=
  (∑ i ∈ Finset.range d, 1 / ((r : ℚ) + i + 1)) / d

theorem offDiagonal (r d : ℕ) (hd : 0 < d) :
    moment r (r+d) = (harmonicBlock r d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he (j : ℕ) : term r (r+d) j =
      window r d j / d - window r d (j+1) / d := by
    rw [← sub_div, window_step]
    simp only [term, Nat.cast_add]
    field_simp
    ring
  have hp (n : ℕ) : ∑ j ∈ Finset.range n, term r (r+d) j =
      window r d 0 / d - window r d n / d := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, he]; ring
  have hlim := (tendsto_const_nhds (x := window r d 0 / d)).sub
    ((window_tends_zero r d).div_const (d : ℝ))
  have hv : (harmonicBlock r d : ℝ) = window r d 0 / d := by
    simp [harmonicBlock, window]
  apply (moment_hasSum r (r+d)).unique
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => by unfold term; positivity) _).2
  simpa only [hp, hv, zero_div, sub_zero] using hlim

theorem moment_comm (r s : ℕ) : moment r s = moment s r := by
  apply (moment_hasSum r s).unique
  exact (moment_hasSum s r).congr_fun (fun j => by simp [term, mul_comm])

end IntegralMethods.Beukers

#print axioms IntegralMethods.Beukers.diagonal
#print axioms IntegralMethods.Beukers.offDiagonal
#print axioms IntegralMethods.Beukers.moment_comm
