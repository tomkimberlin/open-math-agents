import WindowFibers

/-!
Two precise obstructions for the written version of Erdős problem 122.
Natural density zero uses ε = 1/c and counts in [0,N).
-/

namespace Erdos122Windows

open Finset Filter
open scoped Classical Topology

def DensityZero (P : ℕ → Prop) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * ((range n).filter P).card ≤ n

theorem densityZero_subset {P Q : ℕ → Prop} (h : ∀ n, P n → Q n)
    (hQ : DensityZero Q) : DensityZero P := by
  intro c
  obtain ⟨N,hN⟩ := hQ c
  refine ⟨N, fun n hn => ?_⟩
  have inc : (range n).filter P ⊆ (range n).filter Q := by
    intro t ht
    obtain ⟨hm,hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm,h t hp⟩
  exact (Nat.mul_le_mul_left c (card_le_card inc)).trans (hN n hn)

/-- Statistical little-o for positive integer widths and displacements. -/
def SmallInDensity (W f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, DensityZero (fun n => f n ≤ c * W n)

def DivergesInDensity (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, DensityZero (fun n => f n ≤ c)

/-- Literal positive integer widths, allowing the constant one. -/
def AllPositiveWidths (f : ℕ → ℕ) : Prop :=
  ∀ W : ℕ → ℕ, (∀ n, 1 ≤ W n) → SmallInDensity W f → Clusters f W

theorem width_one_empty (f : ℕ → ℕ) (x : ℕ) : window f x 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨_,hlt,hgt⟩ := mem_filter.mp hn
  omega

/-- If admissible positive integer widths exist, the constant one is
admissible and its open windows are empty. Otherwise the assertion is vacuous. -/
theorem literal_integer_classification (f : ℕ → ℕ) :
    AllPositiveWidths f ↔ ¬ DivergesInDensity f := by
  constructor
  · intro hall hdiv
    have small : SmallInDensity (fun _ => 1) f := by
      simpa only [SmallInDensity, DivergesInDensity, Nat.mul_one] using hdiv
    obtain ⟨x,_,hx⟩ := hall (fun _ => 1) (by simp) small 0 0
    simp [width_one_empty] at hx
  · intro h W hW hs
    exfalso
    apply h
    intro c
    apply densityZero_subset _ (hs c)
    intro n hn
    have := Nat.mul_le_mul_left c (hW n)
    omega

/-- A positive width for real left endpoints. Its upper endpoint lies
strictly before the next integer, and its values on natural numbers vanish. -/
noncomputable def thin (x : ℝ) : ℝ := (((⌊x⌋ : ℤ) : ℝ) + 1 - x) / (2*(|x|+1))

theorem thin_pos (x : ℝ) : 0 < thin x := by
  apply div_pos
  · linarith [Int.lt_floor_add_one x]
  · positivity

theorem thin_lt_next (x : ℝ) : x + thin x < (⌊x⌋ : ℝ) + 1 := by
  have hpos : 0 < (⌊x⌋ : ℝ) + 1 - x := sub_pos.mpr (Int.lt_floor_add_one x)
  have hden : 1 < 2*(|x|+1) := by linarith [abs_nonneg x]
  have hlt : thin x < (⌊x⌋ : ℝ) + 1 - x := div_lt_self hpos hden
  linarith

theorem thin_avoids_all_integers (x : ℝ) (m : ℤ) :
    ¬ ((m : ℝ) ∈ Set.Ioo x (x + thin x)) := by
  rintro ⟨hm,hm'⟩
  have hfloor : ⌊x⌋ < m := Int.floor_lt.mpr hm
  have hreal : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hfloor)
  linarith [thin_lt_next x]

/-- For a positive integer-valued arithmetic function, the ratio even tends
to zero on the entire sequence of positive integers. -/
theorem thin_ratio (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ f n) :
    Tendsto (fun n : ℕ => thin n / (f n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n : ℕ => div_nonneg (thin_pos n).le (Nat.cast_nonneg (f n))) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  have h₁ : (1 : ℝ) ≤ f n := by exact_mod_cast hf n
  have hle : thin n / (f n : ℝ) ≤ thin n := div_le_self (thin_pos n).le h₁
  apply hle.trans
  simp only [thin, Int.floor_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Erdos122Windows

#print axioms Erdos122Windows.literal_integer_classification
#print axioms Erdos122Windows.thin_avoids_all_integers
#print axioms Erdos122Windows.thin_ratio
