import Mathlib

/-!
# Erdős 122 under unrestricted positive real widths

Convention audit of the displayed question at https://www.erdosproblems.com/122.
Here the arithmetic displacement takes positive real values, the left endpoint
may be any real, and the width is any positive real function without a growth
or monotonicity condition. This version admits an everywhere-empty witness.
-/

namespace Erdos122RealWidths

open Finset Filter
open scoped Classical Topology

/-- A right-neighborhood missing all displaced points, with arbitrarily
prescribed positive width cap. The displacement is allowed to be real. -/
theorem exists_empty_width {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {B : ℝ → ℝ}
    (hB : ∀ x, 0 < B x) :
    ∃ F : ℝ → ℝ, (∀ x, 0 < F x ∧ F x ≤ B x) ∧
      ∀ x : ℝ, ∀ n : ℕ, (n : ℝ) + f n ∉ Set.Ioo x (x+F x) := by
  have localWidth (x : ℝ) : ∃ w, (0 < w ∧ w ≤ B x) ∧
      ∀ n : ℕ, (n : ℝ) + f n ∉ Set.Ioo x (x+w) := by
    let k := ⌈x+1⌉₊
    let possibles := ((range (k+1)).image (fun n : ℕ => (n : ℝ)+f n)).filter (x < ·)
    let s := insert (x+1) possibles
    have hs : s.Nonempty := ⟨x+1,mem_insert_self _ _⟩
    let u := s.min' hs
    have hu : u ∈ s := min'_mem s hs
    have hux : x < u := by
      rcases mem_insert.mp hu with h | h
      · dsimp [u] at h ⊢
        linarith
      · exact (mem_filter.mp h).2
    have hu₁ : u ≤ x+1 := min'_le _ _ (mem_insert_self _ _)
    let w := min (B x) (u-x)
    have hw : 0 < w := lt_min (hB x) (sub_pos.mpr hux)
    refine ⟨w, ⟨hw,min_le_left _ _⟩, ?_⟩
    intro n hn
    have hu' : x+w ≤ u := by
      have ht : w ≤ u-x := min_le_right _ _
      linarith
    have hnr : (n : ℝ) ≤ x+1 := by linarith [hn.2, hf n]
    have hnk : n ≤ k := by exact_mod_cast hnr.trans (Nat.le_ceil (x+1))
    have hm : (n : ℝ)+f n ∈ s := by
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩,hn.1⟩
    exact (not_lt_of_ge (min'_le _ _ hm)) (hn.2.trans_le hu')
  choose F hF hdisj using localWidth
  exact ⟨F,hF,hdisj⟩

/-- All positive real-valued arithmetic displacements admit widths for which
F(n)/f(n) tends to zero on the entire integer sequence and every open window
is empty. This is the negative answer under the permissive width convention. -/
theorem unrestricted_real_widths (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∃ F : ℝ → ℝ, (∀ x, 0 < F x) ∧
      Tendsto (fun n : ℕ => F n / f n) atTop (𝓝 0) ∧
      ∀ x : ℝ, ∀ n : ℕ, (n : ℝ) + f n ∉ Set.Ioo x (x+F x) := by
  let B (x : ℝ) := f ⌊x⌋₊ / (|x|+1)
  have hB (x : ℝ) : 0 < B x := div_pos (hf _) (by positivity)
  obtain ⟨F, hF, hw⟩ := exists_empty_width (fun n => (hf n).le) hB
  refine ⟨F,fun x => (hF x).1,?_,hw⟩
  apply squeeze_zero (fun n : ℕ => div_nonneg (hF n).1.le (hf n).le) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  have hcap := (hF n).2
  simp only [B, Nat.floor_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hcap
  apply (div_le_iff₀ (hf n)).mpr
  simpa [one_div, div_eq_mul_inv, mul_comm] using hcap

end Erdos122RealWidths

#print axioms Erdos122RealWidths.unrestricted_real_widths
