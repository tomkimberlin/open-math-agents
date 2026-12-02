import DensityGauge

/-! A nondecreasing width which is small in density is pointwise small
relative to a doubled-argument normal upper bound. A quantitative point-fiber
estimate then gives clustering for every such width, without choosing a
width ceiling separately. -/

namespace Erdos122Windows

open Finset Filter
open scoped Classical

theorem densityZero_or {P Q : ℕ → Prop} (hP : DensityZero P) (hQ : DensityZero Q) :
    DensityZero (fun n => P n ∨ Q n) := by
  intro c
  obtain ⟨M,hM⟩ := hP (2*c)
  obtain ⟨N,hN⟩ := hQ (2*c)
  refine ⟨max M N, fun n hn => ?_⟩
  have hp := hM n ((le_max_left _ _).trans hn)
  have hq := hN n ((le_max_right _ _).trans hn)
  have hu : (range n).filter (fun t => P t ∨ Q t) ⊆
      (range n).filter P ∪ (range n).filter Q := by
    intro t ht
    obtain ⟨ht,hp | hq⟩ := mem_filter.mp ht
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,hq⟩)
  have hcount := (card_le_card hu).trans (card_union_le _ _)
  have hscaled := Nat.mul_le_mul_left (2*c) hcount
  have htotal : 2*c*((range n).filter (fun t => P t ∨ Q t)).card ≤ 2*n := by
    nlinarith only [hscaled,hp,hq]
  have hfinal : c*((range n).filter (fun t => P t ∨ Q t)).card ≤ n := by nlinarith only [htotal]
  convert hfinal using 3
  first | rfl | (ext t; simp)

/-- A zero-density exceptional set cannot contain all of [n,2n) for any
sufficiently large n. -/
theorem good_in_dyadic {P : ℕ → Prop} (hP : DensityZero P) :
    ∀ᶠ n in atTop, ∃ t, n ≤ t ∧ t < 2*n ∧ ¬ P t := by
  obtain ⟨N,hN⟩ := hP 3
  refine eventually_atTop.mpr ⟨N+1, fun n hn => ?_⟩
  by_contra! h
  have hsub : Ico n (2*n) ⊆ (range (2*n)).filter P := by
    intro j hj
    obtain ⟨hjn,hj'⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr hj', h j hjn hj'⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hh := hN (2*n) (by omega)
  omega

/-- Monotonicity of W upgrades the statistical comparison to an eventual
pointwise comparison with the doubled-argument normal upper gauge. -/
theorem dyadic_width_bound {f W B : ℕ → ℕ}
    (hW : Monotone W) (hB : Monotone B)
    (hs : SmallInDensity W f) (hupper : DensityZero (fun n => B n < f n)) (c : ℕ) :
    ∀ᶠ n in atTop, c*W n < B (2*n) := by
  filter_upwards [good_in_dyadic (densityZero_or (hs c) hupper)] with n h
  obtain ⟨t,htn,ht₂,ht⟩ := h
  have h₁ : c*W t < f t := Nat.lt_of_not_ge (fun h => ht (Or.inl h))
  have h₂ : f t ≤ B t := Nat.le_of_not_gt (fun h => ht (Or.inr h))
  exact ((Nat.mul_le_mul_left c (hW htn)).trans_lt h₁).trans_le (h₂.trans (hB ht₂.le))

/-- All nondecreasing density-small widths at least two cluster, provided
arbitrarily late fibers are at least a fixed positive proportion of the
normal upper gauge B at doubled argument. -/
theorem clusters_of_fiber_spikes {f W B : ℕ → ℕ} {A : ℕ}
    (hW : Monotone W) (hB : Monotone B) (h₂ : ∀ n, 2 ≤ W n)
    (hs : SmallInDensity W f) (hupper : DensityZero (fun n => B n < f n))
    (spikes : ∀ X : ℕ, ∃ x ≥ X, B (2*x) ≤ A*(fiber f (x+1)).card) :
    Clusters f W := by
  intro K X
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dyadic_width_bound hW hB hs hupper (A*K))
  obtain ⟨x,hx,hsp⟩ := spikes (max X M)
  have hlow := (hM x ((le_max_right _ _).trans hx)).trans_le hsp
  rw [Nat.mul_assoc] at hlow
  have hm := Nat.lt_of_mul_lt_mul_left hlow
  exact ⟨x,(le_max_left _ _).trans hx,hm.trans_le (card_le_card (fiber_subset (h₂ x)))⟩

end Erdos122Windows

#print axioms Erdos122Windows.dyadic_width_bound
#print axioms Erdos122Windows.clusters_of_fiber_spikes
