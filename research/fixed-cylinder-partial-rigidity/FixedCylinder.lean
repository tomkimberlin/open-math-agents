import Mathlib

/-!
# A fixed cylinder witnessing failure of strong mixing

Creutz, *Mixing subshifts of minimal word complexity*, Theorem 5.1, supplies partial
rigidity for subshifts with non-superlinear complexity and an ergodic probability.
Taking partial rigidity as a hypothesis, this file chooses one centered cylinder
before using the entire return sequence. Its integer L is obtained from the rigidity rate.
-/

namespace FerencziCylinder

open Filter Set MeasureTheory Topology
open scoped ENNReal

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {X : Set (ℤ → A)}

def cylinder (x : X) (m : ℕ) : Set X :=
  Subtype.val ⁻¹' (Set.Icc (-(m : ℤ)) (m : ℤ)).pi (fun i => {x.val i})

theorem cylinder_open (x : X) (m : ℕ) : IsOpen (cylinder x m) :=
  (isOpen_set_pi (Set.finite_Icc ..) (fun _ _ => isOpen_discrete _)).preimage continuous_subtype_val

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem cylinder_antitone (x : X) : Antitone (cylinder x) := by
  intro m n h y hy i hi
  obtain ⟨hl,hr⟩ := hi
  exact hy i ⟨by omega,by omega⟩

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem iInter_cylinder (x : X) : ⋂ m, cylinder x m = {x} := by
  ext y
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have h' := Set.mem_iInter.mp h i.natAbs
    exact h' i ⟨by omega, by omega⟩
  · rintro rfl
    exact Set.mem_iInter.mpr fun _ _ _ => rfl

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Any chosen point of full support and zero singleton mass has arbitrarily small
centered cylinders of positive measure. -/
theorem exists_small_cylinder [Measure.IsOpenPosMeasure μ] (x : X) (hx : μ {x} = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ m, 0 < μ.real (cylinder x m) ∧ μ.real (cylinder x m) < ε := by
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun m => (cylinder_open x m).measurableSet.nullMeasurableSet) (cylinder_antitone x)
    ⟨0,measure_ne_top _ _⟩
  rw [iInter_cylinder,hx] at h
  have h' : Tendsto (fun m => μ.real (cylinder x m)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  obtain ⟨m,hm⟩ := (h'.eventually_lt_const hε).exists
  refine ⟨m,?_,hm⟩
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  exact ((cylinder_open x m).measure_pos μ ⟨x,fun _ _ => rfl⟩).ne'

variable (T : X → X)

/-- Return overlap at lag n, using preimages under the n-fold iterate. -/
noncomputable def overlap (E : Set X) (n : ℕ) : ℝ := μ.real (E ∩ T^[n] ⁻¹' E)

/-- A fixed cylinder gives a quantitative witness after discarding finitely many times. -/
theorem fixed_cylinder_of_partial_rigidity [Measure.IsOpenPosMeasure μ]
    (x : X) (hx : μ {x} = 0) {δ : ℝ} (hδ : 0 < δ) (times : ℕ → ℕ)
    (htimes : Tendsto times atTop atTop)
    (rigid : ∀ E : Set X, MeasurableSet E →
      δ * μ.real E ≤ liminf (fun k => overlap μ T E (times k)) atTop) :
    ∃ (L m : ℕ), 0 < L ∧ 0 < μ.real (cylinder x m) ∧
      μ.real (cylinder x m) < 1 / (2*(L:ℝ)) ∧
      (∀ᶠ k in atTop, μ.real (cylinder x m) / L ≤ overlap μ T (cylinder x m) (times k)) ∧
      ¬Tendsto (overlap μ T (cylinder x m)) atTop (𝓝 ((μ.real (cylinder x m))^2)) := by
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt hδ
  let L := l + 1
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hδL : 1/(L:ℝ) < δ := by simpa [L] using hl
  obtain ⟨m,hm,hsmall⟩ := exists_small_cylinder μ x hx
    (show 0 < 1/(2*(L:ℝ)) by positivity)
  let E := cylinder x m
  have bound := rigid E (cylinder_open x m).measurableSet
  have hstrict : μ.real E / L < δ * μ.real E := by
    calc μ.real E / L = (1/(L:ℝ)) * μ.real E := by ring
         _ < _ := mul_lt_mul_of_pos_right hδL hm
  have enough : ∀ᶠ k in atTop, μ.real E / L < overlap μ T E (times k) :=
    eventually_lt_of_lt_liminf (hstrict.trans_le bound)
      (isBoundedUnder_of ⟨0,fun _ => measureReal_nonneg⟩)
  refine ⟨L,m,Nat.succ_pos _,hm,hsmall,enough.mono fun _ h => h.le,?_⟩
  intro mixing
  have lower := ge_of_tendsto (mixing.comp htimes) (enough.mono fun _ h => h.le)
  have hs : μ.real E < 1/(L:ℝ) := hsmall.trans (by apply one_div_lt_one_div_of_lt hL; linarith)
  have contrary := mul_lt_mul_of_pos_right hs hm
  change μ.real E / L ≤ (μ.real E)^2 at lower
  rw [div_eq_mul_inv] at lower
  rw [one_div] at contrary
  nlinarith

/-- Strong mixing would force convergence for every pair of measurable sets,
in particular for the single cylinder supplied by the preceding theorem. -/
theorem not_strongly_mixing_of_partial_rigidity [Measure.IsOpenPosMeasure μ]
    (x : X) (hx : μ {x} = 0) {δ : ℝ} (hδ : 0 < δ) (times : ℕ → ℕ)
    (htimes : Tendsto times atTop atTop)
    (rigid : ∀ E : Set X, MeasurableSet E →
      δ * μ.real E ≤ liminf (fun k => overlap μ T E (times k)) atTop) :
    ¬∀ E F : Set X, MeasurableSet E → MeasurableSet F →
      Tendsto (fun n : ℕ => μ.real (E ∩ T^[n] ⁻¹' F)) atTop (𝓝 (μ.real E * μ.real F)) := by
  obtain ⟨_,m,_,_,_,_,witness⟩ := fixed_cylinder_of_partial_rigidity μ T x hx hδ times htimes rigid
  intro mixing
  apply witness
  unfold overlap
  rw [pow_two]
  exact (mixing _ _ (cylinder_open x m).measurableSet
    (cylinder_open x m).measurableSet)

end FerencziCylinder

#print axioms FerencziCylinder.fixed_cylinder_of_partial_rigidity

#print axioms FerencziCylinder.not_strongly_mixing_of_partial_rigidity
