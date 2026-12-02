import JoiningBound

/-! # The support and induced shift of a continuous coding

A continuous image of a full-support measure on a compact space has support
equal to the image. This identifies the dynamical system on the support of the
symbolic law with the range of the code.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace OMA.MO85984.StrictFactor

/-- Under a continuous map from a compact space with a full-support measure,
every image point belongs to the support, and the complement is open and null. -/
theorem support_map_eq_range {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] (f : C(X,Y)) :
    (μ.map f).support = Set.range f := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have ho := (isCompact_range f.continuous).isClosed.isOpen_compl
    have hpos := (Measure.mem_support_iff_forall y).mp hy _ (ho.mem_nhds hn)
    rw [Measure.map_apply f.continuous.measurable ho.measurableSet] at hpos
    simp at hpos
  · rintro ⟨x, rfl⟩
    apply (Measure.mem_support_iff_forall _).2
    intro U hU
    obtain ⟨V, hVU, hopen, hx⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hVU)
    rw [Measure.map_apply f.continuous.measurable hopen.measurableSet]
    exact μ.measure_pos_of_mem_nhds ((hopen.preimage f.continuous).mem_nhds hx)

/-- The canonical factor map onto the range of a code. -/
def ontoRange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : C(X, Set.range f) :=
  ⟨fun x => ⟨f x, Set.mem_range_self x⟩, f.continuous.subtype_mk _⟩

theorem ontoRange_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : Function.Surjective (ontoRange f) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Equivariance makes the target dynamics a continuous self-map on the range. -/
def rangeDynamics {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : C(X,X)) (S : C(Y,Y)) (f : C(X,Y)) (comm : Function.Semiconj f T S) :
    C(Set.range f, Set.range f) :=
  ⟨fun y => ⟨S y, by obtain ⟨x,hx⟩ := y.property; exact ⟨T x, (comm x).trans (congrArg S hx)⟩⟩,
   (S.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem semiconj_ontoRange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : C(X,X)) (S : C(Y,Y)) (f : C(X,Y)) (comm : Function.Semiconj f T S) :
    Function.Semiconj (ontoRange f) T (rangeDynamics T S f comm) :=
  fun x => Subtype.ext (comm x)

open _root_.MO85984.JoiningBound

/-- Left shift on the bilateral binary process space. -/
def bilateralShift : C(Process ℤ, Process ℤ) :=
  ⟨shift (fun i : ℤ => i + 1), continuous_pi fun i => continuous_apply (i+1)⟩

/-- A clopen atom defines a continuous binary code on a topological automorphism. -/
noncomputable def clopenCode {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (T : K ≃ₜ K) (C : Set K) (hc : IsClopen C) : C(K, Process ℤ) :=
  ⟨name (intOrbit T.toMeasurableEquiv) (bit C), continuous_clopen_name T hc⟩

theorem semiconj_clopenCode {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (T : K ≃ₜ K) (C : Set K) (hc : IsClopen C) :
    Function.Semiconj (clopenCode T C hc) T bilateralShift :=
  fun x => (shift_int_name T.toMeasurableEquiv (bit C) x).symm

/-- The ambient law of the clopen code is a stationary probability whenever its
source probability is invariant. -/
theorem clopenCode_stationary {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] (T : K ≃ₜ K) (C : Set K) (hc : IsClopen C) (μ : Measure K)
    (hμ : MeasurePreserving T μ μ) :
    MeasurePreserving bilateralShift (μ.map (clopenCode T C hc)) (μ.map (clopenCode T C hc)) := by
  let f := clopenCode T C hc
  have hp : MeasurePreserving f μ (μ.map f) := ⟨f.continuous.measurable, rfl⟩
  exact hp.of_semiconj hμ (semiconj_clopenCode T C hc) bilateralShift.continuous.measurable

end OMA.MO85984.StrictFactor

#print axioms OMA.MO85984.StrictFactor.support_map_eq_range
