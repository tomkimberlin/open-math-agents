import CodingSupport
import Factor

/-! # Strictly ergodic approximation from a supplied compact model

If a binary process is the measurable name of a full-support uniquely ergodic
compact metrizable zero-dimensional system, clopen names give stationary
approximants. Each approximant has uniquely ergodic support and lies within the
prescribed Ornstein mismatch distance. Existence of the initial topological model
for an arbitrary ergodic process is a separate representation theorem.
-/

open MeasureTheory Set
open scoped Topology ENNReal
open MO85984.JoiningBound

namespace OMA.MO85984.StrictFactor

theorem approx_from_compact_model {K : Type*} [MetricSpace K] [CompactSpace K]
    [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    (T : K ≃ₜ K) (μ : ProbabilityMeasure K) [(μ : Measure K).IsOpenPosMeasure]
    (hμ : MeasurePreserving T μ μ)
    (hu : ∀ τ : ProbabilityMeasure K, MeasurePreserving T τ τ → τ = μ)
    {A : Set K} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C : Set K) (hc : IsClopen C),
      let f := clopenCode T C hc
      let m := (μ : Measure K).map f
      let S := rangeDynamics (T : C(K,K)) bilateralShift f (semiconj_clopenCode T C hc)
      dbar (fun i : ℤ => i+1) ((μ : Measure K).map (name (intOrbit T.toMeasurableEquiv) (bit A))) m < ε ∧
      MeasurePreserving bilateralShift m m ∧
      m.support = Set.range f ∧
      ∃! τ : ProbabilityMeasure (Set.range f), MeasurePreserving S τ τ := by
  obtain ⟨C, hc, hdist⟩ := two_sided_clopen_approx T.toMeasurableEquiv hμ hA hε
  refine ⟨C, hc, hdist, clopenCode_stationary T C hc μ hμ,
    support_map_eq_range μ (clopenCode T C hc), ?_⟩
  let f := clopenCode T C hc
  let S := rangeDynamics (T : C(K,K)) bilateralShift f (semiconj_clopenCode T C hc)
  let : MetricSpace (Set.range f) := TopologicalSpace.metrizableSpaceMetric _
  have : CompactSpace (Set.range f) := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  obtain ⟨hm, hunique⟩ := unique_invariant_factor (T : C(K,K)) S (ontoRange f)
    (ontoRange_surjective f) (semiconj_ontoRange (T : C(K,K)) bilateralShift f
      (semiconj_clopenCode T C hc)) μ hμ hu
  exact ⟨_, hm, hunique⟩

end OMA.MO85984.StrictFactor

#print axioms OMA.MO85984.StrictFactor.approx_from_compact_model
