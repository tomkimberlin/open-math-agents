import OneSphereCompactH1

/-! Specialize Boris Alexeev's closed six-dimensional recognition theorem to the
project's universe-polymorphic Poincaré statement. The compact small model uses
the accepted R1 reduction and its H1 proof by @timlantin. -/
namespace OMA.PoincareSix
open scoped ContinuousMap Manifold ContDiff
open Metric PoincareConjecture
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1

abbrev SixSphere := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

/-- Exact argument type of the implementation in
Wikipedia.SmoothSixDPoincare.Diffeomorphism in plby/lean-proofs. -/
def ClosedClassification : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M],
    Module.finrank ℝ E = 6 → M ≃ₕ SixSphere → Nonempty (M ≃ₘ⟮𝓘(ℝ,E), 𝓡 6⟯ SixSphere)

universe u

theorem smooth_poincare_six_of_closed_classification (h : ClosedClassification) :
    SmoothConjectureFor.{u} 6 := by
  intro M top haus chart smooth e
  have h6 : 6 ∈ SmoothTrueValues := by norm_num [SmoothTrueValues]
  have := sphere_path_connected (n := 6) (by decide)
  have := path_connected_of_homotopy_equiv e
  obtain ⟨U,hU,g,r,hr⟩ := finite_chart_homotopy_core (EuclideanSpace ℝ (Fin 6)) e
  have : CompactSpace M := compact_of_compact_open_piece U
    (compact_open_piece_from_second_countable OMA.solution h6 g r hr)
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 6)) M
  obtain ⟨N,topN,⟨f⟩⟩ := small_topological_model M
  have : T2Space N := f.isEmbedding.t2Space
  have : CompactSpace N := f.symm.compactSpace
  have : SecondCountableTopology N := f.secondCountableTopology
  obtain ⟨chartN,smoothN,⟨d⟩⟩ := transport_smooth_atlas (n := 6) f
  obtain ⟨s⟩ := h (EuclideanSpace ℝ (Fin 6)) N (by simp) (f.toHomotopyEquiv.trans e)
  exact ⟨d.symm.trans s⟩

#print axioms smooth_poincare_six_of_closed_classification

end OMA.PoincareSix
