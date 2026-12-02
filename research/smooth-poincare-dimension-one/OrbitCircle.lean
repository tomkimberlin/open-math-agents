import CircleDescent
import OrbitPeriods

/-! # A real action with regular orbits identifies a compact one-manifold with the circle -/

open Manifold
open scoped ContDiff Real

namespace PoincareOne

/-- Rescale time so that one full turn of a periodic orbit takes exactly 2π. -/
theorem standard_sphere_of_cyclic_orbit {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [AddAction ℝ M] (x : M)
    (hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => t +ᵥ x))
    (hs : Function.Surjective (fun t : ℝ => t +ᵥ x))
    {T : ℝ} (hT : 0 < T) (hstab : AddAction.stabilizer ℝ x = AddSubgroup.zmultiples T) :
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) M PoincareCircle.StandardCircle ∞) := by
  let c : ℝ := T / (2 * π)
  have hc : 0 < c := div_pos hT (by positivity)
  let scale := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  let orbit : ℝ → M := fun t => t +ᵥ x
  apply PoincareCircle.standard_sphere_of_periodic_parametrization (p := orbit ∘ scale)
  · exact fun t => (scale.toDiffeomorph.isLocalDiffeomorph t).comp (𝓡 1) M (hl (scale t))
  · exact hs.comp scale.surjective
  · intro t s
    change (t * c) +ᵥ x = (s * c) +ᵥ x ↔ _
    rw [← sub_mem_stabilizer_iff x, hstab, AddSubgroup.mem_zmultiples_iff]
    have hTc : (2 * π) * c = T := by
      dsimp [c]
      field_simp
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, ← hTc] at hk
      apply mul_right_cancel₀ hc.ne'
      linarith only [hk]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, ← hTc, hk]
      ring

/-- Each orbit of a locally diffeomorphic real action gives a smooth circle
parametrization of a compact, preconnected one-manifold. -/
theorem standard_sphere_of_regular_real_action {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [AddAction ℝ M]
    [CompactSpace M] [PreconnectedSpace M] (x : M)
    (h : ∀ y : M, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => t +ᵥ y)) :
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) M PoincareCircle.StandardCircle ∞) := by
  obtain ⟨T, hT, hstab⟩ := exists_pos_period (fun y => (h y).isLocalHomeomorph) x
  exact standard_sphere_of_cyclic_orbit x (h x)
    (surjective_vadd_of_open (fun y => (h y).isOpenMap) x) hT hstab

end PoincareOne

#print axioms PoincareOne.standard_sphere_of_regular_real_action
