import Mathlib

/-!
# The round conformal class on the space of null lines

The normalization of a nonzero null vector to time coordinate one identifies its line
with a unit vector. This file computes the induced tangent metric and the differential
of the normalized Lorentz action. See Michael Atiyah, *The Non-Existent Complex
6-Sphere*, arXiv:1610.09366v2, §2 note 4 and §3, for the motivating geometry.
-/

noncomputable section

namespace LightConeConformal

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lorentz (v w : E × ℝ) : ℝ := ⟪v.1, w.1⟫_ℝ - v.2 * w.2

def liftPoint (u : E) : E × ℝ := (u, 1)

def tangent (u : E) : Submodule ℝ E where
  carrier := {w | ⟪u, w⟫_ℝ = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change ⟪u, a + b⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
  smul_mem' := by intro k a ha; change ⟪u, k • a⟫_ℝ = 0; rw [real_inner_smul_right, ha, mul_zero]

def nullHyperplane (u : E) : Submodule ℝ (E × ℝ) where
  carrier := {w | ⟪u, w.1⟫_ℝ = w.2}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change ⟪u, a.1 + b.1⟫_ℝ = a.2 + b.2; rw [inner_add_right, ha, hb]
  smul_mem' := by intro k a ha; change ⟪u, k • a.1⟫_ℝ = k * a.2; rw [real_inner_smul_right, ha]

theorem mem_nullHyperplane {u : E} {w : E × ℝ} :
    w ∈ nullHyperplane u ↔ lorentz (liftPoint u) w = 0 := by
  change ⟪u, w.1⟫_ℝ = w.2 ↔ ⟪u, w.1⟫_ℝ - 1 * w.2 = 0
  rw [one_mul, sub_eq_zero]

/-- The null tangent hyperplane is the kernel of the differential of the cone equation. -/
theorem cone_equation_derivative (u : E) (v : E × ℝ) :
    HasDerivAt (fun t : ℝ => lorentz (u + t • v.1, 1 + t * v.2)
      (u + t • v.1, 1 + t * v.2)) (2 * lorentz (liftPoint u) v) 0 := by
  have hc : HasDerivAt (fun t : ℝ => u + t • v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add u
  have hd : HasDerivAt (fun t : ℝ => 1 + t * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add 1
  apply ((hc.inner ℝ hc).sub (hd.mul hd)).congr_deriv
  simp only [zero_smul, add_zero, zero_mul, lorentz, liftPoint, one_mul, mul_one]
  rw [real_inner_comm v.1 u]
  ring

def project (u : E) (v : E × ℝ) : E := v.1 - v.2 • u

theorem project_mem {u : E} (hu : ⟪u,u⟫_ℝ = 1) {v : E × ℝ} (hv : v ∈ nullHyperplane u) :
    project u v ∈ tangent u := by
  change ⟪u, v.1 - v.2 • u⟫_ℝ = 0
  change ⟪u, v.1⟫_ℝ = v.2 at hv
  rw [inner_sub_right, real_inner_smul_right, hv, hu, mul_one, sub_self]

theorem inner_project {u : E} (hu : ⟪u,u⟫_ℝ = 1) {v w : E × ℝ}
    (hv : v ∈ nullHyperplane u) (hw : w ∈ nullHyperplane u) :
    ⟪project u v, project u w⟫_ℝ = lorentz v w := by
  change ⟪u, v.1⟫_ℝ = v.2 at hv
  change ⟪u, w.1⟫_ℝ = w.2 at hw
  have hv' : ⟪v.1,u⟫_ℝ = v.2 := (real_inner_comm _ _).trans hv
  simp only [project, lorentz, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hv', hw, hu]
  ring

def projectLinear {u : E} (hu : ⟪u,u⟫_ℝ = 1) : nullHyperplane u →ₗ[ℝ] tangent u where
  toFun v := ⟨project u v, project_mem hu v.property⟩
  map_add' v w := by
    apply Subtype.ext
    change (v.val.1 + w.val.1) - (v.val.2 + w.val.2) • u =
      (v.val.1 - v.val.2 • u) + (w.val.1 - w.val.2 • u)
    rw [add_smul]
    abel
  map_smul' k v := by
    apply Subtype.ext
    change k • v.val.1 - (k * v.val.2) • u = k • (v.val.1 - v.val.2 • u)
    rw [smul_sub, mul_smul]

theorem project_surjective {u : E} (hu : ⟪u,u⟫_ℝ = 1) :
    Function.Surjective (projectLinear hu) := by
  intro w
  refine ⟨⟨(w.val, 0), w.property⟩, Subtype.ext ?_⟩
  change w.val - (0 : ℝ) • u = w.val
  simp

theorem mem_ker_iff_radial {u : E} (hu : ⟪u,u⟫_ℝ = 1) (v : nullHyperplane u) :
    v ∈ LinearMap.ker (projectLinear hu) ↔ ∃ r : ℝ, v.val = r • liftPoint u := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv
    have h : v.val.1 - v.val.2 • u = 0 := congrArg Subtype.val hv
    exact ⟨v.val.2, Prod.ext (sub_eq_zero.mp h) (by simp [liftPoint])⟩
  · rintro ⟨r,hr⟩
    apply Subtype.ext
    change project u v.val = 0
    rw [hr]
    simp [project, liftPoint]

/-- The quotient of the null tangent hyperplane by the radial line. -/
abbrev quotientTangent {u : E} (hu : ⟪u,u⟫_ℝ = 1) :=
  nullHyperplane u ⧸ LinearMap.ker (projectLinear hu)

def roundEquiv {u : E} (hu : ⟪u,u⟫_ℝ = 1) : quotientTangent hu ≃ₗ[ℝ] tangent u :=
  (projectLinear hu).quotKerEquivOfSurjective (project_surjective hu)

def quotientMetric {u : E} (hu : ⟪u,u⟫_ℝ = 1) (x y : quotientTangent hu) : ℝ :=
  ⟪(roundEquiv hu x).val, (roundEquiv hu y).val⟫_ℝ

theorem quotientMetric_representatives {u : E} (hu : ⟪u,u⟫_ℝ = 1)
    (v w : nullHyperplane u) :
    quotientMetric hu (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = lorentz v.val w.val := by
  change ⟪project u v.val, project u w.val⟫_ℝ = lorentz v.val w.val
  exact inner_project hu v.property w.property

theorem quotientMetric_pos {u : E} (hu : ⟪u,u⟫_ℝ = 1) {x : quotientTangent hu} (hx : x ≠ 0) :
    0 < quotientMetric hu x x := by
  apply real_inner_self_pos.mpr
  intro h
  apply hx
  apply (roundEquiv hu).injective
  rw [map_zero]
  exact Subtype.ext h

/-- The derivative of the section u ↦ ρ(u)(u,1) along a curve. -/
theorem section_derivative {c : ℝ → E} {ρ : ℝ → ℝ} {s dρ : ℝ} {v : E}
    (hc : HasDerivAt c v s) (hρ : HasDerivAt ρ dρ s) :
    HasDerivAt (fun t => (ρ t • c t, ρ t)) (ρ s • v + dρ • c s, dρ) s := by
  exact (hρ.smul hc).prodMk hρ

theorem section_metric {u v w : E} (hu : ⟪u,u⟫_ℝ = 1)
    (hv : v ∈ tangent u) (hw : w ∈ tangent u) (ρ dρv dρw : ℝ) :
    lorentz (ρ • v + dρv • u, dρv) (ρ • w + dρw • u, dρw) = ρ ^ 2 * ⟪v,w⟫_ℝ := by
  change ⟪u,v⟫_ℝ = 0 at hv
  change ⟪u,w⟫_ℝ = 0 at hw
  have hv' : ⟪v,u⟫_ℝ = 0 := (real_inner_comm _ _).trans hv
  simp only [lorentz, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hv', hw, hu]
  ring

section LorentzAction

variable (A : (E × ℝ) ≃L[ℝ] (E × ℝ))

def normalize (z : E × ℝ) : E := z.2⁻¹ • z.1

def action (u : E) : E := normalize (A (liftPoint u))

def time (u : E) : ℝ := (A (liftPoint u)).2

/-- The differential of a normalized Lorentz transformation in the direction v. -/
def actionDeriv (u v : E) : E :=
  (time A u)⁻¹ • project (action A u) (A (v, 0))

def PreservesLorentz := ∀ v w : E × ℝ, lorentz (A v) (A w) = lorentz v w

theorem time_ne_zero (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) :
    time A u ≠ 0 := by
  intro ht
  have hz := hA (liftPoint u) (liftPoint u)
  change ⟪(A (liftPoint u)).1, (A (liftPoint u)).1⟫_ℝ - time A u * time A u =
    ⟪u,u⟫_ℝ - 1 * 1 at hz
  rw [ht, hu] at hz
  have hi : ⟪(A (liftPoint u)).1, (A (liftPoint u)).1⟫_ℝ = 0 := by linarith
  have hv : (A (liftPoint u)).1 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hi
  have h : A (liftPoint u) = 0 := Prod.ext hv ht
  have he : liftPoint u = 0 := A.injective (h.trans A.map_zero.symm)
  have : (1 : ℝ) = 0 := congrArg Prod.snd he
  norm_num at this

theorem unit_action (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) :
    ⟪action A u, action A u⟫_ℝ = 1 := by
  have h := hA (liftPoint u) (liftPoint u)
  have ht := time_ne_zero A hA hu
  change ⟪(A (liftPoint u)).1, (A (liftPoint u)).1⟫_ℝ - time A u * time A u =
    ⟪u,u⟫_ℝ - 1 * 1 at h
  rw [hu] at h
  have hs : ⟪(A (liftPoint u)).1, (A (liftPoint u)).1⟫_ℝ = time A u * time A u := by linarith
  change ⟪(time A u)⁻¹ • _, (time A u)⁻¹ • _⟫_ℝ = 1
  rw [real_inner_smul_left, real_inner_smul_right, hs]
  field_simp

theorem action_mem_hyperplane (hA : PreservesLorentz A) {u v : E} (hu : ⟪u,u⟫_ℝ = 1)
    (hv : v ∈ tangent u) : A (v,0) ∈ nullHyperplane (action A u) := by
  have ht := time_ne_zero A hA hu
  have h := hA (liftPoint u) (v,0)
  change ⟪u,v⟫_ℝ = 0 at hv
  change ⟪(A (liftPoint u)).1,(A (v,0)).1⟫_ℝ - time A u * (A (v,0)).2 =
    ⟪u,v⟫_ℝ - 1 * 0 at h
  rw [hv] at h
  change ⟪(time A u)⁻¹ • _, (A (v,0)).1⟫_ℝ = (A (v,0)).2
  rw [real_inner_smul_left]
  field_simp
  linarith

theorem actionDeriv_tangent (hA : PreservesLorentz A) {u v : E} (hu : ⟪u,u⟫_ℝ = 1)
    (hv : v ∈ tangent u) : actionDeriv A u v ∈ tangent (action A u) :=
  (tangent _).smul_mem _ (project_mem (unit_action A hA hu) (action_mem_hyperplane A hA hu hv))

theorem actionDeriv_conformal (hA : PreservesLorentz A) {u v w : E} (hu : ⟪u,u⟫_ℝ = 1)
    (hv : v ∈ tangent u) (hw : w ∈ tangent u) :
    ⟪actionDeriv A u v, actionDeriv A u w⟫_ℝ = (time A u)⁻¹ ^ 2 * ⟪v,w⟫_ℝ := by
  simp only [actionDeriv, real_inner_smul_left, real_inner_smul_right]
  rw [inner_project (unit_action A hA hu) (action_mem_hyperplane A hA hu hv)
    (action_mem_hyperplane A hA hu hw), hA]
  simp [lorentz, pow_two, mul_assoc]

/-- The formula above differentiates the actual normalized action, along any
differentiable curve through the unit sphere (the ambient extension also works). -/
theorem action_hasDerivAt (hA : PreservesLorentz A) {c : ℝ → E} {s : ℝ} {v : E}
    (hc : HasDerivAt c v s) (hu : ⟪c s,c s⟫_ℝ = 1) :
    HasDerivAt (fun t => action A (c t)) (actionDeriv A (c s) v) s := by
  have hcv : HasDerivAt (fun t => liftPoint (c t)) (v,0) s := hc.prodMk (hasDerivAt_const _ 1)
  have h := A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hcv
  have hy := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hx := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hi := hy.inv (time_ne_zero A hA hu)
  have hfull := hi.smul hx
  apply hfull.congr_deriv
  change (time A (c s))⁻¹ • (A (v,0)).1 +
    (-(A (v,0)).2 / (time A (c s)) ^ 2) • (A (liftPoint (c s))).1 =
    (time A (c s))⁻¹ • ((A (v,0)).1 - (A (v,0)).2 • ((time A (c s))⁻¹ • (A (liftPoint (c s))).1))
  rw [smul_sub, ← mul_smul, ← mul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem preserves_symm (hA : PreservesLorentz A) : PreservesLorentz A.symm := by
  intro v w
  simpa using (hA (A.symm v) (A.symm w)).symm

theorem lift_action (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) :
    liftPoint (action A u) = (time A u)⁻¹ • A (liftPoint u) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (1 : ℝ) = (time A u)⁻¹ * time A u
  exact (inv_mul_cancel₀ (time_ne_zero A hA hu)).symm

theorem action_left_inv (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) :
    action A.symm (action A u) = u := by
  change normalize (A.symm (liftPoint (action A u))) = u
  rw [lift_action A hA hu, map_smul, A.symm_apply_apply]
  simp [normalize, liftPoint, smul_smul, time_ne_zero A hA hu]

open Metric Module
open scoped Manifold ContDiff

theorem mem_unit_sphere_iff (u : E) : u ∈ sphere (0 : E) 1 ↔ ⟪u,u⟫_ℝ = 1 := by
  rw [mem_sphere_zero_iff_norm, real_inner_self_eq_norm_sq]
  constructor
  · rintro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg u]

def sphereAction (hA : PreservesLorentz A) (u : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨action A u.val, (mem_unit_sphere_iff _).mpr (unit_action A hA ((mem_unit_sphere_iff _).mp u.property))⟩

theorem action_contDiffAt (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) {m : ℕ∞ω} :
    ContDiffAt ℝ m (action A) u := by
  have hg : ContDiff ℝ m (fun x : E => A (liftPoint x)) :=
    A.contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact (hg.snd.contDiffAt.inv (time_ne_zero A hA hu)).smul hg.fst.contDiffAt

theorem sphereAction_contMDiff (hA : PreservesLorentz A) {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] {m : ℕ∞ω} :
    ContMDiff (𝓡 n) (𝓡 n) m (sphereAction A hA) := by
  apply ContMDiff.codRestrict_sphere
  intro x
  exact ((action_contDiffAt A hA ((mem_unit_sphere_iff _).mp x.property)).contMDiffAt).comp x
    (contMDiff_coe_sphere x)

/-- The normalized Lorentz group action on the standard smooth sphere, analytic in both directions. -/
def sphereDiffeomorph (hA : PreservesLorentz A) (n : ℕ) [Fact (finrank ℝ E = n + 1)] :
    sphere (0 : E) 1 ≃ₘ^ω⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1 where
  toFun := sphereAction A hA
  invFun := sphereAction A.symm (preserves_symm A hA)
  left_inv u := Subtype.ext (action_left_inv A hA ((mem_unit_sphere_iff _).mp u.property))
  right_inv u := Subtype.ext (action_left_inv A.symm (preserves_symm A hA)
    ((mem_unit_sphere_iff _).mp u.property))
  contMDiff_toFun := sphereAction_contMDiff A hA
  contMDiff_invFun := sphereAction_contMDiff A.symm (preserves_symm A hA)

theorem fderiv_action_apply (hA : PreservesLorentz A) {u : E} (hu : ⟪u,u⟫_ℝ = 1) (v : E) :
    fderiv ℝ (action A) u v = actionDeriv A u v := by
  let c : ℝ → E := fun s => u + s • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hc0 : c 0 = u := by simp [c]
  have had := action_hasDerivAt A hA hc (hc0 ▸ hu)
  have hd := (action_contDiffAt A hA (m := 1) hu).differentiableAt one_ne_zero
  have hf := (hc0 ▸ hd.hasFDerivAt : HasFDerivAt (action A) (fderiv ℝ (action A) u) (c 0))
  simpa [hc0] using (hf.comp_hasDerivAt 0 hc).unique had

/-- The tangent inclusion used for the round metric on the standard sphere. -/
abbrev tangentInclusion {n : ℕ} [Fact (finrank ℝ E = n + 1)] (u : sphere (0 : E) 1) :
    TangentSpace (𝓡 n) u →L[ℝ] E :=
  mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) u

theorem tangentInclusion_range {n : ℕ} [Fact (finrank ℝ E = n + 1)] (u : sphere (0 : E) 1) :
    (tangentInclusion (n := n) u).range = tangent u.val := by
  rw [tangentInclusion, range_mvfderiv_subtypeVal]
  ext w
  exact Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tangentInclusion_action {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hA : PreservesLorentz A)
    (u : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) u) :
    tangentInclusion (sphereAction A hA u) (mfderiv (𝓡 n) (𝓡 n) (sphereAction A hA) u v) =
      actionDeriv A u.val (tangentInclusion u v) := by
  have hu := (mem_unit_sphere_iff _).mp u.property
  have hs := (sphereAction_contMDiff A hA (n := n) (m := 1) u).mdifferentiableAt one_ne_zero
  have hi := (contMDiff_coe_sphere (m := 1) (n := n) (sphereAction A hA u)).mdifferentiableAt one_ne_zero
  have hi' := (contMDiff_coe_sphere (m := 1) (n := n) u).mdifferentiableAt one_ne_zero
  have ha := (action_contDiffAt A hA (m := 1) hu).contMDiffAt.mdifferentiableAt one_ne_zero
  rw [← fderiv_action_apply A hA hu]
  change mfderiv (𝓡 n) 𝓘(ℝ, E) Subtype.val (sphereAction A hA u) _ = _
  rw [← mfderiv_comp_apply u hi hs v, ← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply u ha hi' v

/-- The manifold derivative rescales the induced round metric. -/
theorem round_conformal {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hA : PreservesLorentz A)
    (u : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) u) :
    ⟪tangentInclusion (sphereAction A hA u) (mfderiv (𝓡 n) (𝓡 n) (sphereAction A hA) u v),
      tangentInclusion (sphereAction A hA u) (mfderiv (𝓡 n) (𝓡 n) (sphereAction A hA) u w)⟫_ℝ =
      (time A u.val)⁻¹ ^ 2 * ⟪tangentInclusion u v, tangentInclusion u w⟫_ℝ := by
  rw [tangentInclusion_action, tangentInclusion_action]
  apply actionDeriv_conformal A hA ((mem_unit_sphere_iff _).mp u.property)
  · rw [← tangentInclusion_range (n := n) u]
    exact ⟨v, rfl⟩
  · rw [← tangentInclusion_range (n := n) u]
    exact ⟨w, rfl⟩

end LorentzAction

end LightConeConformal
