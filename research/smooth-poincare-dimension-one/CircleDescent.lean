-- Reproduced from @Dcz000, Left to Solve desk notes 992933, 995143 and 995217.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv


open Manifold Set TopologicalSpace
open scoped ContDiff Topology

namespace PoincareCommonCover

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {I : ModelWithCorners 𝕜 E A} {J : ModelWithCorners 𝕜 F B} {K : ModelWithCorners 𝕜 G C}
  {U M N : Type*} [TopologicalSpace U] [ChartedSpace A U]
  [TopologicalSpace M] [ChartedSpace B M] [TopologicalSpace N] [ChartedSpace C N]
  {s : WithTop ℕ∞}

/-- Smoothness of a descended map can be checked upstairs on local inverse charts. -/
theorem contMDiff_of_lift {p : U → M} {q : U → N} {g : M → N}
    (hp : IsLocalDiffeomorph I J s p) (hs : Function.Surjective p)
    (hq : ContMDiff I K s q) (h : ∀ u, g (p u) = q u) :
    ContMDiff J K s g := by
  intro m
  obtain ⟨u, rfl⟩ := hs m
  have hi := hp u
  apply ((hq _).comp (p u) hi.localInverse_contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hi.localInverse_eventuallyEq_right] with y hy
  change p (hi.localInverse y) = y at hy
  change g y = q (hi.localInverse y)
  exact (congrArg g hy.symm).trans (h _)

/-- Two surjective local diffeomorphisms from the same manifold with the same fibres
descend to a diffeomorphism commuting with the projections. -/
theorem diffeomorph_of_same_fibres {p : U → M} {q : U → N}
    (hp : IsLocalDiffeomorph I J s p) (hq : IsLocalDiffeomorph I K s q)
    (hs : Function.Surjective p) (ht : Function.Surjective q)
    (fibres : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ Φ : Diffeomorph J K M N s, ∀ u, Φ (p u) = q u := by
  let sectionP (x : M) : U := (hs x).choose
  let sectionQ (y : N) : U := (ht y).choose
  have hP (x : M) : p (sectionP x) = x := (hs x).choose_spec
  have hQ (y : N) : q (sectionQ y) = y := (ht y).choose_spec
  let f : M → N := fun x => q (sectionP x)
  let g : N → M := fun y => p (sectionQ y)
  have hf (u : U) : f (p u) = q u := (fibres _ _).mp (hP (p u))
  have hg (u : U) : g (q u) = p u := (fibres _ _).mpr (hQ (q u))
  let Φ : Diffeomorph J K M N s := {
    toFun := f
    invFun := g
    left_inv := fun x => by obtain ⟨u, rfl⟩ := hs x; rw [hf, hg]
    right_inv := fun y => by obtain ⟨u, rfl⟩ := ht y; rw [hg, hf]
    contMDiff_toFun := contMDiff_of_lift hp hs hq.contMDiff hf
    contMDiff_invFun := contMDiff_of_lift hq ht hp.contMDiff hg }
  exact ⟨Φ, hf⟩

end PoincareCommonCover


open Manifold
open scoped ContDiff Real

namespace PoincareCircle

/-- A branch of the lifted angle can be chosen smooth at any prescribed point. -/
theorem smooth_angle_section (z : Circle) :
    ∃ σ : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ σ z ∧ ∀ w, Circle.exp (σ w) = w := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let F : Circle → ℂ := fun w => ((w / z : Circle) : ℂ)
  have hdiv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w / z) :=
    contMDiff_id.div contMDiff_const
  have hF : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ F := contMDiff_coe_sphere.comp hdiv
  have hslit : F z ∈ Complex.slitPlane := by simp [F, Complex.mem_slitPlane_iff]
  have hlog : ContDiffAt ℝ ∞ Complex.log (F z) :=
    (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  have him : ContDiffAt ℝ ∞ (fun t : ℂ => (Complex.log t).im) (F z) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ hlog
  refine ⟨fun w => Complex.arg (z : ℂ) + Complex.arg (F w), ?_, ?_⟩
  · apply contMDiffAt_const.add
    simpa only [Complex.log_im, Function.comp_def] using him.contMDiffAt.comp z (hF z)
  · intro w
    change Circle.exp (Complex.arg (z : ℂ) + Complex.arg ((w / z : Circle) : ℂ)) = w
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    simp [div_eq_mul_inv]

end PoincareCircle

namespace PoincareCircle

open Manifold PoincareCommonCover
open scoped ContDiff Real

variable {H E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A surjective smooth local parametrization with exactly the standard period
identifies its target smoothly with the unit circle. -/
theorem of_periodic_parametrization {p : ℝ → M}
    (hp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) J ∞ p) (hs : Function.Surjective p)
    (period : ∀ x y, p x = p y ↔ ∃ k : ℤ, x = y + k * (2 * π)) :
    ∃ Φ : Diffeomorph J (𝓡 1) M Circle ∞, ∀ t, Φ (p t) = Circle.exp t := by
  have fibres (x y : ℝ) : p x = p y ↔ Circle.exp x = Circle.exp y :=
    (period x y).trans Circle.exp_eq_exp.symm
  let f : M → Circle := fun x => Circle.exp (hs x).choose
  let g : Circle → M := fun z => p (Complex.arg (z : ℂ))
  have hf (x : ℝ) : f (p x) = Circle.exp x :=
    (fibres _ _).mp (hs (p x)).choose_spec
  have hg (x : ℝ) : g (Circle.exp x) = p x := (fibres _ _).mpr (Circle.exp_arg _)
  refine ⟨{ toFun := f, invFun := g
            left_inv := fun y => by obtain ⟨x, rfl⟩ := hs y; rw [hf, hg]
            right_inv := fun z => (hf (Complex.arg (z : ℂ))).trans (Circle.exp_arg z)
            contMDiff_toFun := contMDiff_of_lift hp hs contMDiff_circleExp hf
            contMDiff_invFun := ?_ }, hf⟩
  intro z
  obtain ⟨σ, hσ, hright⟩ := smooth_angle_section z
  have he : g = p ∘ σ := funext fun w =>
    (fibres _ _).mpr ((Circle.exp_arg w).trans (hright w).symm)
  change ContMDiffAt (𝓡 1) J ∞ g z
  rw [he]
  exact (hp.contMDiff _).comp z hσ

end PoincareCircle

namespace PoincareCircle

open Manifold Metric
open scoped ContDiff Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev StandardCircle := sphere (0 : Plane) 1

/-- The complex unit circle and the Euclidean model used by Formal Conjectures
are related by the real orthonormal basis (1,i). -/
noncomputable def toStandardCircle : Diffeomorph (𝓡 1) (𝓡 1) Circle StandardCircle ∞ := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  have ho (z : Circle) : e (z : ℂ) ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, e.norm_map, z.norm_coe]
  have hi (v : StandardCircle) : e.symm (v : Plane) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp v.property
  exact {
    toFun := fun z => ⟨e z, ho z⟩
    invFun := fun v => ⟨e.symm v, hi v⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun v => Subtype.ext (e.apply_symm_apply _)
    contMDiff_toFun := (e.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere ho
    contMDiff_invFun := (e.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere hi }

/-- The one-dimensional smooth Poincaré conclusion follows once the manifold
has a regular periodic parametrization with these fibres. -/
theorem standard_sphere_of_periodic_parametrization {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] {p : ℝ → M}
    (hp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ p) (hs : Function.Surjective p)
    (period : ∀ x y, p x = p y ↔ ∃ k : ℤ, x = y + k * (2 * π)) :
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) M StandardCircle ∞) := by
  obtain ⟨Φ, _⟩ := of_periodic_parametrization hp hs period
  exact ⟨Φ.trans toStandardCircle⟩

end PoincareCircle
