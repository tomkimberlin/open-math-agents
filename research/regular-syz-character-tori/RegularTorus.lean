import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The character torus of a smooth SYZ fibre

When an integral basis identifies the first homology of a regular torus fibre with
`ℤⁿ`, its rank-one unitary local-system coordinates are characters of this lattice.
We use the additive presentation `ℝ/ℤ` of the unit circle, with its quotient topology.
The character group has the compact-open topology from Mathlib.

Sources: A. Strominger, S.-T. Yau and E. Zaslow, *Mirror Symmetry is T-Duality*
(1996), https://arxiv.org/abs/hep-th/9606040; D. Auroux, *Mirror Symmetry*,
lecture 21, section 1 (2009), https://ocw.mit.edu/courses/18-969-topics-in-geometry-mirror-symmetry-spring-2009/.
Lean formalization: @tomkimberlin.
-/

namespace SYZRegularTorus

noncomputable section

abbrev Lattice (n : ℕ) := Fin n → ℤ
abbrev Torus (n : ℕ) := Fin n → UnitAddCircle
abbrev Character (n : ℕ) := Lattice n →ₜ+ UnitAddCircle

/-- The holonomy character with prescribed values on the coordinate loops. -/
def holonomy {n : ℕ} (u : Torus n) : Character n where
  toAddMonoidHom := ((Pi.basisFun ℤ (Fin n)).constr ℤ u).toAddMonoidHom
  continuous_toFun := continuous_of_discreteTopology

theorem holonomy_apply {n : ℕ} (u : Torus n) (v : Lattice n) :
    holonomy u v = ∑ i, v i • u i := by
  change ((Pi.basisFun ℤ (Fin n)).constr ℤ u) v = _
  simp [Module.Basis.constr_apply_fintype]

@[simp] theorem holonomy_basis {n : ℕ} (u : Torus n) (i : Fin n) :
    holonomy u (Pi.basisFun ℤ (Fin n) i) = u i :=
  (Pi.basisFun ℤ (Fin n)).constr_basis ℤ u i

/-- Evaluation on a coordinate basis identifies a character with its holonomies. -/
def coordinates (n : ℕ) : Character n ≃+ Torus n where
  toFun χ i := χ (Pi.basisFun ℤ (Fin n) i)
  invFun := holonomy
  left_inv χ := by
    have h := (Pi.basisFun ℤ (Fin n)).constr_self ℤ χ.toAddMonoidHom.toIntLinearMap
    exact DFunLike.ext _ _ (fun v ↦ DFunLike.congr_fun h v)
  right_inv u := funext (holonomy_basis u)
  map_add' _ _ := rfl

/-- The coordinate isomorphism respects the compact-open and product topologies. -/
def characterTorus (n : ℕ) : Character n ≃ₜ+ Torus n := by
  have hc : Continuous (coordinates n) :=
    continuous_pi fun i ↦ continuous_eval_const (Pi.basisFun ℤ (Fin n) i)
  exact { coordinates n, hc.homeoOfEquivCompactToT2 with }

private def continuousLatticeMap {n m : ℕ} (a : Lattice n →ₗ[ℤ] Lattice m) :
    Lattice n →ₜ+ Lattice m where
  toAddMonoidHom := a.toAddMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- Covariant transport of circle-valued characters is precomposition by inverse lattice transport. -/
def transport {n m : ℕ} (a : Lattice n ≃ₗ[ℤ] Lattice m) : Character n ≃ₜ+ Character m where
  toFun χ := χ.comp (continuousLatticeMap a.symm.toLinearMap)
  invFun ψ := ψ.comp (continuousLatticeMap a.toLinearMap)
  left_inv χ := DFunLike.ext _ _ fun v ↦ congrArg χ (a.symm_apply_apply v)
  right_inv ψ := DFunLike.ext _ _ fun w ↦ congrArg ψ (a.apply_symm_apply w)
  map_add' _ _ := rfl
  continuous_toFun := (continuousLatticeMap a.symm.toLinearMap).continuous_comp_left
  continuous_invFun := (continuousLatticeMap a.toLinearMap).continuous_comp_left

/-- Simultaneous transport of a character and a loop preserves their holonomy pairing. -/
@[simp] theorem transport_pairing {n m : ℕ} (a : Lattice n ≃ₗ[ℤ] Lattice m)
    (χ : Character n) (v : Lattice n) : transport a χ (a v) = χ v :=
  congrArg χ (a.symm_apply_apply v)

/-- Dual chart transition between coordinate tori. -/
def dualTransition {n m : ℕ} (a : Lattice n ≃ₗ[ℤ] Lattice m) : Torus n ≃ₜ+ Torus m :=
  ((characterTorus n).symm.trans (transport a)).trans (characterTorus m)

/-- With column vectors for lattice transport, the dual torus uses its inverse transpose. -/
theorem dualTransition_apply {n m : ℕ} (a : Lattice n ≃ₗ[ℤ] Lattice m)
    (u : Torus n) (i : Fin m) :
    dualTransition a u i = ∑ j, a.symm.toLinearMap.toMatrix' j i • u j := by
  change holonomy u (a.symm (Pi.basisFun ℤ (Fin m) i)) = _
  simp only [holonomy_apply, Pi.basisFun_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]

/-- Dualizing transitions preserves their order of composition on triple chart overlaps. -/
theorem dualTransition_trans {l m n : ℕ}
    (a : Lattice l ≃ₗ[ℤ] Lattice m) (b : Lattice m ≃ₗ[ℤ] Lattice n) :
    dualTransition (a.trans b) = (dualTransition a).trans (dualTransition b) := by
  ext u i
  change ((transport (a.trans b)) ((characterTorus l).symm u)) (Pi.basisFun ℤ (Fin n) i) =
    (transport b ((characterTorus m).symm ((characterTorus m)
      (transport a ((characterTorus l).symm u))))) (Pi.basisFun ℤ (Fin n) i)
  rw [ContinuousAddEquiv.symm_apply_apply]
  rfl

@[simp] theorem dualTransition_refl (n : ℕ) :
    dualTransition (LinearEquiv.refl ℤ (Lattice n)) = ContinuousAddEquiv.refl (Torus n) := by
  ext u i
  change holonomy u (Pi.basisFun ℤ (Fin n) i) = u i
  exact holonomy_basis u i

open Filter Topology Set

variable {ι B : Type*} [TopologicalSpace B] {n : ℕ}

/-- An integral lattice bundle given by a topological bundle atlas whose transition
functions on overlaps are integral linear isomorphisms. Values outside the chart overlap
play no role. -/
structure IntegralAtlas (Z : FiberBundleCore ι B (Lattice n)) where
  change : ι → ι → B → Lattice n ≃ₗ[ℤ] Lattice n
  agrees : ∀ i j x, x ∈ Z.baseSet i ∩ Z.baseSet j →
    ∀ v, change i j x v = Z.coordChange i j x v

namespace IntegralAtlas

variable {Z : FiberBundleCore ι B (Lattice n)} (L : IntegralAtlas Z)

/-- Local constancy of the entire integral transition follows from continuity on
the lattice bundle overlap, by testing finitely many generators in the discrete lattice. -/
theorem change_locally_constant (i j : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    ∀ᶠ y in 𝓝 x, L.change i j y = L.change i j x := by
  have hopen := (Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)
  have hb (v : Lattice n) : ∀ᶠ y in 𝓝 x, L.change i j y v = L.change i j x v := by
    have hprod : (Z.baseSet i ∩ Z.baseSet j) ×ˢ (univ : Set (Lattice n)) ∈ 𝓝 (x, v) :=
      (hopen.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩
    have hc : ContinuousAt (fun y ↦ Z.coordChange i j y v) x :=
      ((Z.continuousOn_coordChange i j).continuousAt hprod).comp
        (f := fun y : B ↦ (y, v)) (continuousAt_id.prodMk continuousAt_const)
    have hpoint : ({Z.coordChange i j x v} : Set (Lattice n)) ∈ 𝓝 (Z.coordChange i j x v) :=
      (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
    filter_upwards [hc.tendsto hpoint, hopen.mem_nhds hx] with y hy hyMem
    exact (L.agrees i j y hyMem v).trans (hy.trans (L.agrees i j x hx v).symm)
  have h := Filter.eventually_all.mpr (fun k : Fin n ↦ hb (Pi.basisFun ℤ (Fin n) k))
  filter_upwards [h] with y hy
  exact LinearEquiv.toLinearMap_injective ((Pi.basisFun ℤ (Fin n)).ext hy)

/-- The dual torus bundle on the same base and cover. Its transition maps are the
inverse-transpose maps on holonomies. -/
def dualBundle : FiberBundleCore ι B (Torus n) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := dualTransition (L.change i j x)
  coordChange_self i x hx u := by
    have h : L.change i i x = LinearEquiv.refl ℤ (Lattice n) := by
      apply LinearEquiv.ext
      intro v
      exact (L.agrees i i x ⟨hx, hx⟩ v).trans (Z.coordChange_self i x hx v)
    rw [h, dualTransition_refl]
    rfl
  continuousOn_coordChange i j p hp := by
    apply ContinuousAt.continuousWithinAt
    apply ((dualTransition (L.change i j p.1)).continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually
      (L.change_locally_constant i j p.1 hp.1)] with q hq
    exact congrArg (fun a ↦ dualTransition a q.2) hq
  coordChange_comp i j k x hx u := by
    have h : (L.change i j x).trans (L.change j k x) = L.change i k x := by
      apply LinearEquiv.ext
      intro v
      change L.change j k x (L.change i j x v) = L.change i k x v
      rw [L.agrees j k x ⟨hx.1.2, hx.2⟩, L.agrees i j x hx.1 v, L.agrees i k x ⟨hx.1.1, hx.2⟩]
      exact Z.coordChange_comp i j k x hx v
    exact congrArg (fun e ↦ e u) ((dualTransition_trans _ _).symm.trans (congrArg dualTransition h))

/-- Each overlap preserves the value of the character on the corresponding lattice element. -/
theorem coordChange_pairing (i j : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j)
    (v : Lattice n) (u : Torus n) :
    holonomy (L.dualBundle.coordChange i j x u) (Z.coordChange i j x v) = holonomy u v := by
  rw [← L.agrees i j x hx]
  change ((characterTorus n).symm ((characterTorus n) (transport (L.change i j x)
    ((characterTorus n).symm u)))) (L.change i j x v) = _
  rw [ContinuousAddEquiv.symm_apply_apply, transport_pairing]
  rfl

/-- The trivial local system is a continuous section of the character bundle. -/
theorem continuous_zero_section :
    Continuous (fun x : B ↦ (⟨x, (0 : Torus n)⟩ : L.dualBundle.TotalSpace)) :=
  L.dualBundle.continuous_const_section 0 fun i j x _ ↦ (dualTransition (L.change i j x)).map_zero

/-- A lattice element and a dual-torus point lying over the same point of the base. -/
abbrev Paired := {p : Z.TotalSpace × L.dualBundle.TotalSpace // p.1.proj = p.2.proj}

/-- Fibrewise evaluation gives a continuous circle-valued map on the fibre product. -/
theorem continuous_pairing :
    Continuous (fun p : L.Paired ↦ holonomy p.val.2.2 p.val.1.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := Z.indexAt p.val.1.proj
  have hp₁ : p.val.1.proj ∈ Z.baseSet i := Z.mem_baseSet_at _
  have hp₂ : p.val.2.proj ∈ Z.baseSet i := p.property ▸ hp₁
  have hpr₁ : Continuous (fun q : L.Paired ↦ q.val.1) := continuous_fst.comp continuous_subtype_val
  have hpr₂ : Continuous (fun q : L.Paired ↦ q.val.2) := continuous_snd.comp continuous_subtype_val
  have hlocal₁ : ContinuousAt (fun q : L.Paired ↦ ((Z.localTriv i) q.val.1).2) p := by
    apply continuous_snd.continuousAt.comp
    exact ((Z.localTriv i).continuousAt (by exact hp₁)).comp hpr₁.continuousAt
  have hlocal₂ : ContinuousAt
      (fun q : L.Paired ↦ ((L.dualBundle.localTriv i) q.val.2).2) p := by
    apply continuous_snd.continuousAt.comp
    exact ((L.dualBundle.localTriv i).continuousAt (by exact hp₂)).comp hpr₂.continuousAt
  have hlocal := ((characterTorus n).symm.continuous.continuousAt.comp hlocal₂).eval hlocal₁
  apply hlocal.congr_of_eventuallyEq
  have hproj : Continuous fun q : L.Paired ↦ q.val.1.proj := by
    exact Z.continuous_proj.comp hpr₁
  filter_upwards [hproj.continuousAt.tendsto ((Z.isOpen_baseSet i).mem_nhds hp₁)] with q hq
  change holonomy q.val.2.2 q.val.1.2 =
    holonomy (L.dualBundle.coordChange (Z.indexAt q.val.2.proj) i q.val.2.proj q.val.2.2)
      (Z.coordChange (Z.indexAt q.val.1.proj) i q.val.1.proj q.val.1.2)
  generalize hv : q.val.1.2 = v
  generalize hu : q.val.2.2 = u
  rw [← q.property]
  exact (L.coordChange_pairing _ _ _ ⟨Z.mem_baseSet_at _, hq⟩ v u).symm

end IntegralAtlas

end

end SYZRegularTorus

#print axioms SYZRegularTorus.characterTorus
#print axioms SYZRegularTorus.transport_pairing
#print axioms SYZRegularTorus.dualTransition_apply
#print axioms SYZRegularTorus.dualTransition_trans
#print axioms SYZRegularTorus.IntegralAtlas.change_locally_constant
#print axioms SYZRegularTorus.IntegralAtlas.dualBundle
#print axioms SYZRegularTorus.IntegralAtlas.coordChange_pairing
#print axioms SYZRegularTorus.IntegralAtlas.continuous_zero_section
#print axioms SYZRegularTorus.IntegralAtlas.continuous_pairing
