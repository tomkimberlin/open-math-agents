import RegularTorus
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The integral loop lattice of the standard real torus

The covering ℝ → ℝ/ℤ identifies its period group with the fundamental group.
Projection to the factors then computes the based fundamental group of a finite
product, allowing the character model to start directly from loop homotopy classes.

Lean formalization: @tomkimberlin. The underlying lifting and product equivalences
are Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupEquiv` and `Path.Homotopic.pi`.
-/

noncomputable section

namespace SYZRegularTorus

/-- Integer periods of the universal covering of the additive unit circle. -/
def integerPeriods : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) := by
  let periods : ℤ →+ AddSubgroup.zmultiples (1 : ℝ) :=
    { toFun := fun k ↦ ⟨k, ⟨k, by simp⟩⟩
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  refine AddEquiv.ofBijective periods ⟨?_, ?_⟩
  · intro i j hij
    have h : (i : ℝ) = j := congrArg Subtype.val hij
    exact_mod_cast h
  · rintro ⟨v, k, rfl⟩
    exact ⟨k, Subtype.ext (by simp [periods])⟩

/-- The fundamental group of ℝ/ℤ, based at zero, in multiplicative notation for π₁. -/
def circleLoops : FundamentalGroup UnitAddCircle 0 ≃* Multiplicative ℤ := by
  let cov := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  let e : ((↑) : ℝ → UnitAddCircle) ⁻¹' ({0} : Set UnitAddCircle) := ⟨0, by simp⟩
  exact ((cov.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm).trans
    integerPeriods.symm.toMultiplicative

/-- Based loops in a product correspond to tuples of based loops in the factors. -/
def productLoops (n : ℕ) :
    FundamentalGroup (Torus n) 0 ≃* (Fin n → FundamentalGroup UnitAddCircle 0) where
  toFun p i := Path.Homotopic.proj i p
  invFun p := Path.Homotopic.pi p
  left_inv := Path.Homotopic.pi_proj
  right_inv p := funext fun i ↦ Path.Homotopic.proj_pi i p
  map_mul' p q := by
    funext i
    exact (FundamentalGroup.map (⟨fun v : Torus n ↦ v i, continuous_apply i⟩) 0).map_mul p q

/-- The ordinary fundamental group of the standard real n-torus is the integral lattice. -/
def torusLoops (n : ℕ) : FundamentalGroup (Torus n) 0 ≃* Multiplicative (Lattice n) where
  toFun p := Multiplicative.ofAdd fun i ↦ (circleLoops (productLoops n p i)).toAdd
  invFun v := (productLoops n).symm fun i ↦ circleLoops.symm (Multiplicative.ofAdd (v.toAdd i))
  left_inv p := by simp
  right_inv v := by apply Multiplicative.toAdd.injective; funext i; simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    funext i
    change (circleLoops ((productLoops n) (p * q) i)).toAdd = _
    rw [map_mul]
    exact congrArg Multiplicative.toAdd
      (circleLoops.map_mul ((productLoops n) p i) ((productLoops n) q i))

/-- Holonomy on based loops of the standard torus, using the additive model ℝ/ℤ of U(1).
The multiplication convention on π₁ is handled by `torusLoops`. -/
def loopCharacters (n : ℕ) :
    (FundamentalGroup (Torus n) 0 →* Multiplicative UnitAddCircle) ≃* Multiplicative (Torus n) where
  toFun f := Multiplicative.ofAdd fun i ↦
    (f ((torusLoops n).symm (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i)))).toAdd
  invFun u := (holonomy u.toAdd).toAddMonoidHom.toMultiplicative.comp (torusLoops n).toMonoidHom
  left_inv f := by
    let g : Lattice n →+ UnitAddCircle := (f.comp (torusLoops n).symm.toMonoidHom).toAdditive
    have h := (Pi.basisFun ℤ (Fin n)).constr_self ℤ g.toIntLinearMap
    ext p
    apply Multiplicative.toAdd.injective
    change ((Pi.basisFun ℤ (Fin n)).constr ℤ (fun i ↦ g (Pi.basisFun ℤ (Fin n) i)))
      ((torusLoops n p).toAdd) = (f p).toAdd
    rw [show (fun i ↦ g (Pi.basisFun ℤ (Fin n) i)) = (fun i ↦ g.toIntLinearMap
      (Pi.basisFun ℤ (Fin n) i)) by rfl, h]
    change (f ((torusLoops n).symm ((torusLoops n) p))).toAdd = _
    rw [MulEquiv.symm_apply_apply]
  right_inv u := by
    apply Multiplicative.toAdd.injective
    funext i
    change holonomy u.toAdd ((torusLoops n ((torusLoops n).symm
      (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i)))).toAdd) = _
    rw [MulEquiv.apply_symm_apply]
    exact holonomy_basis _ _
  map_mul' _ _ := rfl

/-- The additive holonomy model as the complex unit circle with multiplication. -/
def unitaryCircle : Multiplicative UnitAddCircle ≃* Circle where
  toEquiv := Multiplicative.toAdd.trans (AddCircle.homeomorphCircle one_ne_zero).toEquiv
  map_mul' a b := by
    change AddCircle.homeomorphCircle one_ne_zero (a.toAdd + b.toAdd) = _
    simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

/-- Rank-one unitary characters of the actual based fundamental group of the standard
n-torus, expressed in the product of n complex unit circles. -/
def unitaryLoopCharacters (n : ℕ) :
    (FundamentalGroup (Torus n) 0 →* Circle) ≃* (Fin n → Circle) :=
  (unitaryCircle.symm.monoidHomCongrRight.trans (loopCharacters n)).trans
    { toFun := fun u i ↦ unitaryCircle (Multiplicative.ofAdd (u.toAdd i))
      invFun := fun z ↦ Multiplicative.ofAdd fun i ↦ (unitaryCircle.symm (z i)).toAdd
      left_inv := fun u ↦ by apply Multiplicative.toAdd.injective; funext i; simp
      right_inv := fun z ↦ by funext i; simp
      map_mul' := fun u v ↦ funext fun i ↦ unitaryCircle.map_mul _ _ }

end SYZRegularTorus

#print axioms SYZRegularTorus.integerPeriods
#print axioms SYZRegularTorus.circleLoops
#print axioms SYZRegularTorus.productLoops
#print axioms SYZRegularTorus.torusLoops
#print axioms SYZRegularTorus.loopCharacters
#print axioms SYZRegularTorus.unitaryCircle
#print axioms SYZRegularTorus.unitaryLoopCharacters
