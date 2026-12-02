import Mathlib

/-! # Quaternionification of unitary clutching matrices

The matrix A acts on a doubled complex fibre through diag(A, conj A).
These matrices are simultaneously unitary and symplectic. Complex conjugation
in each coefficient is distinct from the adjoint of a matrix.

Fibre construction: H. B. Lawson, P. Lima-Filho and M.-L. Michelsohn,
*Algebraic cycles and the classical groups II*, §4.
Lean formalization by @tomkimberlin.
-/

namespace MO253577.Quaternionification
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The compact symplectic group as the intersection of U(2n) and Sp(2n,ℂ). -/
def compactSp (ι : Type*) [DecidableEq ι] [Fintype ι] :
    Subgroup (unitaryGroup (ι ⊕ ι) ℂ) where
  carrier := {A | A.val ∈ symplecticGroup ι ℂ}
  one_mem' := (symplecticGroup ι ℂ).one_mem
  mul_mem' := (symplecticGroup ι ℂ).mul_mem
  inv_mem' := by
    intro A hA
    exact SymplecticGroup.transpose_mem (SymplecticGroup.map_mem hA (starRingEnd ℂ))

/-- Transition matrix on the doubled fibre. -/
def doubled (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks A 0 0 ((starRingEnd ℂ).mapMatrix A)

private lemma doubled_unitary (A : unitaryGroup ι ℂ) :
    doubled A.val ∈ unitaryGroup (ι ⊕ ι) ℂ := by
  have h₁ := mem_unitaryGroup_iff.mp A.property
  have h₂ := mem_unitaryGroup_iff.mp (map_star_mem_unitaryGroup_iff.mpr A.property)
  rw [mem_unitaryGroup_iff, doubled, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply]
  change A.val * A.valᴴ = 1 at h₁
  change ((starRingEnd ℂ).mapMatrix A.val) * ((starRingEnd ℂ).mapMatrix A.val)ᴴ = 1 at h₂
  simp only [RingHom.mapMatrix_apply] at h₂
  simp [h₁, h₂]

private lemma doubled_symplectic (A : unitaryGroup ι ℂ) :
    doubled A.val ∈ symplecticGroup ι ℂ := by
  have h₁ := mem_unitaryGroup_iff.mp A.property
  have h₂ := mem_unitaryGroup_iff.mp (map_star_mem_unitaryGroup_iff.mpr A.property)
  change A.val * ((starRingEnd ℂ).mapMatrix A.val)ᵀ = 1 at h₁
  have hstar : star (A.val.map star) = A.valᵀ := by
    ext i j
    change star (star (A.val j i)) = A.val j i
    exact star_star _
  rw [hstar] at h₂
  rw [SymplecticGroup.mem_iff, doubled, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simpa using And.intro h₁ h₂

/-- The standard inclusion of the unitary group in the compact symplectic group. -/
def quaternionify : unitaryGroup ι ℂ →* compactSp ι where
  toFun A := ⟨⟨doubled A.val, doubled_unitary A⟩, doubled_symplectic A⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change doubled (1 : Matrix ι ι ℂ) = 1
    simp [doubled]
  map_mul' A B := by
    apply Subtype.ext
    apply Subtype.ext
    change doubled (A.val * B.val) = doubled A.val * doubled B.val
    simp [doubled, fromBlocks_multiply]

theorem continuous_quaternionify : Continuous (quaternionify (ι := ι)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact continuous_subtype_val.matrix_elem i j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_star.comp (continuous_subtype_val.matrix_elem i j)

theorem injective_quaternionify : Function.Injective (quaternionify (ι := ι)) := by
  intro A B h
  apply Subtype.ext
  ext i j
  exact congrArg (fun M : compactSp ι => M.val.val (.inl i) (.inl j)) h

section Fibre

/-- The two standard signs give Real and Quaternionic structures on the same
underlying doubled complex fibre. -/
def swap (ε : ℝ) (v : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  ((ε : ℂ) • star v.2, star v.1)

omit [DecidableEq ι] [Fintype ι] in
theorem swap_conjugate_linear (ε : ℝ) (c : ℂ) (v : (ι → ℂ) × (ι → ℂ)) :
    swap ε (c • v) = star c • swap ε v := by
  ext i <;> simp [swap, mul_left_comm]

omit [DecidableEq ι] [Fintype ι] in
theorem swap_squared (ε : ℝ) (v : (ι → ℂ) × (ι → ℂ)) :
    swap ε (swap ε v) = (ε : ℂ) • v := by
  ext i <;> simp [swap]

omit [DecidableEq ι] [Fintype ι] in
theorem real_and_quaternionic_squares (v : (ι → ℂ) × (ι → ℂ)) :
    swap 1 (swap 1 v) = v ∧ swap (-1) (swap (-1) v) = -v := by
  simp [swap_squared]

/-- The block action of the complex transition matrix and its conjugate. -/
def blockAction (A : Matrix ι ι ℂ) (v : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (A *ᵥ v.1, (starRingEnd ℂ).mapMatrix A *ᵥ v.2)

theorem blockAction_eq_doubled (A : Matrix ι ι ℂ) (v : (ι → ℂ) × (ι → ℂ)) :
    doubled A *ᵥ Sum.elim v.1 v.2 =
      Sum.elim (blockAction A v).1 (blockAction A v).2 := by
  simp [doubled, fromBlocks_mulVec, blockAction]

theorem equivariant_blockAction (ε : ℝ) (A : Matrix ι ι ℂ) (v : (ι → ℂ) × (ι → ℂ)) :
    swap ε (blockAction A v) = blockAction A (swap ε v) := by
  ext i <;> simp [swap, blockAction, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

omit [DecidableEq ι] [Fintype ι] in
/-- The fixed vectors of the Real swap are exactly the graph of conjugation. -/
theorem real_fixed_iff (v : (ι → ℂ) × (ι → ℂ)) :
    swap 1 v = v ↔ v.2 = star v.1 := by
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · intro h
    apply Prod.ext <;> simp [swap, h]

end Fibre

section Homotopy
open scoped Topology Topology.Homotopy
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private def mapLoop {N : Type*} (f : C(X,Y)) (hf : f x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p.val, fun z hz => (congrArg f (GenLoop.boundary p z hz)).trans hf⟩

private def mapOnClasses {N : Type*} (f : C(X,Y)) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (mapLoop f hf) (fun a b h => by
    change a.val.HomotopicRel b.val (Cube.boundary N) at h
    exact h.comp_continuousMap f)

private theorem mapOnClasses_mk {N : Type*} (f : C(X,Y)) (hf : f x = y) (p : Ω^ N X x) :
    mapOnClasses f hf ⟦p⟧ = ⟦mapLoop f hf p⟧ := rfl

/-- A basepoint-preserving continuous map induces an actual homomorphism
of the cubical homotopy groups used in Mathlib. -/
def mapHomotopyGroup (N : Type*) [DecidableEq N] [Nonempty N] (f : C(X,Y)) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := mapOnClasses f hf
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    ext
    exact hf
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        let i := Classical.arbitrary N
        simp only [HomotopyGroup.mul_spec (i := i), mapOnClasses_mk]
        apply congrArg Quotient.mk'
        ext t
        change f (GenLoop.transAt i b a t) = GenLoop.transAt i (mapLoop f hf b) (mapLoop f hf a) t
        simp only [GenLoop.transAt, GenLoop.coe_copy]
        split_ifs <;> rfl

/-- Quaternionifying the transition map on the five-dimensional equator of S⁶.
The displayed groups are actual homotopy groups at the identity in finite
rank. Stable Bott periodicity is a separate input for their values. -/
def quaternionifyPiFive (ι : Type*) [DecidableEq ι] [Fintype ι] :
    π_ 5 (unitaryGroup ι ℂ) 1 →* π_ 5 (compactSp ι) 1 :=
  mapHomotopyGroup (Fin 5) ⟨quaternionify, continuous_quaternionify⟩ (map_one quaternionify)

end Homotopy

end
end MO253577.Quaternionification

#print axioms MO253577.Quaternionification.quaternionify
#print axioms MO253577.Quaternionification.continuous_quaternionify
#print axioms MO253577.Quaternionification.quaternionifyPiFive

#print axioms MO253577.Quaternionification.equivariant_blockAction
#print axioms MO253577.Quaternionification.real_and_quaternionic_squares
