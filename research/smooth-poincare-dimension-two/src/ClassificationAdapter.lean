import ClassificationOfSurfaces.Representatives
import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4
import Mathlib

/-! Relate the SF Lean classifier to the OMA polygon presentation. The explicit
identification of the two polygon relations is adapted from the accepted OMA R4.H2 proof. -/

open Set Complex OMAImportedSF.Topology.ClassificationOfSurfaces
namespace OMA.SurfaceExclusions

/-- The benchmark's output at small universes, where the OMA reduction needs it. -/
def SFClassifier : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S],
    Nonempty (S ≃ₜ SphereRepresentative) ∨ ∃ p n,
      ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S ≃ₜ Quot (OrientableRel p n))) ∨
      (1 ≤ p ∧ Nonempty (S ≃ₜ Quot (NonOrientableRel p n)))

theorem h1_of_classifier (h : SFClassifier) :
    R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4.H1 := by
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  intro M _ _ _ _ _ _
  rcases h M with sphere | ⟨p,n,⟨hp,⟨homeo⟩⟩ | ⟨hp,⟨homeo⟩⟩⟩
  · exact Or.inl sphere
  · refine Or.inr ⟨true,p,n,hp.imp_right (fun hn => ⟨rfl,hn⟩),?_⟩
    have e : Quot (R true p n) ≃ₜ Quot (OrientableRel p n) := by
      apply Homeomorph.Quot.congrRight
      intro u v
      constructor
      · rintro (⟨i,x,h⟩ | ⟨i,x,rfl,rfl⟩)
        · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact OrientableRel.a x i
          · exact OrientableRel.b x i
        · exact OrientableRel.c x i
      · intro hrel
        cases hrel with
        | a x i => exact Or.inl ⟨i,x,Or.inl ⟨rfl,rfl⟩⟩
        | b x i => exact Or.inl ⟨i,x,Or.inr ⟨rfl,rfl⟩⟩
        | c x i => exact Or.inr ⟨i,x,rfl,rfl⟩
    exact ⟨homeo.trans e.symm⟩
  · refine Or.inr ⟨false,p,n,Or.inl hp,?_⟩
    have e : Quot (R false p n) ≃ₜ Quot (NonOrientableRel p n) := by
      apply Homeomorph.Quot.congrRight
      intro u v
      constructor
      · rintro (⟨i,x,rfl,rfl⟩ | ⟨i,x,rfl,rfl⟩)
        · exact NonOrientableRel.a x i
        · exact NonOrientableRel.c x i
      · intro hrel
        cases hrel with
        | a x i => exact Or.inl ⟨i,x,rfl,rfl⟩
        | c x i => exact Or.inr ⟨i,x,rfl,rfl⟩
    exact ⟨homeo.trans e.symm⟩

end OMA.SurfaceExclusions
#print axioms OMA.SurfaceExclusions.h1_of_classifier
