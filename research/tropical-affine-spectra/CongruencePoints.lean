import EvaluationCenters

/-! # Recovering tropical algebra points from their kernel congruences

A point records every equality of values. For a map over T its congruence
recovers the value of each element by comparing it with a scalar constant.
-/

namespace OMA.TropicalCenters

variable {A : Type*} [CommSemiring A] [Algebra T A]

noncomputable def valueCongruence (f : A →ₐ[T] T) : RingCon A := RingCon.ker f.toRingHom

theorem valueCongruence_injective : Function.Injective (valueCongruence (A := A)) := by
  intro f g eq
  ext x
  have h : valueCongruence f x (algebraMap T A (f x)) := by
    change f x = f (algebraMap T A (f x))
    simp
  rw [eq] at h
  change g x = g (algebraMap T A (f x)) at h
  simpa using h.symm

/-- A kernel congruence at a point is maximal among congruences whose
restrictions to the scalars keep distinct elements of T distinct. -/
theorem maximal_among_scalar_faithful (f : A →ₐ[T] T) (c : RingCon A)
    (hc : ∀ a b : T, c (algebraMap T A a) (algebraMap T A b) → a = b)
    (hfc : valueCongruence f ≤ c) : c = valueCongruence f := by
  apply le_antisymm _ hfc
  intro a b hab
  have liftPoint (x : A) : c x (algebraMap T A (f x)) := by
    apply hfc
    change f x = f (algebraMap T A (f x))
    simp
  exact hc _ _ (c.trans (c.symm (liftPoint a)) (c.trans hab (liftPoint b)))

end OMA.TropicalCenters
#print axioms OMA.TropicalCenters.valueCongruence_injective
#print axioms OMA.TropicalCenters.maximal_among_scalar_faithful
