import EvaluationCenters

namespace OMA.TropicalCenters
noncomputable section

variable {σ : Type*}

/-- On affine space the tropical-algebra homomorphisms themselves remember
the actual values of every coordinate. -/
def affineEvaluationPoints : (σ → T) ≃ (MvPolynomial σ T →ₐ[T] T) where
  toFun x := MvPolynomial.aeval x
  invFun f i := f (MvPolynomial.X i)
  left_inv x := by funext i; simp
  right_inv f := by apply MvPolynomial.algHom_ext; intro i; simp

/-- A family of tropical evaluations induces a continuous map into the
ordinary prime spectrum exactly when each coordinate's nonzero locus is open.
The source can carry any topology. -/
theorem continuous_centers_iff {Y : Type*} [TopologicalSpace Y] (x : Y → σ → T) :
    Continuous (fun t => affineCenter (x t)) ↔ ∀ i, IsOpen {t | x t i ≠ 0} := by
  constructor
  · intro h i
    have hop := (PrimeSpectrum.basicOpen (MvPolynomial.X (R := T) i)).isOpen.preimage h
    convert hop using 1
    ext t
    change _ ↔ affineCenter (x t) ∈ PrimeSpectrum.basicOpen (MvPolynomial.X i)
    rw [PrimeSpectrum.mem_basicOpen]
    change _ ↔ MvPolynomial.eval (x t) (MvPolynomial.X i) ≠ 0
    simp
  · intro coordinates
    apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
    rintro _ ⟨p,rfl⟩
    change IsOpen {t | affineCenter (x t) ∈ PrimeSpectrum.basicOpen p}
    have heq : {t | affineCenter (x t) ∈ PrimeSpectrum.basicOpen p} =
        {t | MvPolynomial.eval (x t) p ≠ 0} := by
      ext t
      exact PrimeSpectrum.mem_basicOpen _ _
    rw [heq]
    clear heq
    induction p using MvPolynomial.induction_on with
    | C a =>
      by_cases ha : a = 0 <;> simp [ha]
    | add p q hp hq =>
      have hs : {t | MvPolynomial.eval (x t) (p+q) ≠ 0} =
          {t | MvPolynomial.eval (x t) p ≠ 0} ∪ {t | MvPolynomial.eval (x t) q ≠ 0} := by
        ext t
        change (MvPolynomial.eval (x t) (p+q) ≠ 0) ↔ _ ≠ 0 ∨ _ ≠ 0
        rw [map_add]
        simp only [ne_eq, Tropical.add_eq_zero_iff]
        tauto
      exact hs ▸ hp.union hq
    | mul_X p i hp =>
      have hs : {t | MvPolynomial.eval (x t) (p * MvPolynomial.X i) ≠ 0} =
          {t | MvPolynomial.eval (x t) p ≠ 0} ∩ {t | x t i ≠ 0} := by
        ext t
        simp
      exact hs ▸ hp.inter (coordinates i)

/-- Apply the criterion on the ordinary product of completed tropical lines
(endowed with their order topology). -/
theorem continuous_from_tropical_affine_space :
    Continuous (fun y : σ → WithTop ℝᵒᵈ => affineCenter (fun i => Tropical.trop (y i))) := by
  apply (continuous_centers_iff _).mpr
  intro i
  have h := (isClosed_singleton (X := WithTop ℝᵒᵈ) (x := ⊤)).isOpen_compl.preimage
      (continuous_apply i : Continuous (fun y : σ → WithTop ℝᵒᵈ => y i))
  convert h using 1
  ext y
  change (Tropical.trop (y i) ≠ Tropical.trop ⊤) ↔ y i ≠ ⊤
  exact not_congr (Tropical.trop_inj_iff _ _)


/-- All ordinary finite-coordinate evaluations have the zero prime as center. -/
theorem generic_center_ideal :
    (affineCenter (fun _ : σ => (1 : T))).asIdeal = ⊥ := by
  rw [center_ideal_eq_span]
  simp

/-- Every continuous map from the ordinary affine prime spectrum to a T1
space is constant, since the zero ideal is a generic point. -/
theorem constant_on_spectrum {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (f : PrimeSpectrum (MvPolynomial σ T) → Y) (hf : Continuous f)
    (p q : PrimeSpectrum (MvPolynomial σ T)) : f p = f q := by
  let g := affineCenter (fun _ : σ => (1 : T))
  have specializes (v : PrimeSpectrum (MvPolynomial σ T)) : g ⤳ v := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change (affineCenter (fun _ : σ => (1 : T))).asIdeal ≤ v.asIdeal
    rw [generic_center_ideal]
    exact bot_le
  exact ((specializes p).map hf).eq.symm.trans ((specializes q).map hf).eq

/-- In positive dimension there is no homeomorphism between the usual completed
tropical affine space and the prime-ideal spectrum of its formal polynomial semiring. -/
theorem no_affine_homeomorphism [Nonempty σ] :
    ¬ Nonempty ((σ → WithTop ℝᵒᵈ) ≃ₜ PrimeSpectrum (MvPolynomial σ T)) := by
  rintro ⟨h⟩
  obtain ⟨i⟩ := ‹Nonempty σ›
  let x : σ → WithTop ℝᵒᵈ := fun _ => 0
  let y : σ → WithTop ℝᵒᵈ := fun _ => ⊤
  have he := constant_on_spectrum h.symm h.symm.continuous (h x) (h y)
  have xy : x = y := by simpa using he
  have hval := congrFun xy i
  exact (WithTop.coe_ne_top : ((0 : ℝᵒᵈ) : WithTop ℝᵒᵈ) ≠ ⊤) hval

end
end OMA.TropicalCenters
#print axioms OMA.TropicalCenters.affineEvaluationPoints
#print axioms OMA.TropicalCenters.continuous_centers_iff
#print axioms OMA.TropicalCenters.continuous_from_tropical_affine_space

#print axioms OMA.TropicalCenters.constant_on_spectrum
#print axioms OMA.TropicalCenters.no_affine_homeomorphism
