import LaurentSupport

namespace OMA.ToricTrinomials
open OMA.RankOneTrinomials (character trinomial torsion fiber_equiv)

/-- The torsion points on a primitive-character fiber over a torsion value form
an infinite set. The proof embeds the full group of nth roots for every n. -/
theorem infinite_torsion_fiber {u v : ℤ} (h : Int.gcd u v = 1) {w : ℂˣ}
    (hw : IsOfFinOrder (w : ℂ)) :
    {p : Torus | torsion p ∧ character u v p = w}.Infinite := by
  intro hf
  let S := {p : Torus | torsion p ∧ character u v p = w}
  have hSf : S.Finite := hf
  let n := S.ncard + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨e, he⟩ := fiber_equiv h w
  let : Finite S := hSf.to_subtype
  let F (t : rootsOfUnity n ℂ) : S :=
    ⟨(e t.val).val, (he t.val).2 ⟨hw, Units.isOfFinOrder_val.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.succ_pos _, (mem_rootsOfUnity _ _).mp t.property⟩)⟩,
      (e t.val).prop⟩
  have inj : Function.Injective F := by
    intro t s hts
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun q : S => (q.val : Torus)) hts
  have count := Nat.card_le_card_of_injective F inj
  rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity] at count
  change S.ncard + 1 ≤ S.ncard at count
  omega

/-- A Laurent trinomial with a nondegenerate triangle of exponents contains
no positive-dimensional torsion coset parametrized by a primitive character. -/
theorem no_primitive_torsion_fiber (A B C : ℂ) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (x y z : ℤ × ℤ) (hd : exponentDet x y z ≠ 0) {u v : ℤ} (huv : Int.gcd u v = 1)
    {w : ℂˣ} (hw : IsOfFinOrder (w : ℂ)) :
    ¬ ∀ p : Torus, character u v p = w → trinomial A B C x y z p = 0 := by
  intro contains
  obtain ⟨k,_,hk⟩ := laurent_counts A B C ha hb hc x y z hd
  have fin := Set.finite_of_encard_eq_coe hk
  apply infinite_torsion_fiber huv hw
  apply fin.subset
  intro p hp
  exact ⟨hp.1, contains p hp.2⟩

end OMA.ToricTrinomials
#print axioms OMA.ToricTrinomials.infinite_torsion_fiber
#print axioms OMA.ToricTrinomials.no_primitive_torsion_fiber
