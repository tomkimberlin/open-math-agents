import Mathlib

/-! # Fibers of a full-rank integer monomial map on the complex two-torus

Bézout row operations make the exponent matrix triangular without changing
its fiber cardinalities. Each nonzero complex unit has exactly |k| distinct
k-th roots for any nonzero integer k.
-/

namespace OMA.TorusMonomials
noncomputable section

abbrev Torus := ℂˣ × ℂˣ

def monomialMap (a b c d : ℤ) (p : Torus) : Torus :=
  (p.1 ^ a * p.2 ^ b, p.1 ^ c * p.2 ^ d)

theorem monomial_comp (r s t u a b c d : ℤ) (p : Torus) :
    monomialMap r s t u (monomialMap a b c d p) =
      monomialMap (a*r+c*s) (b*r+d*s) (a*t+c*u) (b*t+d*u) p := by
  ext1 <;> simp only [monomialMap, mul_zpow, ← zpow_mul, zpow_add] <;> ac_rfl

private theorem unimodular_injective (r s t u : ℤ) (h : r*u-s*t = 1) :
    Function.Injective (monomialMap r s t u) := by
  intro x y eq
  have h' := congrArg (monomialMap u (-s) (-t) r) eq
  rw [monomial_comp, monomial_comp] at h'
  have h₁ : r*u+t*(-s) = 1 := by linear_combination h
  have h₂ : s*u+u*(-s) = 0 := by ring
  have h₃ : r*(-t)+t*r = 0 := by ring
  have h₄ : s*(-t)+u*r = 1 := by linear_combination h
  simpa only [h₁, h₂, h₃, h₄, monomialMap, zpow_one, zpow_zero, mul_one, one_mul,
    Prod.mk.eta] using h'

private theorem pos_power_card (n : ℕ) (hn : 0 < n) (v : ℂˣ) :
    Nat.card {x : ℂˣ // x^n = v} = n := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v : ℂ) hn
  have hz0 : z ≠ 0 := by
    intro eq
    exact v.ne_zero (hz.symm.trans (by simp [eq, hn.ne']))
  let q : ℂˣ := Units.mk0 z hz0
  have hq : q^n = v := Units.ext (by simpa [q] using hz)
  let e : {x : ℂˣ // x^n = v} ≃ rootsOfUnity n ℂ :=
    { toFun := fun x => ⟨x.val / q, (mem_rootsOfUnity _ _).2 (by simp [div_pow, x.property, hq])⟩
      invFun := fun y => ⟨y.val*q, by simp [mul_pow, (mem_rootsOfUnity _ _).1 y.property, hq]⟩
      left_inv := fun x => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun y => Subtype.ext (mul_div_cancel_right _ _) }
  exact (Nat.card_congr e).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ n)

private theorem power_card (k : ℤ) (hk : k ≠ 0) (v : ℂˣ) :
    Nat.card {x : ℂˣ // x^k = v} = k.natAbs := by
  cases k with
  | ofNat n =>
    simpa using pos_power_card n (Nat.pos_of_ne_zero (by simpa using hk)) v
  | negSucc n =>
    simpa only [zpow_negSucc, inv_eq_iff_eq_inv, Int.natAbs_negSucc] using
      pos_power_card (n+1) (Nat.succ_pos n) v⁻¹

private theorem triangular_card (g h k : ℤ) (hg : g ≠ 0) (hk : k ≠ 0) (t : Torus) :
    Nat.card {p : Torus // monomialMap g h 0 k p = t} = g.natAbs * k.natAbs := by
  classical
  let Y := {y : ℂˣ // y^k = t.2}
  let X (y : Y) := {x : ℂˣ // x^g = t.1 / y.val^h}
  let e : {p : Torus // monomialMap g h 0 k p = t} ≃ Σ y : Y, X y :=
    { toFun := fun p =>
        ⟨⟨p.val.2, by simpa [monomialMap] using congrArg Prod.snd p.property⟩,
          ⟨p.val.1, (eq_div_iff_mul_eq').2 (congrArg Prod.fst p.property)⟩⟩
      invFun := fun q => ⟨(q.2.val, q.1.val), by
        apply Prod.ext
        · exact (eq_div_iff_mul_eq').1 q.2.property
        · simpa [monomialMap] using q.1.property⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  have hy : Nat.card Y = k.natAbs := power_card k hk t.2
  have hx (y : Y) : Nat.card (X y) = g.natAbs := power_card g hg _
  let : Finite Y := Nat.finite_of_card_ne_zero (hy.trans_ne (Int.natAbs_ne_zero.mpr hk))
  let (y : Y) : Finite (X y) := Nat.finite_of_card_ne_zero
    ((hx y).trans_ne (Int.natAbs_ne_zero.mpr hg))
  let := Fintype.ofFinite Y
  let (y : Y) := Fintype.ofFinite (X y)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hxn (y : Y) : Fintype.card (X y) = g.natAbs := by simpa [Nat.card_eq_fintype_card] using hx y
  simp only [hxn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hy, Nat.mul_comm]
  simp

/-- Every fiber has cardinality the absolute determinant, including all fibers
over torsion targets. The determinant may have either sign. -/
theorem finite_fiber_card (a b c d : ℤ) (hd : a*d-b*c ≠ 0) (t : Torus) :
    {p : Torus | monomialMap a b c d p = t}.Finite ∧
      {p : Torus | monomialMap a b c d p = t}.ncard = (a*d-b*c).natAbs := by
  classical
  let g := (a.gcd c : ℤ)
  let r := a.gcdA c
  let s := a.gcdB c
  obtain ⟨a', ha⟩ := Int.gcd_dvd_left a c
  obtain ⟨c', hc⟩ := Int.gcd_dvd_right a c
  change a = g*a' at ha
  change c = g*c' at hc
  have hg : g ≠ 0 := by intro eq; simp [eq] at ha hc; simp [ha, hc] at hd
  have hbez : g = a*r+c*s := Int.gcd_eq_gcd_ab a c
  have hdet : g*(a'*d-b*c') = a*d-b*c := by rw [ha, hc]; ring
  have hk : a'*d-b*c' ≠ 0 := by intro e; simp [e] at hdet; exact hd hdet.symm
  have hlin : r*a'-s*(-c') = 1 := by
    apply mul_left_cancel₀ hg
    calc
      g * (r*a' - s*(-c')) = a*r+c*s := by rw [ha,hc]; ring
      _ = g*1 := by simpa using hbez.symm
  let T := monomialMap r s (-c') a'
  have hinj : Function.Injective T := unimodular_injective _ _ _ _ hlin
  have leftZero : a*(-c')+c*a' = 0 := by rw [ha, hc]; ring
  have rightDiag : b*(-c')+d*a' = a'*d-b*c' := by ring
  have fiber (p : Torus) : monomialMap a b c d p = t ↔
      monomialMap g (b*r+d*s) 0 (a'*d-b*c') p = T t := by
    rw [← hinj.eq_iff]
    change monomialMap r s (-c') a' (monomialMap a b c d p) = _ ↔ _
    rw [monomial_comp, ← hbez, leftZero, rightDiag]
  have card : Nat.card {p : Torus | monomialMap a b c d p = t} = (a*d-b*c).natAbs := by
    rw [show {p : Torus | monomialMap a b c d p = t} =
        {p : Torus | monomialMap g (b*r+d*s) 0 (a'*d-b*c') p = T t} from Set.ext fiber]
    exact (triangular_card _ _ _ hg hk _).trans ((Int.natAbs_mul _ _).symm.trans
      (congrArg Int.natAbs hdet))
  exact ⟨Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero
    (card.trans_ne (Int.natAbs_ne_zero.mpr hd))), card⟩

/-- A nonzero determinant also reflects torsion: every preimage of a pair
of roots of unity is a pair of roots of unity. -/
theorem torsion_of_image (a b c d : ℤ) (hd : a*d-b*c ≠ 0) (p : Torus)
    (h₁ : IsOfFinOrder (((monomialMap a b c d p).1 : ℂˣ) : ℂ))
    (h₂ : IsOfFinOrder (((monomialMap a b c d p).2 : ℂˣ) : ℂ)) :
    IsOfFinOrder (p.1 : ℂ) ∧ IsOfFinOrder (p.2 : ℂ) := by
  have e : monomialMap d (-b) (-c) a (monomialMap a b c d p) =
      (p.1^(a*d-b*c), p.2^(a*d-b*c)) := by
    rw [monomial_comp]
    have htop : a*d+c*(-b) = a*d-b*c := by ring
    have hbot : b*(-c)+d*a = a*d-b*c := by ring
    have htr : b*d+d*(-b) = 0 := by ring
    have hbl : a*(-c)+c*a = 0 := by ring
    rw [htop, hbot, htr, hbl]
    simp [monomialMap]
  have hf := Units.isOfFinOrder_val.mp h₁
  have hg := Units.isOfFinOrder_val.mp h₂
  have left : IsOfFinOrder (p.1^(a*d-b*c)) := by
    rw [← show (monomialMap d (-b) (-c) a (monomialMap a b c d p)).1 =
        p.1^(a*d-b*c) from congrArg Prod.fst e]
    exact hf.zpow.mul hg.zpow
  have right : IsOfFinOrder (p.2^(a*d-b*c)) := by
    rw [← show (monomialMap d (-b) (-c) a (monomialMap a b c d p)).2 =
        p.2^(a*d-b*c) from congrArg Prod.snd e]
    exact hf.zpow.mul hg.zpow
  have reflect (n : ℤ) (hn : n ≠ 0) (z : ℂˣ) (hz : IsOfFinOrder (z ^ n)) :
      IsOfFinOrder (z : ℂ) := by
    apply Units.isOfFinOrder_val.mpr
    cases n with
    | ofNat m => exact IsOfFinOrder.of_pow (by simpa using hz) (by simpa using hn : m ≠ 0)
    | negSucc m =>
      rw [zpow_negSucc] at hz
      exact hz.of_inv.of_pow (Nat.succ_ne_zero m)
  exact ⟨reflect _ hd _ left, reflect _ hd _ right⟩

end
end OMA.TorusMonomials

#print axioms OMA.TorusMonomials.finite_fiber_card
#print axioms OMA.TorusMonomials.torsion_of_image
