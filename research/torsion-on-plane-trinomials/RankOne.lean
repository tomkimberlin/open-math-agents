import Mathlib

/-! # Collinear exponent triples in the plane torus

A primitive lattice direction reduces every rank-one Laurent trinomial to a polynomial
in one character. Its degree is at most the length of the exponent interval.
-/

open Polynomial
namespace OMA.RankOneTrinomials

abbrev Torus := ℂˣ × ℂˣ

/-- Evaluation of an integer character on the two-dimensional complex algebraic torus. -/
def character (u v : ℤ) (z : Torus) : ℂˣ := z.1 ^ u * z.2 ^ v

def torsion (z : Torus) : Prop := IsOfFinOrder (z.1 : ℂ) ∧ IsOfFinOrder (z.2 : ℂ)

def trinomial (a b c : ℂ) (x y z : ℤ × ℤ) (w : Torus) : ℂ :=
  a * character x.1 x.2 w + b * character y.1 y.2 w + c * character z.1 z.2 w

/-- Extract a primitive direction from two collinear integer vectors. -/
theorem primitive_direction {m n k l : ℤ} (hne : m ≠ 0 ∨ n ≠ 0) (hdet : m*l = n*k) :
    ∃ u v i j : ℤ, Int.gcd u v = 1 ∧ m = u*i ∧ n = v*i ∧ k = u*j ∧ l = v*j := by
  have hg : 0 < Int.gcd m n := hne.elim (Int.gcd_pos_of_ne_zero_left n)
    (Int.gcd_pos_of_ne_zero_right m)
  obtain ⟨g,u,v,hg',hprim,hm,hn⟩ := Int.exists_gcd_one' hg
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hprim
  have huv : u*l = v*k := by
    apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg'.ne')
    calc u*l*g = m*l := by rw [hm]; ring
         _ = n*k := hdet
         _ = v*k*g := by rw [hn]; ring
  refine ⟨u,v,g,a*k+b*l,hprim,hm,hn,?_,?_⟩
  · linear_combination -k * hab - b * huv
  · linear_combination -l * hab + a * huv

private theorem shift (p q u v t : ℤ) (z : Torus) :
    character (p+u*t) (q+v*t) z = character p q z * character u v z ^ t := by
  simp only [character, zpow_add, mul_zpow, ← zpow_mul]
  exact mul_mul_mul_comm _ _ _ _

private noncomputable def poly (a b c : ℂ) (i j k : ℕ) : ℂ[X] :=
  monomial i a + monomial j b + monomial k c

private theorem degree_le (a b c : ℂ) (i j k N : ℕ) (hi : i ≤ N) (hj : j ≤ N)
    (hk : k ≤ N) : (poly a b c i j k).natDegree ≤ N :=
  natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    ((natDegree_monomial_le _).trans hi) ((natDegree_monomial_le _).trans hj))
    ((natDegree_monomial_le _).trans hk)

private theorem nonzero {a b c : ℂ} (i j k : ℕ) (ha : a ≠ 0) (hij : i ≠ j)
    (hik : i ≠ k) : poly a b c i j k ≠ 0 := by
  intro h
  have h' := congrArg (fun P : ℂ[X] => P.coeff i) h
  apply ha
  simpa [poly, coeff_monomial, hij.symm,hik.symm] using h'

/-- Factor a shifted positive-exponent trinomial through a single integer character. -/
theorem factor (a b c : ℂ) (p q u v : ℤ) (i j k : ℕ) (z : Torus) :
    trinomial a b c (p+u*i,q+v*i) (p+u*j,q+v*j) (p+u*k,q+v*k) z =
    (character p q z : ℂ) * (poly a b c i j k).eval (character u v z : ℂ) := by
  simp only [trinomial, shift, poly, eval_add, eval_monomial, Units.val_mul,
    zpow_natCast, Units.val_pow_eq_pow_val]
  ring

private theorem finite_unit (x : ℂˣ) : IsOfFinOrder (x : ℂ) ↔ IsOfFinOrder x := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n,hn,e⟩
    exact ⟨n,hn,Units.ext (by simpa using e)⟩
  · rintro ⟨n,hn,e⟩
    exact ⟨n,hn,by simpa using congrArg (fun v : ℂˣ => (v : ℂ)) e⟩

private theorem character_torsion (z : Torus) (hz : torsion z) (u v : ℤ) :
    IsOfFinOrder (character u v z : ℂ) := by
  apply (finite_unit _).mpr
  exact ((finite_unit z.1).mp hz.1).zpow.mul ((finite_unit z.2).mp hz.2).zpow

/-- The root-of-unity values of any nonzero polynomial form a finite set of cardinality
at most its degree. -/
theorem torsion_values (P : ℂ[X]) (hp : P ≠ 0) :
    ∃ S : Finset ℂ, S.card ≤ P.natDegree ∧
      ∀ w : ℂ, w ∈ S ↔ P.eval w = 0 ∧ IsOfFinOrder w := by
  classical
  refine ⟨P.roots.toFinset.filter IsOfFinOrder, ?_, ?_⟩
  · exact (Finset.card_filter_le ..).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  · intro w
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot]

private theorem composed (x y : ℂˣ) (a b c d i j : ℤ) :
    (x^a * y^b)^i * (x^c * y^d)^j = x^(a*i+c*j)*y^(b*i+d*j) := by
  simp only [mul_zpow, ← zpow_mul, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- A Bézout split exhibits each primitive character fiber as a translate of a copy of
the one-dimensional torus. If the fiber value is torsion, its base point is torsion. -/
theorem split_character {u v : ℤ} (h : Int.gcd u v = 1) (w : ℂˣ) :
    ∃ r s : ℤ, r*u+s*v = 1 ∧
      ∀ z : Torus, character u v z = w ↔
        ∃ t : ℂˣ, z = (w^r*t^v, w^s*t^(-u)) := by
  obtain ⟨r,s,hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  refine ⟨r,s,hrs,fun z => ⟨?_,?_⟩⟩
  · rintro rfl
    refine ⟨z.1^s*z.2^(-r),?_⟩
    have h₁ : u*r+s*v = 1 := by linear_combination hrs
    have h₂ : v*r+(-r)*v = 0 := by ring
    have h₃ : u*s+s*(-u) = 0 := by ring
    have h₄ : v*s+(-r)*(-u) = 1 := by linear_combination hrs
    apply Prod.ext
    · change z.1 = (z.1^u*z.2^v)^r * (z.1^s*z.2^(-r))^v
      rw [composed,h₁,h₂,zpow_one,zpow_zero,mul_one]
    · change z.2 = (z.1^u*z.2^v)^s * (z.1^s*z.2^(-r))^(-u)
      rw [composed,h₃,h₄,zpow_one,zpow_zero,one_mul]
  · rintro ⟨t,rfl⟩
    have hz : v*u+(-u)*v = 0 := by ring
    change (w^r*t^v)^u * (w^s*t^(-u))^v = w
    rw [composed,hrs,hz,zpow_one,zpow_zero,mul_one]


/-- The parametrization is bijective. A parameter gives a torsion point exactly
when both the fiber value and the parameter are roots of unity. -/
theorem fiber_equiv {u v : ℤ} (h : Int.gcd u v = 1) (w : ℂˣ) :
    ∃ e : ℂˣ ≃ {z : Torus // character u v z = w},
      ∀ t : ℂˣ, torsion (e t).val ↔ IsOfFinOrder (w : ℂ) ∧ IsOfFinOrder (t : ℂ) := by
  classical
  obtain ⟨r,s,hrs,split⟩ := split_character h w
  let F (t : ℂˣ) : Torus := (w^r*t^v,w^s*t^(-u))
  have hinv (t : ℂˣ) : character s (-r) (F t) = t := by
    have a : r*s+s*(-r) = 0 := by ring
    have b : v*s+(-u)*(-r) = 1 := by linear_combination hrs
    change (w^r*t^v)^s * (w^s*t^(-u))^(-r) = t
    rw [composed,a,b,zpow_zero,zpow_one,one_mul]
  let f (t : ℂˣ) : {z : Torus // character u v z = w} := ⟨F t,(split _).2 ⟨t,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t t' eq
      have he : F t = F t' := congrArg Subtype.val eq
      exact (hinv t).symm.trans ((congrArg (character s (-r)) he).trans (hinv t'))
    · intro z
      obtain ⟨t,ht⟩ := (split z.1).1 z.2
      exact ⟨t,Subtype.ext ht.symm⟩
  refine ⟨Equiv.ofBijective f hf,fun t => ?_⟩
  change torsion (F t) ↔ _
  constructor
  · intro ht
    have hw := character_torsion (F t) ht u v
    have hv := character_torsion (F t) ht s (-r)
    rw [(f t).property] at hw
    rw [hinv] at hv
    exact ⟨hw,hv⟩
  · intro ht
    exact ⟨character_torsion (w,t) ht r v,character_torsion (w,t) ht s (-u)⟩

/-- Starting with three collinear exponent vectors with the first isolated, remove the Laurent
monomial at the minimum exponent in the primitive direction. The residual polynomial
has degree at most the lattice span. Exactly those character fibers over its
root-of-unity roots contribute torsion points, and each selected full fiber lies
on the original curve. -/
theorem classify {a b c : ℂ} (ha : a ≠ 0) {x y z : ℤ × ℤ}
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hdet : (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)) :
    ∃ (u v i j : ℤ) (P : ℂ[X]) (S : Finset ℂ),
      Int.gcd u v = 1 ∧
      y = (x.1+u*i,x.2+v*i) ∧ z = (x.1+u*j,x.2+v*j) ∧
      P ≠ 0 ∧ P.natDegree ≤ (max 0 (max i j) - min 0 (min i j)).toNat ∧
      S.card ≤ P.natDegree ∧
      (∀ t, t ∈ S ↔ P.eval t = 0 ∧ IsOfFinOrder t) ∧
      (∀ w : Torus, trinomial a b c x y z w =
        (character (x.1+u*min 0 (min i j)) (x.2+v*min 0 (min i j)) w : ℂ) *
          P.eval (character u v w : ℂ)) ∧
      (∀ w : Torus, torsion w → (trinomial a b c x y z w = 0 ↔ (character u v w : ℂ) ∈ S)) ∧
      (∀ t ∈ S, ∀ w : Torus, (character u v w : ℂ) = t → trinomial a b c x y z w = 0) := by
  classical
  have hn : y.1-x.1 ≠ 0 ∨ y.2-x.2 ≠ 0 := by
    by_contra! h
    exact hxy (Prod.ext (by omega) (by omega))
  obtain ⟨u,v,i,j,hprim,hy₁,hy₂,hz₁,hz₂⟩ := primitive_direction hn hdet
  have hy : y = (x.1+u*i,x.2+v*i) := Prod.ext (by omega) (by omega)
  have hz : z = (x.1+u*j,x.2+v*j) := Prod.ext (by omega) (by omega)
  have hi : i ≠ 0 := by rintro rfl; exact hxy (by simpa using hy.symm)
  have hj : j ≠ 0 := by rintro rfl; exact hxz (by simpa using hz.symm)
  let lo := min 0 (min i j)
  let hi' := max 0 (max i j)
  let I := (-lo).toNat
  let J := (i-lo).toNat
  let K := (j-lo).toNat
  let N := (hi'-lo).toNat
  have hI : (I : ℤ) = -lo := Int.toNat_of_nonneg (by dsimp [lo];omega)
  have hJ : (J : ℤ) = i-lo := Int.toNat_of_nonneg (by dsimp [lo];omega)
  have hK : (K : ℤ) = j-lo := Int.toNat_of_nonneg (by dsimp [lo];omega)
  have hN : (N : ℤ) = hi'-lo := Int.toNat_of_nonneg (by dsimp [lo,hi'];omega)
  let P := poly a b c I J K
  have hp : P ≠ 0 := nonzero _ _ _ ha (by omega) (by omega)
  have hdeg : P.natDegree ≤ N := by
    apply degree_le
    all_goals dsimp [hi',lo] at hN;omega
  obtain ⟨S,hS,memS⟩ := torsion_values P hp
  let p := x.1+u*lo
  let q := x.2+v*lo
  have hx' : (p+u*I,q+v*I) = x := by
    apply Prod.ext <;> dsimp [p,q] <;> rw [hI] <;> ring
  have hy' : (p+u*J,q+v*J) = y := by
    rw [hy]; apply Prod.ext <;> dsimp [p,q] <;> rw [hJ] <;> ring
  have hz' : (p+u*K,q+v*K) = z := by
    rw [hz]; apply Prod.ext <;> dsimp [p,q] <;> rw [hK] <;> ring
  have hf (w : Torus) : trinomial a b c x y z w =
      (character p q w : ℂ) * P.eval (character u v w : ℂ) := by
    simpa only [hx',hy',hz'] using factor a b c p q u v I J K w
  refine ⟨u,v,i,j,P,S,hprim,hy,hz,hp,hdeg,hS,memS,hf,?_,?_⟩
  · intro w hw
    rw [hf,memS]
    simp only [mul_eq_zero, Units.ne_zero, false_or, character_torsion w hw, and_true]
  · intro t ht w hw
    rw [hf,hw,((memS t).mp ht).1,mul_zero]

end OMA.RankOneTrinomials

#print axioms OMA.RankOneTrinomials.primitive_direction
#print axioms OMA.RankOneTrinomials.split_character
#print axioms OMA.RankOneTrinomials.fiber_equiv
#print axioms OMA.RankOneTrinomials.classify
