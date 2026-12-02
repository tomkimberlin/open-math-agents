import Mathlib

/-! Point ideals in the univariate tropical polynomial semiring. See D. Maclagan
and F. Rincón, *Tropical ideals*, FPSAC 2016, Example 2.6, for the ideal of polynomials whose
bend locus contains a given point. The coefficients here use literal max-plus
real arithmetic: Mathlib's tropical minimum is taken in the opposite real order. -/

open Finset Polynomial Tropical

namespace MO72613.Bend

abbrev T := Tropical (WithTop ℝᵒᵈ)
abbrev P := Polynomial T

private lemma sum_le_term {J : Type*} (s : Finset J) (f : J → T) {i : J} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  change untrop (∑ j ∈ s, f j) ≤ untrop (f i)
  rw [Finset.untrop_sum']
  exact Finset.inf_le hi

private lemma sum_attained {J : Type*} (s : Finset J) (f : J → T) (hs : s.Nonempty) :
    ∃ i ∈ s, f i = ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨i, by simp, by simp⟩
    obtain ⟨j,hj,hval⟩ := ih hne
    rcases le_total (f i) (∑ j ∈ s, f j) with h | h
    · exact ⟨i, by simp, (Tropical.add_eq_left h).symm⟩
    · exact ⟨j, Finset.mem_insert_of_mem hj,hval.trans (Tropical.add_eq_right h).symm⟩

noncomputable def weight (a : T) (p : P) (i : ℕ) := p.coeff i * a^i
def Optimal (a : T) (p : P) (i : ℕ) : Prop := weight a p i = p.eval a

/-- Zero is included: every weight of the zero polynomial has the all-zero
value. For every nonzero polynomial at a finite point, optimal exponents lie
in the support, as proved below. -/
def Bends (a : T) (p : P) : Prop :=
  ∃ i j : ℕ, i ≠ j ∧ Optimal a p i ∧ Optimal a p j

private lemma eval_eq_weights (a : T) (p : P) :
    p.eval a = ∑ i ∈ p.support, weight a p i := by
  rw [Polynomial.eval_eq_sum]
  rfl

theorem eval_le (a : T) (p : P) (i : ℕ) : p.eval a ≤ weight a p i := by
  classical
  by_cases h : i ∈ p.support
  · rw [eval_eq_weights]; exact sum_le_term _ _ h
  · rw [weight, Polynomial.notMem_support_iff.mp h, zero_mul]
    exact le_top

private lemma opt_exists (a : T) (p : P) : ∃ i, Optimal a p i := by
  by_cases h : p = 0
  · subst p; exact ⟨0, by simp [Optimal,weight]⟩
  obtain ⟨i,_,hv⟩ := sum_attained _ (weight a p) (Polynomial.support_nonempty.mpr h)
  exact ⟨i, hv.trans (eval_eq_weights a p).symm⟩

private lemma bends_zero (a : T) : Bends a 0 :=
  ⟨0,1,by decide,by simp [Optimal, weight],by simp [Optimal, weight]⟩

private lemma eval_ne_zero (a : T) (ha : a ≠ 0) (p : P) (hp : p ≠ 0) : p.eval a ≠ 0 := by
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr hp
  intro he
  have hh := eval_le a p i
  rw [he] at hh
  have hz : weight a p i = 0 := le_antisymm le_top hh
  exact (mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero _ ha)) hz

theorem optimal_mem_support (a : T) (ha : a ≠ 0) {p : P} (hp : p ≠ 0) {i : ℕ}
    (hi : Optimal a p i) : i ∈ p.support := by
  apply Polynomial.mem_support_iff.mpr
  intro h
  exact eval_ne_zero a ha p hp (hi.symm.trans (by simp [weight,h]))

private lemma opt_add (a : T) {p q : P} {i : ℕ} (hi : Optimal a p i)
    (hle : p.eval a ≤ q.eval a) : Optimal a (p+q) i := by
  have hc : weight a p i ≤ weight a q i := hi ▸ hle.trans (eval_le a q i)
  unfold Optimal
  simp only [weight, Polynomial.coeff_add, add_mul, Polynomial.eval_add]
  exact (Tropical.add_eq_left hc).trans (hi.trans (Tropical.add_eq_left hle).symm)

private lemma bends_add (a : T) {p q : P} (hp : Bends a p) (hq : Bends a q) : Bends a (p+q) := by
  rcases le_total (p.eval a) (q.eval a) with h | h
  · obtain ⟨i,j,hn,h1,h2⟩ := hp
    exact ⟨i,j,hn,opt_add a h1 h,opt_add a h2 h⟩
  · rw [add_comm]
    obtain ⟨i,j,hn,h1,h2⟩ := hq
    exact ⟨i,j,hn,opt_add a h1 h,opt_add a h2 h⟩

private lemma weight_mul (a : T) (p q : P) (k : ℕ) :
    weight a (p*q) k = ∑ u ∈ Finset.HasAntidiagonal.antidiagonal k, weight a p u.1 * weight a q u.2 := by
  rw [weight, Polynomial.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hu, pow_add, weight, weight]
  ac_rfl

private lemma opt_product (a : T) {p q : P} {i j : ℕ} (hi : Optimal a p i) (hj : Optimal a q j) :
    Optimal a (p*q) (i+j) := by
  apply le_antisymm _ (eval_le a _ _)
  rw [weight_mul, Polynomial.eval_mul, ← hi, ← hj]
  exact sum_le_term _ _ (i := (i,j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma bends_mul (a : T) (p : P) {q : P} (hq : Bends a q) : Bends a (p*q) := by
  obtain ⟨k,hk⟩ := opt_exists a p
  obtain ⟨i,j,hn,hi,hj⟩ := hq
  exact ⟨k+i,k+j,by omega,opt_product a hk hi,opt_product a hk hj⟩

private lemma equal_factors {a b x y : T} (hx : a ≤ x) (hy : b ≤ y)
    (hne : a*b ≠ 0) (heq : x*y = a*b) : x=a ∧ y=b := by
  have hxu : x ≠ 0 := fun hz => hne (by simpa [hz] using heq.symm)
  have hyu : y ≠ 0 := fun hz => hne (by simpa [hz] using heq.symm)
  have hau : a ≠ 0 := fun hz => hne (by simp [hz])
  have hbu : b ≠ 0 := fun hz => hne (by simp [hz])
  have finite (t : T) (ht : t ≠ 0) : ∃ r : ℝ, t = trop ((OrderDual.toDual r : ℝᵒᵈ) : WithTop ℝᵒᵈ) := by
    have hu : untrop t ≠ ⊤ := fun hh => ht (untrop_injective (hh.trans untrop_zero.symm))
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hu
    exact ⟨r, untrop_injective hr.symm⟩
  obtain ⟨a',rfl⟩ := finite _ hau
  obtain ⟨b',rfl⟩ := finite _ hbu
  obtain ⟨x',rfl⟩ := finite _ hxu
  obtain ⟨y',rfl⟩ := finite _ hyu
  have hx' : OrderDual.toDual a' ≤ OrderDual.toDual x' := WithTop.coe_le_coe.mp hx
  change x' ≤ a' at hx'
  have hy' : OrderDual.toDual b' ≤ OrderDual.toDual y' := WithTop.coe_le_coe.mp hy
  change y' ≤ b' at hy'
  have he' : x'+y'=a'+b' := WithTop.coe_injective (α := ℝᵒᵈ) (congrArg untrop heq)
  have h1 : x'=a' := by linarith
  have h2 : y'=b' := by linarith
  subst x'; subst y'
  exact ⟨rfl,rfl⟩

private lemma opt_product_split (a : T) (ha : a ≠ 0) {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    {k : ℕ} (hk : Optimal a (p*q) k) :
    ∃ i j, i+j=k ∧ Optimal a p i ∧ Optimal a q j := by
  let F (u : ℕ × ℕ) := weight a p u.1 * weight a q u.2
  have hn : (Finset.HasAntidiagonal.antidiagonal k).Nonempty :=
    ⟨(0,k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add k)⟩
  obtain ⟨⟨i,j⟩,hm,he⟩ := sum_attained _ F hn
  have hprod : weight a p i * weight a q j = p.eval a * q.eval a := by
    calc
      _ = _ := he
      _ = weight a (p*q) k := (weight_mul a p q k).symm
      _ = (p*q).eval a := hk
      _ = _ := Polynomial.eval_mul
  refine ⟨i,j,Finset.HasAntidiagonal.mem_antidiagonal.mp hm,?_⟩
  exact equal_factors (eval_le a p i) (eval_le a q j)
    (mul_ne_zero (eval_ne_zero a ha p hp) (eval_ne_zero a ha q hq)) hprod

/-- Each optimal exponent of the product is a sum of two optimal exponents,
and every such sum is optimal in the product. The nonzero assumptions keep the
optimal sets inside the support. -/
theorem optimal_mul_iff {a : T} (ha : a ≠ 0) {p q : P} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    Optimal a (p*q) k ↔ ∃ i j, i+j=k ∧ Optimal a p i ∧ Optimal a q j := by
  constructor
  · exact opt_product_split a ha hp hq
  · rintro ⟨i,j,rfl,hi,hj⟩
    exact opt_product a hi hj

noncomputable def bendIdeal (a : T) : Ideal P where
  carrier := {p | Bends a p}
  zero_mem' := bends_zero a
  add_mem' := bends_add a
  smul_mem' := bends_mul a

@[simp] theorem mem_bendIdeal (a : T) (p : P) : p ∈ bendIdeal a ↔ Bends a p := Iff.rfl

theorem prime_bendIdeal {a : T} (ha : a ≠ 0) : (bendIdeal a).IsPrime where
  ne_top' := by
    rw [ne_eq, Ideal.eq_top_iff_one, mem_bendIdeal]
    rintro ⟨i,j,hn,hi,hj⟩
    have h0 := optimal_mem_support a ha (p := 1) one_ne_zero hi
    have h1 := optimal_mem_support a ha (p := 1) one_ne_zero hj
    rw [← Polynomial.C_1, Polynomial.support_C (one_ne_zero : (1 : T) ≠ 0)] at h0 h1
    simp only [Finset.mem_singleton] at h0 h1
    exact hn (h0.trans h1.symm)
  mem_or_mem' := by
    intro p q h
    change Bends a p ∨ Bends a q
    by_contra! hh
    have hp : p ≠ 0 := fun he => hh.1 (he ▸ bends_zero a)
    have hq : q ≠ 0 := fun he => hh.2 (he ▸ bends_zero a)
    obtain ⟨k,l,hkl,hk,hl⟩ := h
    obtain ⟨i,j,hk',hi,hj⟩ := opt_product_split a ha hp hq hk
    obtain ⟨v,w,hl',hv,hw⟩ := opt_product_split a ha hp hq hl
    by_cases hidx : i=v
    · exact hh.2 ⟨j,w,by omega,hj,hw⟩
    · exact hh.1 ⟨i,v,hidx,hi,hv⟩

/-- Membership agrees with the usual two-distinct-support-exponents definition. -/
theorem mem_iff_two_maximizers {a : T} (ha : a ≠ 0) (p : P) :
    p ∈ bendIdeal a ↔ p = 0 ∨ ∃ i ∈ p.support, ∃ j ∈ p.support, i ≠ j ∧
      p.coeff i * a^i = p.eval a ∧ p.coeff j * a^j = p.eval a := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    by_cases hp : p=0
    · exact Or.inl hp
    · exact Or.inr ⟨i,optimal_mem_support a ha hp hi,j,optimal_mem_support a ha hp hj,hij,hi,hj⟩
  · rintro (rfl | ⟨i,_,j,_,hij,hi,hj⟩)
    · exact bends_zero a
    · exact ⟨i,j,hij,hi,hj⟩

/-- The binomial X plus b singles out the point b. -/
theorem linear_mem_iff {a : T} (ha : a ≠ 0) (b : T) :
    ((C b + X : P) ∈ bendIdeal a) ↔ a = b := by
  have w0 : weight a (C b+X) 0 = b := by simp [weight]
  have w1 : weight a (C b+X) 1 = a := by simp [weight]
  have hpoly : (C b+X : P) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : P => p.coeff 1) h
    simp at hh
  have restricted (i : ℕ) (h : Optimal a (C b+X) i) : i=0 ∨ i=1 := by
    have hn := Polynomial.mem_support_iff.mp (optimal_mem_support _ ha hpoly h)
    by_contra! hij
    simp [Polynomial.coeff_C,Polynomial.coeff_X,hij.1] at hn
    exact hij.2 hn.symm
  constructor
  · rintro ⟨i,j,hn,hi,hj⟩
    have h := hi.trans hj.symm
    rcases restricted i hi with rfl|rfl <;> rcases restricted j hj with rfl|rfl
    · exact False.elim (hn rfl)
    · exact w1.symm.trans (h.symm.trans w0)
    · exact w1.symm.trans (h.trans w0)
    · exact False.elim (hn rfl)
  · rintro rfl
    have ev : (C a+X).eval a = a := by simp
    exact ⟨0,1,by decide,w0.trans ev.symm,w1.trans ev.symm⟩

noncomputable def finitePoint (r : ℝ) : T := trop ((OrderDual.toDual r : ℝᵒᵈ) : WithTop ℝᵒᵈ)

/-- The ordinary ideal-prime associated to a finite tropical bend point. -/
noncomputable def finiteBendPrime (r : ℝ) : PrimeSpectrum P :=
  ⟨bendIdeal (finitePoint r), prime_bendIdeal (Tropical.trop_coe_ne_zero _)⟩

theorem finiteBendPrime_injective : Function.Injective finiteBendPrime := by
  intro r s h
  have hm : (C (finitePoint r)+X : P) ∈ (finiteBendPrime r).asIdeal :=
    (linear_mem_iff (Tropical.trop_coe_ne_zero _) _).mpr rfl
  rw [h] at hm
  have eq := (linear_mem_iff (a := finitePoint s) (Tropical.trop_coe_ne_zero _) _).mp hm
  exact Eq.symm (WithTop.coe_injective (α := ℝᵒᵈ) (congrArg Tropical.untrop eq))

end MO72613.Bend

#print axioms MO72613.Bend.prime_bendIdeal
#print axioms MO72613.Bend.mem_iff_two_maximizers
#print axioms MO72613.Bend.linear_mem_iff
#print axioms MO72613.Bend.finiteBendPrime_injective
