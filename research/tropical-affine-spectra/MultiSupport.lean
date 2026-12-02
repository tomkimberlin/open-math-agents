import EvaluationCenters
import ExtraPrime

/-! # The closed set above the tropical nonmonomial prime

For the formal polynomial algebra over the max-plus reals, in any set of
variables, the primes above the nonmonomial prime form a Boolean lattice.
The point indexed by a subset of variables is the union of the nonmonomial
prime and the evaluation center of that coordinate face.
-/

namespace OMA.TropicalCenters.MultiSupport
open MvPolynomial
open scoped Pointwise
noncomputable section

variable {σ : Type*}

private theorem sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → T) :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, Tropical.add_eq_zero_iff, ih]

theorem support_add_eq (p q : MvPolynomial σ T) [DecidableEq σ] :
    (p + q).support = p.support ∪ q.support := by
  ext i
  simp only [Finset.mem_union, mem_support_iff, coeff_add, ne_eq, Tropical.add_eq_zero_iff]
  tauto

theorem support_mul_eq (p q : MvPolynomial σ T) [DecidableEq σ] :
    (p * q).support = p.support + q.support := by
  classical
  ext k
  rw [mem_support_iff, coeff_mul, ne_eq, sum_eq_zero_iff, Finset.mem_add]
  push Not
  constructor
  · rintro ⟨⟨i,j⟩, hij, hc⟩
    exact ⟨i, mem_support_iff.mpr (left_ne_zero_of_mul hc), j,
      mem_support_iff.mpr (right_ne_zero_of_mul hc), Finset.HasAntidiagonal.mem_antidiagonal.mp hij⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨(i,j), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,
      mul_ne_zero (mem_support_iff.mp hi) (mem_support_iff.mp hj)⟩

private theorem nonmonomial_add (p q : MvPolynomial σ T) (hp : p ≠ 0)
    (hm : p.support.card ≠ 1) : (p+q).support.card ≠ 1 := by
  classical
  rw [support_add_eq]
  have hpos := (support_nonempty.mpr hp).card_pos
  have hle := Finset.card_le_card (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support))
  omega

def nonMonomial (σ : Type*) : Ideal (MvPolynomial σ T) where
  carrier := {p | p.support.card ≠ 1}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    by_cases hp0 : p = 0
    · simpa [hp0] using hq
    · exact nonmonomial_add p q hp0 hp
  smul_mem' := by
    classical
    intro p q hq
    change q.support.card ≠ 1 at hq
    change (p*q).support.card ≠ 1
    by_cases hp0 : p = 0
    · simp [hp0]
    by_cases hq0 : q = 0
    · simp [hq0]
    obtain ⟨i, hi⟩ := support_nonempty.mpr hp0
    have hpos := (support_nonempty.mpr hq0).card_pos
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (show 1 < q.support.card by omega)
    have hmany : 1 < (p.support + q.support).card :=
      Finset.one_lt_card.mpr ⟨i+a, Finset.mem_add.mpr ⟨i,hi,a,ha,rfl⟩,
        i+b, Finset.mem_add.mpr ⟨i,hi,b,hb,rfl⟩, fun e => hne (add_left_cancel e)⟩
    rw [support_mul_eq]
    omega

@[simp] theorem mem_nonMonomial (p : MvPolynomial σ T) :
    p ∈ nonMonomial σ ↔ p.support.card ≠ 1 := Iff.rfl

instance nonMonomial_isPrime : (nonMonomial σ).IsPrime where
  ne_top' := by simp [Ideal.eq_top_iff_one]
  mem_or_mem' := by
    classical
    intro p q hpq
    by_contra! h
    simp only [mem_nonMonomial, not_not] at h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h.1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h.2
    simp [mem_nonMonomial, support_mul_eq, hi, hj] at hpq

def supportPoint (σ : Type*) : PrimeSpectrum (MvPolynomial σ T) :=
  ⟨nonMonomial σ, nonMonomial_isPrime⟩

/-- Adding the monomials belonging to a coordinate face to the nonmonomial
prime is an honest set-theoretic union of ideals in this particular case. -/
def faceIdeal (s : Set σ) : Ideal (MvPolynomial σ T) where
  carrier := {p | p ∈ nonMonomial σ ∨ p ∈ (affineCenter (facePoint s)).asIdeal}
  zero_mem' := Or.inl (nonMonomial σ).zero_mem
  add_mem' := by
    intro p q hp hq
    by_cases hp0 : p = 0
    · simpa [hp0] using hq
    by_cases hq0 : q = 0
    · simpa [hq0] using hp
    rcases hp with hp | hp
    · exact Or.inl (nonmonomial_add p q hp0 hp)
    rcases hq with hq | hq
    · left
      rw [add_comm]
      exact nonmonomial_add q p hq0 hq
    · exact Or.inr ((affineCenter (facePoint s)).asIdeal.add_mem hp hq)
  smul_mem' := by
    intro p q hq
    exact hq.imp ((nonMonomial σ).mul_mem_left p) ((affineCenter (facePoint s)).asIdeal.mul_mem_left p)

instance faceIdeal_isPrime (s : Set σ) : (faceIdeal s).IsPrime where
  ne_top' := by
    apply (Ideal.ne_top_iff_one _).mpr
    exact not_or.mpr ⟨nonMonomial_isPrime.one_notMem, (affineCenter (facePoint s)).isPrime.one_notMem⟩
  mem_or_mem' := by
    intro p q hpq
    rcases hpq with h | h
    · exact (nonMonomial_isPrime.mem_or_mem h).imp Or.inl Or.inl
    · exact ((affineCenter (facePoint s)).isPrime.mem_or_mem h).imp Or.inr Or.inr

@[simp] theorem X_mem_faceIdeal (i : σ) (s : Set σ) :
    X i ∈ faceIdeal s ↔ i ∈ s := by
  change (X i ∈ nonMonomial σ ∨ eval (facePoint s) (X i) = 0) ↔ i ∈ s
  simp [support_X]

/-- A prime containing every nonmonomial is determined by the variables it contains. -/
theorem prime_eq_faceIdeal (q : PrimeSpectrum (MvPolynomial σ T))
    (hq : supportPoint σ ≤ q) : q.asIdeal = faceIdeal {i | X i ∈ q.asIdeal} := by
  classical
  let s : Set σ := {i | X i ∈ q.asIdeal}
  have hcenter : (affineCenter (facePoint s)).asIdeal ≤ q.asIdeal := by
    rw [center_ideal_eq_span, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (facePoint_eq_zero s i).mp hi
  apply le_antisymm
  · intro p hp
    by_cases hm : p ∈ nonMonomial σ
    · exact Or.inl hm
    right
    change p ∈ (affineCenter (facePoint s)).asIdeal
    obtain ⟨m, hm'⟩ := Finset.card_eq_one.mp (not_not.mp hm)
    have hc : coeff m p ≠ 0 := mem_support_iff.mp (hm' ▸ Finset.mem_singleton_self m)
    have heq : p = C (coeff m p) * m.prod (fun i n => (X i : MvPolynomial σ T)^n) := by
      calc p = ∑ k ∈ p.support, monomial k (coeff k p) := p.as_sum
           _ = _ := by rw [hm']; simp [monomial_eq]
    rw [heq] at hp ⊢
    rcases q.isPrime.mem_or_mem hp with h | h
    · have hu := (MO72613.ExtraPrime.isUnit_of_ne_zero _ hc).map (C (σ := σ))
      exact (q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem h hu)).elim
    · apply (affineCenter (facePoint s)).asIdeal.mul_mem_left
      change (∏ i ∈ m.support, (X i : MvPolynomial σ T) ^ m i) ∈ q.asIdeal at h
      obtain ⟨i, hi, hh⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      have hs : i ∈ s := q.isPrime.mem_of_pow_mem _ hh
      have hvar : X i ∈ (affineCenter (facePoint s)).asIdeal := by
        change eval (facePoint s) (X i) = 0
        simpa using (facePoint_eq_zero s i).mpr hs
      apply Ideal.IsPrime.prod_mem_iff.mpr
      exact ⟨i, hi, (affineCenter (facePoint s)).asIdeal.pow_mem_of_mem hvar _ (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hi))⟩
  · intro p hp
    exact hp.elim (fun h => hq h) (fun h => hcenter h)

def facePrime (s : Set σ) : PrimeSpectrum (MvPolynomial σ T) := ⟨faceIdeal s, faceIdeal_isPrime s⟩

/-- The specialization closure of the nonmonomial prime, with its inclusion order. -/
def closedSupportOrderIso :
    Set σ ≃o ↥(closure ({supportPoint σ} : Set (PrimeSpectrum (MvPolynomial σ T)))) where
  toFun s := ⟨facePrime s, by
    rw [← PrimeSpectrum.le_iff_mem_closure]
    exact fun _ hp => Or.inl hp⟩
  invFun q := {i | X i ∈ q.val.asIdeal}
  left_inv s := by ext i; exact X_mem_faceIdeal i s
  right_inv q := by
    apply Subtype.ext
    exact PrimeSpectrum.ext (prime_eq_faceIdeal q.val (by rw [PrimeSpectrum.le_iff_mem_closure]; exact q.property)).symm
  map_rel_iff' := by
    intro s t
    constructor
    · intro h i hi
      exact (X_mem_faceIdeal i t).mp (h ((X_mem_faceIdeal i s).mpr hi))
    · intro h p hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · right
        apply (center_le_iff (facePoint s) (facePoint t)).2 _ hp
        simpa [Set.subset_def] using h

/-- The proper affine open containing every evaluation misses the entire
Boolean closed subset above the nonmonomial prime. -/
theorem basicOpen_separates (i : σ) :
    Set.range (affineCenter (σ := σ)) ⊆
      (PrimeSpectrum.basicOpen (1 + X (R := T) i) : Set (PrimeSpectrum (MvPolynomial σ T))) ∧
    Disjoint (closure ({supportPoint σ} : Set (PrimeSpectrum (MvPolynomial σ T))))
      (PrimeSpectrum.basicOpen (1 + X (R := T) i) : Set (PrimeSpectrum (MvPolynomial σ T))) := by
  classical
  have hsingle : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := by simp
  have hm : 1 + X i ∈ nonMonomial σ := by
    simp [support_add_eq, support_X, Ne.symm hsingle]
  constructor
  · rintro _ ⟨x,rfl⟩
    change affineCenter x ∈ PrimeSpectrum.basicOpen (1 + X i)
    rw [PrimeSpectrum.mem_basicOpen]
    change eval x (1 + X i) ≠ 0
    simp [Tropical.add_eq_zero_iff]
  · rw [Set.disjoint_left]
    intro q hq hop
    have hin : supportPoint σ ≤ q := (PrimeSpectrum.le_iff_mem_closure _ _).mpr hq
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hop (hin hm)

theorem finite_closed_support (n : ℕ) :
    Nat.card ↥(closure ({supportPoint (Fin n)} : Set (PrimeSpectrum (MvPolynomial (Fin n) T)))) = 2^n := by
  rw [← Nat.card_congr (closedSupportOrderIso (σ := Fin n)).toEquiv]
  simp [Nat.card_eq_fintype_card]

end
end OMA.TropicalCenters.MultiSupport

#print axioms OMA.TropicalCenters.MultiSupport.closedSupportOrderIso
#print axioms OMA.TropicalCenters.MultiSupport.finite_closed_support
#print axioms OMA.TropicalCenters.MultiSupport.basicOpen_separates
