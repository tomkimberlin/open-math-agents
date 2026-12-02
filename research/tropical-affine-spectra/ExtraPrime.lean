import Mathlib

/-!
# An ordinary spectral prime missed by max-plus evaluation

For the literal max-plus polynomial semiring, zero and the polynomials with at least
two distinct exponents form an ordinary prime ideal. The polynomial `1 + X` separates
it from the kernel of evaluation at every max-plus point, including negative infinity.

The max-plus convention here is that of G. Mikhalkin, *Tropical Geometry*, chapter 2.
The comparison uses the **ordinary ideal spectrum** of this semiring, in the affine
semiring specialization of N. Durov's *New Approach to Arakelov Geometry*,
§6.2.1–2 (https://arxiv.org/abs/0704.2030).
Original question: https://mathoverflow.net/questions/72613.
Lean formalization: @tomkimberlin.
-/

namespace MO72613.ExtraPrime

open Polynomial Tropical
open scoped Pointwise

/-- Tropical addition takes the maximum in the usual real order. Semiring zero is −∞. -/
abbrev T := Tropical (WithTop ℝᵒᵈ)
abbrev P := Polynomial T

private theorem sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → T) :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, Tropical.add_eq_zero_iff, ih]

/-- Tropical addition gives the union of the two formal supports. -/
theorem support_add_eq (p q : P) : (p + q).support = p.support ∪ q.support := by
  classical
  ext i
  simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, ne_eq, Tropical.add_eq_zero_iff,
    Finset.mem_union, Polynomial.mem_support_iff]
  tauto

/-- Tropical multiplication gives the Minkowski sum of the two formal supports. -/
theorem support_mul_eq (p q : P) : (p * q).support = p.support + q.support := by
  classical
  ext k
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul, ne_eq, sum_eq_zero_iff, Finset.mem_add]
  push Not
  constructor
  · rintro ⟨⟨i,j⟩, hij, hc⟩
    exact ⟨i, Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc), j,
      Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc), Finset.HasAntidiagonal.mem_antidiagonal.mp hij⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨(i,j), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,
      mul_ne_zero (Polynomial.mem_support_iff.mp hi) (Polynomial.mem_support_iff.mp hj)⟩

/-- The zero polynomial and all polynomials having two or more distinct nonzero terms. -/
def nonMonomial : Ideal P where
  carrier := {p | p.support.card ≠ 1}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change p.support.card ≠ 1 at hp
    change q.support.card ≠ 1 at hq
    change (p+q).support.card ≠ 1
    by_cases hp0 : p = 0
    · simpa [hp0] using hq
    have hpos := (Polynomial.support_nonempty.mpr hp0).card_pos
    rw [support_add_eq]
    have hle := Finset.card_le_card (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support))
    omega
  smul_mem' := by
    intro p q hq
    change q.support.card ≠ 1 at hq
    change (p*q).support.card ≠ 1
    by_cases hp0 : p = 0
    · simp [hp0]
    by_cases hq0 : q = 0
    · simp [hq0]
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp0
    have hpos := (Polynomial.support_nonempty.mpr hq0).card_pos
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (show 1 < q.support.card by omega)
    have hmany : 1 < (p.support + q.support).card :=
      Finset.one_lt_card.mpr ⟨i+a, Finset.mem_add.mpr ⟨i,hi,a,ha,rfl⟩,
        i+b, Finset.mem_add.mpr ⟨i,hi,b,hb,rfl⟩, by omega⟩
    rw [support_mul_eq]
    omega

@[simp] theorem mem_nonMonomial (p : P) : p ∈ nonMonomial ↔ p.support.card ≠ 1 := Iff.rfl

theorem mem_nonMonomial_iff (p : P) :
    p ∈ nonMonomial ↔ p = 0 ∨ ∃ i ∈ p.support, ∃ j ∈ p.support, i ≠ j := by
  rw [mem_nonMonomial, ← Finset.one_lt_card, ← Polynomial.card_support_eq_zero]
  omega

instance nonMonomial_isPrime : nonMonomial.IsPrime where
  ne_top' := by
    rw [ne_eq, Ideal.eq_top_iff_one, mem_nonMonomial, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  mem_or_mem' := by
    intro p q hpq
    by_contra! h
    simp only [mem_nonMonomial, not_not] at h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h.1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h.2
    simp [mem_nonMonomial, support_mul_eq, hi, hj] at hpq

def spectralPoint : PrimeSpectrum P := ⟨nonMonomial, nonMonomial_isPrime⟩

theorem one_add_X_mem : (1 + X : P) ∈ nonMonomial := by
  rw [mem_nonMonomial, support_add_eq, ← Polynomial.C_1, Polynomial.support_C one_ne_zero,
    Polynomial.support_X]
  decide

/-- The usual evaluation point corresponds to the kernel of evaluation into the tropical semifield. -/
noncomputable def evaluationPoint (t : T) : PrimeSpectrum P :=
  PrimeSpectrum.comap (Polynomial.evalRingHom t) ⟨⊥, Ideal.isPrime_bot⟩

theorem evaluationPoint_mem_basicOpen (t : T) :
    evaluationPoint t ∈ PrimeSpectrum.basicOpen (1 + X : P) := by
  rw [PrimeSpectrum.mem_basicOpen]
  change Polynomial.eval t (1 + X : P) ∉ (⊥ : Ideal T)
  simp [Tropical.add_eq_zero_iff]

theorem spectralPoint_not_mem_basicOpen :
    spectralPoint ∉ PrimeSpectrum.basicOpen (1 + X : P) := by
  exact fun h ↦ (PrimeSpectrum.mem_basicOpen _ _).mp h one_add_X_mem

/-- Every tropical point lands in a single proper basic open of the ordinary spectrum. -/
theorem evaluation_range_in_proper_open :
    Set.range evaluationPoint ⊆ (PrimeSpectrum.basicOpen (1 + X : P) : Set (PrimeSpectrum P)) ∧
      spectralPoint ∉ PrimeSpectrum.basicOpen (1 + X : P) :=
  ⟨by rintro _ ⟨t, rfl⟩; exact evaluationPoint_mem_basicOpen t, spectralPoint_not_mem_basicOpen⟩

theorem spectralPoint_not_evaluation : spectralPoint ∉ Set.range evaluationPoint :=
  fun h ↦ spectralPoint_not_mem_basicOpen (evaluation_range_in_proper_open.1 h)

/-- The zero polynomial together with every polynomial having a positive exponent. -/
def positiveDegree : Ideal P where
  carrier := {p | p = 0 ∨ ∃ i ∈ p.support, 0 < i}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro p q hp hq
    obtain rfl | ⟨i, hi, hpos⟩ := hp
    · simpa using hq
    · right
      exact ⟨i, support_add_eq p q ▸ Finset.mem_union_left _ hi, hpos⟩
  smul_mem' := by
    intro p q hq
    by_cases hp0 : p = 0
    · left; simp [hp0]
    obtain rfl | ⟨i, hi, hpos⟩ := hq
    · left; simp
    · right
      obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr hp0
      exact ⟨j+i, support_mul_eq p q ▸ Finset.mem_add.mpr ⟨j,hj,i,hi,rfl⟩, by omega⟩

theorem not_mem_positiveDegree_iff (p : P) :
    p ∉ positiveDegree ↔ ∃ c : T, c ≠ 0 ∧ p = C c := by
  change ¬(p = 0 ∨ ∃ i ∈ p.support, 0 < i) ↔ _
  constructor
  · intro h
    have hp := (not_or.mp h).1
    have hpos := (not_or.mp h).2
    have heq : p = C (p.coeff 0) := by
      ext i
      obtain rfl | hi := Nat.eq_zero_or_pos i
      · simp
      · have hz : p.coeff i = 0 := by
          by_contra hn
          exact hpos ⟨i, Polynomial.mem_support_iff.mpr hn, hi⟩
        simp [hz, Polynomial.coeff_C, hi.ne']
    exact ⟨_, fun hc ↦ hp (heq.trans (by simp [hc])), heq⟩
  · rintro ⟨c, hc, rfl⟩
    simp [Polynomial.support_C hc, hc]

/-- Every finite max-plus scalar is multiplicatively invertible by negating its real coordinate. -/
theorem isUnit_of_ne_zero (c : T) (hc : c ≠ 0) : IsUnit c := by
  have ht : untrop c ≠ ⊤ := fun ht ↦ hc (untrop_injective ht)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ht
  have heq : trop (r : WithTop ℝᵒᵈ) = c := untrop_injective hr
  refine ⟨⟨c, trop ((-r : ℝᵒᵈ) : WithTop ℝᵒᵈ), ?_, ?_⟩, rfl⟩
  · rw [← heq]
    apply untrop_injective
    simp
  · rw [mul_comm, ← heq]
    apply untrop_injective
    simp

/-- Every proper ideal is contained in the ideal of nonunits. -/
theorem le_positiveDegree_of_ne_top (I : Ideal P) (hI : I ≠ ⊤) : I ≤ positiveDegree := by
  intro p hp
  by_contra h
  obtain ⟨c, hc, rfl⟩ := (not_mem_positiveDegree_iff p).mp h
  exact hI (I.eq_top_of_isUnit_mem hp (Polynomial.isUnit_C.mpr (isUnit_of_ne_zero c hc)))

instance positiveDegree_isMaximal : positiveDegree.IsMaximal := by
  refine Ideal.isMaximal_def.mpr ⟨?_, ?_⟩
  · refine (Ideal.ne_top_iff_one _).mpr ?_
    exact (not_mem_positiveDegree_iff _).mpr ⟨1, one_ne_zero, Polynomial.C_1.symm⟩
  · intro J hJ
    by_contra hne
    exact hJ.not_ge (le_positiveDegree_of_ne_top J hne)

theorem unique_maximal (I : Ideal P) (hI : I.IsMaximal) : I = positiveDegree :=
  hI.eq_of_le positiveDegree_isMaximal.ne_top (le_positiveDegree_of_ne_top I hI.ne_top)

theorem X_not_mem_nonMonomial : (X : P) ∉ nonMonomial := by
  simp [mem_nonMonomial, Polynomial.support_X]

theorem X_mem_positiveDegree : (X : P) ∈ positiveDegree :=
  Or.inr ⟨1, by simp [Polynomial.support_X], by decide⟩

theorem X_mem_evaluation_zero : (X : P) ∈ (evaluationPoint 0).asIdeal := by
  change Polynomial.eval (0 : T) X ∈ (⊥ : Ideal T)
  simp

theorem nonMonomial_lt_positiveDegree : nonMonomial < positiveDegree :=
  lt_of_le_of_ne (le_positiveDegree_of_ne_top _ nonMonomial_isPrime.ne_top)
    fun heq ↦ X_not_mem_nonMonomial (heq ▸ X_mem_positiveDegree)

theorem evaluation_zero_lt_positiveDegree : (evaluationPoint 0).asIdeal < positiveDegree := by
  refine lt_of_le_of_ne (le_positiveDegree_of_ne_top _ (evaluationPoint 0).isPrime.ne_top) ?_
  intro heq
  have hp : (1 + X : P) ∈ positiveDegree := nonMonomial_lt_positiveDegree.le one_add_X_mem
  exact (PrimeSpectrum.mem_basicOpen _ _).mp (evaluationPoint_mem_basicOpen 0) (heq ▸ hp)

/-- The two intermediate primes above zero and below the unique maximal ideal
are incomparable. This exhibits a four-element diamond as a subposet. -/
theorem diamond :
    (⊥ : Ideal P) < nonMonomial ∧ (⊥ : Ideal P) < (evaluationPoint 0).asIdeal ∧
    nonMonomial < positiveDegree ∧ (evaluationPoint 0).asIdeal < positiveDegree ∧
    ¬nonMonomial ≤ (evaluationPoint 0).asIdeal ∧ ¬(evaluationPoint 0).asIdeal ≤ nonMonomial := by
  have h₁ := (PrimeSpectrum.mem_basicOpen _ _).mp (evaluationPoint_mem_basicOpen 0)
  have h₂ : (1 + X : P) ≠ 0 := by
    intro hzero
    exact h₁ (hzero ▸ (evaluationPoint 0).asIdeal.zero_mem)
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, bot_lt_iff_ne_bot.mpr ?_, nonMonomial_lt_positiveDegree,
    evaluation_zero_lt_positiveDegree, fun h ↦ h₁ (h one_add_X_mem),
    fun h ↦ X_not_mem_nonMonomial (h X_mem_evaluation_zero)⟩
  · intro h
    exact h₂ (Ideal.mem_bot.mp (h ▸ one_add_X_mem))
  · intro h
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ X_mem_evaluation_zero))

/-- The nonmonomials and X together generate the unique maximal ideal. -/
theorem positiveDegree_le_of_contains {I : Ideal P}
    (hP : nonMonomial ≤ I) (hX : (X : P) ∈ I) : positiveDegree ≤ I := by
  intro p hp
  by_cases hp' : p ∈ nonMonomial
  · exact hP hp'
  have hone : p.support.card = 1 := not_not.mp hp'
  obtain ⟨k, c, hc, rfl⟩ := Polynomial.card_support_eq_one.mp hone
  cases k with
  | zero =>
    have hm := (not_mem_positiveDegree_iff (C c)).mpr ⟨c, hc, rfl⟩
    exact (hm (by simpa using hp)).elim
  | succ k => exact I.mul_mem_left _ (I.pow_mem_of_mem hX _ (Nat.succ_pos _))

/-- The only prime ideals lying over the nonmonomial prime are itself and the
unique maximal ideal. In particular they give its entire specialization closure. -/
theorem primes_above_nonMonomial (I : Ideal P) (hI : I.IsPrime) (hP : nonMonomial ≤ I) :
    I = nonMonomial ∨ I = positiveDegree := by
  by_cases hX : (X : P) ∈ I
  · exact Or.inr (le_antisymm (le_positiveDegree_of_ne_top _ hI.ne_top)
      (positiveDegree_le_of_contains hP hX))
  · left
    refine le_antisymm ?_ hP
    intro p hp
    by_contra hp'
    have hone : p.support.card = 1 := not_not.mp hp'
    obtain ⟨k,c,hc,rfl⟩ := Polynomial.card_support_eq_one.mp hone
    cases hI.mem_or_mem hp with
    | inl hC => exact hI.ne_top (I.eq_top_of_isUnit_mem hC (Polynomial.isUnit_C.mpr
        (isUnit_of_ne_zero c hc)))
    | inr hpow => exact hX (hI.mem_of_pow_mem k hpow)

def closedPoint : PrimeSpectrum P := ⟨positiveDegree, positiveDegree_isMaximal.isPrime⟩

theorem closure_spectralPoint :
    closure ({spectralPoint} : Set (PrimeSpectrum P)) = {spectralPoint, closedPoint} := by
  ext x
  rw [← PrimeSpectrum.le_iff_mem_closure]
  change nonMonomial ≤ x.asIdeal ↔ _
  constructor
  · intro hx
    rcases primes_above_nonMonomial _ x.isPrime hx with hp | hp
    · exact Or.inl (PrimeSpectrum.ext hp)
    · exact Or.inr (PrimeSpectrum.ext hp)
  · rintro (rfl | hx)
    · exact le_rfl
    · obtain rfl : x = closedPoint := hx
      exact nonMonomial_lt_positiveDegree.le

/-- Although the prime contains 1 + X, no semiring homomorphism into any nontrivial
semiring can send this polynomial to zero. Its kernel therefore misses this prime. -/
theorem map_one_add_X_ne_zero {S : Type*} [Semiring S] [Nontrivial S] (f : P →+* S) :
    f (1 + X) ≠ 0 := by
  intro h
  have hidem : (1 : P) + 1 = 1 := by
    ext i
    exact Tropical.add_self _
  have habsorb : (1 : P) + (1 + X) = 1 + X := by rw [← add_assoc, hidem]
  have heq := congrArg f habsorb
  rw [map_add, map_one, h, add_zero] at heq
  exact one_ne_zero heq

theorem nonMonomial_ne_kernel {S : Type*} [Semiring S] [Nontrivial S] (f : P →+* S) :
    nonMonomial ≠ RingHom.ker f := by
  intro h
  have hmem : (1 + X : P) ∈ RingHom.ker f := h ▸ one_add_X_mem
  exact map_one_add_X_ne_zero f hmem

end MO72613.ExtraPrime
