import OMAReductions.R_oeis_a281312_R1

/-! The OEIS comment about prime terms of A281312 refers to membership in A258429.
This file compares that inclusion with the stronger four-value equality in the
accepted project statement. It uses the accepted divisor-sum characterization. -/

namespace A281312Source
open ArithmeticFunction OMA.S_oeis_a281312 OMA.R_oeis_a281312_R1

/-- The defining condition in OEIS A258429, with τ represented by σ₀. -/
def A258429 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, p-1 = (sigma 0 (p-1) - 1)^k

def sourceInclusion : Prop := ∀ p ∈ S, p.Prime → A258429 p

def pairAt (t : ℕ) : Prop := (2 ^ 2 ^ t + 1).Prime ∧ (2 ^ (2 ^ t + 3) - 1).Prime

theorem fermat_mem_iff (t : ℕ) :
    A258429 (2 ^ 2 ^ t + 1) ↔ (2 ^ 2 ^ t + 1).Prime ∧ ∃ u : ℕ, t = 2 ^ u := by
  rw [A258429, Nat.add_sub_cancel, sigma_zero_apply_prime_pow Nat.prime_two, Nat.add_sub_cancel]
  simp only [← pow_mul, Nat.pow_right_inj (by decide : 2 ≤ 2)]
  have h : (∃ k, 2 ^ t = t*k) ↔ t ∣ 2^t := Iff.rfl
  rw [h, Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨hp, u, _, rfl⟩
    exact ⟨hp,u,rfl⟩
  · rintro ⟨hp, u, rfl⟩
    exact ⟨hp,u,(Nat.lt_two_pow_self (n := u)).le,rfl⟩

theorem sourceInclusion_iff :
    sourceInclusion ↔ ∀ t : ℕ, 5 ≤ t → pairAt t → ∃ u : ℕ, t = 2^u := by
  constructor
  · intro hs t _ ht
    exact ((fermat_mem_iff t).mp (hs _ ((mem_S _).2 ⟨2^t,rfl,ht.2⟩) ht.1)).2
  · intro hs p hp hprime
    obtain ⟨e, rfl, hM⟩ := (mem_S p).mp hp
    rcases Nat.eq_zero_or_pos e with rfl | he
    · refine ⟨hprime,0,?_⟩
      norm_num
    · obtain ⟨t,rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) he.ne' hprime
      apply (fermat_mem_iff t).mpr
      refine ⟨hprime, ?_⟩
      by_cases h5 : 5 ≤ t
      · exact hs t h5 ⟨hprime,hM⟩
      · interval_cases t
        · norm_num at hM
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · norm_num at hM
        · exact ⟨2,rfl⟩

/-- A square power of two is necessary for a literal source-compatible joint
prime at index at least five: an odd exponent would supply the divisor seven. -/
theorem fourPower_of_pair {t u : ℕ} (ht : 5 ≤ t) (htu : t = 2^u) (hpair : pairAt t) :
    ∃ j : ℕ, t = 4^j := by
  rcases Nat.even_or_odd u with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ⟨j,by rw [htu,hj,← two_mul, pow_mul]; rfl⟩
  · exfalso
    have hmod : t ≡ 2 [MOD 3] := by
      calc
        t = 4^j*2 := by rw [htu,hj,pow_succ,pow_mul]; rfl
        _ ≡ 1^j*2 [MOD 3] := ((show 4 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
        _ = 2 := by simp
    have heqt : t = 3*(t/3) + 2 := by change t%3 = 2 at hmod; omega
    have h7 : 2^t+3 ≡ 0 [MOD 7] := by
      calc
        2^t+3 = 8^(t/3)*4+3 := by
          calc
            _ = 2^(3*(t/3)+2)+3 := congrArg (fun z : ℕ => 2^z+3) heqt
            _ = _ := by rw [pow_add,pow_mul]; norm_num
        _ ≡ 1^(t/3)*4+3 [MOD 7] := (((show 8 ≡ 1 [MOD 7] by decide).pow _).mul_right 4).add_right 3
        _ ≡ 0 [MOD 7] := by simp
    have hq : 2^t + 3 ≠ 1 :=
      ne_of_gt (lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left 3 _))
    have hp := (Nat.prime_of_pow_sub_one_prime hq hpair.2).2
    have hlow : 2^5 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h7) (by decide) (by omega)) hp

/-- Exact decomposition of the accepted H1 under the literal meaning of the
OEIS membership assertion. The additional case concerns only indices of the
form 4^j. Neither universal assertion is assumed provable here. -/
theorem accepted_iff :
    OMA.R_oeis_a281312_R1.H1 ↔ sourceInclusion ∧
      ∀ j : ℕ, 5 ≤ 4^j → ¬ pairAt (4^j) := by
  constructor
  · intro h
    exact ⟨sourceInclusion_iff.mpr (fun t ht hp => (h t ht hp).elim),fun j => h (4^j)⟩
  · rintro ⟨hs,h4⟩ t ht hp
    obtain ⟨u,hu⟩ := sourceInclusion_iff.mp hs t ht hp
    obtain ⟨j,rfl⟩ := fourPower_of_pair ht hu hp
    exact h4 j ht hp

/-- Outside the four values printed in both OEIS entries, their intersection is
exactly the prime pairs whose Fermat index is 4^j with j ≥ 2. -/
theorem further_common_terms (p : ℕ) (hknown : p ∉ ({2,5,17,65537} : Finset ℕ)) :
    (p ∈ S ∧ A258429 p) ↔ ∃ j : ℕ, 2 ≤ j ∧ p = 2 ^ 2 ^ (4^j) + 1 ∧ pairAt (4^j) := by
  constructor
  · rintro ⟨hs,ha⟩
    obtain ⟨e,rfl,hM⟩ := (mem_S p).mp hs
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact (hknown (by decide)).elim
    · obtain ⟨t,rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) he.ne' ha.1
      have ht : 5 ≤ t := by
        by_contra! h
        interval_cases t
        · norm_num at hM
        · exact hknown (by decide)
        · exact hknown (by decide)
        · norm_num at hM
        · exact hknown (by decide)
      obtain ⟨_,u,hu⟩ := (fermat_mem_iff t).mp ha
      have pair : pairAt t := ⟨ha.1,hM⟩
      obtain ⟨j,rfl⟩ := fourPower_of_pair ht hu pair
      refine ⟨j,?_,rfl,pair⟩
      by_contra! hj
      interval_cases j <;> norm_num at ht
  · rintro ⟨j,_,rfl,h⟩
    refine ⟨(mem_S _).mpr ⟨2^(4^j),rfl,h.2⟩,(fermat_mem_iff _).mpr ⟨h.1,2*j,?_⟩⟩
    rw [pow_mul]
    rfl

def commonCutoff (j : ℕ) : ℕ := 2 ^ 2 ^ (4 ^ j) + 1

/-- The two OEIS sets have at most J + 3 common terms up to the
triple-exponential threshold F_(4^J), for J ≥ 2. -/
theorem commonTerms_count (J : ℕ) (hJ : 2 ≤ J) :
    Set.ncard {p | p ≤ commonCutoff J ∧ p ∈ S ∧ A258429 p} ≤ J + 3 := by
  classical
  let known : Finset ℕ := {2,5,17,65537}
  let possibilities := known ∪ (Finset.Icc 2 J).image commonCutoff
  have hs : {p | p ≤ commonCutoff J ∧ p ∈ S ∧ A258429 p} ⊆ (possibilities : Set ℕ) := by
    intro p hp
    have ⟨hcut,hs⟩ := hp
    change p ∈ known ∪ (Finset.Icc 2 J).image commonCutoff
    by_cases hk : p ∈ known
    · exact Finset.mem_union_left _ hk
    · obtain ⟨j,hj,rfl,_⟩ := (further_common_terms p hk).mp hs
      have hle : j ≤ J := by
        by_contra! hlt
        have hstrict : commonCutoff J < commonCutoff j := by
          unfold commonCutoff
          gcongr <;> decide
        exact (not_lt_of_ge hcut) hstrict
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj,hle⟩,rfl⟩)
  have h := Set.ncard_le_ncard hs (Finset.finite_toSet possibilities)
  rw [Set.ncard_coe_finset] at h
  have hu := Finset.card_union_le known ((Finset.Icc 2 J).image commonCutoff)
  have hi := Finset.card_image_le (s := Finset.Icc 2 J) (f := commonCutoff)
  have hk : known.card = 4 := by decide
  rw [Nat.card_Icc] at hi
  dsimp only [possibilities] at h
  omega

#print axioms fermat_mem_iff
#print axioms sourceInclusion_iff
#print axioms fourPower_of_pair
#print axioms accepted_iff
#print axioms further_common_terms
#print axioms commonTerms_count

end A281312Source
