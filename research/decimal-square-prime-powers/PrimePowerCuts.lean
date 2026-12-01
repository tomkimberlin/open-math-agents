import OMAStatements.S_oeis_a192993

/-!
# Three decimal square cuts and prime-square inputs

The quadratic norm identity, strict sector estimate, and decimal normalization
are due to @betaww (Left to Solve A192993, notes 681697 and 681699).
The new argument uses the entire prime-power norm to force the prime to divide
both cross-products and excludes prime squares and twice prime squares.
The final counting argument adapts @RoaringRagnar's accepted reduction
`reductions/oeis-a192993.R1.lean` (PR #80481), using @JeremyDevs's public
`ways` predicate. A separate descent excludes any single square cut for
powers of 2, powers of 3, and twice powers of 3.
-/
namespace DecimalPrimeSquare

private theorem sum_lt_norm {N D u v x y : ℕ} (hD : 1 ≤ D) (hy : 0 < y)
    (hleft : x ^ 2 + D * u ^ 2 = N) (hright : y ^ 2 + D * v ^ 2 = N)
    (hsectorX : x ^ 2 < D * u ^ 2) (hsectorY : y ^ 2 < D * v ^ 2) :
    y * u + x * v < N := by
  have hsector : x * y < D * u * v := by
    have hh : (x * y) ^ 2 < (D * u * v) ^ 2 := calc
      (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      _ < (D * u ^ 2) * y ^ 2 := Nat.mul_lt_mul_of_pos_right hsectorX (by positivity)
      _ ≤ (D * u ^ 2) * (D * v ^ 2) := Nat.mul_le_mul_left _ hsectorY.le
      _ = (D * u * v) ^ 2 := by ring
    exact lt_of_not_ge fun h => hh.not_ge (Nat.pow_le_pow_left h _)
  zify at hD hleft hright hsector ⊢
  have normId : (N : ℤ) ^ 2 =
      D * ((y : ℤ) * u + x * v) ^ 2 + ((D : ℤ) * u * v - x * y) ^ 2 := calc
    (N : ℤ) ^ 2 = ((x : ℤ) ^ 2 + D * u ^ 2) * ((y : ℤ) ^ 2 + D * v ^ 2) := by
      rw [hleft, hright, pow_two]
    _ = _ := by ring
  have hcorr : 0 < ((D : ℤ) * u * v - x * y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsector)
  have hscale : ((y : ℤ) * u + x * v) ^ 2 ≤ D * ((y : ℤ) * u + x * v) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hD
  by_contra! h
  have hsq : (N : ℤ) ^ 2 ≤ ((y : ℤ) * u + x * v) ^ 2 := by gcongr
  linarith

/-- A prime-power norm with odd prime cannot have two ordered sector representations
whose cross-coordinate factors `y` and `u` are both prime to `p`. -/
theorem prime_power_forces_factor {N p k D u v x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hN : N = p ^ k ∨ N = 2 * p ^ k)
    (hD : 1 ≤ D) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (hleft : x ^ 2 + D * u ^ 2 = N) (hright : y ^ 2 + D * v ^ 2 = N)
    (hsectorX : x ^ 2 < D * u ^ 2) (hsectorY : y ^ 2 < D * v ^ 2) :
    p ∣ y ∨ p ∣ u := by
  have huv : v < u := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D (Nat.pow_le_pow_left h 2)
    have hx2 := Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)
    omega
  have hcross : x * v < y * u :=
    (Nat.mul_lt_mul_of_pos_right hxy hv).trans_le (Nat.mul_le_mul_left y huv.le)
  let A := y * u - x * v
  let B := y * u + x * v
  have hA : 0 < A := Nat.sub_pos_of_lt hcross
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : A < B := by
    have h := Nat.mul_pos hx hv
    dsimp [A, B]
    omega
  have hBN : B < N := sum_lt_norm hD hy hleft hright hsectorX hsectorY
  have hprod : N ∣ A * B := by
    refine ⟨u ^ 2 - v ^ 2, ?_⟩
    have hsq := Nat.pow_le_pow_left huv.le 2
    dsimp [A, B]
    zify [hcross.le, hsq] at hleft hright ⊢
    linear_combination ((u : ℤ) ^ 2) * hright - ((v : ℤ) ^ 2) * hleft
  have hnotA : ¬ N ∣ A := fun h => (hAB.trans hBN).not_ge (Nat.le_of_dvd hA h)
  have hnotB : ¬ N ∣ B := fun h => hBN.not_ge (Nat.le_of_dvd hB h)
  have hdivN : p ^ k ∣ N := by
    rcases hN with h | h <;> simp [h]
  have hpower := hdivN.trans hprod
  have hprevent : (¬ p ^ k ∣ A) ∧ (¬ p ^ k ∣ B) := by
    rcases hN with h | h
    · simpa [h] using And.intro hnotA hnotB
    · have htwo : 2 ∣ A * B := (show 2 ∣ N from h ▸ dvd_mul_right _ _).trans hprod
      have hparity : 2 ∣ A ↔ 2 ∣ B := by dsimp [A,B]; omega
      have hb : 2 ∣ A ∧ 2 ∣ B := (Nat.prime_two.dvd_mul.mp htwo).elim
        (fun h => ⟨h, hparity.mp h⟩) (fun h => ⟨hparity.mpr h, h⟩)
      have cop := (hp.odd_of_ne_two hp2).coprime_two_left.pow_right k
      exact ⟨fun hA => hnotA (h ▸ cop.mul_dvd_of_dvd_of_dvd hb.1 hA),
        fun hB => hnotB (h ▸ cop.mul_dvd_of_dvd_of_dvd hb.2 hB)⟩
  have hpa : p ∣ A := by
    by_contra hpA
    exact hprevent.2 (((hp.coprime_iff_not_dvd.mpr hpA).pow_left k).dvd_of_dvd_mul_left hpower)
  have hpb : p ∣ B := by
    by_contra hpB
    exact hprevent.1 (((hp.coprime_iff_not_dvd.mpr hpB).pow_left k).dvd_of_dvd_mul_right hpower)
  have hadd : A + B = 2 * (y * u) := by dsimp [A, B]; omega
  have hpyu : p ∣ 2 * (y * u) := hadd ▸ Nat.dvd_add hpa hpb
  rcases hp.dvd_mul.mp hpyu with hpt | hyu
  · exact False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpt))
  · exact hp.dvd_mul.mp hyu

/-- For an odd prime and a positive exponent, among two same-form sector
representations of a prime power or twice a prime power, one suffix root is a
multiple of the prime. -/
theorem prime_power_forces_suffix {N p k D u v x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hN : N = p ^ k ∨ N = 2 * p ^ k)
    (hD : 1 ≤ D) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (hleft : x ^ 2 + D * u ^ 2 = N) (hright : y ^ 2 + D * v ^ 2 = N)
    (hsectorX : x ^ 2 < D * u ^ 2) (hsectorY : y ^ 2 < D * v ^ 2) :
    p ∣ x ∨ p ∣ y := by
  rcases prime_power_forces_factor hp hp2 hN hD hu hv hx hy hxy hleft hright hsectorX hsectorY with h | h
  · exact Or.inr h
  · have hpN : p ∣ N := by
      rcases hN with eqn | eqn
      · rw [eqn]; exact dvd_pow_self _ hk.ne'
      · rw [eqn]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _
    have hpu : p ∣ D * u ^ 2 := dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide))) _
    exact Or.inl (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hpu).mpr (hleft ▸ hpN)))

private theorem normalize_cut {N s : ℕ}
    (h : ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = N) :
    ∃ u : ℕ, 0 < u ∧
      s ^ 2 + 10 ^ ((Nat.digits 10 (s ^ 2)).length % 2) * u ^ 2 = N ∧
      s ^ 2 < 10 ^ ((Nat.digits 10 (s ^ 2)).length % 2) * u ^ 2 := by
  obtain ⟨a, ha, hN⟩ := h
  let k := (Nat.digits 10 (s ^ 2)).length
  have split : (10 : ℕ) ^ k = 10 ^ (k % 2) * (10 ^ (k / 2)) ^ 2 := calc
    (10 : ℕ) ^ k = 10 ^ (k % 2 + (k / 2) * 2) := congrArg (fun j : ℕ => 10 ^ j) (by omega)
    _ = _ := by rw [pow_add, pow_mul]
  have square : a ^ 2 * 10 ^ k = 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2 := by
    rw [split, mul_pow]
    exact mul_left_comm _ _ _
  have shorter : s ^ 2 < 10 ^ k := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have bound : 10 ^ k ≤ a ^ 2 * 10 ^ k := calc
    10 ^ k = 1 * 10 ^ k := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (show 0 < a ^ 2 by positivity))
  refine ⟨a * 10 ^ (k / 2), by positivity, ?_, ?_⟩
  · change s ^ 2 + 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2 = N
    rw [← square, add_comm]
    exact hN
  · change s ^ 2 < 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2
    rw [← square]
    exact shorter.trans_le bound

/-- Two of three decimal suffixes give ordered representations by the same quadratic form. -/
theorem three_to_pair {N x y z : ℕ}
    (hx : 0 < x ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (x ^ 2)).length + x ^ 2 = N)
    (hy : 0 < y ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (y ^ 2)).length + y ^ 2 = N)
    (hz : 0 < z ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (z ^ 2)).length + z ^ 2 = N)
    (hxy : x < y) (hyz : y < z) :
    ∃ D u v b c : ℕ, 1 ≤ D ∧ 0 < u ∧ 0 < v ∧ 0 < b ∧ 0 < c ∧ b < c ∧
      b ^ 2 + D * u ^ 2 = N ∧ c ^ 2 + D * v ^ 2 = N ∧ b ^ 2 < D * u ^ 2 ∧ c ^ 2 < D * v ^ 2 := by
  let good (s : ℕ) :=
    0 < s ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = N
  let len (s : ℕ) := (Nat.digits 10 (s ^ 2)).length
  have pair : ∃ b c : ℕ, good b ∧ good c ∧ b < c ∧ len b % 2 = len c % 2 := by
    by_cases he : len x % 2 = len y % 2
    · exact ⟨x, y, hx, hy, hxy, he⟩
    by_cases hf : len x % 2 = len z % 2
    · exact ⟨x, z, hx, hz, hxy.trans hyz, hf⟩
    exact ⟨y, z, hy, hz, hyz, by omega⟩
  obtain ⟨b, c, hb, hc, hbc, parity⟩ := pair
  obtain ⟨u, hu, hbN, hblt⟩ := normalize_cut hb.2
  obtain ⟨v, hv, hcN, hclt⟩ := normalize_cut hc.2
  change (Nat.digits 10 (b ^ 2)).length % 2 = (Nat.digits 10 (c ^ 2)).length % 2 at parity
  rw [← parity] at hcN hclt
  exact ⟨10 ^ (len b % 2), u, v, b, c, Nat.succ_le_of_lt (by positivity),
    hu, hv, hb.1, hc.1, hbc, hbN, hcN, hblt, hclt⟩


/-- A prime square and twice a prime square each admit at most two distinct
square cuts. -/
theorem no_three_cuts_prime_square {N p x y z : ℕ} (hp : p.Prime)
    (hN : N = p ^ 2 ∨ N = 2 * p ^ 2)
    (hx : 0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(Nat.digits 10 (x^2)).length + x^2 = N)
    (hy : 0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(Nat.digits 10 (y^2)).length + y^2 = N)
    (hz : 0 < z ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(Nat.digits 10 (z^2)).length + z^2 = N)
    (hxy : x < y) (hyz : y < z) : False := by
  obtain ⟨D, u, v, a, b, hD, hu, hv, ha, hb, hab, hA, hB, hsA, hsB⟩ :=
    three_to_pair hx hy hz hxy hyz
  have bound : N ≤ 2 * p ^ 2 := by rcases hN with h | h <;> omega
  have small : b < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  by_cases hp2 : p = 2
  · omega
  · rcases prime_power_forces_suffix hp hp2 (by decide) hN hD hu hv ha hb hab hA hB hsA hsB with h | h
    · exact (hab.trans small).not_ge (Nat.le_of_dvd ha h)
    · exact small.not_ge (Nat.le_of_dvd hb h)

/-- The forms corresponding to odd and even suffix lengths each force both
coordinates to be even when their norm is divisible by four. -/
private theorem even_coordinates {s u D : ℕ} (hD : D = 1 ∨ D = 10)
    (hfour : 4 ∣ s ^ 2 + D * u ^ 2) : 2 ∣ s ∧ 2 ∣ u := by
  obtain ⟨m, hm⟩ := hfour
  rcases Nat.even_or_odd s with ⟨a,ha⟩ | ⟨a,ha⟩ <;>
    rcases Nat.even_or_odd u with ⟨b,hb⟩ | ⟨b,hb⟩ <;>
    rcases hD with rfl | rfl <;> subst s <;> subst u <;> ring_nf at hm ⊢ <;> omega

/-- No power of two falls inside the strict positive sector for either
of the binary quadratic forms used by decimal square cuts. -/
theorem no_two_power_sector {k D s u : ℕ} (hD : D = 1 ∨ D = 10)
    (hs : 0 < s) (hu : 0 < u) (hn : s ^ 2 + D * u ^ 2 = 2 ^ k)
    (hsector : s ^ 2 < D * u ^ 2) : False := by
  induction k using Nat.strong_induction_on generalizing s u with
  | h k ih =>
    have hss : 0 < s ^ 2 := by positivity
    match k with
    | 0 | 1 => norm_num at hn; omega
    | t + 2 =>
      have hn' : s ^ 2 + D * u ^ 2 = 4 * 2 ^ t := by rw [hn, pow_add]; ring
      obtain ⟨⟨s₀, rfl⟩, ⟨u₀, rfl⟩⟩ := even_coordinates hD (Dvd.intro _ hn'.symm)
      have hs₀ : 0 < s₀ := by omega
      have hu₀ : 0 < u₀ := by omega
      apply ih t (by omega) hs₀ hu₀
      · ring_nf at hn' ⊢; omega
      · ring_nf at hsector ⊢; omega

theorem no_cut_two_power {k s : ℕ} (hs : 0 < s)
    (hcut : ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = 2 ^ k) :
    False := by
  obtain ⟨u, hu, hN, hsector⟩ := normalize_cut hcut
  apply no_two_power_sector (k := k) (s := s) (u := u) _ hs hu hN hsector
  have h := Nat.mod_lt (Nat.digits 10 (s ^ 2)).length (by decide : 0 < 2)
  generalize (Nat.digits 10 (s ^ 2)).length % 2 = v at *
  interval_cases v <;> decide

/-- When divisibility of the norm forces divisibility of both coordinates,
descent rules out every norm `c * p ^ k` with `1 ≤ c ≤ 2 < p`. -/
theorem no_sector_inert_power {p c D k s u : ℕ} (hp : 2 < p) (hc : 0 < c) (hc' : c ≤ 2)
    (hinert : ∀ x y : ℕ, p ∣ x ^ 2 + D * y ^ 2 → p ∣ x ∧ p ∣ y)
    (hs : 0 < s) (hu : 0 < u) (hn : s ^ 2 + D * u ^ 2 = c * p ^ k)
    (hsector : s ^ 2 < D * u ^ 2) : False := by
  induction k using Nat.strong_induction_on generalizing s u with
  | h k ih =>
    have hss : 0 < s ^ 2 := by positivity
    cases k with
    | zero => simp at hn; omega
    | succ k =>
      have pd : p ∣ s ^ 2 + D * u ^ 2 := hn ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hinert _ _ pd
      have hnorm : p ^ 2 * (x ^ 2 + D * y ^ 2) = c * p ^ (k+1) := by
        convert hn using 1; ring
      cases k with
      | zero =>
        simp at hnorm
        have hh : p * (x ^ 2 + D * y ^ 2) = c := by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
          convert hnorm using 1 <;> ring
        have div : p ∣ c := ⟨_, hh.symm⟩
        exact (by omega : c < p).not_ge (Nat.le_of_dvd hc div)
      | succ t =>
        have hx : 0 < x := Nat.pos_of_mul_pos_left hs
        have hy : 0 < y := Nat.pos_of_mul_pos_left hu
        apply ih t (by omega) hx hy
        · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2)
          rw [hnorm, pow_add]
          ring
        · apply Nat.lt_of_mul_lt_mul_left (a := p ^ 2)
          convert hsector using 1 <;> ring

/-- The two decimal quadratic forms both reduce to the sum of two squares at 3.
The only way that sum vanishes in the prime field is for both coordinates to vanish. -/
private theorem inert_three {D : ℕ} (hD : D = 1 ∨ D = 10) (s u : ℕ)
    (hd : 3 ∣ s ^ 2 + D * u ^ 2) : 3 ∣ s ∧ 3 ∣ u := by
  have hmod : s ^ 2 + D * u ^ 2 ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hd
  have rs := Nat.mod_modEq s 3
  have ru := Nat.mod_modEq u 3
  have hr := (rs.pow 2).add ((ru.pow 2).mul_left D)
  have eq : (s % 3) ^ 2 + D * (u % 3) ^ 2 ≡ 0 [MOD 3] := hr.trans hmod
  have hs := Nat.mod_lt s (by decide : 0 < 3)
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  change s % 3 = 0 ∧ u % 3 = 0
  generalize s % 3 = a at eq hs ⊢
  generalize u % 3 = b at eq hu ⊢
  rcases hD with rfl | rfl <;> interval_cases a <;> interval_cases b <;> revert eq <;> decide

theorem no_cut_three_power {k c s : ℕ} (hc : 0 < c) (hc' : c ≤ 2) (hs : 0 < s)
    (hcut : ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = c * 3 ^ k) :
    False := by
  obtain ⟨u, hu, hN, hsector⟩ := normalize_cut hcut
  apply no_sector_inert_power (by decide : 2 < 3) hc hc' _ hs hu hN hsector
  apply inert_three
  have h := Nat.mod_lt (Nat.digits 10 (s ^ 2)).length (by decide : 0 < 2)
  generalize (Nat.digits 10 (s ^ 2)).length % 2 = v at *
  interval_cases v <;> decide

open OMA.S_oeis_a192993


theorem ways_le_two_of_prime_square {p N : ℕ} (hp : p.Prime)
    (hN : N = p ^ 2 ∨ N = 2 * p ^ 2) : ways N ≤ 2 := by
  by_contra! big
  unfold ways at big
  rcases (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp big with
    ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,ha,hb,hc,hab,hac,hbc⟩
  change 0<a ∧ 0<x ∧ a^2*10^(Nat.digits 10 (x^2)).length+x^2=N at ha
  change 0<b ∧ 0<y ∧ b^2*10^(Nat.digits 10 (y^2)).length+y^2=N at hb
  change 0<c ∧ 0<z ∧ c^2*10^(Nat.digits 10 (z^2)).length+z^2=N at hc
  have uniq (a b x : ℕ) (h : a^2*10^(Nat.digits 10 (x^2)).length+x^2=b^2*10^(Nat.digits 10 (x^2)).length+x^2) : a=b := by
    have hh := Nat.eq_of_mul_eq_mul_right (by positivity : 0<10^(Nat.digits 10 (x^2)).length) (Nat.add_right_cancel h)
    nlinarith
  have xy : x≠y := by rintro rfl; exact hab (by rw [uniq _ _ _ (ha.2.2.trans hb.2.2.symm)])
  have xz : x≠z := by rintro rfl; exact hac (by rw [uniq _ _ _ (ha.2.2.trans hc.2.2.symm)])
  have yz : y≠z := by rintro rfl; exact hbc (by rw [uniq _ _ _ (hb.2.2.trans hc.2.2.symm)])
  have sx : (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) := ⟨ha.2.1,a,ha.1,ha.2.2⟩
  have sy : (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) := ⟨hb.2.1,b,hb.1,hb.2.2⟩
  have sz : (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) := ⟨hc.2.1,c,hc.1,hc.2.2⟩
  have f := fun x y z => no_three_cuts_prime_square (x := x) (y := y) (z := z) hp hN
  rcases lt_or_gt_of_ne xy with h|h <;> rcases lt_or_gt_of_ne xz with i|i <;>
    rcases lt_or_gt_of_ne yz with j|j <;> first
      | exact f _ _ _ sx sy sz (by omega) (by omega)
      | exact f _ _ _ sx sz sy (by omega) (by omega)
      | exact f _ _ _ sy sx sz (by omega) (by omega)
      | exact f _ _ _ sy sz sx (by omega) (by omega)
      | exact f _ _ _ sz sx sy (by omega) (by omega)
      | exact f _ _ _ sz sy sx (by omega) (by omega)

private theorem ways_zero_of_no_cut {N : ℕ}
    (h : ∀ s : ℕ, 0 < s →
      (∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = N) → False) :
    ways N = 0 := by
  unfold ways
  have empty : {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧
      t.1 ^ 2 * 10 ^ (Nat.digits 10 (t.2 ^ 2)).length + t.2 ^ 2 = N} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, s⟩ ⟨ha, hs, heq⟩
    exact h s hs ⟨a, ha, heq⟩
  simp [empty]

theorem ways_two_power (k : ℕ) : ways (2 ^ k) = 0 :=
  ways_zero_of_no_cut (fun _ hs hcut => no_cut_two_power hs hcut)

theorem ways_three_power {c : ℕ} (k : ℕ) (hc : 0 < c) (hc' : c ≤ 2) :
    ways (c * 3 ^ k) = 0 :=
  ways_zero_of_no_cut (fun _ hs hcut => no_cut_three_power hc hc' hs hcut)

end DecimalPrimeSquare

#print axioms DecimalPrimeSquare.prime_power_forces_suffix
#print axioms DecimalPrimeSquare.ways_le_two_of_prime_square
#print axioms DecimalPrimeSquare.no_sector_inert_power
#print axioms DecimalPrimeSquare.ways_two_power
#print axioms DecimalPrimeSquare.ways_three_power
