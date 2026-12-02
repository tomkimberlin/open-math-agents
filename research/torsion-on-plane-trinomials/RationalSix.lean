import RationalLine
import LaurentSupport

/-! # Sixth-root test on a rational line in the two-dimensional torus

A torsion coordinate with rational trace is either a sixth root or squares to minus one.
In the latter case, the other coordinate and its quarter-turn would have nonzero
integer traces whose squares add to four, an impossibility. -/

open scoped ComplexConjugate
namespace OMA.ToricTrinomials

private theorem integral_trace (z : ℂˣ) (hz : IsOfFinOrder (z : ℂ))
    (hr : ∃ q : ℚ, (z : ℂ) + (z : ℂ)⁻¹ = q) :
    ∃ k : ℤ, (z : ℂ) + (z : ℂ)⁻¹ = k ∧ -2 ≤ k ∧ k ≤ 2 := by
  have hu : IsOfFinOrder z := Units.isOfFinOrder_val.mp hz
  have hinv : IsOfFinOrder ((z : ℂ)⁻¹) := by
    simpa using (Units.isOfFinOrder_val.mpr hu.inv)
  have hi := (integral_of_torsion _ hz).add (integral_of_torsion _ hinv)
  obtain ⟨k,hk⟩ := hi.exists_int_iff_exists_rat.mp hr
  have hb : |(k : ℝ)| ≤ 2 := by
    calc
      _ = ‖(k : ℂ)‖ := (Complex.norm_intCast k).symm
      _ = ‖(z : ℂ) + (z : ℂ)⁻¹‖ := by rw [hk]
      _ ≤ ‖(z : ℂ)‖ + ‖(z : ℂ)⁻¹‖ := norm_add_le _ _
      _ = 2 := by simp [hz.norm_eq_one];norm_num
  exact ⟨k,hk,by exact_mod_cast (abs_le.mp hb).1,by exact_mod_cast (abs_le.mp hb).2⟩

private theorem sixth_or_quarter (z : ℂˣ) (hz : IsOfFinOrder (z : ℂ))
    (hr : ∃ q : ℚ, (z : ℂ) + (z : ℂ)⁻¹ = q) :
    (z : ℂ)^6 = 1 ∨ (z : ℂ)^2 = -1 := by
  obtain ⟨k,hk,hl,hh⟩ := integral_trace z hz hr
  have hp : (z : ℂ)^2 - k * (z : ℂ) + 1 = 0 := by
    field_simp [z.ne_zero] at hk
    linear_combination hk
  interval_cases k
  · left
    have h : ((z : ℂ)+1)^2 = 0 := by push_cast at hp; linear_combination hp
    have he : (z : ℂ) = -1 := by linear_combination (sq_eq_zero_iff.mp h)
    rw [he];norm_num
  · left
    have h : (z : ℂ)^3 = 1 := by push_cast at hp; linear_combination ((z : ℂ)-1)*hp
    rw [show 6 = 3*2 by decide,pow_mul,h,one_pow]
  · right
    push_cast at hp
    linear_combination hp
  · left
    have h : (z : ℂ)^3 = -1 := by push_cast at hp; linear_combination ((z : ℂ)+1)*hp
    rw [show 6 = 3*2 by decide,pow_mul,h];norm_num
  · left
    have h : ((z : ℂ)-1)^2 = 0 := by push_cast at hp; linear_combination hp
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h),one_pow]

private theorem exclude_quarter (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (p : Torus) (h : p ∈ TorsionLine A B C) : (p.1 : ℂ)^2 ≠ -1 := by
  intro hq
  let x : ℂ := p.1
  let y : ℂ := p.2
  change x^2 = -1 at hq
  obtain ⟨hx,hy,he⟩ := h
  change (A:ℂ)*x+(B:ℂ)*y = C at he
  have hcj := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,map_ratCast] at hcj
  rw [← Complex.inv_eq_conj (by exact hx.norm_eq_one),
      ← Complex.inv_eq_conj (by exact hy.norm_eq_one)] at hcj
  have hxi : x⁻¹ = -x := by
    apply mul_left_cancel₀ (show x ≠ 0 from p.1.ne_zero)
    rw [mul_inv_cancel₀ p.1.ne_zero]
    linear_combination hq
  rw [hxi] at hcj
  have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB
  have ht : y+y⁻¹ = ((2*C/B : ℚ) : ℂ) := by
    push_cast
    apply (eq_div_iff hb).2
    linear_combination he+hcj
  have ht' : x*y+(x*y)⁻¹ = ((2*A/B : ℚ) : ℂ) := by
    push_cast
    rw [mul_inv_rev,hxi]
    apply (eq_div_iff hb).2
    linear_combination x*he-x*hcj-2*(A:ℂ)*hq
  obtain ⟨m,hm,hm₁,hm₂⟩ := integral_trace p.2 hy ⟨_,ht⟩
  have hxy : IsOfFinOrder (↑(p.1*p.2) : ℂ) := hx.mul hy
  obtain ⟨n,hn,hn₁,hn₂⟩ := integral_trace (p.1*p.2) hxy ⟨_,ht'⟩
  change y+y⁻¹ = m at hm
  change x*y+(x*y)⁻¹ = n at hn
  have hm0 : m ≠ 0 := by
    intro h0
    have heq := ht.symm.trans hm
    rw [h0,Int.cast_zero] at heq
    exact (show (2*C/B : ℚ) ≠ 0 from div_ne_zero (mul_ne_zero (by norm_num) hC) hB)
      (by exact_mod_cast heq)
  have hn0 : n ≠ 0 := by
    intro h0
    have heq := ht'.symm.trans hn
    rw [h0,Int.cast_zero] at heq
    exact (show (2*A/B : ℚ) ≠ 0 from div_ne_zero (mul_ne_zero (by norm_num) hA) hB)
      (by exact_mod_cast heq)
  have hyinv : y*y⁻¹ = 1 := mul_inv_cancel₀ p.2.ne_zero
  have hh : (m:ℂ)^2+(n:ℂ)^2 = 4 := by
    rw [← hm,← hn,mul_inv_rev,hxi]
    linear_combination (y-y⁻¹)^2*hq+4*hyinv
  have hh' : m^2+n^2 = 4 := by exact_mod_cast hh
  interval_cases m <;> interval_cases n <;> norm_num at *

/-- All torsion solutions of a line with three nonzero rational coefficients have
coordinates of order dividing six. Conversely every such pair satisfying the line
equation is a torsion solution. -/
theorem rational_sixth_test (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (p : Torus) : p ∈ TorsionLine A B C ↔
      (p.1 : ℂ)^6 = 1 ∧ (p.2 : ℂ)^6 = 1 ∧
      (A:ℂ)*(p.1:ℂ)+(B:ℂ)*(p.2:ℂ) = C := by
  constructor
  · intro h
    have swap : (p.2,p.1) ∈ TorsionLine B A C := ⟨h.2.1,h.1,by simpa [add_comm] using h.2.2⟩
    exact ⟨(sixth_or_quarter _ h.1 (rational_trace A B C hA hC p h)).resolve_right
      (exclude_quarter A B C hA hB hC p h),
      (sixth_or_quarter _ h.2.1 (rational_trace B A C hB hC _ swap)).resolve_right
        (exclude_quarter B A C hB hA hC _ swap),h.2.2⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,hx⟩,
      isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,hy⟩,he⟩

/-- The three rational coefficients have the same absolute value. -/
def equalLengths (A B C : ℚ) : Prop := (A = C ∨ A = -C) ∧ (B = C ∨ B = -C)

/-- A signed sum of the two coefficients equals the constant. -/
def signedSum (A B C : ℚ) : Prop :=
  A+B = C ∨ A-B = C ∨ -A+B = C ∨ -A-B = C

instance (A B C : ℚ) : Decidable (equalLengths A B C) := by unfold equalLengths; infer_instance

instance (A B C : ℚ) : Decidable (signedSum A B C) := by unfold signedSum; infer_instance

private theorem norm_coordinates {x : ℂ} (h : IsOfFinOrder x) : x.re^2+x.im^2 = 1 := by
  simpa only [← sq, h.norm_eq_one, one_pow] using
    (Complex.normSq_apply x).symm.trans (Complex.normSq_eq_norm_sq x)

private theorem real_sign {x : ℂ} (h : IsOfFinOrder x) (hreal : x.im = 0) :
    x = 1 ∨ x = -1 := by
  have hn := norm_coordinates h
  rw [hreal] at hn
  have eq : x.re^2 = (1:ℝ)^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact Or.inl (Complex.ext e (by simpa using hreal))
  · exact Or.inr (Complex.ext e (by simpa using hreal))

private theorem nonreal_half {x : ℂ} (hx : IsOfFinOrder x) (h6 : x^6=1) (him : x.im ≠ 0) :
    2*x.re = 1 ∨ 2*x.re = -1 := by
  have h0 : x ≠ 0 := by intro h; simp [h] at him
  have hn1 : x-1 ≠ 0 := by intro h; simp [sub_eq_zero.mp h] at him
  have hn2 : x+1 ≠ 0 := by
    intro h
    have eq : x = -1 := by linear_combination h
    simp [eq] at him
  have fac : (x-1)*(x+1)*((x^2-x+1)*(x^2+x+1)) = 0 := by linear_combination h6
  rcases mul_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left (mul_ne_zero hn1 hn2)) with h|h
  · left
    have tr : x+x⁻¹=1 := by field_simp; linear_combination h
    rw [Complex.inv_eq_conj hx.norm_eq_one,Complex.add_conj] at tr
    exact_mod_cast tr
  · right
    have tr : x+x⁻¹= -1 := by field_simp; linear_combination h
    rw [Complex.inv_eq_conj hx.norm_eq_one,Complex.add_conj] at tr
    exact_mod_cast tr

private theorem coefficients_or_real (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (p : Torus) (h : p ∈ TorsionLine A B C) :
    equalLengths A B C ∨ (((p.1:ℂ) = 1 ∨ (p.1:ℂ) = -1) ∧ ((p.2:ℂ) = 1 ∨ (p.2:ℂ) = -1)) := by
  let x : ℂ := p.1
  let y : ℂ := p.2
  have hel : (A:ℂ)*x+(B:ℂ)*y = C := h.2.2
  have hi := congrArg Complex.im hel
  have hr := congrArg Complex.re hel
  simp [Complex.mul_im] at hi
  simp [Complex.mul_re] at hr
  have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have hBr : (B:ℝ) ≠ 0 := by exact_mod_cast hB
  have hCr : (C:ℝ) ≠ 0 := by exact_mod_cast hC
  by_cases hx : x.im = 0
  · have hy : y.im = 0 := by simpa [hx,hBr] using hi
    exact Or.inr ⟨real_sign h.1 hx,real_sign h.2.1 hy⟩
  left
  have hy : y.im ≠ 0 := by intro e; simp [e,hAr,hx] at hi
  obtain ⟨h6x,h6y,_⟩ := (rational_sixth_test A B C hA hB hC p).mp h
  have hx' := nonreal_half h.1 h6x hx
  have hy' := nonreal_half h.2.1 h6y hy
  change 2*x.re = 1 ∨ 2*x.re = -1 at hx'
  change 2*y.re = 1 ∨ 2*y.re = -1 at hy'
  have hnx : x.re^2+x.im^2=1 := norm_coordinates h.1
  have hny : y.re^2+y.im^2=1 := norm_coordinates h.2.1
  have hxre : (x.re)^2 = 1/4 := by rcases hx' with q|q <;> nlinarith [congrArg (fun t:ℝ => t^2) q]
  have hyre : (y.re)^2 = 1/4 := by rcases hy' with q|q <;> nlinarith [congrArg (fun t:ℝ => t^2) q]
  have hi2 : x.im^2 = y.im^2 := by linarith
  have hab : (A:ℝ) = B ∨ (A:ℝ) = -(B:ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi2 with e|e
    · right
      apply mul_right_cancel₀ hy
      rw [e] at hi
      linarith
    · left
      apply mul_right_cancel₀ hy
      rw [e] at hi
      linarith
  have hq : (A = C ∨ A = -C) ∧ (B = C ∨ B = -C) := by
    have hs : ((A:ℝ) = C ∨ (A:ℝ) = -(C:ℝ)) ∧ ((B:ℝ) = C ∨ (B:ℝ) = -(C:ℝ)) := by
      rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy' <;> rcases hab with hab|hab
      all_goals
        have H := congrArg (fun t:ℝ => (A:ℝ)*t) hx'
        have K := congrArg (fun t:ℝ => (B:ℝ)*t) hy'
        first
        | exfalso; apply hCr; linarith only [H,K,hr,hab]
        | constructor <;> (first | (left; linarith only [H,K,hr,hab]) | (right; linarith only [H,K,hr,hab]))
    exact_mod_cast hs
  exact hq

private theorem same_lengths_two {A B C : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h : equalLengths A B C) : (TorsionLine A B C).encard = 2 := by
  have mult (D : ℚ) (hd : D = C ∨ D = -C) :
      ∃ t : ℂˣ, IsOfFinOrder (t:ℂ) ∧ (D:ℂ)*(t:ℂ) = C := by
    rcases hd with e|e
    · exact ⟨1,by simp,by simp [e]⟩
    · refine ⟨-1,isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩,by simp [e]⟩
  obtain ⟨u,hu,hAu⟩ := mult A h.1
  obtain ⟨v,hv,hBv⟩ := mult B h.2
  let f (p : Torus) : Torus := (u*p.1,v*p.2)
  have hmap : Set.MapsTo f (TorsionLine 1 1 1) (TorsionLine A B C) := by
    intro p hp
    refine ⟨hu.mul hp.1,hv.mul hp.2.1,?_⟩
    change (A:ℂ)*((u*p.1:ℂˣ):ℂ)+(B:ℂ)*((v*p.2:ℂˣ):ℂ)=C
    have hl : (p.1:ℂ)+(p.2:ℂ)=1 := by simpa using hp.2.2
    simp only [Units.val_mul,← mul_assoc,hAu,hBv,← mul_add,hl,mul_one]
  have hinj : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · exact mul_left_cancel (show u*a.1=u*b.1 from congrArg Prod.fst hab)
    · exact mul_left_cancel (show v*a.2=v*b.2 from congrArg Prod.snd hab)
  apply le_antisymm (torsionLine_encard_le_two _ _ _ (by exact_mod_cast hA)
    (by exact_mod_cast hB) (by exact_mod_cast hC))
  rw [← torsionLine_one_encard]
  exact Set.encard_le_encard_of_injOn hmap hinj.injOn

private theorem signs_nonempty {A B C : ℚ} (hs : signedSum A B C) : (TorsionLine A B C).Nonempty := by
  have hneg : IsOfFinOrder (-1:ℂ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩
  rcases hs with h|h|h|h
  · exact ⟨(1,1),by simp,by simp,by simpa using (show (A:ℂ)+B=C by exact_mod_cast h)⟩
  · exact ⟨(1,-1),by simp,hneg,by simpa [sub_eq_add_neg] using
      (show (A:ℂ)-B=C by exact_mod_cast h)⟩
  · exact ⟨(-1,1),hneg,by simp,by simpa using (show -(A:ℂ)+B=C by exact_mod_cast h)⟩
  · exact ⟨(-1,-1),hneg,hneg,by simpa [sub_eq_add_neg] using
      (show -(A:ℂ)-B=C by exact_mod_cast h)⟩

private theorem signs_necessary {A B C : ℚ} {p : Torus} (h : p ∈ TorsionLine A B C)
    (hx : (p.1:ℂ)=1 ∨ (p.1:ℂ)= -1) (hy : (p.2:ℂ)=1 ∨ (p.2:ℂ)= -1) : signedSum A B C := by
  have he := h.2.2
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at he
  · exact Or.inl (by exact_mod_cast (show (A:ℂ)+B=C by simpa using he))
  · exact Or.inr (Or.inl (by exact_mod_cast (show (A:ℂ)-B=C by simpa [sub_eq_add_neg] using he)))
  · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast (show -(A:ℂ)+B=C by simpa using he))))
  · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast
      (show -(A:ℂ)-B=C by simpa [sub_eq_add_neg] using he))))

private theorem square_one {z : ℂ} (h : z=1 ∨ z= -1) : z^2=1 := by rcases h with rfl|rfl <;> norm_num

private theorem unique_real_points {A B C : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hn : ¬equalLengths A B C) : (TorsionLine A B C).encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  intro z w hz hw
  have value (t : Torus) (ht : t ∈ TorsionLine A B C) :
      (2*(A:ℂ)*C)*(t.1:ℂ) = (C:ℂ)^2+(A:ℂ)^2-(B:ℂ)^2 := by
    obtain ⟨hx,hy⟩ := (coefficients_or_real A B C hA hB hC t ht).resolve_left hn
    have ex := square_one hx
    have ey := square_one hy
    have line := ht.2.2
    linear_combination -((A:ℂ)*(t.1:ℂ)-(C:ℂ)-(B:ℂ)*(t.2:ℂ))*line
      + (A:ℂ)^2*ex - (B:ℂ)^2*ey
  have a : (A:ℂ) ≠ 0 := by exact_mod_cast hA
  have b : (B:ℂ) ≠ 0 := by exact_mod_cast hB
  have c : (C:ℂ) ≠ 0 := by exact_mod_cast hC
  have ex : (z.1:ℂ)=(w.1:ℂ) := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) a) c)
    ((value z hz).trans (value w hw).symm)
  have ey : (z.2:ℂ)=(w.2:ℂ) := by
    apply mul_left_cancel₀ b
    have line := hz.2.2
    rw [ex] at line
    exact add_left_cancel (line.trans hw.2.2.symm)
  exact Prod.ext (Units.ext ex) (Units.ext ey)

/-- The coefficient-only classification. Equal absolute coefficients give two points,
a signed equality gives one, and all other genuine rational lines contain none. -/
theorem rational_torsion_card (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    (TorsionLine A B C).encard =
      if _ : equalLengths A B C then 2 else if _ : signedSum A B C then 1 else 0 := by
  classical
  split_ifs with he hs
  · exact same_lengths_two hA hB hC he
  · exact le_antisymm (unique_real_points hA hB hC he)
      (Set.one_le_encard_iff_nonempty.mpr (signs_nonempty hs))
  · apply Set.encard_eq_zero.mpr
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hx,hy⟩ := (coefficients_or_real A B C hA hB hC z hz).resolve_left he
    exact hs (signs_necessary hz hx hy)

/-- Exact torsion count for a rational plane Laurent trinomial with noncollinear
exponents. Its three coefficients decide the multiplier of the lattice determinant. -/
theorem rational_laurent_card (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (x y z : ℤ × ℤ) (hd : exponentDet x y z ≠ 0) :
    (LaurentTorsion A B C x y z).encard =
      (if equalLengths B C (-A) then 2 else if signedSum B C (-A) then 1 else 0) *
        ((exponentDet x y z).natAbs : ℕ∞) := by
  have na : (-A : ℚ) ≠ 0 := neg_ne_zero.mpr hA
  rw [normalize_laurent, torsionTrinomial_encard (B:ℂ) (C:ℂ) (-(A:ℂ)) (by exact_mod_cast hB)
    (by exact_mod_cast hC) (by exact_mod_cast na) _ _ _ _ hd, ← Rat.cast_neg]
  rw [rational_torsion_card B C (-A) hB hC na]
  rfl

end OMA.ToricTrinomials
#print axioms OMA.ToricTrinomials.rational_sixth_test
#print axioms OMA.ToricTrinomials.rational_torsion_card
#print axioms OMA.ToricTrinomials.rational_laurent_card
