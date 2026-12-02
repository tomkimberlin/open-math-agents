import Aggregate

/-! The first and second moments over cyclic translations of the H3 offsets.
Every counted hit carries its original index, so repeated offsets contribute
with multiplicity. -/

namespace PrimeShiftEnergy

open scoped BigOperators
open PrimeShiftAggregate

section Fibers

variable {I A : Type*} [DecidableEq A] [Fintype A]

def fiber (U : Finset I) (f : I → A) (s : A) : Finset I := U.filter (fun i => f i = s)

def collisions (U : Finset I) (f : I → A) : Finset (I × I) :=
  (U.product U).filter fun z => f z.1 = f z.2

theorem sum_fibers (U : Finset I) (f : I → A) :
    ∑ s, (fiber U f s).card = U.card := by
  exact (Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)).symm

theorem energy_eq_collisions (U : Finset I) (f : I → A) :
    ∑ s, (fiber U f s).card ^ 2 = (collisions U f).card := by
  rw [← sum_fibers (collisions U f) (fun z => f z.1)]
  apply Finset.sum_congr rfl
  intro s _
  have hh : fiber (collisions U f) (fun z => f z.1) s = (fiber U f s).product (fiber U f s) := by
    ext ⟨i,j⟩
    change (((i,j) ∈ _) ↔ (i,j) ∈ ((fiber U f s) ×ˢ (fiber U f s)))
    simp only [fiber, collisions, Finset.mem_filter]
    change (((i,j) ∈ U ×ˢ U ∧ f i = f j) ∧ f i = s) ↔ (i,j) ∈ ({i ∈ U | f i = s} ×ˢ {j ∈ U | f j = s})
    simp only [Finset.mem_product, Finset.mem_filter]
    grind
  rw [hh,pow_two]
  exact (Finset.card_product _ _).symm

end Fibers

section Overlap

variable {I A : Type*} [DecidableEq A] [Fintype A] [AddCommGroup A]

def hits (D : Finset I) (G : Finset A) (f : I → A) (s : A) : Finset I :=
  D.filter fun t => s + f t ∈ G

def phase (f : I → A) (z : I × A) : A := z.2 - f z.1

omit [Fintype A] in
theorem hits_eq_fiber (D : Finset I) (G : Finset A) (f : I → A) (s : A) :
    (hits D G f s).card = (fiber (D.product G) (phase f) s).card := by
  apply Finset.card_bij (fun i _ => (i, s + f i))
  · intro i hi
    obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hd,hg⟩, add_sub_cancel_right s (f i)⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · rintro ⟨i,p⟩ hp
    obtain ⟨hmem,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hD,hG⟩ := Finset.mem_product.mp hmem
    have he : p = s + f i := sub_eq_iff_eq_add.mp hp
    subst p
    exact ⟨i, Finset.mem_filter.mpr ⟨hD,hG⟩, rfl⟩

theorem sum_hits (D : Finset I) (G : Finset A) (f : I → A) :
    ∑ s, (hits D G f s).card = D.card * G.card := by
  simp_rw [hits_eq_fiber]
  rw [sum_fibers]
  exact Finset.card_product _ _

theorem hits_energy (D : Finset I) (G : Finset A) (f : I → A) :
    ∑ s, (hits D G f s).card ^ 2 = (collisions (D.product G) (phase f)).card := by
  simp_rw [hits_eq_fiber]
  exact energy_eq_collisions _ _

end Overlap

section Moments

variable {A : Type*} [Fintype A]

theorem variance (w : A → ℕ) (m B : ℕ) (hm : Fintype.card A = m) (hs : ∑ s, w s = B) :
    ∑ s, ((m : ℤ) * w s - B)^2 = (m : ℤ)^2 * (∑ s, w s ^ 2 : ℕ) - m * (B : ℤ)^2 := by
  have hi : ∑ s, (w s : ℤ) = B := by exact_mod_cast hs
  push_cast
  have he (s : A) : ((m : ℤ)*w s-B)^2 =
      (m : ℤ)^2*(w s : ℤ)^2 - (2*m*B)*(w s : ℤ) + (B : ℤ)^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,hm,hi,nsmul_eq_mul]
  ring

def badPhases (w : A → ℕ) (m B : ℕ) : Finset A := Finset.univ.filter fun s => 4*m*w s < B

theorem bad_bound (w : A → ℕ) (m B : ℕ) (hm : Fintype.card A = m) (hs : ∑ s, w s = B) :
    9*(B : ℤ)^2*(badPhases w m B).card ≤
      16*((m : ℤ)^2*(∑ s, w s^2 : ℕ) - m*(B : ℤ)^2) := by
  classical
  rw [← variance w m B hm hs, Finset.mul_sum]
  calc
    _ = ∑ _s ∈ badPhases w m B, 9*(B : ℤ)^2 := by simp [mul_comm]
    _ ≤ ∑ s ∈ badPhases w m B, 16*((m : ℤ)*w s-B)^2 := by
      apply Finset.sum_le_sum
      intro s h
      have hh : 4*m*w s < B := (Finset.mem_filter.mp h).2
      have hh' : (4 : ℤ)*(m*w s) < B := by exact_mod_cast (show 4*(m*w s)<B by simpa [mul_assoc] using hh)
      have hl : 3*(B : ℤ) ≤ 4*((B : ℤ)-m*w s) := by linarith
      have hsq := mul_self_le_mul_self (show (0 : ℤ) ≤ 3*B by positivity) hl
      nlinarith only [hsq]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

end Moments

noncomputable def residues (n : ℕ) : Finset (ZMod (4*n)) :=
  (G n).image fun p => ((p-n-1 : ℕ) : ZMod (4*n))

noncomputable def location (n t : ℕ) : ZMod (4*n) := (offset t - 1 : ℕ)

noncomputable def scores (n : ℕ) (s : ZMod (4*n)) : ℕ := (hits (D n) (residues n) (location n) s).card

private theorem val_index {n p : ℕ} (hp : p ∈ G n) : p-n-1 < 4*n := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  omega

theorem residues_card (n : ℕ) : (residues n).card = (G n).card := by
  apply Finset.card_image_iff.mpr
  intro p hp q hq heq
  have hv := congrArg ZMod.val heq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (val_index hp), Nat.mod_eq_of_lt (val_index hq)] at hv
  have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  omega

theorem mem_residues_iff {n : ℕ} [NeZero (4*n)] (z : ZMod (4*n)) :
    z ∈ residues n ↔ n+1+z.val ∈ G n := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (val_index hp)]
    have hpn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    rwa [show n+1+(p-n-1) = p by omega]
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨_,h,?_⟩
    rw [show n+1+z.val-n-1 = z.val by omega]
    exact ZMod.natCast_zmod_val z

theorem score_as_naturals {n : ℕ} [NeZero (4*n)] (s : ℕ) :
    scores n s = ((D n).filter fun t =>
      n+1+(s+(offset t-1))%(4*n) ∈ G n).card := by
  unfold scores
  congr 1
  ext t
  simp only [hits,Finset.mem_filter,mem_residues_iff,location,← Nat.cast_add,ZMod.val_natCast]

theorem score_zero (n : ℕ) : scores n 0 = (W n).card := by
  unfold scores
  congr 1
  ext t
  simp only [hits,W,Finset.mem_filter,zero_add]
  refine and_congr_right fun ht => ?_
  have htI := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
  have hd := (Finset.mem_filter.mp ht).2
  have hpos := offset_pos htI.1
  have hloc : offset t-1 < 4*n := by omega
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp h
    have hv := congrArg ZMod.val eq
    simp only [location,ZMod.val_natCast,Nat.mod_eq_of_lt hloc,Nat.mod_eq_of_lt (val_index hp)] at hv
    have hpn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have heq : n+offset t = p := by omega
    rwa [heq]
  · intro h
    refine Finset.mem_image.mpr ⟨n+offset t,h,?_⟩
    simp [location]

section Actual

variable (n : ℕ) [NeZero (4*n)]

theorem score_sum : ∑ s, scores n s = (D n).card * (G n).card := by
  rw [← residues_card n]
  exact sum_hits _ _ _

theorem score_energy : ∑ s, (scores n s)^2 =
    (collisions ((D n).product (residues n)) (phase (location n))).card :=
  hits_energy _ _ _

theorem residue_bad_bound :
    9*(((D n).card*(G n).card : ℕ) : ℤ)^2 *
        (badPhases (scores n) (4*n) ((D n).card*(G n).card)).card ≤
    16*((4*n : ℕ)^2*(∑ s, scores n s ^ 2 : ℕ) -
      ((4*n : ℕ) : ℤ)*(((D n).card*(G n).card : ℕ) : ℤ)^2) := by
  exact_mod_cast bad_bound (scores n) (4*n) ((D n).card*(G n).card) (ZMod.card _) (score_sum n)

theorem prescribed_fails_iff :
    0 ∈ badPhases (scores n) (4*n) ((D n).card*(G n).card) ↔
    ¬ (D n).card*(G n).card ≤ 16*n*(W n).card := by
  simp only [badPhases,Finset.mem_filter,Finset.mem_univ,true_and,score_zero, not_le]
  rw [show 4 * (4 * n) = 16 * n by omega]

end Actual
end PrimeShiftEnergy
