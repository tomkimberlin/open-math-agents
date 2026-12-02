import OffsetCounting

/-! Exact finite reindexing of the H3 witness and good-prime contributions by
their endpoints. The cutoff in the offset variable includes its upper endpoint. -/
namespace PrimeShiftAggregate.Endpoint

noncomputable section
open Filter
open scoped BigOperators

def cutoff (N p : ℕ) : ℕ := min (p-N) (4*p/5)

/-- This is the strict real inequality F(⌊4p/5⌋) < p/5, cleared of denominators. -/
theorem eventually_rank : ∀ᶠ p : ℕ in atTop, 5*F (4*p/5)<p := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp F_four_lt
  filter_upwards [eventually_ge_atTop (5*B)] with p hp
  have hn : B ≤ (p+4)/5 := by omega
  have hf := hB _ hn
  have inc : offsetIndices (4*p/5) ⊆ offsetIndices (4*((p+4)/5)) := by
    intro t ht
    obtain ⟨hpos,hd⟩ := mem_offsetIndices.mp ht
    exact mem_offsetIndices.mpr ⟨hpos,by omega⟩
  have hcard : F (4*p/5) ≤ F (4*((p+4)/5)) := Finset.card_le_card inc
  omega

/-- A witness is indexed by t even when two offsets have the same value. -/
theorem witness_iff {N p n t : ℕ} (hgood : Good p) (hr : 5*F (4*p/5)<p) :
    (N≤n ∧ n+offset t=p ∧ t∈W n) ↔ (t∈offsetIndices (cutoff N p) ∧ n=p-offset t) := by
  constructor
  · rintro ⟨hn,he,hw⟩
    obtain ⟨ht,_⟩ := Finset.mem_filter.mp hw
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp ht
    exact ⟨mem_offsetIndices.mpr ⟨(Finset.mem_Ico.mp hi).1,by unfold cutoff; omega⟩,by omega⟩
  · rintro ⟨ht,hn⟩
    obtain ⟨hpos,ha⟩ := mem_offsetIndices.mp ht
    obtain ⟨hdN,hdp⟩ := le_min_iff.mp ha
    have hd := offset_pos hpos
    have hrank := rank_le_F (mem_offsetIndices.mpr ⟨hpos,hdp⟩)
    have htlt : t<n := by omega
    have he : n+offset t=p := by omega
    refine ⟨by omega,he,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos,htlt⟩,by omega⟩
    · rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hgood⟩

/-- Good-prime incidence uses all integer offsets 1 through the same cutoff. -/
theorem good_iff {N p n u : ℕ} (hgood : Good p) :
    (N≤n ∧ p∈G n ∧ n+u=p) ↔ (u∈Finset.Icc 1 (cutoff N p) ∧ n=p-u) := by
  constructor
  · rintro ⟨hn,hp,he⟩
    obtain ⟨hnp,hpn⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by unfold cutoff; omega⟩,by omega⟩
  · rintro ⟨hu,hn⟩
    obtain ⟨hpos,ha⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hN,hp⟩ := le_min_iff.mp ha
    exact ⟨by omega,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hgood⟩,by omega⟩

/-- Reindex the finite sum of actual witnesses with endpoint in P. The weight
may depend on both the shift and the original offset index. -/
theorem sum_witness {N L : ℕ} (P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hL : ∀ p ∈ P, p≤L) (hgood : ∀ p ∈ P, Good p) (hr : ∀ p ∈ P, 5*F (4*p/5)<p) :
    (∑ n ∈ Finset.Icc N L, ∑ t ∈ (W n).filter (fun t => n+offset t∈P), w n t) =
    ∑ p ∈ P, ∑ t ∈ offsetIndices (cutoff N p), w (p-offset t) t := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => ⟨z.1+offset z.2,z.2⟩)
    (fun z _ => ⟨z.1-offset z.2,z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,t⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hn,ht⟩ := hz
    obtain ⟨hw,hp⟩ := Finset.mem_filter.mp ht
    have h := (witness_iff (hgood _ hp) (hr _ hp)).mp ⟨(Finset.mem_Icc.mp hn).1,rfl,hw⟩
    simp only [Finset.mem_sigma]
    exact ⟨hp,h.1⟩
  · rintro ⟨p,t⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hp,ht⟩ := hz
    have h := (witness_iff (hgood _ hp) (hr _ hp)).mpr ⟨ht,rfl⟩
    simp only [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨h.1,(Nat.sub_le _ _).trans (hL _ hp)⟩,
      Finset.mem_filter.mpr ⟨h.2.2,by rw [h.2.1]; exact hp⟩⟩
  · rintro ⟨n,t⟩ _
    simp
  · rintro ⟨p,t⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hp,ht⟩ := hz
    have h := (witness_iff (hgood _ hp) (hr _ hp)).mpr ⟨ht,rfl⟩
    simp [h.2.1]
  · rintro ⟨n,t⟩ _
    simp

/-- Reindex the finite sum over G, retaining every ordinary integer offset and
allowing the weight to depend on the shift and on the endpoint. -/
theorem sum_good {N L : ℕ} (P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hL : ∀ p ∈ P, p≤L) (hgood : ∀ p ∈ P, Good p) :
    (∑ n ∈ Finset.Icc N L, ∑ p ∈ (G n) ∩ P, w n p) =
    ∑ p ∈ P, ∑ u ∈ Finset.Icc 1 (cutoff N p), w (p-u) p := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => ⟨z.2,z.2-z.1⟩)
    (fun z _ => ⟨z.1-z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,p⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hn,hp⟩ := hz
    obtain ⟨hg,hp⟩ := Finset.mem_inter.mp hp
    have hnp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hg).1).1
    have h := (good_iff (hgood _ hp)).mp ⟨(Finset.mem_Icc.mp hn).1,hg,show n+(p-n)=p by omega⟩
    simp only [Finset.mem_sigma]
    exact ⟨hp,h.1⟩
  · rintro ⟨p,u⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hp,hu⟩ := hz
    have h := (good_iff (hgood _ hp)).mpr ⟨hu,rfl⟩
    simp only [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨h.1,(Nat.sub_le _ _).trans (hL _ hp)⟩,
      Finset.mem_inter.mpr ⟨h.2.1,hp⟩⟩
  · rintro ⟨n,p⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨_,hp⟩ := hz
    have hnp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1).1
    simp [show p-(p-n)=n by omega]
  · rintro ⟨p,u⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨hp,hu⟩ := hz
    have h := (good_iff (hgood _ hp)).mpr ⟨hu,rfl⟩
    simp [show p-(p-u)=u by omega]
  · rintro ⟨n,p⟩ hz
    simp only [Finset.mem_sigma] at hz
    obtain ⟨_,hp⟩ := hz
    have hnp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1).1
    simp [show p-(p-n)=n by omega]

/-- A comparison at each endpoint transfers to the sums of actual-shift
counts, including any signed weights. For the dispersion comparison take
v(n) = n⁻³ D(n)/n and w(n) = n⁻³. -/
theorem finite_comparison {N L : ℕ} (P : Finset ℕ) (v w : ℕ → ℝ) (c : ℝ)
    (hL : ∀ p ∈ P, p≤L) (hgood : ∀ p ∈ P, Good p) (hr : ∀ p ∈ P, 5*F (4*p/5)<p)
    (he : ∀ p ∈ P, (∑ u ∈ Finset.Icc 1 (cutoff N p), v (p-u)) ≤
      c * ∑ t ∈ offsetIndices (cutoff N p), w (p-offset t)) :
    (∑ n ∈ Finset.Icc N L, v n * ((G n ∩ P).card : ℝ)) ≤
      c * ∑ n ∈ Finset.Icc N L, w n * (((W n).filter (fun t => n+offset t∈P)).card : ℝ) := by
  have hg := sum_good (N := N) P (fun n _ => v n) hL hgood
  have hw := sum_witness (N := N) P (fun n _ => w n) hL hgood hr
  simp only [Finset.sum_const,nsmul_eq_mul] at hg hw
  simp_rw [mul_comm (v _) _,mul_comm (w _) _]
  rw [hg,hw,Finset.mul_sum]
  exact Finset.sum_le_sum he

end
end PrimeShiftAggregate.Endpoint
