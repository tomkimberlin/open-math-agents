import EndpointTail

/-! Equality of the two iterated sums for the actual witness and prime
incidences. Endpoint columns are finite, and the shift rows have nonnegative
summable totals. -/

namespace PrimeShiftAggregate.Endpoint
noncomputable section
open scoped BigOperators

private def slice (J : ℕ → Finset ℕ) (ep : ℕ → ℕ → ℕ) (n p : ℕ) :=
  (J n).filter fun t => ep n t = p

private theorem slice_total {J : ℕ → Finset ℕ} {ep : ℕ → ℕ → ℕ} (w : ℕ → ℝ) (n : ℕ) :
    HasSum (fun p => w n * ((slice J ep n p).card : ℝ)) (w n * (J n).card) := by
  let S := (J n).image (ep n)
  have hf (p : ℕ) (hp : p∉S) : slice J ep n p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    exact hp (Finset.mem_image.mpr ⟨t,ht,he⟩)
  have hs : ∑ p ∈ S, ((slice J ep n p).card : ℝ) = (J n).card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := J n) (t := S) (f := ep n)
      (fun t ht => Finset.mem_image_of_mem _ ht)).symm
  rw [← hs,Finset.mul_sum]
  exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [hf p hp]

private theorem offset_sum (f : ℕ → ℝ) (N L : ℕ) :
    ∑ n ∈ Finset.Icc N L, f n = ∑ i ∈ Finset.range (L+1-N), f (N+i) := by
  have e : Finset.Icc N L = Finset.Ico N (L+1) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [e,Finset.sum_Ico_eq_sum_range]

private theorem fubini {N : ℕ} (J : ℕ → Finset ℕ) (ep : ℕ → ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, N≤n → 0≤w n) (he : ∀ n t, t∈J n → n<ep n t)
    (hs : Summable (fun i : ℕ => w (N+i)*((J (N+i)).card : ℝ))) :
    (∑' i : ℕ, w (N+i)*((J (N+i)).card : ℝ)) =
    ∑' p : ℕ, ∑ n ∈ Finset.Icc N p, w n * ((slice J ep n p).card : ℝ) := by
  let a := fun i p : ℕ => w (N+i)*((slice J ep (N+i) p).card : ℝ)
  have rows (i : ℕ) : HasSum (a i) (w (N+i)*((J (N+i)).card : ℝ)) :=
    slice_total _ _
  have ha : Summable (Function.uncurry a) := by
    apply (summable_prod_of_nonneg (fun ij => mul_nonneg (hw _ (Nat.le_add_right _ _))
      (Nat.cast_nonneg _))).mpr
    refine ⟨fun i => (rows i).summable,?_⟩
    exact hs.congr fun i => (rows i).tsum_eq.symm
  have cols (p : ℕ) : HasSum (fun i => a i p)
      (∑ n ∈ Finset.Icc N p, w n * ((slice J ep n p).card : ℝ)) := by
    rw [offset_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hle : p<N+i := by simp only [Finset.mem_range,not_lt] at hi; omega
    have empty : slice J ep (N+i) p=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht,eq⟩ := Finset.mem_filter.mp ht
      have hh := he _ _ ht
      omega
    simp [a,empty]
  simpa only [funext (fun i => (rows i).tsum_eq),funext (fun p => (cols p).tsum_eq)] using ha.tsum_comm.symm

/-- Nonnegative good-prime mass regrouped as a sum over actual good endpoints. -/
theorem good_tsum {N : ℕ} (w : ℕ → ℝ) (hw : ∀ n, N≤n → 0≤w n)
    (hs : Summable (fun i : ℕ => w (N+i)*((G (N+i)).card : ℝ))) :
    (∑' i : ℕ, w (N+i)*((G (N+i)).card : ℝ)) =
    ∑' p : ℕ, if Good p then ∑ u ∈ Finset.Icc 1 (cutoff N p), w (p-u) else 0 := by
  rw [fubini G (fun _ p => p) w hw (fun n p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1) hs]
  apply tsum_congr
  intro p
  by_cases hg : Good p
  · rw [if_pos hg]
    have eq := sum_good (N := N) (L := p) {p} (fun n _ => w n)
      (by simp) (by simpa using hg)
    have hset (n : ℕ) : slice G (fun _ q => q) n p = G n ∩ {p} := by ext q; simp [slice]
    simpa only [Finset.sum_singleton,Finset.sum_const,nsmul_eq_mul,← hset,mul_comm (w _) _] using eq
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro n _
    have hh : slice G (fun _ q => q) n p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hq' : q∈G n ∧ q=p := Finset.mem_filter.mp hq
      exact hg (hq'.2 ▸ (Finset.mem_filter.mp hq'.1).2)
    simp [hh]

/-- Nonnegative witness mass regrouped as a sum over the original *indices*
up to each endpoint's cutoff. -/
theorem witness_tsum {N : ℕ} (w : ℕ → ℝ) (hw : ∀ n, N≤n → 0≤w n)
    (hs : Summable (fun i : ℕ => w (N+i)*((W (N+i)).card : ℝ)))
    (hr : ∀ p, N<p → Good p → 5*F (4*p/5)<p) :
    (∑' i : ℕ, w (N+i)*((W (N+i)).card : ℝ)) =
    ∑' p : ℕ, if N<p ∧ Good p then ∑ t ∈ offsetIndices (cutoff N p), w (p-offset t) else 0 := by
  have hep (n t : ℕ) (ht : t∈W n) : n<n+offset t :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1).1
  rw [fubini W (fun n t => n+offset t) w hw hep hs]
  apply tsum_congr
  intro p
  by_cases hg : N<p ∧ Good p
  · rw [if_pos hg]
    have eq := sum_witness (N := N) (L := p) {p} (fun n _ => w n)
      (by simp) (by simpa using hg.2) (by simpa using hr p hg.1 hg.2)
    simpa only [Finset.sum_singleton,Finset.mem_singleton,Finset.sum_const,nsmul_eq_mul,slice,
      mul_comm (w _) _] using eq
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro n hn
    have hh : slice W (fun n t => n+offset t) n p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hh' : t∈W n ∧ n+offset t=p := Finset.mem_filter.mp ht
      have gp : Good (n+offset t) := (Finset.mem_filter.mp (Finset.mem_filter.mp hh'.1).2).2
      exact hg (hh'.2 ▸ ⟨(Finset.mem_Icc.mp hn).1.trans_lt (hep n t hh'.1),gp⟩)
    simp [hh]

end
end PrimeShiftAggregate.Endpoint
