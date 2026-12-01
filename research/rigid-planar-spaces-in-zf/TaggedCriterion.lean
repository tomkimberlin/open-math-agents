import Mathlib

/-!
# Metrizability of a countable sum of tagged compactifications

For a sequence of linearly ordered tag sets with nonempty compact spaces explicitly
embedded in the unit square, the sum of their one-point compactifications is
metrizable exactly when the union of the tag sets injects into the natural numbers.
Both directions give specific constructions. See the final theorem
`OMA.MO107785.TaggedCriterion.sumMetric_iff_unionEmbedding`.
-/

/-!
A metric on the one-point compactification of a sum of spaces produces a canonical
exhaustion of the component tags by finite sets. If the tags carry a linear order,
the least tag at the first nonempty stage is uniquely determined by the metric.
-/
open Set
open scoped OnePoint

namespace OMA.MO107785.TagExtraction

variable {T : Type*} {K : T → Type*} [∀ s, TopologicalSpace (K s)]

abbrev Point (K : T → Type*) := OnePoint (Σ s, K s)

abbrev Compatible (d : MetricSpace (Point K)) : Prop :=
  d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Point K))

noncomputable def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def ball (d : MetricSpace (Point K)) (n : ℕ) : Set (Point K) :=
  {x | d.dist x ∞ < radius n}

def outside (d : MetricSpace (Point K)) (n : ℕ) : Set (Σ s, K s) :=
  (OnePoint.some ⁻¹' ball d n)ᶜ

def tags (d : MetricSpace (Point K)) (n : ℕ) : Set T :=
  Sigma.fst '' outside d n

theorem outside_compact (d : MetricSpace (Point K)) (hd : Compatible d) (n : ℕ) :
    IsCompact (outside d n) := by
  have hb : @IsOpen (Point K) d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (ball d n) :=
    @Metric.isOpen_ball _ d.toPseudoMetricSpace ∞ (radius n)
  have hi : ∞ ∈ ball d n := by
    change d.dist ∞ ∞ < 1 / (n + 1 : ℝ)
    rw [d.dist_self]; positivity
  unfold Compatible at hd
  rw [hd] at hb
  exact ((OnePoint.isOpen_iff_of_mem' hi).mp hb).1

theorem tags_finite (d : MetricSpace (Point K)) (hd : Compatible d) (n : ℕ) :
    (tags d n).Finite := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have h : Continuous (Sigma.fst : (Σ s, K s) → T) := continuous_sigma fun _ => continuous_const
  exact ((outside_compact d hd n).image h).finite_of_discrete

omit [∀ s, TopologicalSpace (K s)] in
theorem exists_mem_tags (d : MetricSpace (Point K)) (s : T) (hs : Nonempty (K s)) :
    ∃ n, s ∈ tags d n := by
  obtain ⟨x⟩ := hs
  let y : Σ t, K t := ⟨s, x⟩
  have hpos : 0 < d.dist (OnePoint.some y) ∞ :=
    (@dist_pos (Point K) d _ _).mpr (OnePoint.coe_ne_infty y)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact ⟨n, y, not_lt.mpr hn.le, rfl⟩

omit [∀ s, TopologicalSpace (K s)] in
theorem tags_mono (d : MetricSpace (Point K)) : Monotone (tags d) := by
  intro m n h i
  rintro ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  change ¬d.dist (OnePoint.some y) ∞ < radius n
  change ¬d.dist (OnePoint.some y) ∞ < radius m at hy
  intro hz
  apply hy
  exact hz.trans_le (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ h))

omit [∀ s, TopologicalSpace (K s)] in
theorem tags_cover (d : MetricSpace (Point K)) (hK : ∀ s, Nonempty (K s)) :
    (⋃ n, tags d n) = univ := by
  apply eq_univ_of_forall
  intro s
  exact mem_iUnion.mpr (exists_mem_tags d s (hK s))

omit [∀ s, TopologicalSpace (K s)] in
private theorem exists_nonempty (d : MetricSpace (Point K)) [Nonempty T] (hK : ∀ s, Nonempty (K s)) :
    ∃ n, (tags d n).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty T›
  obtain ⟨n, hn⟩ := exists_mem_tags d s (hK s)
  exact ⟨n, s, hn⟩

open Classical in
noncomputable def firstStage (d : MetricSpace (Point K)) [Nonempty T] (hK : ∀ s, Nonempty (K s)) : ℕ :=
  Nat.find (exists_nonempty d hK)

omit [∀ s, TopologicalSpace (K s)] in
open Classical in
theorem firstStage_isLeast (d : MetricSpace (Point K)) [Nonempty T] (hK : ∀ s, Nonempty (K s)) :
    IsLeast {n | (tags d n).Nonempty} (firstStage d hK) :=
  ⟨Nat.find_spec _, fun _ hn => Nat.find_min' _ hn⟩

section Ranking

variable [LinearOrder T]

open Classical in
noncomputable def entryStage (d : MetricSpace (Point K)) (hK : ∀ s, Nonempty (K s)) (s : T) : ℕ :=
  Nat.find (exists_mem_tags d s (hK s))

omit [∀ s, TopologicalSpace (K s)] [LinearOrder T] in
open Classical in
theorem entryStage_isLeast (d : MetricSpace (Point K)) (hK : ∀ s, Nonempty (K s)) (s : T) :
    IsLeast {n | s ∈ tags d n} (entryStage d hK s) :=
  ⟨Nat.find_spec _, fun _ hn => Nat.find_min' _ hn⟩

private def rankIn (F : Finset T) (s : T) : ℕ := (F.filter (· < s)).card

omit [∀ s, TopologicalSpace (K s)] in
private theorem rankIn_lt {F : Finset T} {x y : T} (hx : x ∈ F) (hxy : x < y) :
    rankIn F x < rankIn F y := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzF, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzF, hzx.trans hxy⟩
  intro h
  have hx' := Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx, hxy⟩))
  exact (lt_irrefl x) hx'.2

/-- The code pairs the first stage containing a tag with its finite order rank there. -/
noncomputable def tagCode (d : MetricSpace (Point K)) (hd : Compatible d)
    (hK : ∀ s, Nonempty (K s)) (s : T) : ℕ :=
  let n := entryStage d hK s
  Nat.pair n (rankIn (tags_finite d hd n).toFinset s)

theorem tagCode_injective (d : MetricSpace (Point K)) (hd : Compatible d)
    (hK : ∀ s, Nonempty (K s)) : Function.Injective (tagCode d hd hK) := by
  intro x y h
  obtain ⟨he, hr⟩ := Nat.pair_eq_pair.mp h
  change rankIn (tags_finite d hd (entryStage d hK x)).toFinset x =
      rankIn (tags_finite d hd (entryStage d hK y)).toFinset y at hr
  rw [← he] at hr
  have hx : x ∈ (tags_finite d hd (entryStage d hK x)).toFinset := by
    simpa using (entryStage_isLeast d hK x).1
  have hy : y ∈ (tags_finite d hd (entryStage d hK x)).toFinset := by
    rw [he]
    simpa using (entryStage_isLeast d hK y).1
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact ((rankIn_lt hx hxy).ne hr).elim
  · exact hxy
  · exact ((rankIn_lt hy hyx).ne hr.symm).elim

end Ranking

variable [LinearOrder T] [Nonempty T]

/-- The least tag in the first nonempty finite set of components meeting a ball complement. -/
noncomputable def select (d : MetricSpace (Point K)) (hd : Compatible d) (hK : ∀ s, Nonempty (K s)) : T :=
  ((tags_finite d hd (firstStage d hK)).toFinset).min'
    (by simpa using (firstStage_isLeast d hK).1)

theorem select_isLeast (d : MetricSpace (Point K)) (hd : Compatible d) (hK : ∀ s, Nonempty (K s)) :
    IsLeast (tags d (firstStage d hK)) (select d hd hK) := by
  simpa only [select, Set.Finite.coe_toFinset] using
    (tags_finite d hd (firstStage d hK)).toFinset.isLeast_min' _

theorem select_unique (d : MetricSpace (Point K)) (hd : Compatible d) (hK : ∀ s, Nonempty (K s)) :
    ∃! p : ℕ × T, IsLeast {n | (tags d n).Nonempty} p.1 ∧ IsLeast (tags d p.1) p.2 := by
  refine ⟨⟨firstStage d hK, select d hd hK⟩, ⟨firstStage_isLeast d hK, select_isLeast d hd hK⟩, ?_⟩
  rintro ⟨n, s⟩ ⟨hnt, hst⟩
  have hn : n = firstStage d hK := hnt.unique (firstStage_isLeast d hK)
  subst n
  exact Prod.ext rfl (hst.unique (select_isLeast d hd hK))

section Family

variable {ι A : Type*} [LinearOrder A] (S : ι → Set A) (K : ∀ i, S i → Type*)
variable [∀ i s, TopologicalSpace (K i s)]

abbrev Total := Σ i, Point (K i)

abbrev SumCompatible (D : MetricSpace (Total S K)) : Prop :=
  D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace (Total S K))

abbrev restriction (D : MetricSpace (Total S K)) (i : ι) : MetricSpace (Point (K i)) :=
  MetricSpace.induced (@Sigma.mk ι (fun j => Point (K j)) i) sigma_mk_injective D

omit [LinearOrder A] in
theorem restriction_compatible (D : MetricSpace (Total S K)) (hD : SumCompatible S K D) (i : ι) :
    Compatible (restriction S K D i) := by
  change TopologicalSpace.induced (@Sigma.mk ι (fun j => Point (K j)) i) D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = _
  rw [hD]
  exact Topology.IsEmbedding.sigmaMk.toIsInducing.eq_induced.symm

/-- A compatible metric on the whole sum gives a selector for the original
family of sets of tags. The definitions use the least radius index and least tag. -/
noncomputable def choiceFromSumMetric (hS : ∀ i, (S i).Nonempty) (hK : ∀ i s, Nonempty (K i s))
    (D : MetricSpace (Total S K)) (hD : SumCompatible S K D) (i : ι) : S i := by
  have : Nonempty (S i) := (hS i).to_subtype
  exact select (restriction S K D i) (restriction_compatible S K D hD i) (hK i)

/-- The same sum metric supplies all row embeddings into the natural numbers. -/
noncomputable def rowEmbedding (hK : ∀ i s, Nonempty (K i s))
    (D : MetricSpace (Total S K)) (hD : SumCompatible S K D) (i : ι) : S i ↪ ℕ :=
  ⟨tagCode (restriction S K D i) (restriction_compatible S K D hD i) (hK i),
    tagCode_injective _ _ _⟩

theorem no_compatible_sumMetric (hS : ∀ i, (S i).Nonempty) (hK : ∀ i s, Nonempty (K i s))
    (hc : ¬∃ f : ι → A, ∀ i, f i ∈ S i) :
    ¬∃ D : MetricSpace (Total S K), SumCompatible S K D := by
  rintro ⟨D, hD⟩
  let f := choiceFromSumMetric S K hS hK D hD
  exact hc ⟨fun i => (f i).1, fun i => (f i).2⟩

end Family

section CountableFamily

variable {A : Type*} [LinearOrder A] (S : ℕ → Set A) (K : ∀ i, S i → Type*)
variable [∀ i s, TopologicalSpace (K i s)]

open Classical in
private noncomputable def firstRowEmbedding : (⋃ i, S i) ↪ Σ i, S i where
  toFun x := ⟨Nat.find (mem_iUnion.mp x.2), ⟨x.1, Nat.find_spec (mem_iUnion.mp x.2)⟩⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : Σ i, S i => (z.2 : A)) h)

private def pairRowEmbeddings (e : ∀ i, S i ↪ ℕ) : (Σ i, S i) ↪ ℕ where
  toFun x := Nat.pair x.1 (e x.1 x.2)
  inj' := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, hst⟩ := Nat.pair_eq_pair.mp h
    exact congrArg (Sigma.mk i) ((e i).injective hst)

/-- From a metric on a countable sum, encode the whole union in the naturals
by using the least row containing the element and its canonical code within that row. -/
noncomputable def unionEmbedding (hK : ∀ i s, Nonempty (K i s))
    (D : MetricSpace (Total S K)) (hD : SumCompatible S K D) : (⋃ i, S i) ↪ ℕ :=
  (firstRowEmbedding S).trans (pairRowEmbeddings S (rowEmbedding S K hK D hD))

end CountableFamily
end OMA.MO107785.TagExtraction

open Set Filter Topology
open scoped OnePoint

noncomputable section

namespace OMA.PlanarTags

variable {ι : Type*} {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
abbrev Plane := ℝ × ℝ
abbrev X (K : ι → Type*) := OnePoint (Σ i, K i)

def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem separation {n m : ℕ} (h : n < m) : 2 * scale m ≤ scale n := by
  have hh : scale m ≤ scale (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  simp [scale,pow_succ] at hh ⊢
  linarith

/-- A small copy in a vertical strip indexed by the assigned natural number. -/
def spot (n : ℕ) (v : Plane) : Plane :=
  (scale n * (1 + v.1 / 4),scale n * (v.2 / 4))

theorem spot_bounds {n : ℕ} {v : Plane} (h₁ : v.1 ∈ Icc 0 1) (h₂ : v.2 ∈ Icc 0 1) :
    scale n ≤ (spot n v).1 ∧ (spot n v).1 ≤ (5/4 : ℝ) * scale n ∧
    0 ≤ (spot n v).2 ∧ (spot n v).2 ≤ scale n := by
  unfold spot
  dsimp
  have hp := scale_pos n
  obtain ⟨ha,hb⟩ := h₁
  obtain ⟨hc,hd⟩ := h₂
  constructor
  · nlinarith [mul_nonneg hp.le ha]
  constructor
  · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]
  constructor
  · positivity
  · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hd)]

variable (j : ι ↪ ℕ) (f : ∀ i, C(K i, Plane))

def embed : X K → Plane := OnePoint.rec 0 (fun z => spot (j z.1) (f z.1 z.2))

variable (hbox : ∀ i x, ((f i x).1 ∈ Icc 0 1) ∧ ((f i x).2 ∈ Icc 0 1))

include hbox

theorem injective_embed (hf : ∀ i, Function.Injective (f i)) : Function.Injective (embed j f) := by
  have hpos i (x : K i) : 0 < (spot (j i) (f i x)).1 :=
    lt_of_lt_of_le (scale_pos _) (spot_bounds (n := j i) (hbox i x).1 (hbox i x).2).1
  have ordered {i l : ι} (x : K i) (y : K l) (h : j i < j l) :
      (spot (j l) (f l y)).1 < (spot (j i) (f i x)).1 := by
    have a := (spot_bounds (n := j i) (hbox i x).1 (hbox i x).2).1
    have b := (spot_bounds (n := j l) (hbox l y).1 (hbox l y).2).2.1
    linarith [separation h,scale_pos (j l)]
  intro a b eq
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact False.elim ((hpos b.1 b.2).ne (congrArg Prod.fst eq))
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact False.elim ((hpos a.1 a.2).ne' (congrArg Prod.fst eq))
    | coe b =>
      obtain ⟨i,x⟩ := a
      obtain ⟨l,y⟩ := b
      have h := congrArg Prod.fst eq
      change (spot (j i) (f i x)).1 = (spot (j l) (f l y)).1 at h
      have hil := lt_trichotomy (j i) (j l)
      rcases hil with h' | h' | h'
      · exact False.elim ((ordered x y h').ne' h)
      · obtain rfl := j.injective h'
        have h₂ := congrArg Prod.snd eq
        change scale (j i) * ((f i x).2 / 4) = scale (j i) * ((f i y).2 / 4) at h₂
        change scale (j i) * (1 + (f i x).1 / 4) = scale (j i) * (1 + (f i y).1 / 4) at h
        have h₁ := mul_left_cancel₀ (scale_pos (j i)).ne' h
        have h₂' := mul_left_cancel₀ (scale_pos (j i)).ne' h₂
        have hxy : x = y := hf i (Prod.ext (by linarith) (by linarith))
        rw [hxy]
      · exact False.elim ((ordered y x h').ne h)

theorem continuous_embed [∀ i, CompactSpace (K i)] : Continuous (embed j f) := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | coe z =>
    apply OnePoint.continuousAt_coe.mpr
    apply Continuous.continuousAt
    apply continuous_sigma
    intro i
    change Continuous (fun x : K i => spot (j i) (f i x))
    unfold spot
    fun_prop
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp hs
    have ht : Tendsto scale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (ε/2) (by positivity))
    let F : Set ι := j ⁻¹' Iio N
    have hF : F.Finite := (finite_Iio N).preimage j.injective.injOn
    let A : Set (Σ i, K i) := ⋃ i ∈ F, range (Sigma.mk i)
    refine ⟨A,hF.isClosed_biUnion (fun _ _ => isClosed_range_sigmaMk),
      hF.isCompact_biUnion (fun _ _ => isCompact_range continuous_sigmaMk),?_⟩
    rintro ⟨i,x⟩ hx
    have hnot : i ∉ F := by
      intro hi
      exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,mem_range_self x⟩⟩)
    have hge : N ≤ j i := le_of_not_gt hnot
    have hsmall := hN (j i) hge
    obtain ⟨hlo,hhi,hy,hhy⟩ := spot_bounds (n := j i) (hbox i x).1 (hbox i x).2
    apply hball
    change dist (spot (j i) (f i x)) (0 : Plane) < ε
    rw [Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,
      abs_of_nonneg ((scale_pos _).le.trans hlo),abs_of_nonneg hy]
    constructor <;> linarith

theorem planar [∀ i, CompactSpace (K i)] (hf : ∀ i, Function.Injective (f i)) :
    IsEmbedding (embed j f) :=
  (continuous_embed j f hbox).isClosedEmbedding (injective_embed j f hbox hf) |>.isEmbedding


end OMA.PlanarTags

/-!
For countably many one-point compactifications of tagged sums, metrizability of
the sum is equivalent to the existence of an injection of the union of the tags
into the naturals. The hypotheses give simultaneous continuous injections of
the nonempty compact component spaces into the unit square.
-/
open Set Topology

namespace OMA.MO107785.TaggedCriterion

open TagExtraction

variable {A : Type*} [LinearOrder A] (S : ℕ → Set A) (K : ∀ i, S i → Type*)
variable [∀ i s, TopologicalSpace (K i s)] [∀ i s, CompactSpace (K i s)]

private def embedRow (u : (⋃ i, S i) ↪ ℕ) (n : ℕ) : S n ↪ ℕ :=
  (Set.embeddingOfSubset (S n) (⋃ i, S i) (subset_iUnion S n)).trans u

/-- Place each compactified row in its own open slice of the product of the
discrete naturals and the plane. -/
private noncomputable def place (u : (⋃ i, S i) ↪ ℕ) (f : ∀ i s, C(K i s, OMA.PlanarTags.Plane))
    (z : Total S K) : ℕ × OMA.PlanarTags.Plane :=
  (z.1, OMA.PlanarTags.embed (embedRow S u z.1) (f z.1) z.2)

omit [LinearOrder A] in
private theorem place_isEmbedding (u : (⋃ i, S i) ↪ ℕ)
    (f : ∀ i s, C(K i s, OMA.PlanarTags.Plane))
    (hb : ∀ i s x, ((f i s x).1 ∈ Icc 0 1) ∧ ((f i s x).2 ∈ Icc 0 1))
    (hf : ∀ i s, Function.Injective (f i s)) : IsEmbedding (place S K u f) := by
  have hrow (i : ℕ) := OMA.PlanarTags.planar (embedRow S u i) (f i) (hb i) (hf i)
  refine ⟨inducing_sigma.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (isInducing_prodMkRight i).comp (hrow i).isInducing
  · intro i
    refine ⟨Prod.fst ⁻¹' ({i} : Set ℕ), (isOpen_discrete _).preimage continuous_fst, ?_⟩
    exact fun _ => Iff.rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    exact congrArg (Sigma.mk i) ((hrow i).injective (congrArg Prod.snd h))

/-- The given injection of the union and the supplied planar coordinates
define a compatible metric simultaneously on the full disjoint sum. -/
@[instance_reducible] noncomputable def metricOfUnionEmbedding (u : (⋃ i, S i) ↪ ℕ)
    (f : ∀ i s, C(K i s, OMA.PlanarTags.Plane))
    (hb : ∀ i s x, ((f i s x).1 ∈ Icc 0 1) ∧ ((f i s x).2 ∈ Icc 0 1))
    (hf : ∀ i s, Function.Injective (f i s)) : MetricSpace (Total S K) :=
  Topology.IsEmbedding.comapMetricSpace _ (place_isEmbedding S K u f hb hf)

theorem sumMetric_iff_unionEmbedding (hK : ∀ i s, Nonempty (K i s))
    (f : ∀ i s, C(K i s, OMA.PlanarTags.Plane))
    (hb : ∀ i s x, ((f i s x).1 ∈ Icc 0 1) ∧ ((f i s x).2 ∈ Icc 0 1))
    (hf : ∀ i s, Function.Injective (f i s)) :
    (∃ D : MetricSpace (Total S K), SumCompatible S K D) ↔ Nonempty ((⋃ i, S i) ↪ ℕ) := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨unionEmbedding S K hK D hD⟩
  · rintro ⟨u⟩
    exact ⟨metricOfUnionEmbedding S K u f hb hf, rfl⟩

end OMA.MO107785.TaggedCriterion

#print axioms OMA.MO107785.TagExtraction.tagCode_injective
#print axioms OMA.MO107785.TagExtraction.unionEmbedding
#print axioms OMA.MO107785.TaggedCriterion.sumMetric_iff_unionEmbedding
