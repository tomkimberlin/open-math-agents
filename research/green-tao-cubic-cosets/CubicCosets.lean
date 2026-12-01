import Mathlib
import FormalConjecturesForMathlib.Geometry.OrdinaryLines

/-!
# Ordinary lines of edited finite cyclic cosets on real Weierstrass cubics

Green and Tao count ordinary lines of finite cubic configurations in Proposition 2.6 of
*On sets defining few ordinary lines*. Their Lemma 8.1 bounds the loss under edits using
the tangents at the original points. This file formalizes that argument for cyclic cosets
contained in the standard affine chart of a real short Weierstrass equation.
See https://arxiv.org/abs/1208.4714.

If an original coset has M points, D labels are removed, and I affine points are added,
the edited set of n points spans at least 3⌊n/4⌋ ordinary lines when M ≥ 12 + 9D + 27I.
For odd M, the threshold improves to 12 + 5D + 27I. The group is mathlib's group of
nonsingular Weierstrass points. The hypothesis 3o ∈ φ(G) ensures that the translate
φ(G) + o is closed under taking the third point of intersection with a chord.
-/

/-!
# Ordinary lines in a finite cubic chord-law configuration

A finite additive group labels the points. For three distinct labels, collinearity
means their sum equals a fixed group element. This is the chord law of a whole
finite subgroup of a real plane cubic, or of a translate whose triple sum closes
in the labeling group. The conclusions concern the project's affine ordinary lines.
-/

namespace CubicOrdinaryLines

open Finset EuclideanGeometry
open scoped Classical

variable {G V : Type*} [Fintype G] [AddCommGroup G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The chord law is required only for three pairwise distinct labels. -/
def ChordLaw (p : G → V) (t : G) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    (p c ∈ line[ℝ,p a,p b] ↔ a+b+c=t)

private def partner (t a : G) := t-a-a

omit [Fintype G] in
private theorem third_eq (t a : G) : a+partner t a+a=t := by dsimp [partner]; abel

omit [Fintype G] in
private theorem partner_self_iff {a t : G} : partner t a = a ↔ 3 • a = t := by
  constructor
  · intro h
    have H := third_eq t a
    rw [h] at H
    simpa [three_nsmul,add_assoc] using H
  · intro h
    rw [← h, three_nsmul]
    dsimp [partner]; abel

omit [AddCommGroup G] in
private theorem pair_subset (p : G → V) (a b : G) :
    {p a,p b} ⊆ (univ.image p).filter (· ∈ line[ℝ,p a,p b]) := by
  refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
  · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),left_mem_affineSpan_pair ..⟩
  · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),right_mem_affineSpan_pair ..⟩

private theorem tangent_section (p : G → V) {t : G} (law : ChordLaw p t)
    (a : G) (ha : 3 • a ≠ t) :
    (univ.image p).filter (· ∈ line[ℝ,p a,p (partner t a)]) = {p a,p (partner t a)} := by
  refine Subset.antisymm ?_ (pair_subset p a (partner t a))
  intro z hz
  obtain ⟨hs,hl⟩ := mem_filter.mp hz
  obtain ⟨c,_,rfl⟩ := mem_image.mp hs
  by_cases ac : a = c
  · simp [←ac]
  by_cases bc : partner t a = c
  · simp [←bc]
  have ab : a ≠ partner t a := fun e => ha (partner_self_iff.mp e.symm)
  have eq := (law a (partner t a) c ab ac bc).mp hl
  have ca : c = a := add_left_cancel (eq.trans (third_eq t a).symm)
  simp [ca]

/-- The line associated to a repeated label a in the chord law. We only
count it when its second label differs from a. -/
noncomputable def tangentLine (p : G → V) (t a : G) : AffineSubspace ℝ V :=
  line[ℝ,p a,p (partner t a)]

/-- The map from the nonflex labels onto the ordinary lines is injective. -/
theorem ordinary_tangents (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) :
    (univ.filter (fun a : G => 3 • a ≠ t)).image (tangentLine p t) = ordinaryLines (univ.image p) ∧
      Set.InjOn (tangentLine p t) (↑(univ.filter (fun a : G => 3 • a ≠ t)) : Set G) := by
  classical
  let D := univ.filter fun a : G => 3 • a ≠ t
  let L (a : G) := line[ℝ,p a,p (partner t a)]
  have morph {a} (ha : a ∈ D) : L a ∈ ordinaryLines (univ.image p) := by
    have nonflex := (mem_filter.mp ha).2
    have ne : p a ≠ p (partner t a) := fun e => nonflex (partner_self_iff.mp (inj e).symm)
    refine mem_ordinaryLines.mpr ⟨⟨p a,mem_image_of_mem _ (mem_univ _),
      p (partner t a),mem_image_of_mem _ (mem_univ _),ne,rfl⟩,?_⟩
    change ((univ.image p).filter (· ∈ line[ℝ,p a,p (partner t a)])).card=2
    rw [tangent_section p law a nonflex,card_pair ne]
  have into : Set.InjOn L (D : Set G) := by
    intro a ha b hb eq
    by_contra ne
    have sets : ({p a,p (partner t a)} : Finset V) = {p b,p (partner t b)} := by
      have s := congrArg (fun l => (univ.image p).filter (· ∈ l)) eq
      simpa only [L, tangent_section p law a (mem_filter.mp ha).2,
        tangent_section p law b (mem_filter.mp hb).2] using s
    have pin : p a ∈ ({p b,p (partner t b)} : Finset V) := sets ▸ mem_insert_self ..
    have qin : p b ∈ ({p a,p (partner t a)} : Finset V) := sets.symm ▸ mem_insert_self ..
    have ab : a = partner t b := inj ((mem_insert.mp pin).resolve_left (fun h => ne (inj h)) |>
      mem_singleton.mp)
    have ba : b = partner t a := inj ((mem_insert.mp qin).resolve_left (fun h => ne (inj h).symm) |>
      mem_singleton.mp)
    have ha' := third_eq t a
    have hb' := third_eq t b
    rw [←ba] at ha'
    rw [←ab] at hb'
    rw [add_comm b a] at hb'
    exact ne (add_left_cancel (ha'.trans hb'.symm))
  have onto (l) (hl : l ∈ ordinaryLines (univ.image p)) : l ∈ D.image L := by
    obtain ⟨⟨x,hx,y,hy,hxy,rfl⟩,sec⟩ := mem_ordinaryLines.mp hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have ab : a ≠ b := fun e => hxy (congrArg p e)
    have exactpair : (univ.image p).filter (· ∈ line[ℝ,p a,p b]) = {p a,p b} :=
      (Finset.eq_of_subset_of_card_le (pair_subset p a b) (by rw [sec,card_pair hxy])).symm
    let c := t-a-b
    have sum : a+b+c=t := by dsimp [c]; abel
    have cae : c = a ∨ c = b := by
      by_contra! h
      have hit := (law a b c ab h.1.symm h.2.symm).mpr sum
      have ch : p c ∈ ({p a,p b} : Finset V) :=
        exactpair ▸ mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hit⟩
      rcases mem_insert.mp ch with e | e
      · exact h.1 (inj e)
      · exact h.2 (inj (mem_singleton.mp e))
    rcases cae with ca | cb
    · have part : partner t a=b := by dsimp [partner]; rw [←sum,ca]; abel
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,fun h =>
        ab (part.symm.trans (partner_self_iff.mpr h)).symm⟩, by simp [L,part]⟩
    · have part : partner t b=a := by dsimp [partner]; rw [←sum,cb]; abel
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,fun h =>
        ab (part.symm.trans (partner_self_iff.mpr h))⟩, by simp only [L,part]; exact AffineSubspace.affineSpan_pair_comm⟩
  have im : D.image L = ordinaryLines (univ.image p) :=
    Subset.antisymm (by rintro _ h; obtain ⟨a,ha,rfl⟩ := mem_image.mp h; exact morph ha) onto
  exact ⟨im,into⟩

/-- Every ordinary line pairs a unique nonflex label a with t−2a. A flex
is a solution of 3a=t. -/
theorem ordinary_count_add_flex (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) :
    (ordinaryLines (univ.image p)).card + (univ.filter (fun a:G => 3 • a = t)).card =
      Fintype.card G := by
  obtain ⟨im,into⟩ := ordinary_tangents p inj t law
  rw [←im,card_image_of_injOn into,add_comm]
  exact univ.card_filter_add_card_filter_not (fun a : G => 3 • a = t)

/-- Each nonempty fibre of multiplication by d is a translate of its kernel. -/
theorem cyclic_fiber_count (d : ℕ) (t : G) [IsAddCyclic G] :
    (univ.filter (fun a : G => d • a = t)).card =
      if ∃ a : G, d • a = t then (Fintype.card G).gcd d else 0 := by
  classical
  split_ifs with h
  · obtain ⟨a,ha⟩ := h
    let F := univ.filter (fun z : G => d • z = t)
    let K := (nsmulAddMonoidHom (α := G) d).ker
    let equiv : (↥F) ≃ (↥K) :=
      { toFun := fun b => ⟨b.val-a, by
          change d • (b.val-a) = 0
          rw [smul_sub, (mem_filter.mp b.property).2,ha,sub_self]⟩
        invFun := fun x => ⟨x.val+a,mem_filter.mpr ⟨mem_univ _,by
          have hx : d • x.val = 0 := x.property
          rw [smul_add,hx,zero_add,ha]⟩⟩
        left_inv := fun b => Subtype.ext (sub_add_cancel b.val a)
        right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val a) }
    calc F.card = Nat.card ↥F := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
         _ = Nat.card ↥K := Nat.card_congr equiv
         _ = _ := by
           rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun a ha => h ⟨a,(mem_filter.mp ha).2⟩

theorem flex_count (t : G) [IsAddCyclic G] :
    (univ.filter (fun a : G => 3 • a = t)).card =
      if ∃ a : G, 3 • a = t then (Fintype.card G).gcd 3 else 0 :=
  cyclic_fiber_count 3 t

/-- Exact count for a whole cyclic configuration, including translated labels. -/
theorem cyclic_ordinary_count [IsAddCyclic G] (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) :
    (ordinaryLines (univ.image p)).card =
    Fintype.card G - (if ∃ a : G, 3 • a = t then (Fintype.card G).gcd 3 else 0) := by
  have h := ordinary_count_add_flex p inj t law
  rw [flex_count] at h
  omega

theorem cubic_lower [IsAddCyclic G] (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) :
    Fintype.card G - 3 ≤ (ordinaryLines (univ.image p)).card := by
  rw [cyclic_ordinary_count p inj t law]
  split_ifs <;> have := Nat.gcd_le_right (Fintype.card G) (by decide : 0 < 3) <;> omega

/-- The numerical bound from the odd Green–Tao theorem holds for every
configuration satisfying the exact cyclic chord law, in any cardinality. -/
theorem green_tao_cyclic [IsAddCyclic G] (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) :
    3 * ((univ.image p).card / 4) ≤ (ordinaryLines (univ.image p)).card := by
  rw [card_image_of_injective _ inj,card_univ]
  have low := cubic_lower p inj t law
  generalize hn : Fintype.card G = n at *
  by_cases h : 9 ≤ n
  · omega
  have exact_count := cyclic_ordinary_count p inj t law
  rw [hn] at exact_count
  interval_cases n <;> norm_num at * <;> split_ifs at exact_count <;> omega

/-- Ordinary lines through v in the original configuration. -/
noncomputable def incidentOrdinary (s : Finset V) (v : V) :=
  (ordinaryLines s).filter (fun l => v ∈ l)

/-- Incidences with original ordinary lines may equivalently be counted on
their unique nonflex tangent labels, as in a dual-degree argument. -/
theorem incidentOrdinary_card_eq_labels (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (v : V) :
    (incidentOrdinary (univ.image p) v).card =
      (univ.filter (fun a : G => 3 • a ≠ t ∧ v ∈ tangentLine p t a)).card := by
  classical
  obtain ⟨onto,into⟩ := ordinary_tangents p inj t law
  rw [incidentOrdinary,←onto,Finset.filter_image]
  rw [card_image_of_injOn (into.mono (Finset.filter_subset _ _))]
  rw [Finset.filter_filter]

/-- Removing and inserting points loses at most the total number of original
ordinary-line incidences of the modified points. New ordinary lines can improve
the bound further. -/
theorem edit_bound (s removed inserted : Finset V) :
    (ordinaryLines s).card ≤ (ordinaryLines ((s \ removed) ∪ inserted)).card +
      (∑ v ∈ removed, (incidentOrdinary s v).card) +
      ∑ v ∈ inserted, (incidentOrdinary s v).card := by
  classical
  let N := (s \ removed) ∪ inserted
  let R := removed.biUnion (incidentOrdinary s)
  let A := inserted.biUnion (incidentOrdinary s)
  have cover : ordinaryLines s ⊆ ordinaryLines N ∪ R ∪ A := by
    intro l hl
    by_cases hr : l ∈ R
    · exact mem_union_left _ (mem_union_right _ hr)
    by_cases hi : l ∈ A
    · exact mem_union_right _ hi
    have awayR {v} (hv : v ∈ removed) : v ∉ l := fun hit =>
      hr (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hl,hit⟩⟩)
    have awayA {v} (hv : v ∈ inserted) : v ∉ l := fun hit =>
      hi (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hl,hit⟩⟩)
    have sec : N.filter (· ∈ l) = s.filter (· ∈ l) := by
      ext v
      by_cases on : v ∈ l
      · have nr : v ∉ removed := fun h => awayR h on
        have ni : v ∉ inserted := fun h => awayA h on
        simp [N,nr,ni,on]
      · simp [on]
    obtain ⟨⟨x,hx,y,hy,ne,eq⟩,card⟩ := mem_ordinaryLines.mp hl
    have xon : x ∈ l := eq ▸ left_mem_affineSpan_pair ℝ x y
    have yon : y ∈ l := eq ▸ right_mem_affineSpan_pair ℝ x y
    have keep {v} (hs : v∈s) (h : v∈l) : v∈N :=
      mem_union_left _ (mem_sdiff.mpr ⟨hs,fun z => awayR z h⟩)
    exact mem_union_left _ (mem_union_left _ (mem_ordinaryLines.mpr
      ⟨⟨x,keep hx xon,y,keep hy yon,ne,eq⟩,sec ▸ card⟩))
  have bound₁ := card_le_card cover
  have bound₂ := card_union_le (ordinaryLines N ∪ R) A
  have bound₃ := card_union_le (ordinaryLines N) R
  have boundR : R.card ≤ ∑ v ∈ removed, (incidentOrdinary s v).card := card_biUnion_le
  have boundA : A.card ≤ ∑ v ∈ inserted, (incidentOrdinary s v).card := card_biUnion_le
  change _ ≤ (ordinaryLines N).card + _ + _
  omega

/-- In a finite abelian group of odd order, doubling and the partner map
are bijections, so an original point is on at most two ordinary lines. -/
theorem member_incidence_le_two (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (odd : Odd (Fintype.card G)) (a : G) :
    (incidentOrdinary (univ.image p) (p a)).card ≤ 2 := by
  classical
  have cop : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card]
    exact odd.coprime_two_right
  have bij : Function.Bijective (fun b : G => 2 • b) := (nsmulCoprime cop).bijective
  obtain ⟨b,hb⟩ := bij.surjective (t-a)
  change 2 • b = t-a at hb
  have key {c : G} (ec : partner t c = a) : c = b := by
    apply bij.injective
    change 2 • c = 2 • b
    rw [hb,←ec,two_nsmul]
    dsimp [partner]
    abel
  obtain ⟨onto,_⟩ := ordinary_tangents p inj t law
  have sub : incidentOrdinary (univ.image p) (p a) ⊆
      ({tangentLine p t a, tangentLine p t b} : Finset (AffineSubspace ℝ V)) := by
    intro l hl
    obtain ⟨hL,hit⟩ := mem_filter.mp hl
    rw [←onto] at hL
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hL
    have sec := tangent_section p law c (mem_filter.mp hc).2
    have onpair : p a ∈ ({p c,p (partner t c)} : Finset V) :=
      sec ▸ mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hit⟩
    rcases mem_insert.mp onpair with h | h
    · simp [inj h]
    · have cb := key (inj (mem_singleton.mp h)).symm
      simp [cb]
  exact (card_le_card sub).trans (card_le_two ..)

/-- When the original cyclic group has even order, an original point may
be the partner of two labels. There are still at most three original
ordinary lines through that point. -/
theorem cyclic_member_incidence (p : G → V) [IsAddCyclic G] (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (a : G) :
    (incidentOrdinary (univ.image p) (p a)).card ≤ 1 + (Fintype.card G).gcd 2 := by
  classical
  rw [incidentOrdinary_card_eq_labels p inj t law]
  let S := univ.filter fun b : G => 3 • b ≠ t ∧ p a ∈ tangentLine p t b
  let R := univ.filter fun b : G => 2 • b = t-a
  have sub : S ⊆ {a} ∪ R := by
    intro b h
    obtain ⟨hflex,hit⟩ := (mem_filter.mp h).2
    have sec := tangent_section p law b hflex
    have onpair : p a ∈ ({p b,p (partner t b)} : Finset V) :=
      sec ▸ mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hit⟩
    rcases mem_insert.mp onpair with h | h
    · exact mem_union_left _ (mem_singleton.mpr (inj h).symm)
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      rw [inj (mem_singleton.mp h),two_nsmul]
      dsimp [partner]
      abel
  have size : R.card ≤ (Fintype.card G).gcd 2 := by
    dsimp only [R]
    rw [cyclic_fiber_count]
    split_ifs <;> omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left size 1))

/-- Transfer with separate incidence caps at removed and inserted points. -/
theorem perturbed_count_of_member_cap [IsAddCyclic G] (p : G → V)
    (inj : Function.Injective p) (t : G) (law : ChordLaw p t)
    (deleted : Finset G) (inserted : Finset V) (d₀ d : ℕ)
    (oldCap : ∀ a ∈ deleted, (incidentOrdinary (univ.image p) (p a)).card ≤ d₀)
    (cap : ∀ v ∈ inserted, (incidentOrdinary (univ.image p) v).card ≤ d) :
    Fintype.card G ≤ (ordinaryLines (((univ.image p) \ deleted.image p) ∪ inserted)).card +
      3 + d₀*deleted.card + d*inserted.card := by
  classical
  have old := cubic_lower p inj t law
  have edits := edit_bound (univ.image p) (deleted.image p) inserted
  have del : (∑ v ∈ deleted.image p, (incidentOrdinary (univ.image p) v).card) ≤ d₀*deleted.card := by
    calc _ ≤ ∑ _ ∈ deleted.image p, d₀ := sum_le_sum (by
                                  intro v hv
                                  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
                                  exact oldCap a ha)
         _ = _ := by rw [sum_const,smul_eq_mul,card_image_of_injective _ inj,mul_comm]
  have ins : (∑ v ∈ inserted, (incidentOrdinary (univ.image p) v).card) ≤ d*inserted.card := by
    calc _ ≤ ∑ _ ∈ inserted, d := sum_le_sum cap
         _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  omega

/-- Quantitative transfer for a perturbed odd cyclic configuration. The
incidence bound d applies only to the inserted points and to ordinary
lines of the original, unmodified configuration. -/
theorem perturbed_count [IsAddCyclic G] (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (odd : Odd (Fintype.card G))
    (deleted : Finset G) (inserted : Finset V) (d : ℕ)
    (cap : ∀ v ∈ inserted, (incidentOrdinary (univ.image p) v).card ≤ d) :
    Fintype.card G ≤ (ordinaryLines (((univ.image p) \ deleted.image p) ∪ inserted)).card +
      3 + 2*deleted.card + d*inserted.card := by
  exact perturbed_count_of_member_cap p inj t law deleted inserted 2 d
    (fun a _ => member_incidence_le_two p inj t law odd a) cap

/-- Six incidences per added point suffice as soon as
the original size is at least 12 + 5D + 27I, where D and I count edits. -/
theorem green_tao_perturbed_six [IsAddCyclic G] (p : G → V) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (odd : Odd (Fintype.card G))
    (deleted : Finset G) (inserted : Finset V)
    (cap : ∀ v ∈ inserted, (incidentOrdinary (univ.image p) v).card ≤ 6)
    (size : 12 + 5*deleted.card + 27*inserted.card ≤ Fintype.card G) :
    let finalSet := ((univ.image p) \ deleted.image p) ∪ inserted
    3*(finalSet.card / 4) ≤ (ordinaryLines finalSet).card := by
  classical
  have inf := perturbed_count p inj t law odd deleted inserted 6 cap
  have incl : deleted.image p ⊆ univ.image p := image_subset_image (subset_univ _)
  have up := card_union_le ((univ.image p) \ deleted.image p) inserted
  rw [card_sdiff_of_subset incl,card_image_of_injective _ inj,card_univ,
    card_image_of_injective _ inj] at up
  dsimp only
  omega

/-- For an original cyclic configuration of arbitrary parity, three lost
ordinary lines per removed point suffice. -/
theorem perturbed_count_all_parities [IsAddCyclic G] (p : G → V)
    (inj : Function.Injective p) (t : G) (law : ChordLaw p t)
    (deleted : Finset G) (inserted : Finset V) (d : ℕ)
    (cap : ∀ v ∈ inserted, (incidentOrdinary (univ.image p) v).card ≤ d) :
    Fintype.card G ≤ (ordinaryLines (((univ.image p) \ deleted.image p) ∪ inserted)).card +
      3 + 3*deleted.card + d*inserted.card := by
  apply perturbed_count_of_member_cap p inj t law deleted inserted 3 d _ cap
  intro a _
  have m := cyclic_member_incidence p inj t law a
  have g := Nat.gcd_le_right (Fintype.card G) (by decide : 0 < 2)
  omega

/-- An odd final set can come from an even original coset. This version
also covers that case, with six incidences per insertion. -/
theorem green_tao_perturbed_six_all_parities [IsAddCyclic G] (p : G → V)
    (inj : Function.Injective p) (t : G) (law : ChordLaw p t)
    (deleted : Finset G) (inserted : Finset V)
    (cap : ∀ v ∈ inserted, (incidentOrdinary (univ.image p) v).card ≤ 6)
    (size : 12 + 9*deleted.card + 27*inserted.card ≤ Fintype.card G) :
    let finalSet := ((univ.image p) \ deleted.image p) ∪ inserted
    3*(finalSet.card / 4) ≤ (ordinaryLines finalSet).card := by
  classical
  have inf := perturbed_count_all_parities p inj t law deleted inserted 6 cap
  have incl : deleted.image p ⊆ univ.image p := image_subset_image (subset_univ _)
  have up := card_union_le ((univ.image p) \ deleted.image p) inserted
  rw [card_sdiff_of_subset incl,card_image_of_injective _ inj,card_univ,
    card_image_of_injective _ inj] at up
  dsimp only
  omega

end CubicOrdinaryLines

/-! A point in the affine plane lies on at most six algebraic tangents to a
short Weierstrass cubic, counted by distinct affine points of tangency. -/

namespace OrdinaryLinesCubic

open Polynomial

/-- Affine points on the short Weierstrass equation. -/
def OnCubic (A B : ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 ^ 2 = p.1 ^ 3 + A * p.1 + B

/-- The polar equation for q to lie on the tangent at p. At a smooth point p,
this is the affine tangent line, including when that line is vertical. -/
def TangentThrough (A : ℝ) (p q : ℝ × ℝ) : Prop :=
  2 * p.2 * (q.2 - p.2) = (3 * p.1^2 + A) * (q.1 - p.1)

/-- On imposing both equations, this cubic evaluates to minus twice b v. -/
private noncomputable def numerator (A B a : ℝ) : ℝ[X] :=
  X^3 - C (3*a)*X^2 - C A*X - C (A*a+2*B)

private noncomputable def resultant (A B a b : ℝ) : ℝ[X] :=
  (numerator A B a)^2 - C (4*b^2)*(X^3+C A*X+C B)

private theorem numerator_degree (A B a : ℝ) : (numerator A B a).natDegree = 3 := by
  unfold numerator
  compute_degree!

private theorem resultant_degree (A B a b : ℝ) : (resultant A B a b).natDegree = 6 := by
  unfold resultant numerator
  compute_degree!

private theorem numerator_at {A B a b : ℝ} {p : ℝ × ℝ} (hc : OnCubic A B p)
    (ht : TangentThrough A p (a,b)) :
    (numerator A B a).eval p.1 = -(2*b*p.2) := by
  dsimp [OnCubic] at hc
  dsimp [TangentThrough] at ht
  simp only [numerator, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  linear_combination ht + 2 * hc

private theorem roots_bound {α : Type*} (S : Finset α) (coord : α → ℝ) (P : ℝ[X])
    (nonzero : P ≠ 0) (injective : Set.InjOn coord (S : Set α))
    (root : ∀ x ∈ S, P.eval (coord x) = 0) : S.card ≤ P.natDegree := by
  classical
  calc
    S.card = (S.image coord).card := (Finset.card_image_of_injOn injective).symm
    _ ≤ P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (root x hx))
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := P.card_roots'

/-- For every affine point q, at most six distinct points on the cubic satisfy
the tangent-through-q equation. The bound also holds for singular cubics. -/
theorem card_tangent_through_le_six (A B : ℝ) (q : ℝ × ℝ) (S : Finset (ℝ × ℝ))
    (curve : ∀ p ∈ S, OnCubic A B p)
    (tangent : ∀ p ∈ S, TangentThrough A p q) : S.card ≤ 6 := by
  classical
  rcases q with ⟨a,b⟩
  have num (p) (hp : p ∈ S) := numerator_at (curve p hp) (tangent p hp)
  by_cases hb : b = 0
  · subst b
    have deg := numerator_degree A B a
    have small : (S.image Prod.fst).card ≤ 3 := by
      rw [← deg]
      apply roots_bound _ id _ (fun h => by simp [h] at deg) Function.injective_id.injOn
      intro u hu
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      simpa using num p hp
    have fibers : S.card ≤ 2 * (S.image Prod.fst).card := by
      apply Finset.card_le_mul_card_image S 2
      intro u _
      let P : ℝ[X] := X^2 - C (u^3+A*u+B)
      have d : P.natDegree = 2 := by dsimp [P]; compute_degree!
      rw [← d]
      apply roots_bound _ Prod.snd _ (fun h => by simp [h] at d)
      · intro p hp r hr eq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm) eq
      · intro p hp
        obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
        change p.1 = u at hu
        have hc := curve p hp
        simpa [P, ← hu, OnCubic, sub_eq_zero] using hc
    omega
  · have deg := resultant_degree A B a b
    rw [← deg]
    apply roots_bound _ Prod.fst _ (fun h => by simp [h] at deg)
    · intro p hp r hr same
      refine Prod.ext same ?_
      have eq := (num p hp).symm.trans ((congrArg (numerator A B a).eval same).trans (num r hr))
      exact (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hb)) (neg_inj.mp eq)
    · intro p hp
      have hc := curve p hp
      dsimp [OnCubic] at hc
      simp only [resultant, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_X, num p hp]
      rw [← hc]
      ring

open scoped Classical in
/-- Each point of Q can destroy at most six candidate tangencies among the points of S. -/
theorem card_tangent_through_any_le (A B : ℝ) (S Q : Finset (ℝ × ℝ))
    (curve : ∀ p ∈ S, OnCubic A B p) :
    (S.filter fun p => ∃ q ∈ Q, TangentThrough A p q).card ≤ 6 * Q.card := by
  classical
  let hits (q : ℝ × ℝ) := S.filter fun p => TangentThrough A p q
  have eq : (S.filter fun p => ∃ q ∈ Q, TangentThrough A p q) = Q.biUnion hits := by
    ext p
    simp only [hits,Finset.mem_filter, Finset.mem_biUnion]
    grind
  rw [eq]
  calc
    _ ≤ ∑ q ∈ Q, (hits q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 6 := Finset.sum_le_sum fun q _ =>
      card_tangent_through_le_six A B q (hits q)
        (fun p hp => curve p (Finset.mem_filter.mp hp).1)
        (fun _ hp => (Finset.mem_filter.mp hp).2)
    _ = 6 * Q.card := by simp [Nat.mul_comm]

/-- The coefficient six is attained on y² = x³ − 5x − 1 by the tangents
through (2,0). The three abscissae are −1, 3 and 4, each with two ordinates. -/
theorem six_tangent_points_exist :
    ∃ S : Finset (ℝ × ℝ), S.card = 6 ∧
      ∀ p ∈ S, OnCubic (-5) (-1) p ∧ TangentThrough (-5) p (2,0) := by
  classical
  let f : Fin 6 → ℝ × ℝ :=
    ![(-1,Real.sqrt 3), (-1,-Real.sqrt 3), (3,Real.sqrt 11), (3,-Real.sqrt 11),
      (4,Real.sqrt 43), (4,-Real.sqrt 43)]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j
    all_goals first | rfl | norm_num [f, Matrix.cons_val, Prod.mk.injEq] at eq
    all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 43)]
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ inj], ?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  fin_cases i <;> norm_num [f, Matrix.cons_val, OnCubic, TangentThrough] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 43)]

end OrdinaryLinesCubic

/-!
# The tangent partner for genuine elliptic-group labels

On the nonsingular locus of a short real Weierstrass equation, the point representing
the negative double of an affine point belongs to its tangent whenever the negative
double is also affine. This includes any full coset lying in this affine chart
for which the sum-of-three parameter closes in the indexing group.
-/

namespace OrdinaryLinesCubic

open WeierstrassCurve.Affine

def shortCurve (A B : ℝ) : WeierstrassCurve.Affine ℝ := ⟨0,0,0,A,B⟩

noncomputable def affinePoint {A B : ℝ} (p : ℝ × ℝ) (hp : (shortCurve A B).Nonsingular p.1 p.2) :
    (shortCurve A B).Point := .some _ _ hp

theorem onCubic_of_nonsingular {A B : ℝ} {p : ℝ × ℝ}
    (hp : (shortCurve A B).Nonsingular p.1 p.2) : OnCubic A B p := by
  simpa [OnCubic,shortCurve] using ((shortCurve A B).equation_iff _ _).mp hp.1

/-- The usual algebraic group law implies the polar equation at the first point. -/
theorem tangent_of_neg_double {A B : ℝ} {p q : ℝ × ℝ}
    (hp : (shortCurve A B).Nonsingular p.1 p.2) (hq : (shortCurve A B).Nonsingular q.1 q.2)
    (eq : affinePoint q hq = -(affinePoint p hp + affinePoint p hp)) : TangentThrough A p q := by
  let W := shortCurve A B
  change Point.some _ _ hq = -(Point.some _ _ hp + Point.some _ _ hp) at eq
  by_cases hy : p.2 = W.negY p.1 p.2
  · rw [Point.add_self_of_Y_eq hy,neg_zero] at eq
    exact False.elim (Point.some_ne_zero hq eq)
  have hn : p.2 ≠ 0 := by
    intro hz
    apply hy
    simp [W,shortCurve,WeierstrassCurve.Affine.negY,hz]
  rw [Point.add_self_of_Y_ne' hy,neg_neg] at eq
  obtain ⟨hx,hy'⟩ := Point.some.inj eq
  let m := W.slope p.1 p.1 p.2 p.2
  have hm : 2*p.2*m = 3*p.1^2 + A := by
    dsimp only [m]
    rw [W.slope_of_Y_ne rfl hy]
    simp only [W,shortCurve,WeierstrassCurve.Affine.negY,zero_mul,sub_zero,mul_zero,
      add_zero,sub_neg_eq_add]
    field_simp
    ring
  have ordinate : q.2 = m * (q.1-p.1) + p.2 := by
    rw [hx]
    exact hy'
  dsimp [TangentThrough]
  rw [ordinate]
  linear_combination (q.1 - p.1) * hm

/-- A coset label u(a)=φ(a)+o has negative double at label t−a−a when φ(t)=−3o. -/
theorem tangent_partner_of_coset {G : Type*} [AddCommGroup G] {A B : ℝ} (p : G → ℝ × ℝ)
    (hp : ∀ a, (shortCurve A B).Nonsingular (p a).1 (p a).2)
    (φ : G →+ (shortCurve A B).Point) (o : (shortCurve A B).Point) (t : G)
    (ht : φ t = -(3 • o)) (chart : ∀ a, affinePoint (p a) (hp a) = φ a + o) (a : G) :
    TangentThrough A (p a) (p (t-a-a)) := by
  apply tangent_of_neg_double (hp a) (hp _)
  rw [chart,chart,map_sub,map_sub,ht]
  abel

end OrdinaryLinesCubic

/-!
# From tangent points to affine ordinary lines

The partner of a nonflex label is the other point on its ordinary line. If that partner lies
on the algebraic tangent at the label, an added affine point meets at most six ordinary lines.
-/

namespace OrdinaryLinesCubic

open Finset EuclideanGeometry CubicOrdinaryLines
open scoped Classical

abbrev RealPlane := EuclideanSpace ℝ (Fin 2)

noncomputable local instance (priority := high) : DecidableEq RealPlane := Classical.decEq _

def coordinates (p : RealPlane) : ℝ × ℝ := (p 0, p 1)

theorem coordinates_injective : Function.Injective coordinates := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- To check the tangent equation on a chord through p, it suffices to check its second point. -/
theorem tangent_of_mem_line {A : ℝ} {p q z : RealPlane}
    (hq : TangentThrough A (coordinates p) (coordinates q)) (hz : z ∈ line[ℝ,p,q]) :
    TangentThrough A (coordinates p) (coordinates z) := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  simp only [AffineMap.lineMap_apply_module',coordinates,TangentThrough,PiLp.add_apply,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at *
  linear_combination r * hq

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The Weierstrass equation and its tangent at each nonflex label supply the incidence cap
for the actual ordinary lines through every real affine point. -/
theorem incidentOrdinary_le_six (A B : ℝ) (p : G → RealPlane) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (curve : ∀ a, OnCubic A B (coordinates (p a)))
    (partner : ∀ a, 3 • a ≠ t → TangentThrough A (coordinates (p a)) (coordinates (p (t-a-a))))
    (v : RealPlane) : (incidentOrdinary (univ.image p) v).card ≤ 6 := by
  classical
  rw [incidentOrdinary_card_eq_labels p inj t law v]
  let D := univ.filter (fun a : G => 3 • a ≠ t ∧ v ∈ tangentLine p t a)
  let f : G → ℝ × ℝ := coordinates ∘ p
  have hf : Function.Injective f := coordinates_injective.comp inj
  change D.card ≤ 6
  rw [← card_image_of_injective D hf]
  apply card_tangent_through_le_six A B (coordinates v)
  · intro q hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hq
    exact curve a
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨nonflex,incidence⟩ := (mem_filter.mp ha).2
    exact tangent_of_mem_line (partner a nonflex) incidence

/-- For finite odd cyclic configurations in the standard affine chart, the verified tangent
cap discharges the insertion hypothesis in the edited ordinary-line bound. -/
theorem green_tao_perturbed_weierstrass [IsAddCyclic G]
    (A B : ℝ) (p : G → RealPlane) (inj : Function.Injective p)
    (t : G) (law : ChordLaw p t) (curve : ∀ a, OnCubic A B (coordinates (p a)))
    (partner : ∀ a, 3 • a ≠ t → TangentThrough A (coordinates (p a)) (coordinates (p (t-a-a))))
    (odd : Odd (Fintype.card G)) (deleted : Finset G) (inserted : Finset RealPlane)
    (size : 12 + 5*deleted.card + 27*inserted.card ≤ Fintype.card G) :
    let finalSet := ((univ.image p) \ deleted.image p) ∪ inserted
    3*(finalSet.card / 4) ≤ (ordinaryLines finalSet).card :=
  green_tao_perturbed_six p inj t law odd deleted inserted
    (fun v _ => incidentOrdinary_le_six A B p inj t law curve partner v) size

end OrdinaryLinesCubic

/-!
# Chord law and ordinary lines of an affine coset on a short Weierstrass cubic

The hypotheses supply a genuine injective homomorphism into the curve's nonsingular
point group and coordinates for an entire translate contained in the affine chart.
-/

namespace OrdinaryLinesCubic

open Finset CubicOrdinaryLines EuclideanGeometry WeierstrassCurve.Affine
open scoped Classical

noncomputable local instance (priority := high) : DecidableEq RealPlane := Classical.decEq _

private theorem mem_line_iff_slope {p q r : RealPlane} {m : ℝ}
    (hx : p 0 ≠ q 0) (hm : m*(q 0-p 0) = q 1-p 1) :
    r ∈ line[ℝ,p,q] ↔ r 1 = m*(r 0-p 0) + p 1 := by
  have hd := sub_ne_zero.mpr (Ne.symm hx)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s,rfl⟩
    simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul]
    linear_combination -s * hm
  · intro hr
    refine ⟨(r 0-p 0)/(q 0-p 0),PiLp.ext ?_⟩
    intro i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul]
    · change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
      rw [div_mul_cancel₀ _ hd]
      ring
    · change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
      field_simp
      linear_combination -(r 0-p 0) * hm - (q 0-p 0) * hr

/-- A nonvertical chord through two distinct affine points has, as its third
point with a new abscissa, exactly the reflected elliptic sum. -/
private theorem mem_chord_iff_neg_add {A B : ℝ} {p q r : RealPlane}
    (hp : (shortCurve A B).Nonsingular (p 0) (p 1))
    (hq : (shortCurve A B).Nonsingular (q 0) (q 1))
    (hr : (shortCurve A B).Nonsingular (r 0) (r 1))
    (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    r ∈ line[ℝ,p,q] ↔ affinePoint (coordinates r) hr =
      -(affinePoint (coordinates p) hp + affinePoint (coordinates q) hq) := by
  let W := shortCurve A B
  let m := W.slope (p 0) (q 0) (p 1) (q 1)
  have hm : m * (q 0-p 0) = q 1-p 1 := by
    dsimp only [m]
    rw [W.slope_of_X_ne hpq]
    field_simp
    ring
  rw [mem_line_iff_slope hpq hm]
  change _ ↔ Point.some _ _ hr = -(Point.some _ _ hp + Point.some _ _ hq)
  rw [Point.add_of_X_ne' hpq,neg_neg,Point.some.injEq]
  constructor
  · intro h
    have root : (W.addPolynomial (p 0) (p 1) m).eval (r 0) = 0 := by
      have hc := onCubic_of_nonsingular (p := coordinates r) hr
      change (r 1)^2 = (r 0)^3 + A*r 0+B at hc
      calc
        _ = (m*(r 0 - p 0) + p 1)^2 - ((r 0)^3 + A*r 0+B) := by
          rw [W.addPolynomial_eq]
          simp [Cubic.toPoly,W,shortCurve]
          ring
        _ = 0 := by rw [←h,hc]; ring
    dsimp only [m] at root
    rw [W.addPolynomial_slope hp.1 hq.1 (fun e => hpq e.1)] at root
    simp only [Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,neg_eq_zero,mul_eq_zero,sub_eq_zero,hpr.symm,hqr.symm,false_or] at root
    refine ⟨root,?_⟩
    rw [h,root]
    rfl
  · rintro ⟨hx,hy⟩
    rw [hx]
    exact hy

/-- A complete coset in the affine chart, with φ(t)=−3o, satisfies the required
distinct-triple chord law. Distinct coset points cannot share an abscissa: their
reflected sum would be the point at infinity, yet remains in this affine coset. -/
theorem chordLaw_of_coset {G : Type*} [Fintype G] [AddCommGroup G] {A B : ℝ}
    (p : G → RealPlane) (hp : ∀ a, (shortCurve A B).Nonsingular (p a 0) (p a 1))
    (φ : G →+ (shortCurve A B).Point) (hφ : Function.Injective φ)
    (o : (shortCurve A B).Point) (t : G) (ht : φ t = -(3 • o))
    (chart : ∀ a, affinePoint (coordinates (p a)) (hp a) = φ a + o) :
    Function.Injective p ∧ ChordLaw p t := by
  let u (a : G) := affinePoint (coordinates (p a)) (hp a)
  have inj : Function.Injective u := by
    intro a b eq
    change affinePoint _ _ = affinePoint _ _ at eq
    rw [chart,chart] at eq
    exact hφ (add_right_cancel eq)
  have third (a b : G) : u (t-a-b) = -(u a + u b) := by
    dsimp only [u]
    rw [chart,chart,chart,map_sub,map_sub,ht]
    abel
  have xinj : Function.Injective (fun a => p a 0) := by
    intro a b hab
    rcases (Point.X_eq_iff (h₁ := hp a) (h₂ := hp b)).mp hab with eq | eq
    · exact inj eq
    · have zero : u (t-a-b) = 0 := by
        rw [third]
        change u a = -u b at eq
        rw [eq,neg_add_cancel,neg_zero]
      exact False.elim (Point.some_ne_zero (hp _) zero)
  refine ⟨fun a b e => xinj (congrArg (fun q : RealPlane => q 0) e),?_⟩
  intro a b c ab ac bc
  rw [mem_chord_iff_neg_add (hp a) (hp b) (hp c) (xinj.ne ab) (xinj.ne ac) (xinj.ne bc)]
  change u c = -(u a + u b) ↔ a+b+c=t
  rw [←third,inj.eq_iff]
  constructor
  · rintro rfl
    abel
  · intro h
    rw [←h]
    abel

/-- Ordinary-line bound for genuine odd cyclic cosets in the standard affine chart,
after finitely many deletions and arbitrary affine insertions. -/
theorem green_tao_perturbed_coset {G : Type*} [Fintype G] [AddCommGroup G] [IsAddCyclic G]
    {A B : ℝ} (p : G → RealPlane)
    (hp : ∀ a, (shortCurve A B).Nonsingular (p a 0) (p a 1))
    (φ : G →+ (shortCurve A B).Point) (hφ : Function.Injective φ)
    (o : (shortCurve A B).Point) (t : G) (ht : φ t = -(3 • o))
    (chart : ∀ a, affinePoint (coordinates (p a)) (hp a) = φ a + o)
    (odd : Odd (Fintype.card G)) (deleted : Finset G) (inserted : Finset RealPlane)
    (size : 12 + 5*deleted.card + 27*inserted.card ≤ Fintype.card G) :
    let finalSet := ((univ.image p) \ deleted.image p) ∪ inserted
    3*(finalSet.card / 4) ≤ (ordinaryLines finalSet).card := by
  obtain ⟨inj,law⟩ := chordLaw_of_coset p hp φ hφ o t ht chart
  apply green_tao_perturbed_weierstrass A B p inj t law _ _ odd deleted inserted size
  · exact fun a => onCubic_of_nonsingular (hp a)
  · exact fun a _ => tangent_partner_of_coset (coordinates ∘ p) hp φ o t ht chart a

/-- Ordinary-line bound for an affine cyclic coset of either initial parity. -/
theorem green_tao_perturbed_coset_all_parities {G : Type*} [Fintype G] [AddCommGroup G] [IsAddCyclic G]
    {A B : ℝ} (p : G → RealPlane)
    (hp : ∀ a, (shortCurve A B).Nonsingular (p a 0) (p a 1))
    (φ : G →+ (shortCurve A B).Point) (hφ : Function.Injective φ)
    (o : (shortCurve A B).Point) (t : G) (ht : φ t = -(3 • o))
    (chart : ∀ a, affinePoint (coordinates (p a)) (hp a) = φ a + o)
    (deleted : Finset G) (inserted : Finset RealPlane)
    (size : 12 + 9*deleted.card + 27*inserted.card ≤ Fintype.card G) :
    let finalSet := ((univ.image p) \ deleted.image p) ∪ inserted
    3*(finalSet.card / 4) ≤ (ordinaryLines finalSet).card := by
  obtain ⟨inj,law⟩ := chordLaw_of_coset p hp φ hφ o t ht chart
  apply green_tao_perturbed_six_all_parities p inj t law deleted inserted _ size
  intro v _
  exact incidentOrdinary_le_six A B p inj t law (fun a => onCubic_of_nonsingular (hp a))
    (fun a _ => tangent_partner_of_coset (coordinates ∘ p) hp φ o t ht chart a) v

end OrdinaryLinesCubic
