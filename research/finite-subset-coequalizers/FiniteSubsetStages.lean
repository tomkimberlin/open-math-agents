import Mathlib.Data.Sym.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

/-!
# Identifying the set-valued diagonal coequalizers

Emily's answer to MathOverflow 127476 proposes identifying, in the n-th symmetric
power, the ways of duplicating a coordinate in a common (n−1)-tuple. This file
computes that Set coequalizer. A multiset records a tuple up to permutation.
https://mathoverflow.net/a/485422 . Lean formalization: @tomkimberlin.
-/

namespace MO127476

open Multiset

variable {α β : Type*}

/-- The two results of duplicating possibly different coordinates of the same tuple,
after passage to multisets. -/
inductive Duplicate : Multiset α → Multiset α → Prop
  | exchange (m : Multiset α) (a b : α) (ha : a ∈ m) (hb : b ∈ m) :
      Duplicate (a ::ₘ m) (b ::ₘ m)

/-- The defining relation is exactly what one obtains by choosing two coordinate
positions of one ordered tuple, duplicating one or the other, and forgetting order. -/
theorem duplicate_iff_coordinates (s t : Multiset α) :
    Duplicate s t ↔ ∃ (l : List α) (i j : Fin l.length),
      s = l.get i ::ₘ (l : Multiset α) ∧ t = l.get j ::ₘ (l : Multiset α) := by
  constructor
  · rintro ⟨m,a,b,ha,hb⟩
    obtain ⟨l,rfl⟩ : ∃ l : List α, (l : Multiset α) = m := Quotient.exists_rep m
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show a ∈ l from ha)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show b ∈ l from hb)
    exact ⟨l,i,j,by rw [hi],by rw [hj]⟩
  · rintro ⟨l,i,j,rfl,rfl⟩
    exact .exchange _ _ _ (List.get_mem _ _) (List.get_mem _ _)

private theorem preserves [DecidableEq α] {s t : Multiset α}
    (h : Relation.EqvGen Duplicate s t) : s.card = t.card ∧ s.toFinset = t.toFinset := by
  induction h with
  | rel x y h =>
    obtain ⟨m,a,b,ha,hb⟩ := h
    exact ⟨by simp, by simp [Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr ha),
      Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr hb)]⟩
  | refl => exact ⟨rfl,rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans x y z _ _ ih jk => exact ⟨ih.1.trans jk.1,ih.2.trans jk.2⟩

/-- Keeping one copy of every letter in the base allows every extra copy to be
moved to a chosen pivot. -/
private theorem funnel (extra base : Multiset α) (pivot : α) (hp : pivot ∈ base)
    (hin : ∀ x ∈ extra, x ∈ base) :
    Relation.EqvGen Duplicate (base + extra) (base + replicate extra.card pivot) := by
  induction extra using Multiset.induction_on generalizing base with
  | empty => simpa using (Relation.EqvGen.refl (r := Duplicate) base)
  | cons x tail ih =>
    have hx := hin x (mem_cons_self x tail)
    have hstep : Duplicate (x ::ₘ (base + tail)) (pivot ::ₘ (base + tail)) :=
      .exchange _ _ _ (mem_add.mpr (Or.inl hx)) (mem_add.mpr (Or.inl hp))
    have ht := ih (pivot ::ₘ base) (mem_cons_self _ _) (fun y hy ↦
      mem_cons_of_mem (hin y (mem_cons_of_mem hy)))
    simpa [Multiset.add_cons, Multiset.cons_add, Multiset.replicate_succ] using
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) (by simpa [Multiset.cons_add] using ht)

private theorem normalize [DecidableEq α] (s : Multiset α) (a : α) (ha : a ∈ s) :
    Relation.EqvGen Duplicate s (s.toFinset.val + replicate (s.card - s.toFinset.card) a) := by
  have hle : s.toFinset.val ≤ s := by simpa using s.dedup_le
  have h := funnel (s - s.toFinset.val) s.toFinset.val a (by simpa using ha)
    (fun x hx ↦ by simpa using Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  simpa only [add_tsub_cancel_of_le hle, Multiset.card_sub hle, Finset.card] using h

/-- The generated equivalence remembers precisely total multiplicity and support. -/
theorem generated_iff [DecidableEq α] (s t : Multiset α) :
    Relation.EqvGen Duplicate s t ↔ s.card = t.card ∧ s.toFinset = t.toFinset := by
  refine ⟨preserves, ?_⟩
  rintro ⟨hc,hs⟩
  by_cases h : s = 0
  · have ht : t = 0 := Multiset.card_eq_zero.mp (hc ▸ (by simp [h] : s.card = 0))
    subst s; subst t
    exact .refl _
  obtain ⟨a,ha⟩ := exists_mem_of_ne_zero h
  have hat : a ∈ t := mem_toFinset.mp (hs ▸ mem_toFinset.mpr ha)
  apply Relation.EqvGen.trans _ _ _ (normalize s a ha)
  rw [hc,hs]
  exact Relation.EqvGen.symm _ _ (normalize t a hat)

/-- Coequalizing all duplicate-a-coordinate arrows into the ordinary symmetric power. -/
def Stage (α : Type*) (n : ℕ) := Quot fun s t : Sym α n ↦ Duplicate s.val t.val

def stageMk {n : ℕ} (s : Sym α n) : Stage α n := Quot.mk _ s

/-- The universal property for a map out of the finite-stage Set coequalizer. -/
theorem stage_lift_unique {n : ℕ} (f : Sym α n → β)
    (hf : ∀ s t : Sym α n, Duplicate s.val t.val → f s = f t) :
    ∃! g : Stage α n → β, ∀ s, g (stageMk s) = f s := by
  refine ⟨Quot.lift f hf, fun _ ↦ rfl, ?_⟩
  intro g hg
  funext q
  induction q using Quot.ind with | _ s => exact hg s

private theorem mk_eq_of_chain {s t : Multiset α} (h : Relation.EqvGen Duplicate s t) :
    ∀ {n : ℕ} (hs : s.card = n) (ht : t.card = n),
      stageMk (⟨s,hs⟩ : Sym α n) = stageMk ⟨t,ht⟩ := by
  classical
  induction h with
  | rel s t h =>
    intro n hs ht
    exact Quot.sound (r := fun u v : Sym α n ↦ Duplicate u.val v.val) (a := ⟨s,hs⟩) (b := ⟨t,ht⟩) h
  | refl => intros; rfl
  | symm _ _ _ ih =>
    intro n hs ht
    exact (ih ht hs).symm
  | trans s t u hst _ ih jk =>
    intro n hs hu
    have ht : t.card = n := (preserves hst).1.symm.trans hs
    exact (ih hs ht).trans (jk ht hu)

/-- Direct support, which remains well-defined after the identifications. -/
def stageSupport [DecidableEq α] (n : ℕ) : Stage α n → Finset α :=
  Quot.lift (fun s : Sym α n ↦ s.val.toFinset) fun _ _ h ↦ (preserves (.rel _ _ h)).2

theorem stageSupport_injective [DecidableEq α] (n : ℕ) : Function.Injective (stageSupport (α := α) n) := by
  rintro q r
  induction q using Quot.ind with | _ s =>
    induction r using Quot.ind with | _ t =>
      intro h
      exact mk_eq_of_chain ((generated_iff _ _).mpr ⟨s.property.trans t.property.symm, h⟩)
        s.property t.property

/-- Nonempty finite subsets of a given cardinality bound. -/
abbrev Bounded (α : Type*) (n : ℕ) := {s : Finset α // s.Nonempty ∧ s.card ≤ n}

theorem stageSupport_bounds [DecidableEq α] (n : ℕ) (q : Stage α (n+1)) :
    (stageSupport _ q).Nonempty ∧ (stageSupport _ q).card ≤ n+1 := by
  induction q using Quot.ind with | _ s =>
    change s.val.toFinset.Nonempty ∧ s.val.toFinset.card ≤ n+1
    have hs := s.property
    constructor
    · have hpos : 0 < s.val.card := by omega
      obtain ⟨a,ha⟩ := exists_mem_of_ne_zero (card_pos.mp hpos)
      exact ⟨a, mem_toFinset.mpr ha⟩
    · exact s.val.toFinset_card_le.trans_eq hs

/-- Positive stage n parametrizes nonempty subsets of size at most n. -/
noncomputable def boundedEquiv [DecidableEq α] (n : ℕ) : Stage α (n+1) ≃ Bounded α (n+1) :=
  Equiv.ofBijective (fun q ↦ ⟨stageSupport _ q, stageSupport_bounds n q⟩) <| by
    refine ⟨fun q r h ↦ stageSupport_injective _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hn, hle⟩
    obtain ⟨a,ha⟩ := hn
    let m := s.val + replicate (n+1-s.card) a
    have hm : m.card = n+1 := by
      change (s.val + _).card = _
      rw [Multiset.card_add, card_replicate]
      change s.card + (n+1-s.card) = _
      omega
    refine ⟨stageMk ⟨m,hm⟩, Subtype.ext ?_⟩
    change m.toFinset = s
    ext x
    simp only [m, mem_toFinset, mem_add, Finset.mem_val, mem_replicate]
    constructor
    · rintro (hx | ⟨_, rfl⟩)
      · exact hx
      · exact ha
    · exact Or.inl

private theorem duplicate_map (f : α → β) {s t : Multiset α} (h : Duplicate s t) :
    Duplicate (s.map f) (t.map f) := by
  obtain ⟨m,a,b,ha,hb⟩ := h
  rw [map_cons,map_cons]
  exact Duplicate.exchange _ _ _ (mem_map.mpr ⟨a,ha,rfl⟩) (mem_map.mpr ⟨b,hb,rfl⟩)

/-- A map of alphabets acts even when distinct elements are identified. -/
def stageMap {n : ℕ} (f : α → β) : Stage α n → Stage β n :=
  Quot.map (Sym.map f) fun _ _ h ↦ duplicate_map f h

theorem stageMap_support [DecidableEq α] [DecidableEq β] {n : ℕ} (f : α → β) (q : Stage α n) :
    stageSupport n (stageMap f q) = (stageSupport n q).image f := by
  induction q using Quot.ind with | _ s => exact Multiset.toFinset_map _ _

/-- In positive degrees the transition is the inclusion of successive cardinality bounds. -/
noncomputable def next [DecidableEq α] (n : ℕ) (q : Stage α (n+1)) : Stage α (n+2) :=
  (boundedEquiv (n+1)).symm ⟨stageSupport _ q, (stageSupport_bounds n q).1,
    (stageSupport_bounds n q).2.trans (Nat.le_succ _)⟩

theorem next_support [DecidableEq α] (n : ℕ) (q : Stage α (n+1)) :
    stageSupport _ (next n q) = stageSupport _ q :=
  congrArg Subtype.val ((boundedEquiv (n+1)).apply_symm_apply _)

/-- Duplicating any chosen coordinate realizes the same transition. -/
theorem next_mk [DecidableEq α] {n : ℕ} (s : Sym α (n+1)) (a : α) (ha : a ∈ s.val) :
    next n (stageMk s) = stageMk ⟨a ::ₘ s.val, by simp⟩ := by
  apply stageSupport_injective
  rw [next_support]
  change s.val.toFinset = (a ::ₘ s.val).toFinset
  rw [toFinset_cons, Finset.insert_eq_of_mem (show a ∈ s.val.toFinset from mem_toFinset.mpr ha)]

abbrev NonemptySubset (α : Type*) := {s : Finset α // s.Nonempty}

def includeStage [DecidableEq α] (n : ℕ) (q : Stage α (n+1)) : NonemptySubset α :=
  ⟨stageSupport _ q, (stageSupport_bounds n q).1⟩

theorem include_next [DecidableEq α] (n : ℕ) (q : Stage α (n+1)) :
    includeStage (n+1) (next n q) = includeStage n q := Subtype.ext (next_support _ _)

private noncomputable def realize [DecidableEq α] (s : NonemptySubset α) (n : ℕ)
    (h : s.val.card ≤ n+1) : Stage α (n+1) :=
  (boundedEquiv n).symm ⟨s.val,s.property,h⟩

private theorem realize_support [DecidableEq α] (s : NonemptySubset α) (n : ℕ)
    (h : s.val.card ≤ n+1) : stageSupport _ (realize s n h) = s.val :=
  congrArg Subtype.val ((boundedEquiv n).apply_symm_apply _)

private theorem realize_coherence [DecidableEq α] (g : ∀ n : ℕ, Stage α (n+1) → β)
    (hnext : ∀ n q, g (n+1) (next n q) = g n q)
    (s : NonemptySubset α) {n k : ℕ} (hn : s.val.card ≤ n+1) (hle : n ≤ k)
    (hk : s.val.card ≤ k+1) : g k (realize s k hk) = g n (realize s n hn) := by
  induction k, hle using Nat.le_induction with
  | base => rfl
  | succ j hnj ih =>
    have hj : s.val.card ≤ j+1 := by omega
    have heq : realize s (j+1) hk = next j (realize s j hj) :=
      stageSupport_injective _ ((realize_support s _ _).trans
        ((next_support j _).trans (realize_support s _ _)).symm)
    rw [heq, hnext, ih hj]

/-- Universal property of the sequential colimit of all positive stages in Set.
Its representatives are the nonempty finite subsets, naturally indexed by their bounds. -/
theorem positive_colimit [DecidableEq α] (g : ∀ n : ℕ, Stage α (n+1) → β)
    (hnext : ∀ n q, g (n+1) (next n q) = g n q) :
    ∃! f : NonemptySubset α → β, ∀ n q, f (includeStage n q) = g n q := by
  let f : NonemptySubset α → β := fun s ↦ g s.val.card (realize s s.val.card (Nat.le_succ _))
  have hf (n : ℕ) (q : Stage α (n+1)) : f (includeStage n q) = g n q := by
    let s := includeStage n q
    have hs : s.val.card ≤ n+1 := (stageSupport_bounds n q).2
    have hq : realize s n hs = q := stageSupport_injective _ (realize_support _ _ _)
    let bound := max s.val.card n
    have hc : s.val.card ≤ bound+1 := (le_max_left _ _).trans (Nat.le_succ _)
    change g s.val.card _ = _
    rw [← realize_coherence g hnext s (Nat.le_succ _) (le_max_left _ n) hc,
      realize_coherence g hnext s hs (le_max_right _ n) hc, hq]
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  funext s
  let q := realize s s.val.card (Nat.le_succ _)
  have hq : includeStage s.val.card q = s := Subtype.ext (realize_support _ _ _)
  rw [← hq, hf', hf]

/-- Adjoining the empty subset as a separate point gives the full finite powerset. -/
noncomputable def adjoinEmpty [DecidableEq α] : Option (NonemptySubset α) ≃ Finset α where
  toFun := fun s ↦ s.elim ∅ Subtype.val
  invFun := fun s ↦ if h : s.Nonempty then some ⟨s,h⟩ else none
  left_inv q := by cases q with
    | none => simp
    | some s => simp [s.property]
  right_inv s := by
    by_cases h : s.Nonempty
    · simp [h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The claimed exact-cardinality stage already fails in degree two on a singleton. -/
theorem singleton_counterexample :
    Nonempty (Stage Unit 2) ∧ IsEmpty {s : Finset Unit // s.card = 2} := by
  refine ⟨⟨stageMk ⟨replicate 2 (), by simp⟩⟩, ⟨?_⟩⟩
  rintro ⟨s,hs⟩
  have hle := Finset.card_le_univ s
  simp at hle
  omega

/-- There cannot be a stage-zero to stage-one arrow for all sets: test the empty set. -/
theorem no_empty_alphabet_initial_arrow : IsEmpty (Stage Empty 0 → Stage Empty 1) := by
  refine ⟨fun f ↦ ?_⟩
  let q : Stage Empty 0 := stageMk ⟨0, rfl⟩
  obtain ⟨a,_⟩ := (stageSupport_bounds 0 (f q)).1
  exact a.elim

/-- With union, finite subsets give precisely the free commutative monoid on
generators required to be idempotent. The target itself can be any commutative monoid. -/
theorem finiteSubset_universal {M : Type*} [CommMonoid M] [DecidableEq α] (f : α → M)
    (hid : ∀ a, f a * f a = f a) :
    ∃! h : Finset α → M, h ∅ = 1 ∧ (∀ a, h {a} = f a) ∧
      ∀ s t, h (s ∪ t) = h s * h t := by
  let h : Finset α → M := fun s ↦ ∏ x ∈ s, f x
  have merge (s t : Finset α) : h (s ∪ t) = h s * h t := by
    induction s using Finset.induction_on with
    | empty => simp [h]
    | @insert a s ha ih =>
      have hinsert : h (insert a s) = f a * h s := Finset.prod_insert ha
      rw [Finset.insert_union, hinsert]
      by_cases ht : a ∈ t
      · have hsut : a ∈ s ∪ t := Finset.mem_union_right _ ht
        rw [Finset.insert_eq_of_mem hsut, ih]
        have absorb : f a * h t = h t := by
          have split : h t = f a * h (t.erase a) := (Finset.mul_prod_erase t f ht).symm
          conv_lhs => rw [split]
          rw [← mul_assoc, hid, ← split]
        rw [mul_right_comm, absorb, mul_comm (h s)]
      · have hsu : a ∉ s ∪ t := by simp [ha,ht]
        change ∏ x ∈ insert a (s ∪ t), f x = _
        rw [Finset.prod_insert hsu]
        change f a * h (s ∪ t) = _
        rw [ih, mul_assoc]
  refine ⟨h, ⟨by simp [h], by intro; simp [h], merge⟩, ?_⟩
  rintro h' ⟨h0, h1, hu⟩
  funext s
  induction s using Finset.induction_on with
  | empty => simpa [h] using h0
  | @insert a s ha ih =>
    calc
      h' (insert a s) = h' ({a} ∪ s) := by rw [Finset.singleton_union]
      _ = f a * h s := by rw [hu,h1,ih]
      _ = h (insert a s) := (Finset.prod_insert ha).symm

end MO127476

#print axioms MO127476.duplicate_iff_coordinates
#print axioms MO127476.stage_lift_unique
#print axioms MO127476.generated_iff
#print axioms MO127476.stageSupport_injective
#print axioms MO127476.boundedEquiv
#print axioms MO127476.stageMap_support
#print axioms MO127476.next_mk
#print axioms MO127476.positive_colimit
#print axioms MO127476.adjoinEmpty
#print axioms MO127476.singleton_counterexample
#print axioms MO127476.no_empty_alphabet_initial_arrow
#print axioms MO127476.finiteSubset_universal
