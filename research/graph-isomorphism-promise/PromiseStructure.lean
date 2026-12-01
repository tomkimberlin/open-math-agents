import Mathlib

/-!
# Dense graphs with a prescribed large clique

These lemmas analyze the graph restrictions in the Left to Solve graph-isomorphism
reduction `wpc-graph-isomorphism-in-p.R1.H2`. For graphs of order at least 32, its
vertex-deletion condition and degree condition imply the diameter bound. A disconnected
graph satisfying the degree condition is a disjoint union of two equally large cliques.
Under the degree and complete-graph embedding conditions, the cliques of the prescribed
size split into one or two classes according to whether they intersect.

The conclusions describe promised instances. The algorithmic step is to construct a
uniform polynomial-time isomorphism decider on that class.
-/

namespace OMA.GraphIsoDiameter

open SimpleGraph Finset

private theorem crossing {V : Type*} {G : SimpleGraph V} {s : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ s) (hv : v ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ s
    · exact ih hy hv
    · exact ⟨x,hu,y,hy,hxy⟩

/-- When each closed neighborhood contains at least half the vertices, a connected
finite graph has a walk of length at most three between any two vertices. -/
theorem short_walk_of_dense {V : Type*} [Fintype V] (G : SimpleGraph V)
    (connected : G.Preconnected)
    (dense : ∀ u, Fintype.card V ≤ 2*(Nat.card (G.neighborSet u) + 1))
    (u v : V) : ∃ p : G.Walk u v, p.length ≤ 3 := by
  classical
  let C (a : V) := insert a (G.neighborFinset a)
  have self (a : V) : a ∈ C a := mem_insert_self ..
  have cardC (a : V) : (C a).card = Nat.card (G.neighborSet a) + 1 := by
    simp [C,G.notMem_neighborFinset_self,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have step {a b : V} (h : b ∈ C a) : ∃ w : G.Walk a b, w.length ≤ 1 := by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons ((G.mem_neighborFinset a b).mp h) .nil, by simp⟩
  by_cases disjoint : Disjoint (C u) (C v)
  · have cover : C u ∪ C v = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,card_union_of_disjoint disjoint,cardC,cardC]
      have h₁ := dense u
      have h₂ := dense v
      omega
    obtain ⟨w⟩ := connected u v
    have outside : v ∉ C u :=
      fun hv => Finset.disjoint_left.mp disjoint hv (self v)
    obtain ⟨x,hx,y,hy,hxy⟩ := crossing w (self u) outside
    have yv : y ∈ C v := by
      have both : y ∈ C u ∪ C v := cover ▸ mem_univ _
      exact (mem_union.mp both).resolve_left hy
    obtain ⟨left,hl⟩ := step hx
    obtain ⟨right,hr⟩ := step yv
    exact ⟨left.append (.cons hxy right.reverse), by simp; omega⟩
  · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp disjoint
    obtain ⟨left,hl⟩ := step hx
    obtain ⟨right,hr⟩ := step hy
    exact ⟨left.append right.reverse, by simp; omega⟩

/-- The deletion and degree clauses in H2 imply its distance clause for every
graph on at least 32 vertices. -/
theorem diameter_clause {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 32 ≤ n)
    (degree : ∀ u, 2*(Nat.card (G.neighborSet u)+1) = n)
    (deletions : ∀ D : Finset (Fin n), D.card < n / 32 →
      (G.induce {v | v ∉ D}).Connected) (u v : Fin n) :
    ∃ p : G.Walk u v, p.length ≤ 3 := by
  classical
  have connected := deletions ∅ (by simp; omega)
  let forget : G.induce {v | v ∉ (∅ : Finset (Fin n))} →g G :=
    ⟨Subtype.val,fun h => h⟩
  have full := connected.preconnected.map forget (fun v => ⟨⟨v,by simp⟩,rfl⟩)
  exact short_walk_of_dense G full (fun a => by simpa using (degree a).ge) u v

/-- A disconnected graph in which every closed neighborhood has exactly half
the vertices is the disjoint union of two equally large complete graphs. -/
theorem two_cliques_of_disconnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (degree : ∀ u, 2*(Nat.card (G.neighborSet u)+1) = Fintype.card V)
    (disconnected : ¬ G.Preconnected) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧
      2*A.card = Fintype.card V ∧ A.card = B.card ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
  classical
  let C (x : V) := insert x (G.neighborFinset x)
  have size (x : V) : 2*(C x).card = Fintype.card V := by
    simpa [C,G.notMem_neighborFinset_self,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
      using degree x
  have reach {x y : V} (hy : y ∈ C x) : G.Reachable x y := by
    rcases mem_insert.mp hy with rfl | hy
    · exact .refl _
    · exact ((G.mem_neighborFinset x y).mp hy).reachable
  unfold SimpleGraph.Preconnected at disconnected
  push Not at disconnected
  obtain ⟨u,v,separate⟩ := disconnected
  have dis : Disjoint (C u) (C v) := Finset.disjoint_left.mpr
    (fun z hu hv => separate ((reach hu).trans (reach hv).symm))
  have cover : C u ∪ C v = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_union_of_disjoint dis]
    have := size u
    have := size v
    omega
  have same {a b : V} (apart : ¬G.Reachable a b) (all : C a ∪ C b = univ)
      {x : V} (hx : x ∈ C a) : C x = C a := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_union.mp (show z ∈ C a ∪ C b from all ▸ mem_univ _) with inside | outside
      · exact inside
      · exact (apart ((reach hx).trans ((reach hz).trans (reach outside).symm))).elim
    · have := size x
      have := size a
      omega
  have sideU := fun {x : V} (hx : x ∈ C u) => same separate cover hx
  have sideV := fun {x : V} (hx : x ∈ C v) =>
    same (fun h => separate h.symm) ((union_comm _ _).trans cover) hx
  refine ⟨C u,C v,dis,cover,size u,by have := size u; have := size v; omega,?_⟩
  intro x y
  constructor
  · intro edge
    have hy : y ∈ C x := mem_insert_of_mem ((G.mem_neighborFinset x y).mpr edge)
    refine ⟨edge.ne,?_⟩
    rcases mem_union.mp (show x ∈ C u ∪ C v from cover ▸ mem_univ _) with hx | hx
    · exact Or.inl ⟨hx,sideU hx ▸ hy⟩
    · exact Or.inr ⟨hx,sideV hx ▸ hy⟩
  · rintro ⟨hne,hs⟩
    have hy : y ∈ C x := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rwa [sideU hx]
      · rwa [sideV hx]
    exact (G.mem_neighborFinset x y).mp ((mem_insert.mp hy).resolve_left hne.symm)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Two intersecting cliques lie in a single closed neighborhood. -/
theorem clique_overlap (cap : ∀ u, 2*(Nat.card (G.neighborSet u)+1) ≤ Fintype.card V)
    {A B : Finset V} (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (meet : (A ∩ B).Nonempty) :
    2*(A.card+B.card) ≤ Fintype.card V+2*(A ∩ B).card := by
  classical
  obtain ⟨x,hx⟩ := meet
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  have contain {S : Finset V} (hs : G.IsClique (S : Set V)) (xs : x ∈ S) :
      S ⊆ insert x (G.neighborFinset x) := by
    intro y hy
    by_cases eq : x = y
    · exact eq ▸ mem_insert_self ..
    · exact mem_insert_of_mem ((G.mem_neighborFinset x y).mpr (hs xs hy eq))
  have bound := card_le_card (union_subset (contain hA xa) (contain hB xb))
  have hxcap := cap x
  simp [G.notMem_neighborFinset_self] at bound
  rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] at hxcap
  have := card_union_add_card_inter A B
  omega

/-- The intersection relation on equal-sized cliques of more than a third of
the vertices is transitive when every closed neighborhood has size at most n/2. -/
theorem intersect_trans {k : ℕ}
    (cap : ∀ u, 2*(Nat.card (G.neighborSet u)+1) ≤ Fintype.card V)
    (large : Fintype.card V < 3*k) {A B C : Finset V}
    (a : G.IsClique (A : Set V)) (b : G.IsClique (B : Set V)) (c : G.IsClique (C : Set V))
    (ha : A.card = k) (hb : B.card = k) (hc : C.card = k)
    (ab : (A ∩ B).Nonempty) (bc : (B ∩ C).Nonempty) : (A ∩ C).Nonempty := by
  classical
  by_contra none
  have dis : Disjoint (A ∩ B) (B ∩ C) := disjoint_left.mpr fun x hx hy =>
    none ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).2⟩⟩
  have inside : (A ∩ B) ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have bound := card_le_card inside
  rw [card_union_of_disjoint dis] at bound
  have low₁ := clique_overlap G cap a b ab
  have low₂ := clique_overlap G cap b c bc
  omega

abbrev CliqueOfSize (k : ℕ) := ↥(G.cliqueSet k)

/-- Two large cliques are equivalent precisely when they share a vertex. -/
def cliqueSetoid {k : ℕ}
    (cap : ∀ u, 2*(Nat.card (G.neighborSet u)+1) ≤ Fintype.card V)
    (large : Fintype.card V < 3*k) : Setoid (CliqueOfSize G k) where
  r A B := (A.val ∩ B.val).Nonempty
  iseqv := {
    refl := fun A => by
      rw [inter_self]
      apply Finset.card_pos.mp
      rw [A.property.2]
      omega
    symm := fun {A B} h => by rwa [inter_comm]
    trans := fun {A B C} => intersect_trans G cap large A.property.1 B.property.1 C.property.1
      A.property.2 B.property.2 C.property.2 }

/-- The large cliques have at most two intersection classes. -/
theorem clique_classes_le_two {k : ℕ}
    (cap : ∀ u, 2*(Nat.card (G.neighborSet u)+1) ≤ Fintype.card V)
    (large : Fintype.card V < 3*k) : Nat.card (Quotient (cliqueSetoid G cap large)) ≤ 2 := by
  classical
  let Q := Quotient (cliqueSetoid G cap large)
  let : Fintype Q := Fintype.ofFinite Q
  change Nat.card Q ≤ 2
  rw [Nat.card_eq_fintype_card]
  by_contra! many
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset Q)) (n := 3)
    (by rw [card_univ]; omega)
  obtain ⟨p,q,r,hpq,hpr,hqr,_⟩ := card_eq_three.mp hs
  obtain ⟨A,rfl⟩ := Quotient.exists_rep p
  obtain ⟨B,rfl⟩ := Quotient.exists_rep q
  obtain ⟨C,rfl⟩ := Quotient.exists_rep r
  have dis {D E : CliqueOfSize G k}
      (diff : Quotient.mk (cliqueSetoid G cap large) D ≠ Quotient.mk (cliqueSetoid G cap large) E) :
      Disjoint D.val E.val := disjoint_left.mpr fun x dx ex =>
    diff (Quotient.sound (show (D.val ∩ E.val).Nonempty from ⟨x,mem_inter.mpr ⟨dx,ex⟩⟩))
  have disU : Disjoint (A.val ∪ B.val) C.val := disjoint_union_left.mpr ⟨dis hpr,dis hqr⟩
  have bound := card_le_univ (A.val ∪ B.val ∪ C.val)
  rw [card_union_of_disjoint disU,card_union_of_disjoint (dis hpq),
    A.property.2,B.property.2,C.property.2] at bound
  omega

/-- The clique size from the graph-isomorphism promise has at most two
intersection classes at every order n ≥ 32, including its integer rounding. -/
theorem promise_clique_classes {n : ℕ} (H : SimpleGraph (Fin n)) (hn : 32 ≤ n)
    (degree : ∀ u, 2*(Nat.card (H.neighborSet u)+1) = n) :
    Nat.card (Quotient (cliqueSetoid H (k := 3*n/8)
      (fun u => by simpa using (degree u).le) (by simp; omega))) ≤ 2 :=
  clique_classes_le_two H _ _


/-- H2 asks for an embedding of the complete graph. Its existence ensures that
the family is nonempty, so its number of classes is exactly one or two. -/
theorem promise_one_or_two {n : ℕ} (H : SimpleGraph (Fin n)) (hn : 32 ≤ n)
    (degree : ∀ u, 2*(Nat.card (H.neighborSet u)+1) = n)
    (emb : Nonempty ((⊤ : SimpleGraph (Fin (3*n/8))) ↪g H)) :
    let S := cliqueSetoid H (k := 3*n/8)
      (fun u => by simpa using (degree u).le) (by simp; omega)
    Nat.card (Quotient S) = 1 ∨ Nat.card (Quotient S) = 2 := by
  classical
  dsimp only
  obtain ⟨f⟩ := emb
  have existsClique := f.isContained.not_cliqueFree
  unfold SimpleGraph.CliqueFree at existsClique
  push Not at existsClique
  obtain ⟨s,hs⟩ := existsClique
  let S := cliqueSetoid H (k := 3*n/8)
    (fun u => by simpa using (degree u).le) (by simp; omega)
  have nonemptyQ : Nonempty (Quotient S) := ⟨Quotient.mk S ⟨s,hs⟩⟩
  have pos := Nat.card_pos_iff.mpr ⟨nonemptyQ,inferInstance⟩
  have bound := promise_clique_classes H hn degree
  change Nat.card (Quotient S) ≤ 2 at bound
  change Nat.card (Quotient S) = 1 ∨ Nat.card (Quotient S) = 2
  omega

#print axioms diameter_clause
#print axioms two_cliques_of_disconnected
#print axioms promise_one_or_two

end OMA.GraphIsoDiameter
