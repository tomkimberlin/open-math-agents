import Mathlib

/-!
# A separated product for the quantum Schubert expression on three letters

Coefficients appear in the basis `1, u₁, u₂, u₁u₂, u₂u₁, u₁u₂u₁` of the ordinary
nil-Coxeter algebra. Fomin, Gelfand and Postnikov give the six polynomials in
Section 14, p. 593 of https://math.mit.edu/~apost/papers/qschub_journal.pdf .
Their expressions on three letters use only the quantum parameter `q₁`.
-/

namespace QuantumSchubertThree

/-- The permutations associated with the ordered basis, in zero-based one-line notation. -/
def perm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![1,0,2], ![0,2,1], ![1,2,0], ![2,0,1], ![2,1,0]]

def length (i : Fin 6) : ℕ :=
  (Finset.univ.filter fun (p : Fin 3 × Fin 3) => p.1 < p.2 ∧ perm i p.2 < perm i p.1).card

/-- All ordered basis products with a given nonzero result. -/
def factors : Fin 6 → List (Fin 6 × Fin 6) :=
  ![[(0,0)], [(0,1),(1,0)], [(0,2),(2,0)], [(0,3),(1,2),(3,0)],
    [(0,4),(2,1),(4,0)], [(0,5),(1,4),(2,3),(3,1),(4,2),(5,0)]]

theorem factors_checked : ∀ i j k : Fin 6,
    (i,j) ∈ factors k ↔ length i + length j = length k ∧ ∀ a, perm i (perm j a) = perm k a := by decide

theorem factors_nodup : ∀ k, (factors k).Nodup := by decide

variable {R : Type*} [CommRing R]

def product (u v : Fin 6 → R) (k : Fin 6) : R :=
  ((factors k).map fun p => u p.1 * v p.2).sum

def quantum (a b q : R) : Fin 6 → R :=
  ![1, a, a+b, a*b+q, a^2-q, a*(a*b+q)]

/-- At `q=0` this is `(1+a u₂)(1+a u₁)`. -/
def first (a q : R) : Fin 6 → R := ![1, a, a, q, a^2-q, a*q]

/-- `1 + b u₂ + qb u₁u₂u₁`, which becomes the classical second factor at `q=0`. -/
def second (b q : R) : Fin 6 → R := ![1, 0, b, 0, 0, q*b]

theorem separated_product (a b q : R) : product (first a q) (second b q) = quantum a b q := by
  funext i
  fin_cases i <;> simp [product, factors, first, second, quantum, List.map_cons] <;> ring

end QuantumSchubertThree

#print axioms QuantumSchubertThree.separated_product
