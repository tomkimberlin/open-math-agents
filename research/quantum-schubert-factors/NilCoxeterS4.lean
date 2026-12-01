import Mathlib

/-!
# A single-variable factorization obstruction in the ordinary nil-Coxeter algebra

At n=4 put q₁=1 and q₂=q₃=x₃=0. Rows and columns of the matrices below are the
eight prefixes of reduced words for the permutation 3241. An ordinary nil-Coxeter
basis element indexed by w carries prefix u to u w exactly when lengths add and
u w remains a prefix. Otherwise its image in the interval representation is zero.
The quantum polynomial entries are the corresponding entries of Fomin, Gelfand
and Postnikov's table of quantum Schubert polynomials, Section 14, page 594.
https://math.mit.edu/~apost/papers/qschub_journal.pdf

The matrix result applies to simultaneous coefficients of all permutations in a
single product of ordinary nil-Coxeter elements. Operators on an enlarged state
space with a final projection are outside the hypotheses.
-/

namespace QuantumSchubertObstruction

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

/-- The permutations of 1234, in lexicographic order, encoded using Fin 4. -/
def perms : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![0, 3, 2, 1],
    ![1, 0, 2, 3],
    ![1, 0, 3, 2],
    ![1, 2, 0, 3],
    ![1, 2, 3, 0],
    ![1, 3, 0, 2],
    ![1, 3, 2, 0],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 1, 0, 3],
    ![2, 1, 3, 0],
    ![2, 3, 0, 1],
    ![2, 3, 1, 0],
    ![3, 0, 1, 2],
    ![3, 0, 2, 1],
    ![3, 1, 0, 2],
    ![3, 1, 2, 0],
    ![3, 2, 0, 1],
    ![3, 2, 1, 0]]

def lengths : Fin 24 → ℕ := ![0, 1, 1, 2, 2, 3, 1, 2, 2, 3, 3, 4, 2, 3, 3, 4, 4, 5, 3, 4, 4, 5, 5, 6]
def prefixId : Fin 8 → Fin 24 := ![0, 2, 6, 8, 12, 9, 14, 15]

/-- The index of the interval transition from row i to column j.
The sentinel 24 represents a zero entry. -/
def entry : Fin 8 → Fin 8 → ℕ :=
  ![![0, 2, 6, 8, 12, 9, 14, 15],
    ![24, 0, 24, 24, 6, 24, 8, 9],
    ![24, 24, 0, 2, 24, 3, 12, 13],
    ![24, 24, 24, 0, 24, 1, 6, 7],
    ![24, 24, 24, 24, 0, 24, 2, 3],
    ![24, 24, 24, 24, 24, 0, 24, 6],
    ![24, 24, 24, 24, 24, 24, 0, 1],
    ![24, 24, 24, 24, 24, 24, 24, 0]]

theorem permutation_table : (∀ w : Equiv.Perm (Fin 4), ∃ i, ∀ j, w j = perms i j) ∧
    (∀ i j : Fin 24, (∀ k, perms i k = perms j k) → i = j) := by decide

theorem lengths_checked : ∀ w, lengths w =
    (Finset.univ.filter (fun (p : Fin 4 × Fin 4) => p.1 < p.2 ∧ perms w p.2 < perms w p.1)).card := by decide

/-- Exactly the length-additive left factors of 3241 are admitted as states. -/
theorem prefix_checked : ∀ u : Fin 24, (∃ i, prefixId i = u) ↔
    ∃ v : Fin 24, lengths u + lengths v = lengths 15 ∧
      ∀ j, perms u (perms v j) = perms 15 j := by decide

/-- Every matrix entry has been compared with the ordinary nil-Coxeter
multiplication rule in the one-line permutation convention. -/
theorem entry_checked : ∀ (i j : Fin 8) (w : Fin 24),
    entry i j = w.val ↔ lengths (prefixId i) + lengths w = lengths (prefixId j) ∧
    ∀ k, perms (prefixId i) (perms w k) = perms (prefixId j) k := by decide

/-- Only these twelve labels can occur as entries. The other quantum Schubert
polynomials multiply the zero matrix in this representation. -/
def value (a b : ℤ) : ℕ → ℤ
  | 0 => 1 -- 1234
  | 1 => a+b -- 1243
  | 2 => a+b -- 1324
  | 3 => a*b+1 -- 1342
  | 6 => a -- 2134
  | 7 => a*(a+b) -- 2143
  | 8 => a*b+1 -- 2314
  | 9 => 0 -- 2341
  | 12 => a^2-1 -- 3124
  | 13 => a^2*b+a -- 3142
  | 14 => a*(a*b+1) -- 3214
  | 15 => 0 -- 3241
  | _ => 0

abbrev Mat := Matrix (Fin 8) (Fin 8) ℤ

/-- The image of the quantum Schubert expression at x₁=a and x₂=b. -/
def G (a b : ℤ) : Mat := fun i j => value a b (entry i j)


/-- The generator numbered i swaps positions i and i+1 in one-line notation. -/
def simple : Fin 3 → Fin 24 := ![6,2,1]

def successor : Fin 24 → Fin 3 → Fin 24 :=
  ![![6, 2, 1],
    ![7, 4, 0],
    ![12, 0, 3],
    ![13, 5, 2],
    ![18, 1, 5],
    ![19, 3, 4],
    ![0, 8, 7],
    ![1, 10, 6],
    ![14, 6, 9],
    ![15, 11, 8],
    ![20, 7, 11],
    ![21, 9, 10],
    ![2, 14, 13],
    ![3, 16, 12],
    ![8, 12, 15],
    ![9, 17, 14],
    ![22, 13, 17],
    ![23, 15, 16],
    ![4, 20, 19],
    ![5, 22, 18],
    ![10, 18, 21],
    ![11, 23, 20],
    ![16, 19, 23],
    ![17, 21, 22]]

theorem successor_checked : ∀ (w : Fin 24) (i : Fin 3) (j : Fin 4),
    perms (successor w i) j = perms w (Equiv.swap i.castSucc i.succ j) := by decide

theorem simple_checked : ∀ (i : Fin 3) (j : Fin 4),
    perms (simple i) j = Equiv.swap i.castSucc i.succ j := by decide

def basisImage (w : Fin 24) : Mat := fun i j => if entry i j = w.val then 1 else 0

/-- Every right multiplication by a simple generator follows the ordinary
nil-Coxeter rule under this assignment. Since every basis element is a reduced
product of simple generators, this verifies the interval representation. -/
theorem generators_checked : basisImage 0 = 1 ∧ ∀ w i,
    basisImage w * basisImage (simple i) =
    if lengths (successor w i) = lengths w + 1 then basisImage (successor w i) else 0 := by
  decide

/-- The reachable basis labels are exactly the twelve recorded in the FGP table below. -/
theorem reachable_labels : ∀ w : Fin 24,
    (∃ i j, entry i j = w.val) ↔ w.val ∈
      ([0,1,2,3,6,7,8,9,12,13,14,15] : List ℕ) := by decide

/-- Sending the quantum expression to the interval matrices only uses the
coefficients of reachable basis elements. -/
theorem projected_expression (a b : ℤ) (c : Fin 24 → ℤ)
    (h : ∀ w : Fin 24, (∃ i j, entry i j = w.val) → c w = value a b w.val) :
    (∑ w, c w • basisImage w) = G a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G, basisImage]
  by_cases hval : entry i j < 24
  · let w : Fin 24 := ⟨entry i j,hval⟩
    rw [Finset.sum_eq_single w]
    · simpa [w] using h w ⟨i,j,rfl⟩
    · intro v _ hne
      have neq : entry i j ≠ v.val := fun he => hne (Fin.ext he.symm)
      simp [neq]
    · simp
  · have bound : ∀ i j, entry i j ≤ 24 := by decide
    have e : entry i j = 24 := by have := bound i j; omega
    rw [e]
    change (∑ w : Fin 24, c w * (if 24 = w.val then 1 else 0)) = 0
    apply Finset.sum_eq_zero
    intro w _
    simp [show 24 ≠ w.val by omega]

private def W : Mat := ![![1, 0, 0, -1, 1, 0, 0, -1],
    ![0, 1, 0, 0, 0, 0, -1, 0],
    ![0, 0, 1, 0, 0, -1, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem origin_right_inverse : G 0 0 * W = 1 := by decide
private theorem nonseparable_entry : G 1 1 0 7 = 0 ∧ (G 1 0 * W * G 0 1) 0 7 = 1 := by decide

/-- Even arbitrary eight-by-eight integer factors cannot separate x₁ from x₂
on these four specializations of the interval representation. -/
theorem no_separate_factors : ¬ ∃ A₀ A₁ B₀ B₁ : Mat,
    G 0 0 = A₀ * B₀ ∧ G 1 0 = A₁ * B₀ ∧
    G 0 1 = A₀ * B₁ ∧ G 1 1 = A₁ * B₁ := by
  rintro ⟨A₀,A₁,B₀,B₁,z,l,r,m⟩
  have hz : A₀ * (B₀ * W) = 1 := by rw [← mul_assoc,←z,origin_right_inverse]
  have rev : (B₀ * W) * A₀ = 1 := mul_eq_one_comm.mp hz
  have eq : G 1 0 * W * G 0 1 = G 1 1 := by
    rw [l,r,m]
    calc _ = A₁ * ((B₀ * W) * A₀) * B₁ := by simp only [mul_assoc]
         _ = A₁ * B₁ := by rw [rev,mul_one]
  have val := congrArg (fun x : Mat => x 0 7) eq
  change (G 1 0 * W * G 0 1) 0 7 = G 1 1 0 7 at val
  rw [nonseparable_entry.1,nonseparable_entry.2] at val
  norm_num at val

/-- A simultaneous generating expression with the twelve specialized FGP
coefficients cannot factor into a matrix depending on a alone followed by
one depending on b alone, even allowing arbitrary functions as factors. -/
theorem no_projected_separation (coeff : ℤ → ℤ → Fin 24 → ℤ)
    (fgp : ∀ a b w, (∃ i j, entry i j = w.val) → coeff a b w = value a b w.val) :
    ¬ ∃ A B : ℤ → Mat, ∀ a b, (∑ w, coeff a b w • basisImage w) = A a * B b := by
  rintro ⟨A,B,separate⟩
  have h (a b : ℤ) : G a b = A a * B b :=
    (projected_expression a b (coeff a b) (fgp a b)).symm.trans (separate a b)
  exact no_separate_factors ⟨A 0,A 1,B 0,B 1,h 0 0,h 1 0,h 0 1,h 1 1⟩

end QuantumSchubertObstruction

#print axioms QuantumSchubertObstruction.generators_checked
#print axioms QuantumSchubertObstruction.no_projected_separation
