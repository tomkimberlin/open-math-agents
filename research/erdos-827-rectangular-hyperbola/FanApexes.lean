import RectangularHyperbola

/-!
# A rainbow five-set from 21 apexes of a fixed four-cycle

A point is an eligible apex of a four-point set Q if the points of Q can be
cyclically ordered so that each consecutive pair forms a triangle of the
same circumradius with the apex. Under the general-position hypotheses of
Erdős problem 827, 21 eligible apexes suffice. All 21 apexes and the four
vertices of Q lie on one proper rectangular hyperbola, giving 25 points
to which the result in `RectangularHyperbola` applies. The order and the
radius may vary with the apex.

Contributor: @tomkimberlin, assisted by Codex.

To verify both files, place them beside the lakefile in the pinned
Formal Conjectures checkout and run these two commands there.

```sh
lake env lean -o RectangularHyperbola.olean RectangularHyperbola.lean
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean FanApexes.lean'
```

The declarations below in `OMA.FanHyperbola` are from @bnb9001's Left to Solve
proof (Apache-2.0). The shared-chord and point-reflection arguments come
from the preceding reduction, as credited in that proof. The excerpts are
lines 27–298, 444–473 and 513–572 of this source, Git blob 038270f2f0f784441c5e29905911ccc56f85c6d0.

https://github.com/lefttosolve2/open-math-agents/blob/52bc038aff1211bcedd7677f7e0530df03b82a9e/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean
-/

namespace OMA.FanHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma coord_of_sum {a b p q : ℝ²} (h : a + b = p + q) (i : Fin 2) : b i = p i + q i - a i := by
  have := congrArg (fun z : ℝ² => z i) h
  simp only [PiLp.add_apply] at this
  linarith

/-- First coordinate of the complex square of `4 x - M`. -/
noncomputable def sqx (M x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
/-- Second coordinate of the complex square of `4 x - M`. -/
noncomputable def sqy (M x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
/-- Collinearity of the squares of `4a - M`, `4x - M`, `4y - M`. -/
noncomputable def colz (M a x y : ℝ²) : ℝ :=
  (sqx M x - sqx M a) * (sqy M y - sqy M a) - (sqy M x - sqy M a) * (sqx M y - sqx M a)

theorem core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

/-- A fan four-cycle `b₁ b₂ b₃ b₄` at `a` is a parallelogram, and `a` lies on its rectangular
hyperbola: with `M = b₁ + b₂ + b₃ + b₄`, the squares of `4a - M`, `4b₁ - M`, `4b₂ - M` are
collinear. -/
theorem apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ ∧ colz (b₁ + b₂ + b₃ + b₄) a b₁ b₂ = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  refine ⟨?_, ?_⟩
  · have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
      rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rw [l, m] at k
    exact k
  · have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
      rw [← h, dist_comm, dist_sq]
    have K := core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
      (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp)))
      (sq o₄ (k₄ a (by simp))) ((b₁ + b₂ + b₃ + b₄) 0) ((b₁ + b₂ + b₃ + b₄) 1)
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 0, coord_of_sum hc 0,
        coord_of_sum he 0, coord_of_sum hd 0])
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 1, coord_of_sum hc 1,
        coord_of_sum he 1, coord_of_sum hd 1])
    simp only [colz, sqx, sqy]
    rw [coord_of_sum hb 0, coord_of_sum hb 1, coord_of_sum hc 0, coord_of_sum hc 1]
    linear_combination K


/-- Collinearity determinant of three planar points. -/
def col3 (Z0 Z1 U0 U1 W0 W1 : ℝ) : ℝ := (U0 - Z0) * (W1 - Z1) - (U1 - Z1) * (W0 - Z0)

lemma col3_rep {Z0 Z1 U0 U1 W0 W1 X0 X1 Y0 Y1 : ℝ} (h : col3 Z0 Z1 U0 U1 W0 W1 = 0)
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3] at h ⊢
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring
  · exact h
  · linear_combination -h
  · ring

lemma col3_vert {U0 U1 W0 W1 Z0 Z1 X0 X1 Y0 Y1 : ℝ}
    (hZ : (Z0 = U0 ∧ Z1 = U1) ∨ (Z0 = W0 ∧ Z1 = W1))
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3]
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

lemma colz_eq (M a x y : ℝ²) :
    colz M a x y = col3 (sqx M a) (sqy M a) (sqx M x) (sqy M x) (sqx M y) (sqy M y) := by
  simp only [colz, col3]

/-- In a parallelogram the four vertices have only two squares. -/
lemma sq_rep {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) :
    ∀ x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²),
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₁ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₁) ∨
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₂ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₂) := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [sqx, sqy, PiLp.add_apply]
  rcases hx with rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0) = -(4 * b₁ 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1) = -(4 * b₁ 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring
  · right
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0) = -(4 * b₂ 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1) = -(4 * b₂ 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring

lemma sum4 {b₁ b₂ b₃ b₄ : ℝ²} (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) :
    ∑ z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), z = b₁ + b₂ + b₃ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]),
    sum_pair d34]
  abel

/-- Apexes and vertices of a fan four-cycle lie on its hyperbola, in label-free form. -/
theorem on_hyp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) {a : ℝ²} (ha : a ∈ X) (haQ : a ∉ Q)
    (hc : ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
      OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
      OnCircleOfRadius {a, b₄, b₁} r) :
    (∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) a x y = 0) ∧
    (∀ v ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) v x y = 0) := by
  obtain ⟨r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := hc
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, col⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  rw [sum4 d]
  have rep := sq_rep par
  refine ⟨fun x hx y hy => ?_, fun v hv x hx y hy => ?_⟩
  · rw [colz_eq] at col ⊢
    exact col3_rep col (rep x hx) (rep y hy)
  · rw [colz_eq]
    exact col3_vert (rep v hv) (rep x hx) (rep y hy)

/-- The hyperbola of a parallelogram is a genuine conic. -/
lemma nondeg {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) (d12 : b₁ ≠ b₂) (d23 : b₂ ≠ b₃) :
    (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 ≠ 0 := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  have e4 : b₄ 0 = b₁ 0 + b₃ 0 - b₂ 0 := by linarith
  have f4 : b₄ 1 = b₁ 1 + b₃ 1 - b₂ 1 := by linarith
  have iden : (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 =
      256 * ((b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2) * ((b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2) := by
    simp only [sqx, sqy, PiLp.add_apply]
    rw [e4, f4]
    ring
  rw [iden]
  have n1 : (b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2 ≠ 0 := by
    intro h
    apply d12
    apply ext2
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
  have n2 : (b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2 ≠ 0 := by
    intro h
    apply d23
    apply ext2
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
  positivity

lemma collinear_of_cr3 {v w x : ℝ²} (hvw : v ≠ w)
    (h : (w 0 - v 0) * (x 1 - v 1) - (w 1 - v 1) * (x 0 - v 0) = 0) :
    Collinear ℝ ({v, w, x} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  have A : 0 < (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 := by
    rcases eq_or_ne (w 0 - v 0) 0 with h0 | h0
    · have h1 : w 1 - v 1 ≠ 0 := fun h1 => hvw (ext2 (by linarith) (by linarith)).symm
      positivity
    · positivity
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · set N := (p 0 - v 0) * (w 0 - v 0) + (p 1 - v 1) * (w 1 - v 1) with hN
    set A' := (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 with hA'
    have key0 : (p 0 - v 0) * A' = N * (w 0 - v 0) := by
      rw [hN, hA']; linear_combination (-(w 1 - v 1)) * h
    have key1 : (p 1 - v 1) * A' = N * (w 1 - v 1) := by
      rw [hN, hA']; linear_combination (w 0 - v 0) * h
    refine ⟨N / A', ?_⟩
    apply ext2
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 0 - v 0) = p 0 - v 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key0]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have : N / A' * (w 1 - v 1) = p 1 - v 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key1]
      linarith

/-- `Q` is a fan four-cycle at `a`. -/
def cycP (a : ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
    OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
    OnCircleOfRadius {a, b₄, b₁} r

/-- Labelled data of a fan four-cycle: a parallelogram whose hyperbola is a genuine conic. -/
lemma label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ : ℝ², b₁ ∈ Q ∧ b₂ ∈ Q ∧
      (sqy (∑ z ∈ Q, z) b₁ - sqy (∑ z ∈ Q, z) b₂) ^ 2 +
        (sqx (∑ z ∈ Q, z) b₂ - sqx (∑ z ∈ Q, z) b₁) ^ 2 ≠ 0 := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  refine ⟨b₁, b₂, by simp, by simp, ?_⟩
  rw [sum4 d]
  exact nondeg par d.1 d.2.2.2.1


end OMA.FanHyperbola

namespace Erdos827TraceFree

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem pos_slope (k : ℝ) : ∃ m : ℝ, 0 < m ∧ m^2-k*m=1 := by
  let d := Real.sqrt (k^2+4)
  have hd : d^2=k^2+4 := Real.sq_sqrt (by positivity)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have ha : -k < d := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -k-d by linarith) (show 0 ≤ -k+d by linarith)]
  exact ⟨(k+d)/2,by linarith,by nlinarith⟩

/-- Rotating coordinates writes a centered, trace-free quadratic level as
a fixed product, including the degenerate (zero-product) case. -/
theorem product_level (A B L : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ m K : ℝ, (K = 0 ↔ L = 0) ∧ ∀ x y : ℝ,
      A*(x^2-y^2) + 2*B*x*y = L ↔ (x-m*y)*(m*x+y) = K := by
  by_cases hA : A=0
  · subst A
    have hB := hAB.resolve_left (by simp)
    refine ⟨0,L/(2*B),?_,?_⟩
    · simp [hB]
    · intro x y
      rw [eq_div_iff (mul_ne_zero (by norm_num) hB)]
      constructor <;> intro h <;> nlinarith
  · let k := -(2*B)/A
    have hk : k*A = -(2*B) := by dsimp [k]; field_simp
    obtain ⟨m,hm,hm'⟩ := pos_slope k
    refine ⟨m,(m*L)/A,?_,?_⟩
    · simp [hm.ne',hA]
    · intro x y
      have key : A*((x-m*y)*(m*x+y)) = m*(A*(x^2-y^2)+2*B*x*y) := by
        linear_combination -A*x*y*hm' -m*x*y*hk
      rw [eq_div_iff hA,mul_comm _ A,key]
      exact (mul_right_inj' hm.ne').symm

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_two,Real.dist_eq,
      Real.dist_eq,sq_abs,sq_abs]

/-- A change of orthogonal axes with translation, a quarter-plane scaling,
and an optional reflection. Its forward map normalizes the conic. -/
noncomputable def normalize (m u v d e : ℝ) (hd : d ≠ 0) (he : e^2=1) : Plane ≃ Plane where
  toFun p := !₂[((4*p 0-u)-m*(4*p 1-v))/d, e*(m*(4*p 0-u)+(4*p 1-v))/d]
  invFun p := !₂[(u + d*(p 0 + m*e*p 1)/(1+m^2))/4,
    (v+d*(-m*p 0+e*p 1)/(1+m^2))/4]
  left_inv p := by
    ext i
    have h : 1+m^2 ≠ 0 := by positivity
    fin_cases i <;> simp <;> field_simp <;> rw [he] <;> ring
  right_inv p := by
    ext i
    have h : 1+m^2 ≠ 0 := by positivity
    fin_cases i <;> simp <;> field_simp <;> ring_nf
    rw [he]; ring


/-- A nonzero product level is a similarity image of xy=1. The equivalence g
maps the standard coordinates to the original plane, and has the same direction
and scale convention as the rectangular-hyperbola rainbow theorem. -/
theorem nonzero_model (m u v K : ℝ) (hK : K ≠ 0) :
    ∃ (g : Plane ≃ Plane) (scale : ℝ), 0 < scale ∧
      (∀ x y, dist (g x) (g y) = scale * dist x y) ∧
      ∀ p : Plane, (((4*p 0-u)-m*(4*p 1-v)) * (m*(4*p 0-u)+(4*p 1-v)) = K ↔
        ∃ t : ℝ, t ≠ 0 ∧ p = g !₂[t,1/t]) := by
  let d := Real.sqrt |K|
  let e := if 0 < K then (1:ℝ) else -1
  have ed : e^2=1 := by dsimp [e]; split_ifs <;> norm_num
  have eK : e*K=|K| := by
    dsimp [e]; split_ifs with pos
    · rw [abs_of_pos pos,one_mul]
    · rw [abs_of_nonpos (le_of_not_gt pos),neg_one_mul]
  have hd : 0 < d := Real.sqrt_pos.mpr (abs_pos.mpr hK)
  have d2 : d^2 = |K| := Real.sq_sqrt (abs_nonneg _)
  let f := normalize m u v d e hd.ne' ed
  let invScale := Real.sqrt (16*(1+m^2)/d^2)
  have hI : 0 < invScale := Real.sqrt_pos.mpr (by positivity)
  have hI2 : invScale^2=16*(1+m^2)/d^2 := Real.sq_sqrt (by positivity)
  have metric (x y : Plane) : dist (f x) (f y) = invScale*dist x y := by
    have h : dist (f x) (f y)^2 = (invScale*dist x y)^2 := by
      rw [dist_sq,mul_pow,hI2,dist_sq]
      simp only [f,normalize,Equiv.coe_fn_mk,Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_toLp]
      field_simp
      ring_nf
      rw [ed]
      ring
    have ht := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    simpa [abs_of_nonneg (dist_nonneg : 0 ≤ dist (f x) (f y)),abs_of_nonneg
      (mul_nonneg hI.le (dist_nonneg : 0 ≤ dist x y))] using ht
  refine ⟨f.symm,invScale⁻¹,inv_pos.mpr hI,?_,?_⟩
  · intro x y
    have h := metric (f.symm x) (f.symm y)
    simp at h
    rw [h,← mul_assoc,inv_mul_cancel₀ hI.ne',one_mul]
  · intro p
    have hp : (((4*p 0-u)-m*(4*p 1-v)) * (m*(4*p 0-u)+(4*p 1-v)) = K ↔
        (f p) 0*(f p) 1 = 1) := by
      change _ ↔ (_ / d) * (e * _ / d) = 1
      rw [div_mul_div_comm,div_eq_iff (mul_ne_zero hd.ne' hd.ne'),one_mul,← sq,d2,← eK]
      rw [mul_left_comm]
      exact (mul_right_inj' (show e ≠ 0 by intro hz; rw [hz] at ed; norm_num at ed)).symm
    rw [hp]
    constructor
    · intro h
      have nz : (f p) 0 ≠ 0 := by intro hz; rw [hz,zero_mul] at h; exact zero_ne_one h
      refine ⟨(f p) 0,nz,?_⟩
      apply f.injective
      rw [f.apply_symm_apply]
      ext i
      fin_cases i
      · rfl
      · change (f p) 1 = 1/((f p) 0)
        exact (eq_div_iff nz).mpr ((mul_comm _ _).trans h)
    · rintro ⟨t,ht,rfl⟩
      rw [f.apply_symm_apply]
      change t*(1/t)=1
      field_simp

end Erdos827TraceFree

namespace Erdos827FanModel
open OMA.FanHyperbola EuclideanGeometry Erdos827 Finset Erdos827TraceFree
open scoped Classical

/-- A line contains at most two members of a set in general position. -/
theorem line_cap (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (a b c : ℝ) (coef : a ≠ 0 ∨ b ≠ 0) :
    (X.filter (fun p => a*p 0 + b*p 1 + c = 0)).card ≤ 2 := by
  by_contra! many
  obtain ⟨p,q,s,hp,hq,hs,pq,ps,qs⟩ := Finset.two_lt_card_iff.mp many
  obtain ⟨pX,pL⟩ := Finset.mem_filter.mp hp
  obtain ⟨qX,qL⟩ := Finset.mem_filter.mp hq
  obtain ⟨sX,sL⟩ := Finset.mem_filter.mp hs
  apply gp.1 pX qX sX pq qs ps
  apply collinear_of_cr3 pq
  rcases coef with ha | hb
  · apply (mul_eq_zero.mp (b := _) (show a*((q 0-p 0)*(s 1-p 1)-(q 1-p 1)*(s 0-p 0))=0 by
      linear_combination (s 1-p 1)*(qL-pL) - (q 1-p 1)*(sL-pL))).resolve_left ha
  · apply (mul_eq_zero.mp (b := _) (show b*((q 0-p 0)*(s 1-p 1)-(q 1-p 1)*(s 0-p 0))=0 by
      linear_combination (q 0-p 0)*(sL-pL) - (s 0-p 0)*(qL-pL))).resolve_left hb

/-- The four vertices and all the eligible apexes lie on a single proper
rectangular hyperbola. The labelling can vary from apex to apex. -/
theorem eligible_hyperbola (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (Q : Finset ℝ²) (hQ : Q ∈ X.powersetCard 4) (exists_apex : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ (g : Plane ≃ Plane) (scale : ℝ), 0 < scale ∧
      (∀ x y, dist (g x) (g y) = scale*dist x y) ∧
      ∀ p ∈ (X.filter (fun a => a ∉ Q ∧ cycP a Q)) ∪ Q, ∃ t : ℝ, t ≠ 0 ∧ p = g !₂[t,1/t] := by
  obtain ⟨b,c,hb,hc,hn⟩ := label gp hQ exists_apex
  obtain ⟨QX,Q4⟩ := Finset.mem_powersetCard.mp hQ
  let M := ∑ z ∈ Q, z
  let A := sqy M b - sqy M c
  let B := sqx M c - sqx M b
  let L := sqy M b * sqx M c - sqx M b * sqy M c
  let F := X.filter (fun a => a ∉ Q ∧ cycP a Q)
  let W := F ∪ Q
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! both
    change A^2+B^2 ≠ 0 at hn
    simp [both.1,both.2] at hn
  obtain ⟨m,K,_,model⟩ := product_level A B L hAB
  have level {p} (hp : p ∈ W) :
      ((4*p 0-M 0)-m*(4*p 1-M 1))*(m*(4*p 0-M 0)+(4*p 1-M 1))=K := by
    apply (model _ _).mp
    have hz : colz M p b c = 0 := by
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨pX,pn,pc⟩ := Finset.mem_filter.mp h
        exact (on_hyp gp hQ pX pn pc).1 b hb c hc
      · obtain ⟨o,ho,hno,oc⟩ := exists_apex
        exact (on_hyp gp hQ ho hno oc).2 p h b hb c hc
    dsimp only [colz] at hz
    calc _ = A*(sqx M p) + B*(sqy M p) := by dsimp only [sqx,sqy]; ring
         _ = L := by dsimp only [A,B,L]; linear_combination hz
  have hK : K ≠ 0 := by
    intro zero
    obtain ⟨a,ha,na,ac⟩ := exists_apex
    have hW : 5 ≤ W.card := by
      have hsub : insert a Q ⊆ W := Finset.insert_subset
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,na,ac⟩)) Finset.subset_union_right
      have hc := Finset.card_le_card hsub
      simpa only [Finset.card_insert_of_notMem na,Q4] using hc
    let S := X.filter (fun p => 4*p 0+(-4*m)*p 1+(-M 0+m*M 1)=0)
    let T := X.filter (fun p => 4*m*p 0+4*p 1+(-m*M 0-M 1)=0)
    have sub : W ⊆ S ∪ T := by
      intro p hp
      have hpX : p ∈ X := (Finset.union_subset (Finset.filter_subset _ _) QX) hp
      have hz := level hp
      rw [zero] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpX,by linarith⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpX,by linarith⟩)
    have s2 : S.card ≤ 2 := line_cap X gp _ _ _ (Or.inl (by norm_num))
    have t2 : T.card ≤ 2 := line_cap X gp _ _ _ (Or.inr (by norm_num))
    have := (Finset.card_le_card sub).trans (Finset.card_union_le S T)
    omega
  obtain ⟨g,scale,sp,sg,param⟩ := nonzero_model m (M 0) (M 1) K hK
  exact ⟨g,scale,sp,sg,fun _ hp => (param _).mp (level hp)⟩

end Erdos827FanModel

namespace Erdos827FanModel
open Finset EuclideanGeometry Erdos827 OMA.FanHyperbola
open scoped Classical

/-- Twenty-one distinct apexes at the same four-cycle suffice: the four
vertices also lie on its proper rectangular hyperbola. -/
theorem twenty_one_apexes (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (Q : Finset ℝ²) (hQ : Q ∈ X.powersetCard 4)
    (many : 21 ≤ (X.filter (fun a => a ∉ Q ∧ cycP a Q)).card) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  let F := X.filter (fun a => a ∉ Q ∧ cycP a Q)
  let W := F ∪ Q
  have bigF : 21 ≤ F.card := many
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have eap : ∃ a ∈ X, a ∉ Q ∧ cycP a Q := ⟨a,Finset.mem_filter.mp ha⟩
  obtain ⟨g,scale,hscale,hg,hW⟩ := eligible_hyperbola X gp Q hQ eap
  obtain ⟨QX,Q4⟩ := Finset.mem_powersetCard.mp hQ
  have dis : Disjoint F Q := Finset.disjoint_left.mpr (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have size : 25 ≤ W.card := by
    rw [show W = F ∪ Q from rfl,Finset.card_union_of_disjoint dis,Q4]
    omega
  have sub : W ⊆ X := Finset.union_subset (Finset.filter_subset _ _) QX
  let z (p : ℝ²) := g.symm p 0
  have param (p) (hp : p ∈ W) : z p ≠ 0 ∧ p = g (Erdos827Hyperbola.point (z p)) := by
    obtain ⟨t,ht,eq⟩ := hW p hp
    have he : z p = t := by
      change (g.symm p) 0 = t
      rw [eq, g.symm_apply_apply]
      rfl
    exact he.symm ▸ ⟨ht,eq⟩
  let S := W.image z
  have cardS : S.card = W.card := Finset.card_image_of_injOn (by
    intro p hp q hq same
    rw [(param p hp).2,(param q hq).2,same])
  refine Erdos827Hyperbola.twenty_five_hyperbola_finset S (cardS ▸ size) ?_ g scale hscale hg X ?_
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact (param p hp).1
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    rw [← (param p hp).2]
    exact sub hp

end Erdos827FanModel

#print axioms Erdos827FanModel.twenty_one_apexes
