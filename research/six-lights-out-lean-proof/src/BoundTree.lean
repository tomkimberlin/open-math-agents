import Mathlib

/-! A finite, exact branch-and-bound certificate for signed integer linear inequalities.
The candidate row weights may be produced by an untrusted LP solver. -/
namespace LightsOutBounds

abbrev Box (k : ℕ) := Fin k → ℤ × ℤ
abbrev Signs (r k : ℕ) := Fin r → Fin k → ℤ
abbrev Weights (r : ℕ) := List (Fin r × ℕ)

def mass {r : ℕ} : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 + mass l

def combination {r k : ℕ} (a : Signs r k) (j : Fin k) : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 * a p.1 j + combination a j l

private theorem combine_lower {r k : ℕ} (a : Signs r k) (x : Fin k → ℤ) (h : ℤ)
    (rows : ∀ s, -h ≤ ∑ j, a s j * x j) (w : Weights r) :
    -h * mass w ≤ ∑ j, combination a j w * x j := by
  induction w with
  | nil => simp [mass, combination]
  | cons p l ih =>
    simp only [mass, combination, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hp := mul_le_mul_of_nonneg_left (rows p.1) (Int.natCast_nonneg p.2)
    linarith

private theorem interval_bound {u l c x : ℤ} (hl : l ≤ x) (hu : x ≤ u) :
    c*x ≤ max (c*l) (c*u) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)

/-- A leaf checks whether a nonnegative integer combination of rows contradicts the box. -/
def cuts {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r) : Bool :=
  decide ((∑ j, max (combination a j w * (b j).1) (combination a j w * (b j).2)) < -h * mass w)

theorem cuts_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r)
    (hc : cuts a h b w = true) (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  have h₁ := combine_lower a x h hr w
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    interval_bound (c := combination a j w) (hb j).1 (hb j).2)
  exact (not_lt_of_ge (h₁.trans h₂)) (of_decide_eq_true hc)

inductive Tree (k : ℕ) where
  | empty (i : Fin k)
  | leaf (index : ℕ)
  | split (i : Fin k) (cut : ℤ) (left right : Tree k)
deriving Inhabited

def below {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i ((b i).1, c)

def above {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i (c + 2, (b i).2)

def check {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => cuts a h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      check a h parity ws l (below b i c) && check a h parity ws t (above b i c)

theorem check_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) (t : Tree k) (b : Box k) (hc : check a h parity ws t b = true)
    (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hp : ∀ j, x j % 2 = parity j % 2) (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  induction t generalizing b with
  | empty i =>
    have hbad : (b i).2 < (b i).1 := of_decide_eq_true hc
    exact (not_lt_of_ge (le_trans (hb i).1 (hb i).2)) hbad
  | leaf id => exact cuts_sound a h b (ws id) hc x hb hr
  | split i c l t hl ht =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hx : x i ≤ c
    · apply hl (below b i c) hc.1.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [below] using And.intro (hb i).1 hx
      · simpa [below, Function.update_of_ne hj] using hb j
    · have hxi : c + 2 ≤ x i := by
        have := hp i
        have := hc.1.1
        omega
      apply ht (above b i c) hc.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [above] using And.intro hxi (hb i).2
      · simpa [above, Function.update_of_ne hj] using hb j

end LightsOutBounds
#print axioms LightsOutBounds.cuts_sound
#print axioms LightsOutBounds.check_sound
