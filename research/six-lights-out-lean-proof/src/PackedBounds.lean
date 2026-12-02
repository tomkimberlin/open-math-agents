import BoundTree

namespace LightsOutBounds

/-- One place per column. Multiplication by a natural row weight and addition
perform all column counts simultaneously. -/
def encodeCols (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + base * encodeCols base k (fun j => f (j+1))

private theorem encode_add (base k : ℕ) (f g : ℕ → ℕ) :
    encodeCols base k (fun j => f j + g j) = encodeCols base k f + encodeCols base k g := by
  induction k generalizing f g with
  | zero => simp [encodeCols]
  | succ k ih =>
    simp only [encodeCols, ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

private theorem encode_mul (base k c : ℕ) (f : ℕ → ℕ) :
    encodeCols base k (fun j => c * f j) = c * encodeCols base k f := by
  induction k generalizing f with
  | zero => simp [encodeCols]
  | succ k ih => simp only [encodeCols, ih (fun j => f (j+1))]; ring

private theorem encode_zero (base k : ℕ) : encodeCols base k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encodeCols, ih]

private theorem digit_encode (base k j : ℕ) (f : ℕ → ℕ) (hb : 0 < base)
    (hj : j < k) (hf : ∀ i, i < k → f i < base) :
    encodeCols base k f / base ^ j % base = f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [encodeCols, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, encodeCols, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih j (fun i => f (i+1)) (by omega) (fun i hi => hf (i+1) (by omega))

def weightTotal {r : ℕ} : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 + weightTotal l

private theorem mass_cast {r : ℕ} (w : Weights r) : (weightTotal w : ℤ) = mass w := by
  induction w with
  | nil => rfl
  | cons p l ih => simp [weightTotal, mass, ih]

def packedCount {r : ℕ} (rows : Fin r → ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * rows p.1 + packedCount rows l

def countNeg {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * (neg p.1 j).toNat + countNeg neg j l

private theorem count_le {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) (w : Weights r) :
    countNeg neg j w ≤ weightTotal w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases he : neg p.1 j <;> simp [countNeg, weightTotal, he] <;> omega

private theorem pack_eq {r : ℕ} (base k : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols base k (fun j => (neg s j).toNat)) (w : Weights r) :
    packedCount rows w = encodeCols base k (fun j => countNeg neg j w) := by
  induction w with
  | nil => exact (encode_zero base k).symm
  | cons p w ih =>
    change p.2 * rows p.1 + packedCount rows w =
      encodeCols base k (fun j => p.2 * (neg p.1 j).toNat + countNeg neg j w)
    rw [encode_add, encode_mul, ← hrows, ih]

def signOf {r k : ℕ} (neg : Fin r → ℕ → Bool) : Signs r k :=
  fun s j => if neg s j.val then -1 else 1

private theorem sign_count {r k : ℕ} (neg : Fin r → ℕ → Bool) (j : Fin k) (w : Weights r) :
    combination (signOf neg) j w = (weightTotal w : ℤ) - 2 * countNeg neg j.val w := by
  induction w with
  | nil => simp [weightTotal, combination, countNeg]
  | cons p w ih =>
    cases he : neg p.1 j.val <;>
      simp [signOf, combination, countNeg, weightTotal, ih, he] <;> ring

/-- Below the packing base all weighted column counts can be extracted without a carry. -/
theorem packed_combination {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (w : Weights r) (h : weightTotal w < 2^bits) (j : Fin k) :
    combination (signOf neg) j w = (weightTotal w : ℤ) -
      2 * ((packedCount rows w >>> (bits*j.val) % (2^bits) : ℕ) : ℤ) := by
  rw [sign_count, pack_eq (2^bits) k neg rows hrows, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [digit_encode (2^bits) k j.val _ (by positivity) j.isLt
    (fun i _ => lt_of_le_of_lt (count_le _ _ _) h)]


def fastCuts {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (b : Box k) (w : Weights r) : Bool :=
  let total := weightTotal w
  let packed := packedCount rows w
  decide (total < 2^bits) &&
    decide ((∑ j : Fin k,
      (fun c : ℤ => max (c * (b j).1) (c * (b j).2))
        ((total : ℤ) - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ))) < -h * total)

theorem fastCuts_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (b : Box k) (w : Weights r) (hc : fastCuts bits rows h b w = true) :
    cuts (signOf neg) h b w = true := by
  simp only [fastCuts, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [cuts, decide_eq_true_eq, packed_combination bits neg rows hrows w hc.1,
    ← mass_cast]
  exact hc.2

def fastCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => fastCuts bits rows h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      fastCheck bits rows h parity ws l (below b i c) &&
      fastCheck bits rows h parity ws t (above b i c)

theorem fastCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (b : Box k)
    (hc : fastCheck bits rows h p ws t b = true) : check (signOf neg) h p ws t b = true := by
  induction t generalizing b with
  | empty i => exact hc
  | leaf id => exact fastCuts_sound bits neg rows hrows h b (ws id) hc
  | split i c l t hl ht =>
    simp only [fastCheck, Bool.and_eq_true] at hc
    simp only [check, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, hl _ hc.1.2⟩, ht _ hc.2⟩

end LightsOutBounds
#print axioms LightsOutBounds.packed_combination
