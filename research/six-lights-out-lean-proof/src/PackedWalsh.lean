import WalshBridge
import PackedKernel

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

theorem phase_translate (a q : ZMod 2) : phase (a + q) = phase a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

def maskSign (m s : ℕ) : ℤ := if m.testBit s then -1 else 1

theorem mask_phase (m s : ℕ) : phase (bitAt m s) = maskSign m s := by
  cases h : m.testBit s <;> simp [maskSign,phase,bitAt,h]

theorem mask_mul (a b s : ℕ) : maskSign a s * maskSign b s = maskSign (a ^^^ b) s := by
  rw [← mask_phase, ← mask_phase, ← phase_translate, ← bitAt_xor, mask_phase]

theorem quiet_by_xor {n : ℕ} (b : Cell n → ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (s : ℕ) : Quiet (fun c => bitAt (b c) s) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, hb]
  simp [bitAt]

def splitBoard {n : ℕ} (b e : Cell n → ℕ) (s t : ℕ) : Board n :=
  fun c => bitAt (b c) s + bitAt (e c) t

theorem split_quiet {n : ℕ} (b e : Cell n → ℕ) (s u : ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (he : ∀ c, xorFold (neighbors c) e = 0) :
    Quiet (splitBoard b e s u) := quiet_add (quiet_by_xor b hb s) (quiet_by_xor e he u)

theorem split_table {n r t k : ℕ} (b e : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (ha : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed)
    (hf : ∀ c ∈ fixed, b c = 0 ∧ e c = 0)
    (he : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin t, maskSign (e c) u.val = 0)
    (s : Fin r) (c : Cell n) :
    ∑ u : Fin t, phase (splitBoard b e s.val u.val c) =
      (t:ℤ)*(selectedSign (fun (i : Fin r) j => maskSign (neg j) i.val) s (tag c) +
        if c ∈ fixed then 1 else 0) := by
  simp_rw [splitBoard, phase_translate, mask_phase, ← Finset.mul_sum]
  cases h : tag c with
  | none =>
    by_cases hfixed : c ∈ fixed
    · obtain ⟨hb, hh⟩ := hf c hfixed
      simp [hb,hh,maskSign,hfixed,selectedSign]
    · simp [hfixed, selectedSign, he c h hfixed]
  | some j =>
    obtain ⟨hb,hh,hf'⟩ := ha c j h
    simp [hb,hh,maskSign,hf',selectedSign,mul_comm]

theorem pin_table {n k g : ℕ} (b : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (pin : Fin g → Fin k) (shift : Fin g → ℕ)
    (ha : ∀ c j, tag c = some j → b c = neg j)
    (hp : ∀ i j, bitAt (neg (pin j)) (shift i) = if i = j then 1 else 0) :
    ∀ i j c, tag c = some (pin j) → bitAt (b c) (shift i) = if i = j then 1 else 0 := by
  intro i j c h
  rw [ha c (pin j) h, hp]

/-- All signed scalar products are values of a single precomputed character-mean table. -/
theorem sign_tables {r k u : ℕ} (neg : Fin k → ℕ)
    (all : Fin u → ℕ) (mean : Fin u → ℤ)
    (hmean : ∀ i, ∑ s : Fin r, maskSign (all i) s.val = mean i)
    (i₁ : Fin k → Fin u) (i₂ : Fin k → Fin k → Fin u)
    (h₁ : ∀ j, neg j = all (i₁ j) ∧ mean (i₁ j) = 0)
    (h₂ : ∀ i j, neg i ^^^ neg j = all (i₂ i j) ∧
      mean (i₂ i j) = if i = j then r else 0) :
    (∀ j, ∑ s : Fin r, maskSign (neg j) s.val = 0) ∧
    (∀ i j, ∑ s : Fin r, maskSign (neg i) s.val * maskSign (neg j) s.val =
      if i = j then r else 0) := by
  constructor
  · intro j
    rw [(h₁ j).1, hmean, (h₁ j).2]
  · intro i j
    simp_rw [mask_mul]
    rw [(h₂ i j).1, hmean, (h₂ i j).2]

end LightsOutBridge.Walsh
