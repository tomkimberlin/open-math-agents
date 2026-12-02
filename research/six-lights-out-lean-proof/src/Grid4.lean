import WalshData
import Means16
namespace LightsOutBridge.Walsh.Grid4
open OMA.S_oeis_a353071
open LightsOutBounds.N4

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro "decideGridRows" : tactic => `(tactic|
  (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel))
local macro "decideFirstIndex" : tactic => `(tactic|
  (intro i; fin_cases i <;> decide +kernel))

def codesWord : ℕ := 0x6de9b5a78964a215
def codes (i : ℕ) : ℕ := (codesWord >>> (4 * i)) &&& 0xf
def tagsWord : ℕ := 0x4ab7938567428103
def tags (i : ℕ) : ℕ := (tagsWord >>> (4 * i)) &&& 0xf
def pinsWord : ℕ := 0xc88
def pins (i : ℕ) : ℕ := (pinsWord >>> (3 * i)) &&& 0x7
def code (c : Cell 4) : ℕ := codes (cellId c)
def tag (c : Cell 4) : Option (Fin 12) :=
  let v := tags (cellId c)
  if h : v < 12 then some ⟨v,h⟩ else none
def fixed : Finset (Cell 4) := Finset.univ.filter fun c => code c = 0
def neg (j : Fin 12) : ℕ := negMasks[j.val]!
def row16Word : ℕ := 0x6996c33ca55a0ff0996633cc55aaff0096963c3c5a5af0f06666ccccaaaa0000
def row16 (i : ℕ) : ℕ := (row16Word >>> (16 * i)) &&& 0xffff
def row1Word : ℕ := 0x0
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

def b (c : Cell 4) : ℕ := row16 (code c % 16)
def e (c : Cell 4) : ℕ := row1 ((code c / 16) % 1)
def pin (i : Fin 4) : Fin 12 := Fin.ofNat 12 (pins i.val)
def shift (i : Fin 4) : ℕ := 2 ^ i.val
def marked (j : Fin 12) : Bool := distinguished[j.val]!
def m (j : Fin 12) : ℤ := counts[j.val]!

theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by decideGridRows
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by decideGridRows : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by decideGridRows : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

theorem scalar_products :
    (∀ j, ∑ s : Fin 16, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 16, signs s i * signs s j = ((if i=j then 16 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H16.mask H16.mean H16.means
    (fun j => Fin.ofNat 16 columns[j.val]!)
    (fun i j => Fin.ofNat 16 (columns[i.val]! ^^^ columns[j.val]!)) <;> decideFirstIndex

def fixedInRowWord : ℕ := 0x0
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

theorem fixed_card : fixed.card = 0 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 4) : (∑ c : Fin 4, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

theorem upper_of_infeasible (bad : ∀ x : Fin 12 → ℤ,
    (∀ j, (bounds j).1 ≤ x j ∧ x j ≤ (bounds j).2) →
    (∀ j, x j % 2 = parity j % 2) → ¬ ∀ s, -0 ≤ ∑ j, signs s j * x j) :
    worstCost 4 ≤ 7 := by
  refine worstCost_le (r := 16) (t := 1) (by decide +kernel) (by decide +kernel) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 0 (by rw [fixed_card]; decide +kernel)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c j hj => (active c j hj).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s j
    change maskSign (neg j) s.val = 1 ∨ maskSign (neg j) s.val = -1
    unfold maskSign
    split <;> simp
  · intro x box p
    apply bad x
    · intro j
      have conv : ∀ i, bounds i = (roundedLower (m i) 0 (marked i), roundedUpper (m i) 0) := by decide +kernel
      rw [conv]
      exact box j
    · intro j
      simpa [parity,m] using p j

#print axioms upper_of_infeasible

end LightsOutBridge.Walsh.Grid4
