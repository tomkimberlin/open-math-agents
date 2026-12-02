import KernelBridge

/-! A byte lookup computes the Hamming weight of the first `k` bits in a natural
number. The lookup and the base-256 decomposition are both proved in Lean. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def lowCount (k b : ℕ) : ℕ := ∑ i ∈ Finset.range k, (b.testBit i).toNat

def byteTable : Array ℕ := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 7, 6, 7, 7, 8]

private theorem byteTable_correct (b : ℕ) : byteTable[b % 256]! = lowCount 8 b := by
  have h : ∀ x : Fin 256, byteTable[x.val]! = lowCount 8 x.val := by decide
  rw [h ⟨b % 256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change (((b % 2 ^ 8).testBit i).toNat) = _
  rw [Nat.testBit_mod_two_pow b 8 i]
  simp [hi']

private theorem lowCount_add (k m b : ℕ) :
    lowCount (k + m) b = lowCount k b + lowCount m (b >>> k) := by
  simp [lowCount, Finset.sum_range_add, Nat.testBit_shiftRight]

def byteChunks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, b => byteTable[b % 256]! + byteChunks q (b >>> 8)

private theorem byteChunks_eq (q b : ℕ) : byteChunks q b = lowCount (8 * q) b := by
  induction q generalizing b with
  | zero => simp [byteChunks, lowCount]
  | succ q ih =>
    rw [byteChunks, byteTable_correct, ih, Nat.mul_succ, Nat.add_comm (8 * q) 8, lowCount_add]

def packedWeight (k b : ℕ) : ℕ :=
  byteChunks (k / 8) b + lowCount (k % 8) (b >>> (8 * (k / 8)))

theorem packedWeight_eq (k b : ℕ) : packedWeight k b = lowCount k b := by
  rw [packedWeight, byteChunks_eq, ← lowCount_add, Nat.div_add_mod]

theorem weight_of_mask {n : ℕ} (b : ℕ) :
    weight (fun c : Cell n => if b.testBit (finProdFinEquiv c).val then 1 else 0) =
      packedWeight (n*n) b := by
  rw [weight_eq_sum, packedWeight_eq, lowCount,
    ← Fin.sum_univ_eq_sum_range (fun i => (b.testBit i).toNat)]
  calc
    _ = ∑ i : Cell n, (b.testBit (finProdFinEquiv i).val).toNat := by
      apply Finset.sum_congr rfl
      intro i _
      cases b.testBit (finProdFinEquiv i).val <;> rfl
    _ = _ := Equiv.sum_comp finProdFinEquiv (fun i : Fin (n*n) => (b.testBit i.val).toNat)

end LightsOutBridge
