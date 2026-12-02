import PackedBounds

namespace LightsOutBounds

def rawCost (bits : ℕ) (total : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | n+1, packed, low, high =>
    let c : ℤ := total - 2 * ((packed % (2^bits) : ℕ) : ℤ)
    let lo : ℤ := ((low % 16 : ℕ) : ℤ) - 6
    let hi : ℤ := ((high % 16 : ℕ) : ℤ) - 6
    max (c*lo) (c*hi) + rawCost bits total n (packed >>> bits) (low >>> 4) (high >>> 4)

def unpackBox (k low high : ℕ) : Box k := fun j =>
  ((((low >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6, (((high >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6)

theorem rawCost_eq (bits k packed low high : ℕ) (total : ℤ) :
    rawCost bits total k packed low high = ∑ j : Fin k,
      (fun c : ℤ => max (c * (unpackBox k low high j).1) (c * (unpackBox k low high j).2))
        (total - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ)) := by
  induction k generalizing packed low high with
  | zero => simp [rawCost]
  | succ k ih =>
    rw [rawCost, Fin.sum_univ_succ, ih]
    simp only [unpackBox, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero,
      Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add, add_comm (bits * _) bits,
      add_comm (4 * _) 4]

def radixCut {r : ℕ} (bits k : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (lo hi : ℕ) (w : Weights r) : Bool :=
  let total := weightTotal w
  decide (total < 2^bits) && decide (rawCost bits total k (packedCount rows w) lo hi < -h * total)

theorem radixCut_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (lo hi : ℕ) (w : Weights r) (hc : radixCut bits k rows h lo hi w = true) :
    cuts (signOf neg) h (unpackBox k lo hi) w = true := by
  apply fastCuts_sound bits neg rows hrows
  simpa only [radixCut, rawCost_eq, fastCuts] using hc

end LightsOutBounds
