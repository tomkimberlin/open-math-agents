import SerialTree
import RadixBounds

namespace LightsOutBounds

private def nib (v j : ℕ) : ℕ := (v >>> (4*j)) % 16

private theorem nib_succ (v j : ℕ) : nib v (j+1) = nib (v/16) j := by
  simp only [nib, Nat.mul_add, Nat.mul_one, add_comm (4*j) 4,
    Nat.shiftRight_eq_div_pow, pow_add, Nat.div_div_eq_div_mul]
  rfl

def putNib (v : ℕ) : ℕ → ℕ → ℕ
  | 0, digit => digit%16 + 16 * (v/16)
  | j+1, digit => v%16 + 16 * putNib (v/16) j digit

private theorem nib_put (v i j digit : ℕ) :
    nib (putNib v i digit) j = if j = i then digit % 16 else nib v j := by
  induction i generalizing v j with
  | zero =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ← nib_succ]
      simp
  | succ i ih =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ih, ← nib_succ]
      simp

private theorem unpack_below {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 9) :
    unpackBox k lo (putNib hi i.val (c+6).toNat) = below (unpackBox k lo hi) i c := by
  funext j
  change ((nib lo j : ℤ)-6, (nib (putNib hi i.val (c+6).toNat) j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, below, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, below, Function.update_of_ne he, unpackBox, nib]

private theorem unpack_above {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 7) :
    unpackBox k (putNib lo i.val (c+8).toNat) hi = above (unpackBox k lo hi) i c := by
  funext j
  change ((nib (putNib lo i.val (c+8).toNat) j : ℤ)-6, (nib hi j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, above, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, above, Function.update_of_ne he, unpackBox, nib]

def radixCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (p : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → ℕ → ℕ → Bool
  | .empty i, lo, hi => decide (nib hi i < nib lo i)
  | .leaf id, lo, hi => radixCut bits k rows h lo hi (ws id)
  | .split i c l t, lo, hi =>
    decide (-6 ≤ c ∧ c ≤ 7 ∧ c % 2 = p i % 2) &&
    radixCheck bits rows h p ws l lo (putNib hi i.val (c+6).toNat) &&
    radixCheck bits rows h p ws t (putNib lo i.val (c+8).toNat) hi

theorem radixCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (lo hi : ℕ)
    (hc : radixCheck bits rows h p ws t lo hi = true) :
    Infeasible (signOf neg) h p (unpackBox k lo hi) := by
  induction t generalizing lo hi with
  | empty i =>
    intro x bx _ _
    have hb := bx i
    change (nib lo i : ℤ)-6 ≤ x i ∧ x i ≤ (nib hi i : ℤ)-6 at hb
    have := of_decide_eq_true hc
    omega
  | leaf id =>
    intro x bx _ hr
    exact cuts_sound _ _ _ _ (radixCut_sound bits neg rows hrows h lo hi _ hc) x bx hr
  | split i c l t hl ht =>
    simp only [radixCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply split_infeasible i c hc.1.1.2.2
    · rw [← unpack_below lo hi i c hc.1.1.1 (by omega)]
      exact hl _ _ hc.1.2
    · rw [← unpack_above lo hi i c hc.1.1.1 hc.1.1.2.1]
      exact ht _ _ hc.2

end LightsOutBounds
#print axioms LightsOutBounds.radixCheck_sound
