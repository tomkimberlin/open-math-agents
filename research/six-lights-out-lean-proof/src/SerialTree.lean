import PackedBounds

namespace LightsOutBounds

/-- Row indices are delta-encoded in ascending order; all weights are positive. -/
private def unpackWeights256 (rb wb : ℕ) : ℕ → ℕ → ℕ → Weights 256
  | 0, _, _ => []
  | n+1, next, bits =>
    let idx := next + bits % (2^rb)
    let weight := ((bits >>> rb) % (2^wb)) + 1
    (⟨idx % 256, Nat.mod_lt _ (by decide)⟩, weight) ::
      unpackWeights256 rb wb n (idx+1) (bits >>> (rb+wb))

def readWeights (raw : ℕ) : Weights 256 :=
  unpackWeights256 ((raw >>> 8) % 16) ((raw >>> 12) % 32) (raw % 256) 0 (raw >>> 17)

/-- The certificate tree is in prefix order. The finite fuel bounds the depth. -/
def readTree (k : ℕ) [NeZero k] : ℕ → ℕ → Tree k × ℕ
  | 0, bits => (.leaf (bits % 128 / 2), bits >>> 7)
  | d+1, bits =>
    if bits % 2 = 0 then (.leaf (bits % 128 / 2), bits >>> 7)
    else
      let col : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
      let cut : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
      let (l, more) := readTree k d (bits >>> 11)
      let (r, rest) := readTree k d more
      (.split col cut l r, rest)

def traceBox {k : ℕ} [NeZero k] : ℕ → ℕ → Box k → Box k
  | 0, _, b => b
  | d+1, bits, b =>
    let i : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    let c : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
    traceBox d (bits >>> 11) (if bits % 2 = 0 then below b i c else above b i c)

def Infeasible {r k : ℕ} (a : Signs r k) (h : ℤ) (p : Fin k → ℤ) (b : Box k) : Prop :=
  ∀ x : Fin k → ℤ, (∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2) →
    (∀ j, x j % 2 = p j % 2) → ¬∀ s, -h ≤ ∑ j, a s j*x j

theorem split_infeasible {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {b : Box k} (i : Fin k) (c : ℤ) (he : c % 2 = p i % 2)
    (l : Infeasible a h p (below b i c)) (t : Infeasible a h p (above b i c)) :
    Infeasible a h p b := by
  intro x bx px hr
  by_cases hx : x i ≤ c
  · refine l x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [below] using And.intro (bx i).1 hx
    · simpa [below, Function.update_of_ne hj] using bx j
  · have hxi : c+2 ≤ x i := by have := px i; omega
    refine t x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [above] using And.intro hxi (bx i).2
    · simpa [above, Function.update_of_ne hj] using bx j

end LightsOutBounds
