import KernelBridge

/-! Certification of a whole binary kernel by parallel row-space witnesses. Each
site carries one bit for every dual witness, so each grid-neighbor XOR checks one
site in every row-space identity at once. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

def cellId {n : ℕ} (c : Cell n) : ℕ := (finProdFinEquiv c).val

theorem cellId_injective {n : ℕ} : Function.Injective (@cellId n) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext h)

def bitAt (b i : ℕ) : ZMod 2 := if b.testBit i then 1 else 0

def maskBoard {n : ℕ} (b : ℕ) : Board n := fun c => bitAt b (cellId c)

theorem bitAt_xor (x y i : ℕ) : bitAt (x ^^^ y) i = bitAt x i + bitAt y i := by
  simp only [bitAt, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

def xorFold {ι : Type*} (s : Finset ι) (b : ι → ℕ) : ℕ := s.fold (· ^^^ ·) 0 b

theorem bitAt_fold {ι : Type*} (s : Finset ι) (b : ι → ℕ) (i : ℕ) :
    bitAt (xorFold s b) i = ∑ j ∈ s, bitAt (b j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xorFold, bitAt]
  | insert j s hj ih => simpa [xorFold, hj, bitAt_xor] using congrArg (bitAt (b j) i + ·) ih

def generator {d n : ℕ} (masks : Fin d → ℕ) : Fin d → Board n := fun j => maskBoard (masks j)

def combine {d n : ℕ} (B : Fin d → Board n) (x : Fin d → ZMod 2) : Board n :=
  ∑ j, x j • B j

theorem quiet_combine {d n : ℕ} {B : Fin d → Board n} (h : ∀ j, Quiet (B j))
    (x : Fin d → ZMod 2) : Quiet (combine B x) := by
  change (toggleMatrix n).mulVec (∑ j, x j • B j) = 0
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ j, (toggleMatrix n).mulVec (B j) = 0 from h,
    smul_zero, Finset.sum_const_zero]

/-- All dual objectives together, transposed into one mask per grid site. -/
def targetColumn {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c : Cell n) : ℕ :=
  2 ^ cellId c ^^^ xorFold (Finset.univ.filter (fun j => anchors j = c)) masks

theorem bitAt_target {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c i : Cell n) :
    bitAt (targetColumn anchors masks c) (cellId i) =
      (Pi.single i (1 : ZMod 2) + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) : Board n) c := by
  rw [targetColumn, bitAt_xor, bitAt_fold, Finset.sum_filter, Pi.add_apply, Finset.sum_apply]
  congr 1
  · by_cases h : i = c
    · subst i
      simp [bitAt]
    · have h' : cellId c ≠ cellId i := fun hh => h ((cellId_injective hh).symm)
      simp [bitAt, Nat.testBit_two_pow_of_ne h', Pi.single_eq_of_ne (Ne.symm h)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : anchors j = c
    · simp [h, generator, maskBoard]
    · simp [h]

theorem dual_row {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ)
    (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c) (i : Cell n) :
    (toggleMatrix n).mulVec (fun c => bitAt (dual c) (cellId i)) =
      Pi.single i 1 + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, h, bitAt_target]

/-- A checked packed dual certificate recovers any quiet board from its values at
the chosen anchor cells. -/
theorem quiet_reconstruction {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    {q : Board n} (hq : Quiet q) : q = combine (generator masks) (q ∘ anchors) := by
  funext i
  have hh := quiet_orthogonal hq (fun c => bitAt (dual c) (cellId i))
  rw [dual_row anchors masks dual h i, dotProduct_add, dotProduct_single, mul_one, dotProduct_sum] at hh
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hh
  change q i = (∑ j, (q ∘ anchors) j • generator masks j) i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hadd : ∀ z : ZMod 2, -z = z := by decide
  have he := neg_eq_iff_add_eq_zero.mpr hh
  rw [hadd] at he
  simpa only [mul_comm] using he

theorem quiet_iff_span {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    (hB : ∀ j, Quiet (generator (n := n) masks j)) (q : Board n) :
    Quiet q ↔ ∃ x : Fin d → ZMod 2, q = combine (generator masks) x := by
  constructor
  · exact fun hq => ⟨_, quiet_reconstruction anchors masks dual h hq⟩
  · rintro ⟨x,rfl⟩
    exact quiet_combine hB x

end LightsOutBridge
