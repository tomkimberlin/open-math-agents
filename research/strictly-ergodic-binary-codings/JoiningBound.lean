import Mathlib

/-!
# The common-source upper bound for Ornstein's distance

An equivariant pair of names on a probability-preserving system gives a
stationary joining. At coordinate zero its mismatch probability is exactly the
probability that the two source labels disagree. Using a coordinate successor
allows both the one-sided and the two-sided binary shift.
-/

namespace MO85984.JoiningBound

open MeasureTheory
open scoped ENNReal

abbrev Process (I : Type*) := I → Bool

def shift {I : Type*} (next : I → I) (x : Process I) (i : I) : Bool := x (next i)

theorem measurable_shift {I : Type*} (next : I → I) : Measurable (shift next) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (next i))

def pairShift {I : Type*} (next : I → I) (z : Process I × Process I) :
    Process I × Process I := (shift next z.1, shift next z.2)

theorem measurable_pairShift {I : Type*} (next : I → I) : Measurable (pairShift next) :=
  ((measurable_shift next).comp measurable_fst).prodMk ((measurable_shift next).comp measurable_snd)

def IsJoining {I : Type*} (next : I → I) (μ ν : Measure (Process I))
    (J : Measure (Process I × Process I)) : Prop :=
  IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧ J.map (pairShift next) = J

def mismatch (I : Type*) [Zero I] : Set (Process I × Process I) :=
  {z | z.1 0 ≠ z.2 0}

theorem measurableSet_mismatch (I : Type*) [Zero I] : MeasurableSet (mismatch I) :=
  (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)).compl

noncomputable def dbar {I : Type*} [Zero I] (next : I → I) (μ ν : Measure (Process I)) : ℝ≥0∞ :=
  ⨅ J : {J // IsJoining next μ ν J}, J.val (mismatch I)

variable {Ω I : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Jointly push forward the common source. Equivariance need only hold almost everywhere. -/
theorem common_joining (next : I → I) {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    (a b : Ω → Process I) (ha : Measurable a) (hb : Measurable b)
    (ea : ∀ᵐ x ∂ν, shift next (a x) = a (T x))
    (eb : ∀ᵐ x ∂ν, shift next (b x) = b (T x)) :
    IsJoining next (ν.map a) (ν.map b) (ν.map (fun x => (a x, b x))) := by
  let pair := fun x => (a x,b x)
  have hp : Measurable pair := ha.prodMk hb
  refine ⟨Measure.isProbabilityMeasure_map hp.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hp]
    rfl
  · rw [Measure.map_map measurable_snd hp]
    rfl
  · rw [Measure.map_map (measurable_pairShift next) hp]
    calc
      ν.map (pairShift next ∘ pair) = ν.map (pair ∘ T) := by
        apply Measure.map_congr
        filter_upwards [ea,eb] with x hax hbx
        exact Prod.ext hax hbx
      _ = (ν.map T).map pair := (Measure.map_map hp hT.measurable).symm
      _ = ν.map pair := by rw [hT.map_eq]

theorem common_bound [Zero I] (next : I → I) {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    (a b : Ω → Process I) (ha : Measurable a) (hb : Measurable b)
    (ea : ∀ᵐ x ∂ν, shift next (a x) = a (T x))
    (eb : ∀ᵐ x ∂ν, shift next (b x) = b (T x)) :
    dbar next (ν.map a) (ν.map b) ≤ ν {x | a x 0 ≠ b x 0} := by
  let J := ν.map (fun x => (a x,b x))
  have hJ : IsJoining next (ν.map a) (ν.map b) J := common_joining next hT a b ha hb ea eb
  calc
    dbar next (ν.map a) (ν.map b) ≤ J (mismatch I) := by
      exact iInf_le (fun j : {j // IsJoining next (ν.map a) (ν.map b) j} => j.val (mismatch I)) ⟨J,hJ⟩
    _ = ν {x | a x 0 ≠ b x 0} := Measure.map_apply (ha.prodMk hb) (measurableSet_mismatch I)

/-- Orbit names from a specified time action, covering arbitrary binary labels. -/
def name (orbit : I → Ω → Ω) (label : Ω → Bool) (x : Ω) (i : I) : Bool := label (orbit i x)

theorem name_bound [Zero I] (next : I → I) {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    (orbit : I → Ω → Ω) (hmeas : ∀ i, Measurable (orbit i)) (hzero : ∀ x, orbit 0 x = x)
    (hstep : ∀ i x, orbit (next i) x = orbit i (T x))
    (a b : Ω → Bool) (ha : Measurable a) (hb : Measurable b) :
    dbar next (ν.map (name orbit a)) (ν.map (name orbit b)) ≤ ν {x | a x ≠ b x} := by
  have eqv (f : Ω → Bool) :
      ∀ᵐ x ∂ν, shift next (name orbit f x) = name orbit f (T x) := by
    exact Filter.Eventually.of_forall (fun x => funext (fun i => congrArg f (hstep i x)))
  simpa [name,hzero] using common_bound next hT (name orbit a) (name orbit b)
    (measurable_pi_lambda _ (fun i => ha.comp (hmeas i)))
    (measurable_pi_lambda _ (fun i => hb.comp (hmeas i))) (eqv a) (eqv b)

theorem one_sided_name_bound {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    (a b : Ω → Bool) (ha : Measurable a) (hb : Measurable b) :
    dbar Nat.succ (ν.map (name (fun n : ℕ => T^[n]) a)) (ν.map (name (fun n : ℕ => T^[n]) b)) ≤
      ν {x | a x ≠ b x} :=
  name_bound Nat.succ hT _ hT.measurable.iterate (fun _ => rfl) (fun n x => by
    exact Function.iterate_succ_apply T n x) a b ha hb

/-- Positive and negative iterates of an invertible measurable transformation. -/
def intOrbit (T : Ω ≃ᵐ Ω) : ℤ → Ω → Ω
  | .ofNat n => (T : Ω → Ω)^[n]
  | .negSucc n => (T.symm : Ω → Ω)^[n+1]

theorem measurable_intOrbit (T : Ω ≃ᵐ Ω) (i : ℤ) : Measurable (intOrbit T i) := by
  cases i with
  | ofNat n => exact T.measurable.iterate n
  | negSucc n => exact T.symm.measurable.iterate (n+1)

theorem intOrbit_step (T : Ω ≃ᵐ Ω) (i : ℤ) (x : Ω) :
    intOrbit T (i+1) x = intOrbit T i (T x) := by
  cases i with
  | ofNat n => exact Function.iterate_succ_apply T n x
  | negSucc n =>
    cases n with
    | zero => exact (T.symm_apply_apply x).symm
    | succ n =>
      change (T.symm : Ω → Ω)^[n+1] x = (T.symm : Ω → Ω)^[n+1+1] (T x)
      rw [Function.iterate_succ_apply (T.symm : Ω → Ω) (n+1) (T x), T.symm_apply_apply]

theorem shift_int_name (T : Ω ≃ᵐ Ω) (a : Ω → Bool) (x : Ω) :
    shift (fun i : ℤ => i+1) (name (intOrbit T) a x) = name (intOrbit T) a (T x) :=
  funext (fun i => congrArg a (intOrbit_step T i x))

theorem two_sided_name_bound (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T ν ν)
    (a b : Ω → Bool) (ha : Measurable a) (hb : Measurable b) :
    dbar (fun n : ℤ => n+1) (ν.map (name (intOrbit T) a)) (ν.map (name (intOrbit T) b)) ≤
      ν {x | a x ≠ b x} :=
  name_bound _ hT (intOrbit T) (measurable_intOrbit T) (fun _ => rfl) (intOrbit_step T) a b ha hb

/-- Forget the negative coordinates of a bilateral process. -/
def future (x : Process ℤ) (n : ℕ) : Bool := x n

theorem measurable_future : Measurable future :=
  measurable_pi_lambda _ (fun n : ℕ => measurable_pi_apply (n : ℤ))

/-- Restricting a bilateral stationary joining gives a unilateral stationary joining
with the same mismatch at time zero. -/
theorem future_nonexpanding (μ η : Measure (Process ℤ)) :
    dbar Nat.succ (μ.map future) (η.map future) ≤ dbar (fun n : ℤ => n+1) μ η := by
  apply le_iInf
  rintro ⟨J,hprob,hfst,hsnd,hstat⟩
  change dbar Nat.succ (μ.map future) (η.map future) ≤ J (mismatch ℤ)
  let _ : IsProbabilityMeasure J := hprob
  let T := pairShift (fun n : ℤ => n+1)
  have hT : MeasurePreserving T J J := ⟨measurable_pairShift _, hstat⟩
  rw [← hfst, ← hsnd, Measure.map_map measurable_future measurable_fst,
    Measure.map_map measurable_future measurable_snd]
  exact common_bound Nat.succ hT (future ∘ Prod.fst) (future ∘ Prod.snd)
    (measurable_future.comp measurable_fst) (measurable_future.comp measurable_snd)
    (Filter.Eventually.of_forall (fun _ => rfl))
    (Filter.Eventually.of_forall (fun _ => rfl))

section Clopen

open Set
open scoped symmDiff

variable {K : Type*}

/-- The names of the two atoms in a binary partition are retained. -/
noncomputable abbrev bit (A : Set K) : K → Bool := A.boolIndicator

theorem measurable_bit [MeasurableSpace K] {A : Set K} (hA : MeasurableSet A) : Measurable (bit A) := by
  classical
  exact Measurable.ite hA measurable_const measurable_const

theorem mismatch_bits (A C : Set K) : {x | bit A x ≠ bit C x} = A ∆ C := by
  classical
  ext x
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C <;> simp [bit,Set.boolIndicator,ha,hc,Set.symmDiff_def]


theorem continuous_clopen_name [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (T : K ≃ₜ K) {C : Set K} (hC : IsClopen C) :
    Continuous (name (intOrbit T.toMeasurableEquiv) (bit C)) := by
  apply continuous_pi
  intro i
  apply ((continuous_boolIndicator_iff_isClopen C).2 hC).comp
  cases i with
  | ofNat n => exact T.continuous.iterate n
  | negSucc n => exact T.symm.continuous.iterate (n+1)

variable [MetricSpace K] [CompactSpace K] [TotallyDisconnectedSpace K]
variable [MeasurableSpace K] [BorelSpace K] {ρ : Measure K} [IsProbabilityMeasure ρ]

/-- One named Borel atom can be approximated by a clopen atom for the given measure. -/
theorem exists_clopen_approx {A : Set K} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set K, IsClopen C ∧ ρ (A ∆ C) < ε := by
  have hh := (ENNReal.half_pos hε).ne'
  obtain ⟨P,hPA,_,hp,hpErr⟩ := hA.exists_isCompact_isClosed_sdiff_lt (μ := ρ)
    (measure_ne_top ρ _) hh
  obtain ⟨Q,hQA,_,hq,hqErr⟩ := hA.compl.exists_isCompact_isClosed_sdiff_lt (μ := ρ)
    (measure_ne_top ρ _) hh
  have hdis : P ⊆ Qᶜ := by
    intro x hxp hxq
    exact hQA hxq (hPA hxp)
  obtain ⟨C,hC,hPC,hCQ⟩ := exists_clopen_of_closed_subset_open hp hq.isOpen_compl hdis
  refine ⟨C,hC,?_⟩
  calc
    ρ (A ∆ C) ≤ ρ ((A \ P) ∪ (Aᶜ \ Q)) := by
      apply measure_mono
      intro x hx
      rcases hx with ⟨hxA,hxC⟩ | ⟨hxC,hxA⟩
      · exact Or.inl ⟨hxA,fun hp => hxC (hPC hp)⟩
      · exact Or.inr ⟨hxA,hCQ hxC⟩
    _ ≤ ρ (A \ P) + ρ (Aᶜ \ Q) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hpErr hqErr
    _ = ε := ENNReal.add_halves _

theorem two_sided_clopen_approx (T : K ≃ᵐ K) (hT : MeasurePreserving T ρ ρ)
    {A : Set K} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set K, IsClopen C ∧
      dbar (fun n : ℤ => n+1) (ρ.map (name (intOrbit T) (bit A)))
        (ρ.map (name (intOrbit T) (bit C))) < ε := by
  obtain ⟨C,hC,hClose⟩ := exists_clopen_approx (ρ := ρ) hA hε
  refine ⟨C,hC,(two_sided_name_bound T hT _ _ (measurable_bit hA)
    (measurable_bit hC.isOpen.measurableSet)).trans_lt ?_⟩
  rwa [mismatch_bits]

theorem one_sided_clopen_approx {T : K → K} (hT : MeasurePreserving T ρ ρ)
    {A : Set K} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set K, IsClopen C ∧
      dbar Nat.succ (ρ.map (name (fun n : ℕ => T^[n]) (bit A)))
        (ρ.map (name (fun n : ℕ => T^[n]) (bit C))) < ε := by
  obtain ⟨C,hC,hClose⟩ := exists_clopen_approx (ρ := ρ) hA hε
  refine ⟨C,hC,(one_sided_name_bound hT _ _ (measurable_bit hA)
    (measurable_bit hC.isOpen.measurableSet)).trans_lt ?_⟩
  rwa [mismatch_bits]

end Clopen

end MO85984.JoiningBound

#print axioms MO85984.JoiningBound.common_bound
#print axioms MO85984.JoiningBound.name_bound
#print axioms MO85984.JoiningBound.one_sided_name_bound
#print axioms MO85984.JoiningBound.two_sided_name_bound
#print axioms MO85984.JoiningBound.two_sided_clopen_approx
#print axioms MO85984.JoiningBound.future_nonexpanding
#print axioms MO85984.JoiningBound.continuous_clopen_name
#print axioms MO85984.JoiningBound.one_sided_clopen_approx
