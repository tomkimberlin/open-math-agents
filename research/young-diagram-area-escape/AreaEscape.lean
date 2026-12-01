import Mathlib

/-!
# Plancherel-scale limit shapes for the positive z-measures

The scale is isotropic division by the square root of the number of cells, so a
nonempty diagram has Lebesgue area one. A deterministic limit shape means
concentration in area of symmetric difference around one fixed measurable set
of area one. We allow every such measurable set as a candidate. This convention
expresses retention of the area, including area in long rows or columns.

At each fixed size we use the Borodin–Olshanski z-weight written using hook
lengths. Parameters are fixed as the size grows. The admissibility condition
allows zero weights as well as the strictly positive series.
-/
open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OMA.S_mo_206938
noncomputable section

def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

def hook (Y : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (Y.rowLen c.1 - (c.2 + 1)) + (Y.colLen c.2 - (c.1 + 1)) + 1

def rising (t : ℂ) (n : ℕ) : ℂ := ∏ k ∈ Finset.range n, (t + k)

/-- At level n the hook-length formula turns (dim Y)²/n! into n!/∏ hook(c)². -/
def levelWeight (z z' : ℂ) (Y : YoungDiagram) : ℂ :=
  (Y.card.factorial : ℂ) / rising (z*z') Y.card *
    ∏ c ∈ Y.cells, ((z + (content c : ℂ)) * (z' + (content c : ℂ)) / (hook Y c : ℂ)^2)

/-- The fixed-level z-measures are probability measures with possibly vanishing weights.
The condition on zz' excludes poles and is satisfied for the standard admissible series. -/
def admissible (z z' : ℂ) : Prop :=
  (z*z').im = 0 ∧ 0 < (z*z').re ∧ ∀ Y, (levelWeight z z' Y).im = 0 ∧
    0 ≤ (levelWeight z z' Y).re

def scaledDiagram (Y : YoungDiagram) : Set (ℝ × ℝ) :=
  {p | ∃ c ∈ Y.cells,
    (c.2 : ℝ) / Real.sqrt Y.card ≤ p.1 ∧ p.1 < (c.2 + 1 : ℝ) / Real.sqrt Y.card ∧
    (c.1 : ℝ) / Real.sqrt Y.card ≤ p.2 ∧ p.2 < (c.1 + 1 : ℝ) / Real.sqrt Y.card}

def areaDifference (A B : Set (ℝ × ℝ)) : ℝ≥0∞ := volume ((A \ B) ∪ (B \ A))

def levelMass (z z' : ℂ) (n : ℕ) (P : YoungDiagram → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' Y : YoungDiagram, if Y.card = n ∧ P Y then ENNReal.ofReal (levelWeight z z' Y).re else 0

/-- Concentration in area of symmetric difference under the fixed-size measures. -/
def limitShape (z z' : ℂ) (D : Set (ℝ × ℝ)) : Prop :=
  MeasurableSet D ∧ volume D = 1 ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => levelMass z z' n (fun Y => ENNReal.ofReal ε ≤ areaDifference (scaledDiagram Y) D))
      atTop (𝓝 0)

def noDeterministicUnitAreaShape : Prop := ∀ z z', admissible z z' → ¬ ∃ D, limitShape z z' D

end
end OMA.S_mo_206938

/-! A bounded square meets the first K rows and columns in at most 2KL cells.
As a result, concentration of the area in finitely many rows and columns forces
vanishing area in bounded windows on the square-root scale. -/

namespace OMA.S_mo_206938
open Finset Filter
open scoped Topology

/-- Cells strictly beyond both the first K rows and the first K columns. -/
def beyond (Y : YoungDiagram) (K : ℕ) := Y.cells.filter fun c => K ≤ c.1 ∧ K ≤ c.2

/-- Cells in the L by L square at the origin. -/
def box (Y : YoungDiagram) (L : ℕ) := Y.cells.filter fun c => c.1 < L ∧ c.2 < L

theorem box_bound (Y : YoungDiagram) (K L : ℕ) :
    (box Y L).card ≤ (beyond Y K).card + 2*K*L := by
  let rows := range K ×ˢ range L
  let cols := range L ×ˢ range K
  have subset : box Y L ⊆ (beyond Y K ∪ rows) ∪ cols := by
    intro c hc
    rcases mem_filter.mp hc with ⟨hY,hi,hj⟩
    simp only [mem_union, beyond, mem_filter, rows, cols, mem_product, mem_range]
    by_cases hrow : c.1 < K
    · exact Or.inl (Or.inr ⟨hrow,hj⟩)
    · by_cases hcol : c.2 < K
      · exact Or.inr ⟨hi,hcol⟩
      · exact Or.inl (Or.inl ⟨hY, Nat.le_of_not_gt hrow,Nat.le_of_not_gt hcol⟩)
  calc
    _ ≤ _ := card_le_card subset
    _ ≤ _ := card_union_le _ _
    _ ≤ ((beyond Y K).card + rows.card) + cols.card := by gcongr; exact card_union_le _ _
    _ = _ := by simp [rows,cols]; ring

/-- Any d by d square contained in the diagram is wholly inside the d window. -/
theorem square_le_box {Y : YoungDiagram} {d L : ℕ} (hsize : d ≤ L)
    (hSquare : ∀ i < d, ∀ j < d, (i,j) ∈ Y) : d*d ≤ (box Y L).card := by
  have h : range d ×ˢ range d ⊆ box Y L := by
    rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    exact mem_filter.mpr ⟨hSquare i h.1 j h.2,h.1.trans_le hsize,h.2.trans_le hsize⟩
  simpa using card_le_card h

/-- On a growth path whose area lies asymptotically in finitely many rows
and columns, every sublinear square window contains a vanishing fraction. -/
theorem boxFraction_tendsto_zero (Y : ℕ → YoungDiagram) (L : ℕ → ℕ)
    (hwindow : Tendsto (fun n => (L n : ℝ) / n) atTop (𝓝 0))
    (hstrips : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
      ∀ᶠ n in atTop, ((beyond (Y n) K).card : ℝ) / n < ε) :
    Tendsto (fun n => ((box (Y n) (L n)).card : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with n
    exact lt_of_lt_of_le ha (by positivity)
  · intro ε hε
    obtain ⟨K,hK⟩ := hstrips (ε/2) (by positivity)
    have hscale : Tendsto (fun n => ((2:ℝ)*K) * ((L n : ℝ) / n)) atTop (𝓝 0) := by
      simpa using hwindow.const_mul ((2:ℝ)*K)
    filter_upwards [hK, hscale.eventually_lt_const (show (0:ℝ) < ε/2 by positivity)] with n hn hs
    have hb : ((box (Y n) (L n)).card : ℝ) ≤ (beyond (Y n) K).card + (2:ℝ)*K*L n := by
      exact_mod_cast box_bound (Y n) K (L n)
    calc
      _ ≤ ((beyond (Y n) K).card + (2:ℝ)*K*L n) / n := div_le_div_of_nonneg_right hb (by positivity)
      _ = ((beyond (Y n) K).card : ℝ) / n + ((2:ℝ)*K) * ((L n : ℝ) / n) := by ring
      _ < ε := by linarith

end OMA.S_mo_206938
#print axioms OMA.S_mo_206938.box_bound
#print axioms OMA.S_mo_206938.square_le_box
#print axioms OMA.S_mo_206938.boxFraction_tendsto_zero

open Finset Filter
open scoped Topology
namespace OMA.S_mo_206938

/-- Row and column lengths counted before removing the K×K overlap. -/
noncomputable def stripLengths (Y : YoungDiagram) (K : ℕ) : ℕ :=
  (∑ i ∈ range K, Y.rowLen i) + ∑ j ∈ range K, Y.colLen j

theorem strip_overlap (Y : YoungDiagram) (K : ℕ) :
    (beyond Y K).card + stripLengths Y K ≤ Y.card + K*K := by
  let R := Y.cells.filter (fun c => c.1 < K)
  let C := Y.cells.filter (fun c => c.2 < K)
  have hR : (∑ i ∈ range K, Y.rowLen i) = R.card := by
    simpa [YoungDiagram.rowLen_eq_card,YoungDiagram.row,R] using
      sum_card_fiberwise_eq_card_filter Y.cells (range K) Prod.fst
  have hC : (∑ j ∈ range K, Y.colLen j) = C.card := by
    simpa [YoungDiagram.colLen_eq_card,YoungDiagram.col,C] using
      sum_card_fiberwise_eq_card_filter Y.cells (range K) Prod.snd
  have hdiff : beyond Y K = Y.cells \ (R ∪ C) := by
    ext c
    simp only [beyond,R,C,mem_filter]
    by_cases h : c ∈ Y.cells <;> simp [h, not_or]
  have hsubset : R ∪ C ⊆ Y.cells := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : (R ∩ C).card ≤ K*K := by
    have h : R ∩ C ⊆ range K ×ˢ range K := by
      intro c h
      obtain ⟨hr,hc⟩ := mem_inter.mp h
      exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hr).2,mem_range.mpr (mem_filter.mp hc).2⟩
    simpa using card_le_card h
  have h := card_union_add_card_inter R C
  have htotal := card_sdiff_add_card_eq_card hsubset
  rw [stripLengths, hR, hC, hdiff]
  change _ ≤ Y.cells.card + _
  omega

/-- A pathwise formulation of the no-dust hypothesis in terms of row and
column lengths suffices for area escape through every sublinear window. -/
theorem boxFraction_of_full_coordinates (Y : ℕ → YoungDiagram) (L : ℕ → ℕ)
    (size : ∀ n, (Y n).card = n)
    (hwindow : Tendsto (fun n => (L n : ℝ) / n) atTop (𝓝 0))
    (hfull : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
      ∀ᶠ n in atTop, 1-ε < (stripLengths (Y n) K : ℝ) / n) :
    Tendsto (fun n => ((box (Y n) (L n)).card : ℝ) / n) atTop (𝓝 0) := by
  apply boxFraction_tendsto_zero Y L hwindow
  intro ε hε
  obtain ⟨K,hK⟩ := hfull (ε/2) (by positivity)
  refine ⟨K,?_⟩
  have hsmall : Tendsto (fun n : ℕ => ((K:ℝ)*K)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hK, hsmall.eventually_lt_const (show 0 < ε/2 by positivity), eventually_ge_atTop 1] with n hn hs hnpos
  have hh := strip_overlap (Y n) K
  rw [size] at hh
  have hh' : ((beyond (Y n) K).card : ℝ) + stripLengths (Y n) K ≤ n + (K:ℝ)*K := by exact_mod_cast hh
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhdiv := div_le_div_of_nonneg_right hh' hp.le
  rw [add_div,add_div,div_self hp.ne'] at hhdiv
  linarith
end OMA.S_mo_206938
#print axioms OMA.S_mo_206938.strip_overlap
#print axioms OMA.S_mo_206938.boxFraction_of_full_coordinates

open Filter Finset
open scoped Topology
namespace OMA.S_mo_206938

private theorem diagonal_missing (Y : YoungDiagram) : ∃ k, (k,k) ∉ Y := by
  refine ⟨Y.card,?_⟩
  intro h
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
  have h2 : Y.rowLen Y.card ≤ Y.card := by
    rw [Y.rowLen_eq_card]
    exact card_le_card (filter_subset _ _)
  omega

noncomputable def durfee (Y : YoungDiagram) : ℕ := Nat.find (diagonal_missing Y)

theorem durfee_square (Y : YoungDiagram) : ∀ i < durfee Y, ∀ j < durfee Y, (i,j) ∈ Y := by
  intro i hi j hj
  have h : (max i j,max i j) ∈ Y := by
    exact not_not.mp (Nat.find_min (diagonal_missing Y) (max_lt hi hj))
  exact Y.up_left_mem (le_max_left i j) (le_max_right i j) h

theorem durfee_sq_card (Y : YoungDiagram) : durfee Y * durfee Y ≤ Y.card :=
  (square_le_box (le_refl (durfee Y)) (durfee_square Y)).trans (card_le_card (filter_subset _ _))

theorem durfee_tendsto (Y : ℕ → YoungDiagram)
    (size : ∀ n, (Y n).card = n)
    (hfull : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
      ∀ᶠ n in atTop, 1-ε < (stripLengths (Y n) K : ℝ) / n) :
    Tendsto (fun n => (durfee (Y n) : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  let d := fun n => durfee (Y n)
  have hsqrt (n : ℕ) : (d n : ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have h := durfee_sq_card (Y n)
    rw [size] at h
    exact_mod_cast (by simpa [pow_two,d] using h : d n ^ 2 ≤ n)
  have hscale : Tendsto (fun n : ℕ => Real.sqrt n / n) atTop (𝓝 0) := by
    simp only [Real.sqrt_div_self']
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun n : ℕ => (d n : ℝ)/n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => by gcongr; exact hsqrt n) hscale
  have hbox := boxFraction_of_full_coordinates Y d size hd hfull
  have hsquare : Tendsto (fun n : ℕ => (d n : ℝ)^2/n) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ hbox
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (by simpa [pow_two,d] using square_le_box (le_refl (d n)) (durfee_square (Y n)) :
      d n ^ 2 ≤ (box (Y n) (d n)).card)
  convert Real.continuous_sqrt.continuousAt.tendsto.comp hsquare using 1
  · funext n
    simp [Real.sqrt_div, d]
  · simp

end OMA.S_mo_206938
#print axioms OMA.S_mo_206938.durfee_tendsto

open MeasureTheory Set Filter
open scoped Topology symmDiff ENNReal

namespace OMA.S_mo_206938

/-- If unit-area sets escape every observation window, their symmetric difference
from a fixed, tight unit-area set tends to the largest possible area, two. -/
theorem area_difference_tendsto_two {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A W : ℕ → Set α) (D : Set α)
    (aMeas : ∀ n, MeasurableSet (A n)) (dMeas : MeasurableSet D)
    (aOne : ∀ n, μ (A n) = 1) (dOne : μ D = 1)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ k, μ.real (D \ W k) < ε)
    (escape : ∀ k, Tendsto (fun n => μ.real (A n ∩ W k)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (A n ∆ D)) atTop (𝓝 2) := by
  have afin (n) : μ (A n) ≠ ∞ := by simp [aOne]
  have dfin : μ D ≠ ∞ := by simp [dOne]
  have overlap : Tendsto (fun n => μ.real (A n ∩ D)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨k,hk⟩ := tight (ε / 2) (by positivity)
    have hev := (tendsto_order.mp (escape k)).2 (ε / 2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    refine ⟨N,fun n hn => ?_⟩
    have sub : A n ∩ D ⊆ (A n ∩ W k) ∪ (D \ W k) := by
      intro x hx
      by_cases h : x ∈ W k
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨hx.2,h⟩
    have fin₁ := measure_ne_top_of_subset (inter_subset_left : A n ∩ W k ⊆ A n) (afin n)
    have fin₂ := measure_ne_top_of_subset (sdiff_subset : D \ W k ⊆ D) dfin
    have le := (measureReal_mono sub (measure_union_lt_top fin₁.lt_top fin₂.lt_top).ne).trans
      (measureReal_union_le (μ := μ) _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith [hN n hn]
  have eqn (n) : μ.real (A n ∆ D) = 2 - 2 * μ.real (A n ∩ D) := by
    rw [measureReal_symmDiff_eq (aMeas n) dMeas (afin n) dfin]
    have h₁ := measureReal_sdiff_add_inter (μ := μ) (s := A n) dMeas (afin n)
    have h₂ := measureReal_sdiff_add_inter (μ := μ) (s := D) (aMeas n) dfin
    rw [inter_comm D (A n)] at h₂
    have ha : μ.real (A n) = 1 := by simp [Measure.real, aOne]
    have hd : μ.real D = 1 := by simp [Measure.real, dOne]
    linarith
  simp_rw [eqn]
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (overlap.const_mul 2)

#print axioms area_difference_tendsto_two

end OMA.S_mo_206938
