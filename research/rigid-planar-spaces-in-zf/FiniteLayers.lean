import Mathlib

/-!
# Metrics from finite layers of separating functions

The input is a sequence of unordered finite sets of continuous unit-interval
coordinates. The distance uses their maxima, so it requires no ordering of a
layer. Compactness identifies the metric topology with the given topology.
-/

namespace MO107785.FiniteLayers

open scoped NNReal
open Set

noncomputable section

variable {X : Type*} [TopologicalSpace X]

abbrev Coordinates (X : Type*) [TopologicalSpace X] := ℕ → Finset C(X, Icc (0 : ℝ) 1)

def Separates (F : Coordinates X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ n, ∃ f ∈ F n, f x ≠ f y

def block (F : Coordinates X) (n : ℕ) (x y : X) : ℝ≥0 :=
  (F n).sup fun f => nndist (f x) (f y)

theorem block_le_one (F : Coordinates X) (n : ℕ) (x y : X) :
    block F n x y ≤ 1 := by
  apply Finset.sup_le
  intro f _
  change |(f x).val - (f y).val| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(f x).property.1,(f x).property.2,(f y).property.1,(f y).property.2]

theorem block_triangle (F : Coordinates X) (n : ℕ) (x y z : X) :
    block F n x z ≤ block F n x y + block F n y z := by
  apply Finset.sup_le
  intro f hf
  exact (nndist_triangle (f x) (f y) (f z)).trans
    (add_le_add (Finset.le_sup (f := fun g => nndist (g x) (g y)) hf)
      (Finset.le_sup (f := fun g => nndist (g y) (g z)) hf))

theorem continuous_block (F : Coordinates X) (n : ℕ) :
    Continuous (fun p : X × X => block F n p.1 p.2) := by
  apply Continuous.finset_sup_apply
  intro f _
  exact (f.continuous.comp continuous_fst).nndist (f.continuous.comp continuous_snd)

def weight (n : ℕ) : ℝ := (1/2 : ℝ)^n / 2

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_summable : Summable weight := summable_geometric_two.div_const 2

def contribution (F : Coordinates X) (n : ℕ) (x y : X) : ℝ :=
  weight n * block F n x y

theorem contribution_nonneg (F : Coordinates X) (n : ℕ) (x y : X) :
    0 ≤ contribution F n x y := mul_nonneg (weight_pos n).le (block F n x y).coe_nonneg

theorem contribution_le (F : Coordinates X) (n : ℕ) (x y : X) :
    contribution F n x y ≤ weight n := by
  simpa [contribution] using mul_le_mul_of_nonneg_left
    (show (block F n x y : ℝ) ≤ 1 by exact_mod_cast block_le_one F n x y) (weight_pos n).le

theorem contribution_summable (F : Coordinates X) (x y : X) :
    Summable (fun n => contribution F n x y) :=
  weight_summable.of_nonneg_of_le (fun n => contribution_nonneg F n x y)
    (fun n => contribution_le F n x y)

def distance (F : Coordinates X) (x y : X) : ℝ := ∑' n, contribution F n x y

theorem distance_self (F : Coordinates X) (x : X) : distance F x x = 0 := by
  have hz (n : ℕ) : block F n x x = 0 := by
    apply le_antisymm _ bot_le
    exact Finset.sup_le (by simp)
  simp [distance,contribution,hz]

theorem distance_comm (F : Coordinates X) (x y : X) : distance F x y = distance F y x := by
  simp only [distance,contribution,block,nndist_comm]

theorem distance_triangle (F : Coordinates X) (x y z : X) :
    distance F x z ≤ distance F x y + distance F y z := by
  unfold distance
  rw [← (contribution_summable F x y).tsum_add (contribution_summable F y z)]
  apply (contribution_summable F x z).tsum_le_tsum _ ((contribution_summable F x y).add
    (contribution_summable F y z))
  intro n
  simpa [contribution,mul_add] using mul_le_mul_of_nonneg_left
    (show (block F n x z : ℝ) ≤ (block F n x y : ℝ) + block F n y z by
      exact_mod_cast block_triangle F n x y z) (weight_pos n).le

theorem distance_pos (F : Coordinates X) (hs : Separates F) {x y : X} (h : x ≠ y) :
    0 < distance F x y := by
  obtain ⟨n,f,hf,hxy⟩ := hs x y h
  apply (contribution_summable F x y).tsum_pos (fun n => contribution_nonneg F n x y) n
  apply mul_pos (weight_pos n)
  have hpos : 0 < nndist (f x) (f y) :=
    pos_iff_ne_zero.mpr (fun hzero => hxy (eq_of_nndist_eq_zero hzero))
  have hblock : nndist (f x) (f y) ≤ block F n x y :=
    Finset.le_sup (f := fun g => nndist (g x) (g y)) hf
  exact_mod_cast hpos.trans_le hblock

theorem continuous_distance (F : Coordinates X) :
    Continuous (fun p : X × X => distance F p.1 p.2) := by
  apply continuous_tsum (u := weight)
  · intro n
    exact continuous_const.mul (NNReal.continuous_coe.comp (continuous_block F n))
  · exact weight_summable
  · intro n p
    simpa [Real.norm_eq_abs,abs_of_nonneg (contribution_nonneg F n p.1 p.2)] using
      contribution_le F n p.1 p.2

theorem distance_le_one (F : Coordinates X) (x y : X) : distance F x y ≤ 1 := by
  have bound := (contribution_summable F x y).tsum_le_tsum (fun n => contribution_le F n x y)
    weight_summable
  have hsum : (∑' n, weight n) = 1 := by
    unfold weight
    rw [tsum_div_const,tsum_geometric_two]
    norm_num
  exact bound.trans hsum.le

/-- A distinct type lets the original topology and the constructed metric
topology coexist in the continuity argument. -/
structure WithDistance (F : Coordinates X) where
  val : X

@[instance_reducible] def chosenMetric (F : Coordinates X) (hs : Separates F) : MetricSpace (WithDistance F) where
  dist x y := distance F x.val y.val
  dist_self x := distance_self F x.val
  dist_comm x y := distance_comm F x.val y.val
  dist_triangle x y z := distance_triangle F x.val y.val z.val
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    congr
    by_contra hne
    exact (distance_pos F hs hne).ne' h

/-- Compactness upgrades continuity of the identity into the metric topology
to a homeomorphism. In particular this construction also proves the original
topology is Hausdorff, without a separate separation axiom. -/
theorem topology_compatible [CompactSpace X] (F : Coordinates X) (hs : Separates F) :
    letI := chosenMetric F hs
    IsHomeomorph (WithDistance.mk (F := F)) := by
  let _ := chosenMetric F hs
  apply isHomeomorph_iff_continuous_bijective.mpr
  constructor
  · rw [continuous_iff_continuous_dist]
    exact continuous_distance F
  · exact ⟨fun _ _ h => congrArg WithDistance.val h, fun p => ⟨p.val,rfl⟩⟩

/-- The actual metric on X. Its topology is definitionally the input topology. -/
abbrev compatibleMetric [CompactSpace X] (F : Coordinates X) (hs : Separates F) :
    MetricSpace X :=
  letI := chosenMetric F hs
  (topology_compatible F hs).isEmbedding.comapMetricSpace WithDistance.mk

theorem open_iff [CompactSpace X] (F : Coordinates X) (hs : Separates F) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > (0 : ℝ), ∀ y, distance F x y < ε → y ∈ U := by
  let _ := compatibleMetric F hs
  rw [Metric.isOpen_iff]
  constructor <;> intro h x hx <;> obtain ⟨ε,hε,hU⟩ := h x hx
  · exact ⟨ε,hε, fun y hy => hU (Metric.mem_ball'.mpr hy)⟩
  · exact ⟨ε,hε, fun y hy => hU y (Metric.mem_ball'.mp hy)⟩

section Naturality

variable {Y : Type*} [TopologicalSpace Y]

/-- Transport each finite layer along a homeomorphism, preserving the whole layer. -/
def pullback (e : X ≃ₜ Y) (F : Coordinates Y) : Coordinates X := fun n =>
  (F n).map {
    toFun := fun f => f.comp ⟨e, e.continuous⟩
    inj' := by
      intro f g h
      apply ContinuousMap.ext
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact congrArg (fun k : C(X, Icc (0 : ℝ) 1) => k x) h }

theorem distance_pullback (e : X ≃ₜ Y) (F : Coordinates Y) (x y : X) :
    distance (pullback e F) x y = distance F (e x) (e y) := by
  simp only [distance,contribution,block,pullback,Finset.sup_map]
  rfl

end Naturality

section Sum

variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
variable (F : (i : ι) → Coordinates (Y i))

/-- A constant between different components avoids selecting basepoints. -/
def sumDistance : (Σ i, Y i) → (Σ i, Y i) → ℝ := by
  classical
  exact fun ⟨i,x⟩ ⟨j,y⟩ => if h : i = j then distance (F i) x (h.symm ▸ y) else 2

@[simp] theorem sumDistance_same (i : ι) (x y : Y i) :
    sumDistance F ⟨i,x⟩ ⟨i,y⟩ = distance (F i) x y := by simp [sumDistance]

@[simp] theorem sumDistance_ne {i j : ι} (h : i ≠ j) (x : Y i) (y : Y j) :
    sumDistance F ⟨i,x⟩ ⟨j,y⟩ = 2 := by simp [sumDistance,h]

theorem distance_nonneg (K : Coordinates X) (x y : X) : 0 ≤ distance K x y :=
  tsum_nonneg (fun n => contribution_nonneg K n x y)

theorem sumDistance_triangle (x y z : Σ i, Y i) :
    sumDistance F x z ≤ sumDistance F x y + sumDistance F y z := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik
    · simpa using distance_triangle (F i) x y z
    · simp [hik, distance_nonneg]
  · rcases eq_or_ne i k with rfl | hik
    · simp only [sumDistance_same,sumDistance_ne F hij,sumDistance_ne F hij.symm]
      linarith [distance_le_one (F i) x z]
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hij,distance_nonneg]
      · simp [hik,hij,hjk]

/-- The open sets of the sum metric are exactly the opens of the coproduct topology. -/
theorem sum_open_iff [∀ i, CompactSpace (Y i)] (hs : ∀ i, Separates (F i))
    (U : Set (Σ i, Y i)) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > (0 : ℝ), ∀ y, sumDistance F x y < ε → y ∈ U := by
  rw [isOpen_sigma_iff]
  constructor
  · rintro h ⟨i,x⟩ hx
    obtain ⟨ε,hε,hxε⟩ := (open_iff (F i) (hs i) _).1 (h i) x hx
    refine ⟨min ε 2,lt_min hε (by norm_num),?_⟩
    rintro ⟨j,y⟩ hy
    rcases eq_or_ne i j with rfl | hij
    · exact hxε y (by simpa using hy.trans_le (min_le_left _ _))
    · rw [sumDistance_ne F hij] at hy
      exact (lt_irrefl _ (hy.trans_le (min_le_right _ _))).elim
  · intro h i
    apply (open_iff (F i) (hs i) _).2
    intro x hx
    obtain ⟨ε,hε,hxε⟩ := h ⟨i,x⟩ hx
    exact ⟨ε,hε,fun y hy => hxε ⟨i,y⟩ (by simpa using hy)⟩

/-- The sum metric has its given topology and needs no choice of points or embeddings. -/
@[instance_reducible] def sumMetric [∀ i, CompactSpace (Y i)] (hs : ∀ i, Separates (F i)) :
    MetricSpace (Σ i, Y i) := by
  apply MetricSpace.ofDistTopology (sumDistance F) _ _ (sumDistance_triangle F) (sum_open_iff F hs)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases eq_or_ne i j with rfl | hij
    · have hd : distance (F i) x y = 0 := by simpa using h
      have he : x = y := by
        by_contra hne
        exact (distance_pos (F i) (hs i) hne).ne' hd
      rw [he]
    · simp [hij] at h
  · rintro ⟨i,x⟩
    simp [distance_self]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [distance_comm]
    · simp [hij,hij.symm]

end Sum

end

end MO107785.FiniteLayers
#print axioms MO107785.FiniteLayers.topology_compatible
#print axioms MO107785.FiniteLayers.sumMetric
#print axioms MO107785.FiniteLayers.distance_pullback
