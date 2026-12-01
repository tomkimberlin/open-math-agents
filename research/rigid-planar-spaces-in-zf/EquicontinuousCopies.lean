import Mathlib

/-!
For one metrized model, the bounded orbit supremum gives a homeomorphism-invariant
distance. When the full homeomorphism group is equicontinuous this distance is
compatible with the original topology. Its transport to any given copy has a unique
value independent of the homeomorphism used.
-/
namespace OMA.MO107785.Invariant

variable {X Y : Type*} [MetricSpace X]

private def capped (x y : X) : ℝ := min (dist x y) 1

private theorem capped_nonneg (x y : X) : 0 ≤ capped x y :=
  le_min dist_nonneg zero_le_one

private theorem capped_triangle (x y z : X) : capped x z ≤ capped x y + capped y z := by
  by_cases hxy : dist x y ≤ 1
  · by_cases hyz : dist y z ≤ 1
    · simpa only [capped, min_eq_left hxy, min_eq_left hyz] using
        (min_le_left (dist x z) 1).trans (dist_triangle x y z)
    · have h := capped_nonneg x y
      calc capped x z ≤ 1 := min_le_right _ _
           _ ≤ capped x y + capped y z := by simpa only [capped, min_eq_right (le_of_not_ge hyz), le_add_iff_nonneg_left] using h
  · have h := capped_nonneg y z
    calc capped x z ≤ 1 := min_le_right _ _
         _ ≤ capped x y + capped y z := by simpa only [capped, min_eq_right (le_of_not_ge hxy), le_add_iff_nonneg_right] using h

private def values (x y : X) : Set ℝ := Set.range fun h : X ≃ₜ X => capped (h x) (h y)

/-- Bounded orbit supremum of the initial metric. -/
noncomputable def envelope (x y : X) : ℝ := sSup (values x y)

private theorem member_le (h : X ≃ₜ X) (x y : X) : capped (h x) (h y) ≤ envelope x y := by
  apply le_csSup (s := values x y)
  · exact ⟨1, fun _ ⟨g, e⟩ => e ▸ min_le_right _ _⟩
  · exact ⟨h, rfl⟩

private theorem envelope_le {x y : X} {a : ℝ} (ha : ∀ h : X ≃ₜ X, capped (h x) (h y) ≤ a) :
    envelope x y ≤ a :=
  csSup_le ⟨_, Homeomorph.refl X, rfl⟩ fun _ ⟨h, e⟩ => e ▸ ha h

private theorem capped_le_envelope (x y : X) : capped x y ≤ envelope x y :=
  member_le (Homeomorph.refl X) x y

theorem envelope_le_one (x y : X) : envelope x y ≤ 1 := envelope_le fun _ => min_le_right _ _

theorem envelope_self (x : X) : envelope x x = 0 :=
  le_antisymm (envelope_le fun h => by simp [capped])
    ((capped_nonneg x x).trans (capped_le_envelope x x))

private theorem envelope_comm_le (x y : X) : envelope x y ≤ envelope y x :=
  envelope_le fun h => by simpa only [capped, dist_comm (h y) (h x)] using member_le h y x

theorem envelope_comm (x y : X) : envelope x y = envelope y x :=
  le_antisymm (envelope_comm_le x y) (envelope_comm_le y x)

theorem envelope_triangle (x y z : X) : envelope x z ≤ envelope x y + envelope y z :=
  envelope_le fun h => (capped_triangle (h x) (h y) (h z)).trans
    (add_le_add (member_le h x y) (member_le h y z))

theorem envelope_separates (x y : X) (h : envelope x y = 0) : x = y := by
  have hd := capped_le_envelope x y
  rw [h, capped, min_le_iff] at hd
  exact dist_eq_zero.mp (le_antisymm (hd.resolve_right (by norm_num)) dist_nonneg)

private theorem envelope_map_le (h : X ≃ₜ X) (x y : X) :
    envelope (h x) (h y) ≤ envelope x y :=
  envelope_le fun g => member_le (h.trans g) x y

theorem envelope_map (h : X ≃ₜ X) (x y : X) : envelope (h x) (h y) = envelope x y :=
  le_antisymm (envelope_map_le h x y) (by simpa using envelope_map_le h.symm (h x) (h y))

abbrev EquicontinuousHomeomorphisms (X : Type*) [MetricSpace X] :=
  Equicontinuous (fun h : X ≃ₜ X => (h : X → X))

theorem envelope_topology (he : EquicontinuousHomeomorphisms X) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, envelope x y < ε → y ∈ s := by
  rw [Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨r, hr, hrsub⟩ := hs x hx
    refine ⟨min r 1, lt_min hr zero_lt_one, fun y hy => hrsub ?_⟩
    have hc := (capped_le_envelope x y).trans_lt hy
    have hd : dist x y < 1 :=
      (min_lt_iff.mp (hc.trans_le (min_le_right _ _))).resolve_right (lt_irrefl _)
    rw [capped, min_eq_left hd.le] at hc
    simpa only [Metric.mem_ball, dist_comm y x] using hc.trans_le (min_le_left _ _)
  · intro hs x hx
    obtain ⟨r, hr, hrsub⟩ := hs x hx
    obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (he x) (r / 2) (by positivity)
    refine ⟨δ, hδ, fun y hy => hrsub y ?_⟩
    exact (envelope_le fun h => (min_le_left _ _).trans (hd y hy h).le).trans_lt (by linarith)

@[instance_reducible] noncomputable def invariantMetric (he : EquicontinuousHomeomorphisms X) : MetricSpace X :=
  MetricSpace.ofDistTopology envelope envelope_self envelope_comm envelope_triangle
    (envelope_topology he) envelope_separates

theorem invariantMetric_compatible (he : EquicontinuousHomeomorphisms X) :
    (invariantMetric he).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

/-- On a compact source, equicontinuity follows from any compatible model on
which every homeomorphism is an isometry. -/
theorem equicontinuous_of_compact_invariant_model [CompactSpace X]
    {Z : Type*} [MetricSpace Z] (e : X ≃ₜ Z)
    (hi : ∀ h : Z ≃ₜ Z, Isometry (h : Z → Z)) : EquicontinuousHomeomorphisms X := by
  have : CompactSpace Z := e.compactSpace
  have f := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous)
  have g := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous)
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hback⟩ := g ε hε
  obtain ⟨δ, hδ, hfwd⟩ := f r hr
  refine ⟨δ, hδ, fun y hy h => ?_⟩
  have hc := (hi (e.symm.trans (h.trans e))).dist_eq (e x) (e y)
  have hsmall : dist (e (h x)) (e (h y)) < r := by
    simpa only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using
      hc.trans_lt (hfwd (by simpa only [dist_comm y x] using hy))
  simpa using hback hsmall

/-- Equicontinuity is automatic on a rigid model. -/
theorem equicontinuous_of_rigid (hr : ∀ h : X ≃ₜ X, h = Homeomorph.refl X) :
    EquicontinuousHomeomorphisms X := by
  intro x
  refine Metric.equicontinuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun y hy h => ?_⟩
  rw [hr h]
  change dist x y < ε
  rwa [dist_comm]

variable [TopologicalSpace Y]

/-- Common metric value on a copy, expressed without selecting a homeomorphism. -/
noncomputable def copyDistance (X : Type*) [MetricSpace X] (y z : Y) : ℝ :=
  sSup (Set.range fun e : Y ≃ₜ X => envelope (e y) (e z))

theorem copyDistance_eq (e : Y ≃ₜ X) (y z : Y) :
    copyDistance X y z = envelope (e y) (e z) := by
  have h (f : Y ≃ₜ X) : envelope (f y) (f z) = envelope (e y) (e z) := by
    simpa using envelope_map (e.symm.trans f) (e y) (e z)
  have hr : Set.range (fun f : Y ≃ₜ X => envelope (f y) (f z)) = {envelope (e y) (e z)} := by
    ext t
    constructor
    · rintro ⟨f, rfl⟩
      exact h f
    · rintro rfl
      exact ⟨e, rfl⟩
  simp [copyDistance, hr]

theorem copy_topology (he : EquicontinuousHomeomorphisms X) (e : Y ≃ₜ X) (s : Set Y) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, copyDistance X x y < ε → y ∈ s := by
  rw [← e.isOpen_image, envelope_topology he]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hmem⟩ := h (e x) ⟨x, hx, rfl⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    obtain ⟨y', hy', heq⟩ := hmem (e y) (by rwa [← copyDistance_eq e])
    exact e.injective heq ▸ hy'
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hmem⟩ := h x hx
    refine ⟨r, hr, fun y hy => ⟨e.symm y, hmem _ ?_, e.apply_symm_apply y⟩⟩
    simpa only [copyDistance_eq e, e.apply_symm_apply] using hy

/-- The witness that a copy is homeomorphic to the model is used only to prove
the metric axioms and topology; its points' distances are given by the displayed formula. -/
@[instance_reducible] noncomputable def copyMetric (he : EquicontinuousHomeomorphisms X)
    (hc : Nonempty (Y ≃ₜ X)) : MetricSpace Y :=
  MetricSpace.ofDistTopology (copyDistance X)
    (fun x => hc.elim fun e => by rw [copyDistance_eq e, envelope_self])
    (fun x y => hc.elim fun e => by simp only [copyDistance_eq e, envelope_comm (e x) (e y)])
    (fun x y z => hc.elim fun e => by simpa only [copyDistance_eq e] using envelope_triangle (e x) (e y) (e z))
    (fun s => hc.elim fun e => copy_topology he e s)
    (fun x y h => hc.elim fun e => e.injective <|
      envelope_separates _ _ (by rwa [← copyDistance_eq e]))

theorem copyMetric_compatible (he : EquicontinuousHomeomorphisms X)
    (hc : Nonempty (Y ≃ₜ X)) :
    (copyMetric he hc).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Y) := rfl

end OMA.MO107785.Invariant

/-!
A family of topological copies of a *single* equicontinuous metric model has a
compatible metric on its disjoint sum. The distance in different components is 1.
Existence of a homeomorphism to the model is a proposition for each component;
a simultaneous family of such homeomorphisms is not needed.
-/
namespace OMA.MO107785.Invariant

variable {ι : Type*} {E : ι → Type*}

section BoundedSum
variable [∀ i, MetricSpace (E i)]

open Classical in
private noncomputable def sumDist (u v : Σ i, E i) : ℝ :=
  if h : u.1 = v.1 then dist (h ▸ u.2) v.2 else 1

@[simp] private theorem sumDist_same (i : ι) (x y : E i) :
    sumDist ⟨i, x⟩ ⟨i, y⟩ = dist x y := by simp [sumDist]

private theorem sumDist_ne {i j : ι} (h : i ≠ j) (x : E i) (y : E j) :
    sumDist ⟨i, x⟩ ⟨j, y⟩ = 1 := by simp [sumDist, h]

private theorem sum_triangle (hb : ∀ i (x y : E i), dist x y ≤ 1) (u v w : Σ i, E i) :
    sumDist u w ≤ sumDist u v + sumDist v w := by
  rcases u with ⟨i, x⟩
  rcases v with ⟨j, y⟩
  rcases w with ⟨k, z⟩
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik
    · simpa only [sumDist_same] using dist_triangle x y z
    · simp [sumDist_ne hik, dist_nonneg]
  · rcases eq_or_ne i k with rfl | hik
    · simp only [sumDist_same, sumDist_ne hij, sumDist_ne hij.symm]
      linarith [hb i x z]
    · rcases eq_or_ne j k with rfl | hjk
      · simp [sumDist_ne hij, dist_nonneg]
      · simp [sumDist_ne hik, sumDist_ne hij, sumDist_ne hjk]

private theorem sum_topology (s : Set (Σ i, E i)) :
    IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, sumDist u v < ε → v ∈ s := by
  rw [isOpen_sigma_iff]
  constructor
  · rintro h ⟨i, x⟩ hx
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (h i) x hx
    refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
    rintro ⟨j, y⟩ hy
    rcases eq_or_ne i j with rfl | hij
    · apply hs
      simpa only [Metric.mem_ball, dist_comm y x, sumDist_same] using hy.trans_le (min_le_left _ _)
    · rw [sumDist_ne hij] at hy
      exact (lt_irrefl _ (hy.trans_le (min_le_right _ _))).elim
  · intro h i
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hs⟩ := h ⟨i, x⟩ hx
    refine ⟨r, hr, fun y hy => hs ⟨i, y⟩ ?_⟩
    simpa only [Metric.mem_ball, dist_comm y x, sumDist_same] using hy

/-- A compatible metric on the disjoint sum of a supplied family of bounded metrics. -/
@[instance_reducible] noncomputable def boundedSumMetric (hb : ∀ i (x y : E i), dist x y ≤ 1) :
    MetricSpace (Σ i, E i) := by
  refine MetricSpace.ofDistTopology sumDist ?_ ?_ (sum_triangle hb) sum_topology ?_
  · rintro ⟨i, x⟩
    simp
  · rintro ⟨i, x⟩ ⟨j, y⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [dist_comm]
    · simp [sumDist_ne hij, sumDist_ne hij.symm]
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    rcases eq_or_ne i j with rfl | hij
    · simpa only [sumDist_same, dist_eq_zero, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
    · simp [sumDist_ne hij] at h
end BoundedSum

variable {X : Type*} [MetricSpace X] [∀ i, TopologicalSpace (E i)]

/-- The component metrics, and therefore the sum metric, are obtained without
selecting a family of homeomorphisms to the fixed metric model. -/
@[instance_reducible] noncomputable def copiesSumMetric (he : EquicontinuousHomeomorphisms X)
    (hc : ∀ i, Nonempty (E i ≃ₜ X)) : MetricSpace (Σ i, E i) := by
  letI : ∀ i, MetricSpace (E i) := fun i => copyMetric he (hc i)
  apply boundedSumMetric
  intro i x y
  change copyDistance X x y ≤ 1
  exact (hc i).elim fun e => by rw [copyDistance_eq e]; exact envelope_le_one _ _

theorem copiesSumMetric_compatible (he : EquicontinuousHomeomorphisms X)
    (hc : ∀ i, Nonempty (E i ≃ₜ X)) :
    (copiesSumMetric he hc).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Σ i, E i)) := rfl

end OMA.MO107785.Invariant
