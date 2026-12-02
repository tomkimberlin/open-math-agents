import BendPrime

/-! On the finite tropical affine line, ordinary Zariski topology pulls back
along the bend-prime map to the cofinite topology. Mikhalkin's draft *Tropical
Geometry*, chapter 2, Proposition 2.22, gives the usual topology for the tropical
spectrum of the free tropical algebra. -/

open Polynomial Set Tropical
open scoped Topology

namespace MO72613.Bend

private theorem exists_coord {z : T} (hz : z ≠ 0) : ∃ r : ℝ, z = finitePoint r := by
  have hu : untrop z ≠ ⊤ := fun h => hz (untrop_injective (h.trans untrop_zero.symm))
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hu
  exact ⟨r, untrop_injective hr.symm⟩

private noncomputable def coord (z : T) : ℝ :=
  if h : z = 0 then 0 else Classical.choose (exists_coord h)

private theorem finite_coord {z : T} (hz : z ≠ 0) : z = finitePoint (coord z) := by
  simp only [coord, dif_neg hz]
  exact Classical.choose_spec (exists_coord hz)

private theorem point_injective : Function.Injective finitePoint := by
  intro x y h
  exact WithTop.coe_injective (α := ℝᵒᵈ) (congrArg untrop h)

private theorem finite_mul (x y : ℝ) : finitePoint x * finitePoint y = finitePoint (x+y) := rfl

private theorem finite_pow (x : ℝ) (k : ℕ) : finitePoint x ^ k = finitePoint (k*x) := by
  induction k with
  | zero => simp; rfl
  | succ k ih => rw [pow_succ, ih, finite_mul]; congr 1; push_cast; ring

private theorem coeff_weight {p : P} {i : ℕ} (hi : i ∈ p.support) (r : ℝ) :
    weight (finitePoint r) p i = finitePoint (coord (p.coeff i) + i*r) := by
  calc
    _ = finitePoint (coord (p.coeff i)) * (finitePoint r)^i :=
      congrArg (fun c : T => c * (finitePoint r)^i) (finite_coord (Polynomial.mem_support_iff.mp hi))
    _ = _ := by rw [finite_pow, finite_mul]

/-- A nonzero polynomial has finitely many finite bend points. A pair of
distinct exponents i,j yields at most one possible equality of affine weights. -/
theorem finite_bend_locus (p : P) (hp : p ≠ 0) :
    {r : ℝ | p ∈ (finiteBendPrime r).asIdeal}.Finite := by
  classical
  let root (k : ℕ × ℕ) : ℝ :=
    (coord (p.coeff k.2) - coord (p.coeff k.1)) / ((k.1 : ℝ) - k.2)
  apply (((p.support ×ˢ p.support).image root).finite_toSet).subset
  intro r hr
  rcases (mem_iff_two_maximizers (Tropical.trop_coe_ne_zero _) _).mp hr with h0 | ⟨i,hi,j,hj,hij,h1,h2⟩
  · exact (hp h0).elim
  refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,?_⟩
  have eq : weight (finitePoint r) p i = weight (finitePoint r) p j := h1.trans h2.symm
  rw [coeff_weight hi, coeff_weight hj] at eq
  have hh := point_injective eq
  have hn : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  apply (div_eq_iff hn).mpr
  linarith

noncomputable abbrev bendTopology : TopologicalSpace ℝ :=
  TopologicalSpace.induced finiteBendPrime inferInstance

private theorem singleton_closed (r : ℝ) : IsClosed[bendTopology] ({r} : Set ℝ) := by
  apply isClosed_induced_iff.mpr
  let p := (C (finitePoint r) + X : P)
  refine ⟨PrimeSpectrum.zeroLocus {p},PrimeSpectrum.isClosed_zeroLocus _,?_⟩
  ext s
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    SetLike.mem_coe, Set.mem_singleton_iff]
  exact (linear_mem_iff (a := finitePoint s) (Tropical.trop_coe_ne_zero _) _).trans point_injective.eq_iff

theorem closed_bend_iff (s : Set ℝ) :
    IsClosed[bendTopology] s ↔ s = Set.univ ∨ s.Finite := by
  constructor
  · intro h
    obtain ⟨Z,hZ,rfl⟩ := isClosed_induced_iff.mp h
    obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hZ
    by_cases hI : I = ⊥
    · left; simp [hI]
    obtain ⟨p,hp,hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    right
    exact (finite_bend_locus p hp0).subset (fun _ hr => hr hp)
  · let : TopologicalSpace ℝ := bendTopology
    rintro (rfl | hs)
    · exact isClosed_univ
    induction s, hs using Set.Finite.induction_on with
    | empty => exact isClosed_empty
    | @insert x s _ _ ih =>
      rw [← Set.singleton_union]
      exact (singleton_closed x).union ih

/-- The pullback along the injective map to the ordinary ideal spectrum is
exactly Mathlib's cofinite topology. -/
theorem bendTopology_eq_cofinite : bendTopology = TopologicalSpace.cofinite := by
  apply TopologicalSpace.ext_isClosed
  intro s
  rw [closed_bend_iff, ← @isOpen_compl_iff _ s TopologicalSpace.cofinite]
  change (s = Set.univ ∨ s.Finite) ↔ (sᶜ.Nonempty → sᶜᶜ.Finite)
  rw [compl_compl]
  by_cases hs : s = univ
  · simp [hs]
  · have hn : sᶜ.Nonempty := Set.ssubset_univ_iff_nonempty_compl.mp (lt_of_le_of_ne (Set.subset_univ _) hs)
    simp [hs,hn]

/-- The ray [0, ∞) witnesses strict failure of equality with the usual topology. -/
theorem bendTopology_ne_usual : bendTopology ≠ (inferInstance : TopologicalSpace ℝ) := by
  intro heq
  have h : IsClosed[bendTopology] (Set.Ici (0 : ℝ)) := heq ▸ isClosed_Ici
  rcases (closed_bend_iff _).mp h with hu | hf
  · have hh : (-1 : ℝ) ∈ Set.Ici 0 := by rw [hu]; exact Set.mem_univ _
    norm_num at hh
  · exact Set.Ici_infinite (0 : ℝ) hf

theorem continuous_finiteBendPrime : Continuous finiteBendPrime := by
  apply continuous_iff_isClosed.mpr
  intro Z hZ
  have h : IsClosed[bendTopology] (finiteBendPrime ⁻¹' Z) := isClosed_induced_iff.mpr ⟨Z,hZ,rfl⟩
  rcases (closed_bend_iff _).mp h with hu | hf
  · rw [hu]; exact isClosed_univ
  · exact hf.isClosed

theorem not_embedding_finiteBendPrime : ¬ Topology.IsEmbedding finiteBendPrime :=
  fun h => bendTopology_ne_usual h.eq_induced.symm

end MO72613.Bend

#print axioms MO72613.Bend.finite_bend_locus
#print axioms MO72613.Bend.closed_bend_iff
#print axioms MO72613.Bend.bendTopology_eq_cofinite
#print axioms MO72613.Bend.bendTopology_ne_usual

#print axioms MO72613.Bend.continuous_finiteBendPrime
#print axioms MO72613.Bend.not_embedding_finiteBendPrime
