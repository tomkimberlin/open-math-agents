import Mathlib
import FormalConjecturesForMathlib.LinearAlgebra.QuadraticForm.UInvariant

/-!
# Even Clifford algebras at u-invariant fifteen

For a field of characteristic different from two, `UInvariantCriterion.fifteen_iff`
characterizes maximal anisotropic dimension 15 by existence of an anisotropic 15-form
and universality of every such form. The subsequent theorems assume this maximal
dimension. They place a necessary condition on any prospective example of the open
field-existence question.

`UInvariantFifteen.normalForm` gives an orthogonal basis of a 15-form in which its
first coefficient is the signed determinant in a chosen original basis. For the
remaining fourteen coefficients the negative of their product is a nonzero square.
The signs follow from 15·14/2 = 105 and 14·13/2 = 91. The orthogonal-complement and
determinant arguments adapt @Dugongue's seven-dimensional exclusion.
[Original proof, PR 1833](https://github.com/lefttosolve2/open-math-agents/pull/1833)

`UInvariantFifteen.evenCliffordZeroDivisors` constructs two nonzero elements whose
product vanishes in the even Clifford algebra. Their construction uses the product
of the fourteen complementary basis vectors and its square.

## Classical consequence for the Schur index

The numerical bound follows from standard central simple algebra theory. The even
Clifford algebra of a nonsingular 15-form is central simple and has dimension 2¹⁴,
hence degree 128. Write it as a matrix algebra Mₖ(D) over a division algebra.
The Lean theorem supplies zero divisors, so k > 1. The equality
128 = k · ind(D) implies that the Schur index divides 64. Elman–Karpenko–Merkurjev
give the dimension formula in §11, central simplicity in Proposition 11.6(2), and
the relation between matrix size, index, and degree in Appendix §98.C.
[The Algebraic and Geometric Theory of Quadratic Forms](https://sites.ualberta.ca/~karpenko/publ/Kniga.pdf)
-/

namespace UInvariantCriterion

open QuadraticForm QuadraticMap

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- Restriction to a coordinate hyperplane preserves anisotropy. -/
private theorem pred_mem {n : ℕ} (h : n + 1 ∈ anisotropicDims F) : n ∈ anisotropicDims F := by
  obtain ⟨Q,hQ⟩ := mem_anisotropicDims_iff.mp h
  let incl : (Fin n → F) →ₗ[F] (Fin (n+1) → F) := (0 : (Fin n → F) →ₗ[F] F).vecCons LinearMap.id
  refine mem_anisotropicDims_iff.mpr ⟨Q.comp incl,?_⟩
  intro v hv
  have zero := hQ (incl v) hv
  exact funext fun i => congr_fun zero i.succ

theorem anisotropicDims_downward {m n : ℕ} (h : n ∈ anisotropicDims F) (hmn : m ≤ n) :
    m ∈ anisotropicDims F := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (pred_mem h)

/-- An isotropic vector for ⟨−a⟩ ⊥ Q gives a representation of a by Q. -/
theorem represents_of_succ_not_mem {n : ℕ} (absent : n + 1 ∉ anisotropicDims F)
    (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Anisotropic) (a : F) :
    ∃ x, Q x = a := by
  let head : QuadraticForm F F := (-a) • (QuadraticMap.sq (R := F))
  let split := (Fin.consLinearEquiv F (fun _ : Fin (n+1) => F)).symm
  let ext := (head.prod Q).comp split.toLinearMap
  have hx : ¬ext.Anisotropic := fun h => absent (mem_anisotropicDims_iff.mpr ⟨ext,h⟩)
  obtain ⟨v,hn,hv⟩ := ext.not_anisotropic_iff_exists.mp hx
  change (-a) * (v 0 * v 0) + Q (Fin.tail v) = 0 at hv
  have hv0 : v 0 ≠ 0 := by
    intro zero
    have vt : Fin.tail v = 0 := hQ _ (by simpa [zero] using hv)
    apply hn
    funext i
    exact Fin.cases zero (fun j => congr_fun vt j) i
  refine ⟨(v 0)⁻¹ • Fin.tail v,?_⟩
  rw [Q.map_smul,smul_eq_mul]
  field_simp
  linear_combination hv

/-- If every anisotropic n-form is universal, no (n+1)-dimensional anisotropic
form exists: in a diagonal basis its n-dimensional tail represents minus its head. -/
theorem succ_not_mem_of_represents {n : ℕ}
    (universal : ∀ Q : QuadraticForm F (Fin n → F), Q.Anisotropic →
      ∀ a : F, a ≠ 0 → ∃ x, Q x = a) : n + 1 ∉ anisotropicDims F := by
  intro mem
  obtain ⟨Q,hQ⟩ := mem_anisotropicDims_iff.mp mem
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w,⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (weightedSumSquares F w).Anisotropic := by
    intro v hv
    have eq : Q (e.symm v) = 0 := by
      rw [← e.map_app (e.symm v)]
      simpa using hv
    simpa using hQ _ eq
  have dim : Module.finrank F (Fin (n+1) → F) = n+1 := by simp
  generalize Module.finrank F (Fin (n+1) → F) = N at w hW dim
  subst N
  let T := weightedSumSquares F (fun j : Fin n => w j.succ)
  have cons_eval (z : F) (v : Fin n → F) :
      weightedSumSquares F w (Fin.cons z v) = w 0 * (z * z) + T v := by
    simp [T,weightedSumSquares_apply,Fin.sum_univ_succ,smul_eq_mul]
  have tail_aniso : T.Anisotropic := by
    intro v hv
    have eq := hW (Fin.cons 0 v) (by rw [cons_eval,hv]; simp)
    exact funext fun j => by simpa using congr_fun eq j.succ
  obtain ⟨v,hv⟩ : ∃ v, T v = -(w 0) := by
    by_cases hz : w 0 = 0
    · exact ⟨0,by simp [hz]⟩
    · exact universal T tail_aniso _ (neg_ne_zero.mpr hz)
  have eq := hW (Fin.cons 1 v) (by rw [cons_eval,hv]; ring)
  have bad := congr_fun eq 0
  simp at bad

/-- At the greatest anisotropic dimension, every anisotropic form is surjective. -/
theorem represents_of_isGreatest {n : ℕ} (h : IsGreatest (anisotropicDims F) n)
    (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Anisotropic) (a : F) : ∃ x, Q x = a :=
  represents_of_succ_not_mem (fun mem => (Nat.not_succ_le_self n) (h.2 mem)) Q hQ a

theorem succ_not_mem_iff {n : ℕ} :
    n + 1 ∉ anisotropicDims F ↔
      ∀ Q : QuadraticForm F (Fin n → F), Q.Anisotropic → ∀ a : F, a ≠ 0 → ∃ x, Q x = a :=
  ⟨fun absent Q hQ a _ => represents_of_succ_not_mem absent Q hQ a, succ_not_mem_of_represents⟩

theorem isGreatest_iff {n : ℕ} :
    IsGreatest (anisotropicDims F) n ↔
      (∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic) ∧
      ∀ Q : QuadraticForm F (Fin n → F), Q.Anisotropic → ∀ a : F, a ≠ 0 → ∃ x, Q x = a := by
  constructor
  · rintro ⟨mem,upper⟩
    refine ⟨mem_anisotropicDims_iff.mp mem,?_⟩
    exact fun Q h a _ => represents_of_isGreatest ⟨mem,upper⟩ Q h a
  · rintro ⟨mem,rep⟩
    refine ⟨mem_anisotropicDims_iff.mpr mem,?_⟩
    intro m hm
    by_contra! large
    exact succ_not_mem_of_represents rep (anisotropicDims_downward hm large)

/-- The fixed-field criterion for the open value fifteen. -/
theorem fifteen_iff :
    IsGreatest (anisotropicDims F) 15 ↔
      (∃ Q : QuadraticForm F (Fin 15 → F), Q.Anisotropic) ∧
      ∀ Q : QuadraticForm F (Fin 15 → F), Q.Anisotropic → ∀ a : F, a ≠ 0 → ∃ x, Q x = a :=
  isGreatest_iff

end UInvariantCriterion

namespace UInvariantFifteen

open QuadraticForm QuadraticMap

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- Every diagonal anisotropic form of maximal dimension fifteen admits an orthogonal
basis beginning in its signed discriminant. The signed discriminant of the
fourteen-dimensional complementary form is a nonzero square. -/
theorem signedComplement (h : IsGreatest (anisotropicDims F) 15)
    (w : Fin 15 → F) (hQ0 : (weightedSumSquares F w).Anisotropic) :
    ∃ p : Fin 14 → F, ∃ c : F, c ≠ 0 ∧ -(∏ i, p i) = c ^ 2 ∧
      ∃ e : (Fin 15 → F) ≃ₗ[F] (Fin 15 → F), ∀ x,
        weightedSumSquares F w (e x) =
          weightedSumSquares F (Fin.cons (-(∏ i, w i)) p) x := by
  classical
  let _ := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  have hw (i : Fin 15) : w i ≠ 0 := by
    intro hi
    have h0 : weightedSumSquares F w (Pi.single i (1 : F)) = 0 := by
      simp [weightedSumSquares_apply, Pi.single_apply, hi]
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun (hQ0 _ h0) i)
  set d : F := ∏ i, w i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw i
  obtain ⟨v₀, hv₀⟩ := UInvariantCriterion.represents_of_isGreatest
    h (weightedSumSquares F w) hQ0 (-d)
  let φ : (Fin 15 → F) →ₗ[F] F :=
    { toFun := fun x => ∑ i : Fin 15, w i * v₀ i * x i
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hφv₀ : φ v₀ = -d := by
    have : φ v₀ = weightedSumSquares F w v₀ := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hv₀]
  have hφ_surj : Function.Surjective φ := by
    intro c
    refine ⟨(c / (-d)) • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, hφv₀, div_mul_cancel₀ _ (neg_ne_zero.mpr hd)]
  let W : Submodule F (Fin 15 → F) := LinearMap.ker φ
  have hW_rank : Module.finrank F W = 14 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    have hr : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    rw [hr, finrank_top, Module.finrank_self] at h
    have h7 : Module.finrank F (Fin 15 → F) = 15 := by simp
    rw [h7] at h
    change 1 + Module.finrank F W = 15 at h
    omega
  have hQ_orth : ∀ t : F, ∀ y ∈ W,
      weightedSumSquares F w (t • v₀ + y) = (-d) * t ^ 2 + weightedSumSquares F w y := by
    intro t y hy
    have hcross : ∑ i : Fin 15, w i * v₀ i * y i = 0 := LinearMap.mem_ker.mp hy
    have hsum : weightedSumSquares F w (t • v₀ + y) =
        t ^ 2 * weightedSumSquares F w v₀ +
        2 * t * (∑ i : Fin 15, w i * v₀ i * y i) +
        weightedSumSquares F w y := by
      simp only [weightedSumSquares_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hv₀, hcross]; ring
  let Q_W : QuadraticForm F W := (weightedSumSquares F w).comp W.subtype
  obtain ⟨p, ⟨eW⟩⟩ := Q_W.equivalent_weightedSumSquares
  generalize Module.finrank F W = mW at p eW hW_rank
  subst hW_rank
  let E : (Fin 15 → F) →ₗ[F] (Fin 15 → F) :=
    { toFun := fun x => (x 0) • v₀ + W.subtype (eW.symm (fun j : Fin 14 => x j.succ))
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul]
        have : (fun j : Fin 14 => x j.succ + y j.succ) =
            (fun j : Fin 14 => x j.succ) + (fun j : Fin 14 => y j.succ) := rfl
        rw [this, map_add, map_add]; abel
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        have : (fun j : Fin 14 => a * x j.succ) = a • (fun j : Fin 14 => x j.succ) := rfl
        rw [this, map_smul, map_smul] }
  let w₂ : Fin 15 → F := Fin.cons (-d) p
  have hQE : ∀ x : Fin 15 → F, weightedSumSquares F w (E x) = weightedSumSquares F w₂ x := by
    intro x
    have hmem : W.subtype (eW.symm (fun j : Fin 14 => x j.succ)) ∈ W :=
      (eW.symm (fun j : Fin 14 => x j.succ)).2
    have h1 := hQ_orth (x 0) _ hmem
    have h2 : weightedSumSquares F w (W.subtype (eW.symm (fun j : Fin 14 => x j.succ))) =
        weightedSumSquares F p (fun j : Fin 14 => x j.succ) := by
      change Q_W (eW.symm (fun j : Fin 14 => x j.succ)) = _
      exact eW.symm.map_app _
    have hw2_0 : w₂ 0 = -d := rfl
    have hw2_succ : ∀ j : Fin 14, w₂ j.succ = p j := fun _ => rfl
    rw [show E x = (x 0) • v₀ + W.subtype (eW.symm (fun j : Fin 14 => x j.succ)) from rfl, h1, h2]
    simp only [weightedSumSquares_apply, Fin.sum_univ_succ, smul_eq_mul, hw2_0, hw2_succ]
    ring
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : W.subtype (eW.symm (fun j : Fin 14 => x j.succ)) ∈ W :=
      (eW.symm (fun j : Fin 14 => x j.succ)).2
    have hφx : φ (E x) = (-d) * x 0 := by
      change φ ((x 0) • v₀ + W.subtype (eW.symm (fun j : Fin 14 => x j.succ))) = _
      rw [map_add, map_smul, smul_eq_mul, hφv₀, LinearMap.mem_ker.mp hmem, add_zero]
      ring
    rw [hx, map_zero] at hφx
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hφx.symm).resolve_left (neg_ne_zero.mpr hd)
    have hwy : W.subtype (eW.symm (fun j : Fin 14 => x j.succ)) = 0 := by
      have : E x = (x 0) • v₀ + W.subtype (eW.symm (fun j : Fin 14 => x j.succ)) := rfl
      rw [hx0, zero_smul, zero_add] at this
      exact this.symm.trans hx
    have heW0 : eW.symm (fun j : Fin 14 => x j.succ) = 0 := Subtype.ext hwy
    have hxrest : (fun j : Fin 14 => x j.succ) = 0 := by
      have := congrArg eW heW0
      simpa using this
    funext i
    refine Fin.cases hx0 (fun j => congr_fun hxrest j) i
  have hE_bij : Function.Bijective E :=
    ⟨hE_inj, LinearMap.injective_iff_surjective.mp hE_inj⟩
  let eE : (Fin 15 → F) ≃ₗ[F] (Fin 15 → F) := LinearEquiv.ofBijective E hE_bij
  let M : Matrix (Fin 15) (Fin 15) F := LinearMap.toMatrix' E
  have hc₀ : M.det ≠ 0 := by
    have hM_mul : M * LinearMap.toMatrix' (eE.symm : (Fin 15 → F) →ₗ[F] (Fin 15 → F)) = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : E.comp (eE.symm : (Fin 15 → F) →ₗ[F] (Fin 15 → F)) = LinearMap.id :=
        LinearMap.ext fun x => eE.apply_symm_apply x
      rw [show E * (eE.symm : (Fin 15 → F) →ₗ[F] (Fin 15 → F)) = LinearMap.id from hcomp,
        LinearMap.toMatrix'_id]
    have hdet_mul := congrArg Matrix.det hM_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact left_ne_zero_of_mul_eq_one hdet_mul
  have hgram : M.transpose * Matrix.diagonal w * M = Matrix.diagonal w₂ := by
    have hpol : ∀ x y : Fin 15 → F,
        ∑ k : Fin 15, w k * E x k * E y k = ∑ k : Fin 15, w₂ k * x k * y k := by
      intro x y
      have hxy := hQE (x + y)
      have hx := hQE x
      have hy := hQE y
      have hdiff : weightedSumSquares F w (E (x + y)) -
          weightedSumSquares F w (E x) - weightedSumSquares F w (E y) =
          weightedSumSquares F w₂ (x + y) - weightedSumSquares F w₂ x -
          weightedSumSquares F w₂ y := by rw [hxy, hx, hy]
      have hL : weightedSumSquares F w (E (x + y)) -
          weightedSumSquares F w (E x) - weightedSumSquares F w (E y) =
          2 * ∑ k : Fin 15, w k * E x k * E y k := by
        rw [map_add]
        simp only [weightedSumSquares_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hR : weightedSumSquares F w₂ (x + y) -
          weightedSumSquares F w₂ x - weightedSumSquares F w₂ y =
          2 * ∑ k : Fin 15, w₂ k * x k * y k := by
        simp only [weightedSumSquares_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, hR] at hdiff
      exact mul_left_cancel₀ (NeZero.ne (2 : F)) hdiff
    ext i j
    have hij := hpol (Pi.single i (1 : F)) (Pi.single j (1 : F))
    have hM_col : ∀ a k : Fin 15, E (Pi.single a (1 : F)) k = M k a := by
      intro a k
      simp [M, LinearMap.toMatrix'_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hL' : (∑ x : Fin 15, (∑ x_1 : Fin 15, M x_1 i *
        (if x_1 = x then w x_1 else 0)) * M x j) =
        ∑ k : Fin 15, w k * E (Pi.single i (1 : F)) k * E (Pi.single j (1 : F)) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (fun hk => absurd (Finset.mem_univ k) hk)]
      simp only [ite_true, hM_col i k, hM_col j k]; ring
    have hR' : (if i = j then w₂ i else 0) =
        ∑ k : Fin 15, w₂ k * (Pi.single i (1 : F) : Fin 15 → F) k *
          (Pi.single j (1 : F) : Fin 15 → F) k := by
      rw [Finset.sum_eq_single i]
      · by_cases h : i = j <;> simp [h]
      · intro k _ hk; simp [Pi.single_apply, hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL', hR', hij]
  have hdet_gram := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet_gram
  have hprod_w : (∏ i : Fin 15, w i) = d := rfl
  have hprod_w2 : (∏ i : Fin 15, w₂ i) = (-d) * ((∏ i : Fin 14, p i)) := by
    simp [Fin.prod_univ_succ, w₂]
  rw [hprod_w, hprod_w2] at hdet_gram
  set c₀ := M.det
  have hp_sq : (∏ i : Fin 14, p i) = -(c₀ ^ 2) := by
    have h1 : d * ((∏ i : Fin 14, p i)) = d * (-(c₀ ^ 2)) := by
      linear_combination hdet_gram
    exact mul_left_cancel₀ hd h1
  exact ⟨p, c₀, hc₀, by rw [hp_sq, neg_neg], eE, hQE⟩


/-- The split normal form applies to every fifteen-dimensional anisotropic quadratic
form on the standard coordinate space, without choosing a diagonalization in advance.
The original determinant representative here is the one in the basis given by `a`. -/
theorem normalForm (h : IsGreatest (anisotropicDims F) 15)
    (Q : QuadraticForm F (Fin 15 → F)) (hQ : Q.Anisotropic) :
    ∃ w : Fin 15 → F, ∃ p : Fin 14 → F, ∃ c : F, c ≠ 0 ∧ -(∏ i, p i) = c ^ 2 ∧
      (∃ a : (Fin 15 → F) ≃ₗ[F] (Fin 15 → F), ∀ x, Q (a x) = weightedSumSquares F w x) ∧
      ∃ b : (Fin 15 → F) ≃ₗ[F] (Fin 15 → F), ∀ x,
        Q (b x) = weightedSumSquares F (Fin.cons (-(∏ i, w i)) p) x := by
  classical
  let _ := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have dim : Module.finrank F (Fin 15 → F) = 15 := by simp
  generalize Module.finrank F (Fin 15 → F) = N at w e dim
  subst N
  have aniso : (weightedSumSquares F w).Anisotropic := by
    intro x hx
    have zero := hQ (e.symm x) ((e.symm.map_app x).trans hx)
    simpa using congrArg e zero
  obtain ⟨p, c, hc, hp, b, hb⟩ := signedComplement h w aniso
  refine ⟨w, p, c, hc, hp, ⟨e.symm.toLinearEquiv, e.symm.map_app⟩,
    b.trans e.symm.toLinearEquiv, ?_⟩
  intro x
  exact (e.symm.map_app (b x)).trans (hb x)

end UInvariantFifteen

namespace UInvariantFifteen

section Products

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private theorem moveAcross {n : ℕ} (g : Fin n → A) (a : A)
    (anti : ∀ i, g i * a = -(a * g i)) :
    (List.ofFn g).prod * a = ((-1 : F) ^ n) • (a * (List.ofFn g).prod) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let rest := (List.ofFn (fun j : Fin n => g j.succ)).prod
    have hrest : rest * a = ((-1 : F) ^ n) • (a * rest) :=
      ih _ (fun j => anti j.succ)
    rw [List.ofFn_succ, List.prod_cons]
    change (g 0 * rest) * a = _ • (a * (g 0 * rest))
    rw [mul_assoc, hrest, mul_smul_comm, ← mul_assoc, anti, neg_mul, smul_neg,
      mul_assoc, pow_succ, mul_neg_one, neg_smul]

private theorem volumeSquare {n : ℕ} (g : Fin n → A) (p : Fin n → F)
    (square : ∀ i, g i * g i = algebraMap F A (p i))
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    (List.ofFn g).prod * (List.ofFn g).prod =
      algebraMap F A (((-1 : F) ^ (n.choose 2)) * ∏ i, p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let rest := (List.ofFn (fun j : Fin n => g j.succ)).prod
    have swap : rest * g 0 = ((-1 : F) ^ n) • (g 0 * rest) :=
      moveAcross (fun j : Fin n => g j.succ) (g 0) (fun j => anti _ _ (Fin.succ_ne_zero j))
    have sqr : rest * rest =
        algebraMap F A (((-1 : F) ^ (n.choose 2)) * ∏ i : Fin n, p i.succ) :=
      ih _ _ (fun i => square i.succ)
        (fun i j hij => anti i.succ j.succ (Fin.succ_injective _ |>.ne hij))
    rw [List.ofFn_succ, List.prod_cons]
    change (g 0 * rest) * (g 0 * rest) = _
    calc
      _ = g 0 * (rest * g 0) * rest := by simp only [mul_assoc]
      _ = ((-1 : F) ^ n) • ((g 0 * g 0) * (rest * rest)) := by
        rw [swap, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by
        rw [square, sqr, Algebra.smul_def, ← map_mul, ← map_mul, Fin.prod_univ_succ,
          Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
        congr 1
        ring

end Products


open CliffordAlgebra QuadraticForm QuadraticMap

private theorem prodEven {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : ∀ l : List V, Even l.length → (l.map (ι Q)).prod ∈ even Q
  | [], _ => by simp
  | [x], h => by simp at h
  | x :: y :: xs, h => by
    have hlen : Even xs.length := by
      rw [Nat.even_iff] at h ⊢
      simp only [List.length_cons] at h
      omega
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc]
    exact (even Q).mul_mem (ι_mul_ι_mem_evenOdd_zero Q x y) (prodEven Q xs hlen)

/-- Every anisotropic 15-form over a field of u-invariant 15 has a pair of
nonzero elements of its even Clifford algebra whose product is zero. -/
theorem evenCliffordZeroDivisors {F : Type*} [Field F] [NeZero (2 : F)]
    (h : IsGreatest (anisotropicDims F) 15) (Q : QuadraticForm F (Fin 15 → F))
    (hQ : Q.Anisotropic) : ∃ x y : even Q, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  classical
  let _ := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, p, c, hc, hp, _, b, hb⟩ := normalForm h Q hQ
  let v (i : Fin 14) := b (Pi.single i.succ (1 : F))
  let g (i : Fin 14) := ι Q (v i)
  have gv (i : Fin 14) : Q (v i) = p i := by
    dsimp only [v]
    rw [hb, weightedSumSquares_apply, Finset.sum_eq_single i.succ]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have square (i : Fin 14) : g i * g i = algebraMap F _ (p i) :=
    (ι_sq_scalar Q (v i)).trans (congrArg _ (gv i))
  have anti (i j : Fin 14) (hij : i ≠ j) : g i * g j = -(g j * g i) := by
    apply ι_mul_ι_comm_of_isOrtho
    change Q (b _ + b _) = Q (b _) + Q (b _)
    rw [← map_add, hb, hb, hb]
    simp only [weightedSumSquares_apply, Pi.add_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd : i.succ ≠ j.succ := (Fin.succ_injective _).ne hij
    by_cases hki : k = i.succ
    · simp [hki,hd]
    · simp [Pi.single_apply,hki]
  let z := (List.ofFn g).prod
  have zmem : z ∈ even Q := by
    simpa [z,g,List.map_ofFn,Function.comp_def] using
      prodEven Q (List.ofFn v) (by rw [List.length_ofFn]; exact ⟨7, rfl⟩)
  have sq := volumeSquare g p square anti
  have comb : (Nat.choose 14 2) = 91 := by decide
  have zsq : z * z = algebraMap F _ (c ^ 2) := by
    have sign : (-1 : F) ^ 91 = -1 := by norm_num
    rw [comb,sign,neg_one_mul,hp] at sq
    exact sq
  have flip : z * g 0 = -(g 0 * z) := by
    let tail := (List.ofFn (fun j : Fin 13 => g j.succ)).prod
    have swap : tail * g 0 = -(g 0 * tail) := by
      have hs := moveAcross (F := F) (fun j : Fin 13 => g j.succ) (g 0)
        (fun j => anti _ _ (Fin.succ_ne_zero j))
      change tail * g 0 = ((-1 : F) ^ 13) • (g 0 * tail) at hs
      rw [show (-1 : F) ^ 13 = -1 from by norm_num, neg_one_smul] at hs
      exact hs
    have zhead : z = g 0 * tail := by
      exact congrArg List.prod (List.ofFn_succ (f := g))
    rw [zhead,mul_assoc,swap,mul_neg]
  have gne : g 0 ≠ 0 := by
    intro zero
    have hprod : (∏ i, p i) ≠ 0 := fun bad => (pow_ne_zero 2 hc) (by simpa [bad] using hp.symm)
    have hp0 := Finset.prod_ne_zero_iff.mp hprod (0 : Fin 14) (Finset.mem_univ _)
    have := square 0
    rw [zero,zero_mul] at this
    exact hp0 ((algebraMap F (CliffordAlgebra Q)).injective (by simpa using this.symm))
  have nonscalar (a : F) (ha : a ≠ 0) : z ≠ algebraMap F _ a := by
    intro eq
    rw [eq, ← Algebra.commutes a (g 0), ← Algebra.smul_def] at flip
    have bad : (2 : F) • (a • g 0) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp flip
    exact (smul_ne_zero (two_ne_zero : (2 : F) ≠ 0) (smul_ne_zero ha gne)) bad
  let ze : even Q := ⟨z,zmem⟩
  let ce := algebraMap F (even Q) c
  refine ⟨ze-ce,ze+ce,?_,?_,?_⟩
  · intro zero
    exact nonscalar c hc (congrArg Subtype.val (sub_eq_zero.mp zero))
  · intro zero
    apply nonscalar (-c) (neg_ne_zero.mpr hc)
    simpa [ce,ze] using congrArg Subtype.val (eq_neg_of_add_eq_zero_left zero)
  · apply Subtype.ext
    change (z - algebraMap F _ c) * (z + algebraMap F _ c) = 0
    rw [sub_mul,mul_add,mul_add,zsq,Algebra.commutes c z, map_pow, pow_two]
    abel

end UInvariantFifteen
