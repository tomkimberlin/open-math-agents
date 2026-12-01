import Mathlib

/-!
# The abelian group law for the first two Chern classes

Whitney's sum formula gives the cross term B(x,y) in the second coordinate,
where B on degree-two integral cohomology is the symmetric cup product.
The results here are algebraic and apply to any symmetric biadditive pairing.
-/

namespace MO125745.ChernExtension

structure Pairing (A C : Type*) [AddCommGroup A] [AddCommGroup C] where
  form : A →+ A →+ C
  symmetric (x y : A) : form x y = form y x

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

@[ext] structure Extension (B : Pairing A C) where
  first : A
  second : C
  deriving DecidableEq

variable (B : Pairing A C)

instance : Zero (Extension B) := ⟨⟨0,0⟩⟩
instance : Add (Extension B) := ⟨fun p q => ⟨p.first + q.first,
  p.second + q.second + B.form p.first q.first⟩⟩
instance : Neg (Extension B) := ⟨fun p => ⟨-p.first,-p.second + B.form p.first p.first⟩⟩

@[simp] theorem first_zero : (0 : Extension B).first = 0 := rfl
@[simp] theorem second_zero : (0 : Extension B).second = 0 := rfl
@[simp] theorem first_add (p q : Extension B) : (p+q).first = p.first+q.first := rfl
@[simp] theorem second_add (p q : Extension B) :
    (p+q).second = p.second+q.second+B.form p.first q.first := rfl
@[simp] theorem first_neg (p : Extension B) : (-p).first = -p.first := rfl
@[simp] theorem second_neg (p : Extension B) :
    (-p).second = -p.second + B.form p.first p.first := rfl

instance : AddCommGroup (Extension B) where
  add_assoc p q r := by ext <;> simp <;> abel
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  neg_add_cancel p := by ext <;> simp
  add_comm p q := by
    ext
    · exact add_comm _ _
    · simp only [second_add,B.symmetric p.first q.first]
      abel
  nsmul := nsmulRec
  zsmul := zsmulRec

def projection : Extension B →+ A where
  toFun := Extension.first
  map_zero' := rfl
  map_add' _ _ := rfl

def inclusion : C →+ Extension B where
  toFun c := ⟨0,c⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def lift (x : A) : Extension B := ⟨x,0⟩

/-- Projection and inclusion give a short exact sequence. -/
theorem short_exact :
    Function.Injective (inclusion B) ∧ (projection B).ker = (inclusion B).range ∧
      Function.Surjective (projection B) := by
  refine ⟨fun x y h => congrArg Extension.second h,?_,fun x => ⟨lift B x,rfl⟩⟩
  ext p
  change p.first = 0 ↔ ∃ c, (inclusion B) c = p
  constructor
  · intro h
    exact ⟨p.second,Extension.ext h.symm rfl⟩
  · rintro ⟨c,rfl⟩
    rfl

/-- Adding a class to itself n times retains its self-cup correction. -/
theorem nsmul_formula (p : Extension B) (n : ℕ) :
    n • p = ⟨n • p.first, n • p.second + n.choose 2 • B.form p.first p.first⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [succ_nsmul,ih]
    ext
    · exact (succ_nsmul _ _).symm
    · simp only [second_add,Nat.choose_succ_succ n 1,Nat.choose_one_right,add_nsmul,
        succ_nsmul,map_nsmul,AddMonoidHom.nsmul_apply]
      abel

/-- The lifted torsion generator contributes a relation in the kernel. -/
theorem torsion_relation (x : A) (m : ℕ) (hm : m • x = 0) :
    m • lift B x = inclusion B (m.choose 2 • B.form x x) := by
  rw [nsmul_formula]
  simp [lift,inclusion,hm]

section Presentation

variable {P R : Type*} [AddCommGroup P] [AddCommGroup R]

/-- Lift the chosen generators and adjoin the second-coordinate group. -/
def realize (s : P →+ Extension B) : P × C →+ Extension B where
  toFun p := s p.1 + inclusion B p.2
  map_zero' := by simp
  map_add' p q := by simp; abel

theorem realize_surjective (s : P →+ Extension B)
    (hs : Function.Surjective ((projection B).comp s)) :
    Function.Surjective (realize B s) := by
  intro y
  obtain ⟨p,hp⟩ := hs y.first
  change (s p).first = y.first at hp
  refine ⟨(p, y.second - (s p).second), ?_⟩
  ext <;> simp [realize,inclusion,hp]

/-- A relation on the first-coordinate generators has a unique correction in
the second coordinate. These corrections add because all base relations map to zero. -/
def correction (s : P →+ Extension B) (r : R →+ P)
    (hr : ∀ u, (s (r u)).first = 0) : R →+ C where
  toFun u := (s (r u)).second
  map_zero' := by simp
  map_add' u v := by simp [hr]

/-- The corrected relations present the whole extension. In a lattice
presentation of the base, these are the relations for a Smith form calculation,
with the relations of the second-coordinate group already imposed in C. -/
noncomputable def presentation (s : P →+ Extension B) (r : R →+ P)
    (hs : Function.Surjective ((projection B).comp s))
    (hex : ((projection B).comp s).ker = r.range)
    (hr : ∀ u, (s (r u)).first = 0) :
    ((P × C) ⧸ (r.prod (-correction B s r hr)).range) ≃+ Extension B := by
  have hk : (realize B s).ker = (r.prod (-correction B s r hr)).range := by
    ext ⟨p,c⟩
    change s p + inclusion B c = 0 ↔ ∃ u, (r u,-(s (r u)).second) = (p,c)
    constructor
    · intro h
      have h₁ : (s p).first = 0 := by
        simpa [inclusion] using congrArg Extension.first h
      have h₂ : (s p).second + c = 0 := by
        simpa [inclusion] using congrArg Extension.second h
      have hw : p ∈ ((projection B).comp s).ker := h₁
      rw [hex] at hw
      obtain ⟨u,hu⟩ := hw
      refine ⟨u,Prod.ext hu ?_⟩
      rw [hu]
      exact neg_eq_of_add_eq_zero_right h₂
    · rintro ⟨u,h⟩
      cases h
      ext <;> simp [inclusion,hr]
  rw [←hk]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (realize B s) (realize_surjective B s hs)

/-- Columns for the corrected base relations and for the relations in the
second-coordinate group. In coordinates this maps (u,v) to (ru,tv−cu). -/
def relationMatrix {Q S : Type*} [AddCommGroup Q] [AddCommGroup S]
    (r : R →+ P) (c : R →+ Q) (t : S →+ Q) : R × S →+ P × Q where
  toFun z := (r z.1,t z.2 - c z.1)
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp
    abel

/-- If both coordinate groups are given by lattice generators and relations,
the cokernel of the block relation matrix is exactly the extension. Here s
lifts the base generators, q presents the second group, and c lifts the
corrections of the base relations to the second lattice. -/
noncomputable def matrixPresentation {Q S : Type*} [AddCommGroup Q] [AddCommGroup S]
    (s : P →+ Extension B) (q : Q →+ C)
    (r : R →+ P) (c : R →+ Q) (t : S →+ Q)
    (hs : Function.Surjective ((projection B).comp s))
    (hq : Function.Surjective q)
    (hbase : ((projection B).comp s).ker = r.range)
    (hsecond : q.ker = t.range)
    (hc : ∀ u, s (r u) = inclusion B (q (c u))) :
    ((P × Q) ⧸ (relationMatrix r c t).range) ≃+ Extension B := by
  let F : P × Q →+ Extension B :=
    (realize B s).comp ((AddMonoidHom.id P).prodMap q)
  have hF (p : P) (a : Q) : F (p,a) = s p + inclusion B (q a) := rfl
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨⟨p,a⟩,h⟩ := realize_surjective B s hs y
    obtain ⟨b,rfl⟩ := hq a
    exact ⟨(p,b),h⟩
  have hk : F.ker = (relationMatrix r c t).range := by
    ext ⟨p,a⟩
    change F (p,a) = 0 ↔ ∃ z : R × S, (r z.1,t z.2 - c z.1) = (p,a)
    rw [hF]
    constructor
    · intro h
      have hp : p ∈ ((projection B).comp s).ker := by
        change (s p).first = 0
        simpa [inclusion] using congrArg Extension.first h
      rw [hbase] at hp
      obtain ⟨u,rfl⟩ := hp
      rw [hc] at h
      have ha : a + c u ∈ q.ker := by
        change q (a + c u) = 0
        simpa [inclusion,add_comm] using congrArg Extension.second h
      rw [hsecond] at ha
      obtain ⟨v,hv⟩ := ha
      exact ⟨(u,v),Prod.ext rfl (by simp [hv])⟩
    · rintro ⟨⟨u,v⟩,h⟩
      cases h
      have hv : t v ∈ q.ker := hsecond.symm ▸ (show t v ∈ t.range from ⟨v,rfl⟩)
      change q (t v) = 0 at hv
      simp [hc,hv]
  rw [←hk]
  exact QuotientAddGroup.quotientKerEquivOfSurjective F surj

/-- A free lattice element with one nonzero coordinate maps to the chosen lift. -/
noncomputable def liftedGenerators {ι : Type*} (x : ι → A) :
    (ι →₀ ℤ) →+ Extension B :=
  (Finsupp.linearCombination ℤ (fun i => lift B (x i))).toAddMonoidHom

@[simp] theorem liftedGenerators_single {ι : Type*} (x : ι → A) (i : ι) :
    liftedGenerators B x (Finsupp.single i 1) = lift B (x i) := by
  simp [liftedGenerators]

/-- The diagonal base relation for a generator of order dividing m carries
the self-cup correction, including when its coordinate is expressed in a lattice. -/
theorem liftedGenerators_relation {ι : Type*} (x : ι → A) (i : ι) (m : ℕ)
    (hm : m • x i = 0) :
    liftedGenerators B x (m • Finsupp.single i 1) =
      inclusion B (m.choose 2 • B.form (x i) (x i)) := by
  rw [map_nsmul,liftedGenerators_single,torsion_relation B _ _ hm]

end Presentation

/-- Multiplication of residues mod two gives the nonzero pairing on the cyclic group of order two. -/
def binaryPair : Pairing (ZMod 2) (ZMod 2) where
  form :=
    { toFun := fun a => { toFun := fun b => a*b, map_zero' := mul_zero _, map_add' := mul_add _ }
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp [add_mul] }
  symmetric := mul_comm

private def encode (p : Extension binaryPair) : ZMod 4 :=
  (p.first.val : ZMod 4) + 2 * (p.second.val : ZMod 4)

private def decode (a : ZMod 4) : Extension binaryPair :=
  ⟨(a.val : ZMod 2), ((a.val / 2 : ℕ) : ZMod 2)⟩

/-- The nonzero cup-square example gives the cyclic group of order four. -/
def binaryEquiv : Extension binaryPair ≃+ ZMod 4 where
  toFun := encode
  invFun := decode
  left_inv := by
    rintro ⟨x,y⟩
    exact (by decide : ∀ a b : ZMod 2, decode (encode ⟨a,b⟩) = ⟨a,b⟩) x y
  right_inv := by decide
  map_add' := by
    rintro ⟨x,y⟩ ⟨z,w⟩
    exact (by decide : ∀ a b c d : ZMod 2,
      encode (⟨a,b⟩ + ⟨c,d⟩) = encode ⟨a,b⟩ + encode ⟨c,d⟩) x y z w

/-- No homomorphic section of the projection exists for the nonzero binary pairing. -/
theorem binary_nonsplit :
    ¬∃ s : ZMod 2 →+ Extension binaryPair, ∀ x, (projection binaryPair) (s x) = x := by
  rintro ⟨s,hs⟩
  have hzero : s 1 + s 1 = 0 := by
    rw [←map_add, show (1+1 : ZMod 2) = 0 by decide,map_zero]
  have hfirst : (s 1).first = 1 := hs 1
  have hsecond := congrArg Extension.second hzero
  simp only [second_add,second_zero,hfirst] at hsecond
  have bad : ∀ a : ZMod 2, a+a+binaryPair.form 1 1 ≠ 0 := by decide
  exact bad _ hsecond

end MO125745.ChernExtension

#print axioms MO125745.ChernExtension.short_exact
#print axioms MO125745.ChernExtension.nsmul_formula
#print axioms MO125745.ChernExtension.torsion_relation
#print axioms MO125745.ChernExtension.binaryEquiv
#print axioms MO125745.ChernExtension.binary_nonsplit
#print axioms MO125745.ChernExtension.presentation
#print axioms MO125745.ChernExtension.liftedGenerators_relation
#print axioms MO125745.ChernExtension.matrixPresentation
