import Mathlib

/-!
# Internal symmetry and automorphism groups

Vipul Naik asks when group actions on an object admit a classifying internal
group, how its global points compare with ordinary automorphisms, and the same
two questions for actions preserving the multiplication of an internal group.
https://mathoverflow.net/questions/17742/automorphism-group-objects

The construction below uses the cartesian case allowed in the question. For an
exponentiable object X in a cartesian category with equalizers, its internal
endomorphism monoid is represented by X^X. Equalizing the two inverse equations
constructs the internal group of units. For an internal group X, first impose
preservation of multiplication with an equalizer testing pairs of inputs. The
resulting groups represent the respective actions, naturally in the acting
group, and their global points are the corresponding external automorphism groups.
For the group case, the required exponential for X×X can be obtained by applying
`CategoryTheory.tensorClosed` to X twice. The construction follows the exponential
and inverse-pair method in S. Carnahan's answer and its cited exercise in Mac Lane
and Moerdijk, *Sheaves in Geometry and Logic*, p. 213.
https://mathoverflow.net/a/17834
-/

section
/-!
# The endomorphism monoid of an exponentiable object

A T-parameterized endomorphism of X is an arrow X × T ⟶ X. Composing
endomorphisms while keeping the parameter fixed gives a monoid. Currying exhibits
the exponential X^X as the representing object of this monoid-valued presheaf.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed Opposite
open scoped MonObj

namespace OMA.MO17742.InternalEnd

universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

@[ext] structure Family (X T : C) where
  app : X ⊗ T ⟶ X

instance (X T : C) : Monoid (Family X T) where
  one := ⟨fst _ _⟩
  mul f g := ⟨lift g.app (snd X T) ≫ f.app⟩
  one_mul f := by
    apply Family.ext
    change lift f.app (snd X T) ≫ fst X T = f.app
    simp
  mul_one f := by
    apply Family.ext
    change lift (fst X T) (snd X T) ≫ f.app = f.app
    simp
  mul_assoc f g h := by
    ext
    change lift h.app (snd X T) ≫ lift g.app (snd X T) ≫ f.app =
      lift (lift h.app (snd X T) ≫ g.app) (snd X T) ≫ f.app
    simp [← Category.assoc,comp_lift]

def restrict (X : C) {S T : C} (i : S ⟶ T) : Family X T →* Family X S where
  toFun f := ⟨X ◁ i ≫ f.app⟩
  map_one' := by
    apply Family.ext
    change X ◁ i ≫ fst X T = fst X S
    simp
  map_mul' f g := by
    ext
    change X ◁ i ≫ lift g.app (snd X T) ≫ f.app =
      lift (X ◁ i ≫ g.app) (snd X S) ≫ X ◁ i ≫ f.app
    simp [← Category.assoc, comp_lift, lift_whiskerLeft]

def families (X : C) : Cᵒᵖ ⥤ MonCat.{v} where
  obj T := MonCat.of (Family X T.unop)
  map i := MonCat.ofHom (restrict X i.unop)
  map_id T := by ext f; change X ◁ 𝟙 _ ≫ f.app = f.app; simp
  map_comp i j := by ext f; change X ◁ (j.unop ≫ i.unop) ≫ f.app =
    X ◁ j.unop ≫ X ◁ i.unop ≫ f.app; simp

variable (X : C) [Closed X]

def representable : (families X ⋙ forget _).RepresentableBy ((ihom X).obj X) where
  homEquiv := {
    toFun := fun f => ⟨uncurry f⟩
    invFun := fun f => curry f.app
    left_inv := fun _ => curry_uncurry _
    right_inv := fun _ => Family.ext (uncurry_curry _) }
  homEquiv_comp i f := Family.ext (uncurry_natural_left i f)

/-- The canonical monoid object on the exponential X^X. -/
@[instance_reducible] noncomputable def endMonoid : MonObj ((ihom X).obj X) :=
  MonObj.ofRepresentableBy _ (families X) (representable X)

/-- The representing equivalence respects multiplication on generalized points. -/
noncomputable def endPoints (T : C) :
    letI := endMonoid X
    (T ⟶ (ihom X).obj X) ≃* Family X T := by
  letI := endMonoid X
  let e := (yonedaMonObjIsoOfRepresentableBy ((ihom X).obj X) (families X) (representable X)).app (op T)
  exact e.monCatIsoToMulEquiv

/-- At the terminal parameter, parameterized endomorphisms are ordinary endomorphisms. -/
def atUnit : Family X (𝟙_ C) ≃* End X where
  toFun f := (ρ_ X).inv ≫ f.app
  invFun f := ⟨fst X (𝟙_ C) ≫ f⟩
  left_inv f := by ext; simp [← rightUnitor_hom]
  right_inv f := by simp
  map_mul' f g := by
    change (ρ_ X).inv ≫ lift g.app (snd X (𝟙_ C)) ≫ f.app =
      ((ρ_ X).inv ≫ g.app) ≫ (ρ_ X).inv ≫ f.app
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

end OMA.MO17742.InternalEnd
end

section
/-!
# Internal units in a cartesian category with equalizers

A point of the equalizer below consists of two parameterized elements of an
internal monoid which are inverse in both orders. Its generalized points
represent the group of units, naturally in the parameter object.
-/

namespace OMA.MO17742.InternalUnits

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj

universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private def products (M : C) [MonObj M] : M ⊗ M ⟶ M ⊗ M :=
  lift (fst M M * snd M M) (snd M M * fst M M)

private def identities (M : C) [MonObj M] : M ⊗ M ⟶ M ⊗ M := lift 1 1

private theorem pair_condition {M T : C} [MonObj M] (p : T ⟶ M ⊗ M) :
    p ≫ products M = p ≫ identities M ↔
      (p ≫ fst M M) * (p ≫ snd M M) = 1 ∧ (p ≫ snd M M) * (p ≫ fst M M) = 1 := by
  constructor
  · intro h
    constructor
    · simpa [products, identities, MonObj.comp_mul] using congrArg (fun f => f ≫ fst M M) h
    · simpa [products, identities, MonObj.comp_mul] using congrArg (fun f => f ≫ snd M M) h
  · rintro ⟨h₁,h₂⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [products, identities, MonObj.comp_mul, h₁, h₂]

variable [HasEqualizers C]

noncomputable abbrev unitsObject (M : C) [MonObj M] : C := equalizer (products M) (identities M)

private noncomputable abbrev inclusion (M : C) [MonObj M] : unitsObject M ⟶ M ⊗ M := equalizer.ι _ _

private noncomputable def asUnit {M T : C} [MonObj M] (f : T ⟶ unitsObject M) : (T ⟶ M)ˣ :=
  let p := f ≫ inclusion M
  have h : p ≫ products M = p ≫ identities M := by
    change (f ≫ equalizer.ι _ _) ≫ _ = (f ≫ equalizer.ι _ _) ≫ _
    rw [Category.assoc, equalizer.condition, ← Category.assoc]
  ⟨p ≫ fst M M, p ≫ snd M M, ((pair_condition p).mp h).1, ((pair_condition p).mp h).2⟩

private noncomputable def ofUnit {M T : C} [MonObj M] (u : (T ⟶ M)ˣ) : T ⟶ unitsObject M :=
  equalizer.lift (lift (u : T ⟶ M) u.inv) ((pair_condition _).mpr (by simp))

/-- The group of invertible generalized elements of the monoid. -/
def unitPresheaf (M : C) [MonObj M] : Cᵒᵖ ⥤ GrpCat.{v} := yonedaMonObj M ⋙ MonCat.units

/-- The internal units have exactly the expected generalized points. -/
noncomputable def representable (M : C) [MonObj M] :
    (unitPresheaf M ⋙ forget _).RepresentableBy (unitsObject M) where
  homEquiv := {
    toFun := asUnit
    invFun := ofUnit
    left_inv f := by
      apply equalizer.hom_ext
      dsimp only [ofUnit]
      rw [equalizer.lift_ι]
      exact lift_comp_fst_snd (f ≫ inclusion M)
    right_inv u := by
      apply Units.ext
      change (ofUnit u ≫ inclusion M) ≫ fst M M = u.val
      exact (congrArg (fun p => p ≫ fst M M) (equalizer.lift_ι _ _)).trans (lift_fst _ _)
  }
  homEquiv_comp f g := by
    apply Units.ext
    change ((f ≫ g) ≫ inclusion M) ≫ fst M M = f ≫ ((g ≫ inclusion M) ≫ fst M M)
    simp only [Category.assoc]

/-- The representing object carries the canonical internal group structure. -/
@[instance_reducible] noncomputable def unitsGroup (M : C) [MonObj M] : GrpObj (unitsObject M) :=
  GrpObj.ofRepresentableBy (unitsObject M) (unitPresheaf M) (representable M)

end OMA.MO17742.InternalUnits
end

section
/-! Actions on an object are naturally encoded by homomorphisms of presheaves
from the group of parameters to invertible endomorphism families. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Opposite
open scoped MonObj
namespace OMA.MO17742.ActionFamilies
open InternalEnd
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {X G T S : C}

def eval (f : Family X T) (t : S ⟶ T) (x : S ⟶ X) : S ⟶ X := lift x t ≫ f.app

theorem ext_eval {f g : Family X T}
    (h : ∀ (S : C) (t : S ⟶ T) (x : S ⟶ X), eval f t x = eval g t x) : f = g := by
  apply Family.ext
  simpa [eval] using h (X ⊗ T) (snd X T) (fst X T)

@[simp] theorem eval_one (t : S ⟶ T) (x : S ⟶ X) : eval (1 : Family X T) t x = x := by
  change lift x t ≫ fst X T = x
  simp

@[simp] theorem eval_mul (f g : Family X T) (t : S ⟶ T) (x : S ⟶ X) :
    eval (f*g) t x = eval f t (eval g t x) := by
  change lift x t ≫ lift g.app (snd X T) ≫ f.app = _
  simp [eval, ← Category.assoc, comp_lift]

@[simp] theorem eval_restrict {R : C} (i : R ⟶ T) (f : Family X T) (t : S ⟶ R) (x : S ⟶ X) :
    eval (restrict X i f) t x = eval f (t ≫ i) x := by
  change lift x t ≫ X ◁ i ≫ f.app = _
  simp [eval,← Category.assoc,lift_whiskerLeft]

def autoFamilies (X : C) : Cᵒᵖ ⥤ GrpCat.{v} := families X ⋙ MonCat.units

variable [GrpObj G]

def acted (a : ModObj G X) (g : T ⟶ G) : Family X T :=
  ⟨lift (snd X T ≫ g) (fst X T) ≫ a.smul⟩

theorem eval_acted (a : ModObj G X) (g : T ⟶ G) (t : S ⟶ T) (x : S ⟶ X) :
    eval (acted a g) t x = lift (t ≫ g) x ≫ a.smul := by
  simp [eval, acted, ← Category.assoc, comp_lift]

def actionHom (a : ModObj G X) (T : C) : (T ⟶ G) →* Family X T where
  toFun := acted a
  map_one' := by
    let := a
    apply ext_eval
    intro S t x
    rw [eval_acted, eval_one, MonObj.comp_one]
    exact one_smul (S ⟶ G) x
  map_mul' g h := by
    let := a
    apply ext_eval
    intro S t x
    simp only [eval_mul, eval_acted, MonObj.comp_mul]
    exact mul_smul (t ≫ g) (t ≫ h) x

def ofAction (a : ModObj G X) : yonedaGrpObj G ⟶ autoFamilies X where
  app T := GrpCat.ofHom (actionHom a T.unop).toHomUnits
  naturality {S T} i := by
    apply GrpCat.hom_ext
    ext g : 1
    change unop S ⟶ G at g
    apply Units.ext
    change acted a (i.unop ≫ g) = restrict X i.unop (acted a g)
    apply ext_eval
    intro R t x
    rw [eval_restrict,eval_acted,eval_acted,Category.assoc]

abbrev Transformation (G X : C) [GrpObj G] := yonedaGrpObj G ⟶ autoFamilies X

def atParam (b : Transformation G X) (T : C) : (T ⟶ G) →* (Family X T)ˣ := (b.app (op T)).hom

def point (b : Transformation G X) (g : T ⟶ G) (x : T ⟶ X) : T ⟶ X :=
  eval (atParam b T g).val (𝟙 T) x

theorem point_id (b : Transformation G X) (x : T ⟶ X) : point b 1 x = x := by
  simp [point]

theorem param (b : Transformation G X) {T S : C} (i : S ⟶ T) (g : T ⟶ G) :
    (atParam b S (i ≫ g)).val =
      restrict X i (atParam b T g).val := by
  exact congrArg Units.val (congr($(b.naturality i.op) g))

theorem point_mul (b : Transformation G X) (g h : T ⟶ G) (x : T ⟶ X) :
    point b (g*h) x = point b g (point b h x) := by
  simp [point]

theorem point_natural (b : Transformation G X) (i : S ⟶ T) (g : T ⟶ G) (x : T ⟶ X) :
    i ≫ point b g x = point b (i ≫ g) (i ≫ x) := by
  unfold point
  rw [param b i g,eval_restrict]
  simp [eval,← Category.assoc,comp_lift]

@[instance_reducible] def toAction (b : Transformation G X) : ModObj G X where
  smul := point b (fst G X) (snd G X)
  one_smul := by
    rw [point_natural]
    change (point b _ _) = (λ_ X).hom
    simp only [leftUnitor_hom]
    have eq : fst (𝟙_ C) X ≫ (η : 𝟙_ C ⟶ G) = 1 := by
      rw [Hom.one_def]
      congr 1
      apply Subsingleton.elim
    simp [eq, point_id]
  mul_smul := by
    simp [point_natural]
    have h := point_mul b (fst (G ⊗ G) X ≫ fst G G)
      (fst (G ⊗ G) X ≫ snd G G) (snd (G ⊗ G) X)
    simpa [Hom.mul_def,← comp_lift] using h


@[simp] theorem point_ofAction (a : ModObj G X) (g : T ⟶ G) (x : T ⟶ X) :
    point (ofAction a) g x = lift g x ≫ a.smul := by
  change eval (acted a g) (𝟙 T) x = _
  simp [eval_acted]

theorem eval_param (b : Transformation G X) (g : T ⟶ G) (t : S ⟶ T) (x : S ⟶ X) :
    eval (atParam b T g).val t x = point b (t ≫ g) x := by
  unfold point
  rw [param b t g,eval_restrict,Category.id_comp]

@[simp] theorem toAction_lift (b : Transformation G X) (g : T ⟶ G) (x : T ⟶ X) :
    lift g x ≫ (toAction b).smul = point b g x := by
  change lift g x ≫ point b (fst G X) (snd G X) = _
  simp [point_natural]

private theorem action_ext {a b : ModObj G X} (h : a.smul = b.smul) : a = b := by
  cases a
  cases b
  congr

/-- Internal actions correspond to morphisms into the presheaf of invertible families. -/
def equivalence : ModObj G X ≃ Transformation G X where
  toFun := ofAction
  invFun := toAction
  left_inv a := by
    apply action_ext
    change point (ofAction a) (fst G X) (snd G X) = a.smul
    simp
  right_inv b := by
    apply NatTrans.ext
    funext T
    apply GrpCat.hom_ext
    ext g : 1
    change T.unop ⟶ G at g
    apply Units.ext
    change acted (toAction b) g = (atParam b T.unop g).val
    apply ext_eval
    intro S t x
    rw [eval_acted, toAction_lift, eval_param]

/-- Any internal group action induces a homomorphism from the global points
of the acting group to ordinary automorphisms of the object. -/
def globalActionHom (a : ModObj G X) : (𝟙_ C ⟶ G) →* Aut X :=
  ((Units.mapEquiv (atUnit X)).trans (Aut.unitsEndEquivAut X)).toMonoidHom.comp
    (actionHom a (𝟙_ C)).toHomUnits

theorem globalActionHom_hom (a : ModObj G X) (g : 𝟙_ C ⟶ G) :
    (globalActionHom a g).hom = lift (toUnit X ≫ g) (𝟙 X) ≫ a.smul := by
  change (ρ_ X).inv ≫ lift (snd X (𝟙_ C) ≫ g) (fst X (𝟙_ C)) ≫ a.smul = _
  simp [← Category.assoc, comp_lift]

end OMA.MO17742.ActionFamilies
end

section
/-! Internal automorphisms of any exponentiable object. The global group is
canonically isomorphic to the usual automorphisms in the ambient category. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed Opposite
open scoped MonObj

namespace OMA.MO17742.Symmetry
open InternalEnd InternalUnits
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable (X : C) [Closed X] [HasEqualizers C]

noncomputable local instance : MonObj ((ihom X).obj X) := endMonoid X

noncomputable def group : Grp C :=
  letI := unitsGroup ((ihom X).obj X)
  ⟨unitsObject ((ihom X).obj X)⟩

/-- Parameterized automorphisms are invertible parameterized endomorphisms. -/
noncomputable def pointsIso : yonedaGrp.obj (group X) ≅ families X ⋙ MonCat.units :=
  (yonedaGrpObjIsoOfRepresentableBy (unitsObject ((ihom X).obj X)) (unitPresheaf _)
    (InternalUnits.representable _)) ≪≫
  Functor.isoWhiskerRight (yonedaMonObjIsoOfRepresentableBy ((ihom X).obj X) (families X)
    (InternalEnd.representable X)) MonCat.units

noncomputable def points (T : C) : (T ⟶ (group X).X) ≃* (Family X T)ˣ :=
  ((pointsIso X).app (op T)).groupIsoToMulEquiv

/-- The global points identify with the automorphism group of X. -/
noncomputable def globalPoints : (𝟙_ C ⟶ (group X).X) ≃* Aut X :=
  (points X (𝟙_ C)).trans ((Units.mapEquiv (atUnit X)).trans (Aut.unitsEndEquivAut X))

end OMA.MO17742.Symmetry
end

section
/-! The internal symmetry group represents internal actions on X. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed Opposite
open scoped MonObj

namespace OMA.MO17742.Symmetry
open ActionFamilies
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasEqualizers C]
variable (X : C) [Closed X]

/-- The universal property of the internal automorphism group. -/
noncomputable def actionsEquiv (G : Grp C) : (G ⟶ group X) ≃ ModObj G.X X :=
  (yonedaGrpFullyFaithful.homEquiv (X := G) (Y := group X)).trans
    ((Iso.homCongr (Iso.refl _) (pointsIso X)).trans ActionFamilies.equivalence.symm)

omit [HasEqualizers C] [Closed X] in
theorem point_precompose {H G : Grp C} (k : H ⟶ G) (b : Transformation G.X X)
    {T : C} (g : T ⟶ H.X) (x : T ⟶ X) :
    point (yonedaGrp.map k ≫ b) g x = point b (g ≫ k.hom.hom) x := rfl

/-- Restriction of an action along an internal group homomorphism corresponds to
precomposition of its classifying homomorphism. -/
theorem actions_natural {G H : Grp C} (k : H ⟶ G) (f : G ⟶ group X) :
    (actionsEquiv X H (k ≫ f)).smul = (k.hom.hom ▷ X) ≫ (actionsEquiv X G f).smul := by
  change point (𝟙 _ ≫ yonedaGrp.map (k ≫ f) ≫ (pointsIso X).hom) (fst H.X X) (snd H.X X) =
    (k.hom.hom ▷ X) ≫ point (𝟙 _ ≫ yonedaGrp.map f ≫ (pointsIso X).hom) (fst G.X X) (snd G.X X)
  simp [point_natural]
  rfl

/-- A global element acts through the ordinary automorphism corresponding
to its image under the classifying map. -/
theorem globalActionHom_classified {G : Grp C} (f : G ⟶ group X) (g : 𝟙_ C ⟶ G.X) :
    globalActionHom (actionsEquiv X G f) g = globalPoints X (g ≫ f.hom.hom) := by
  let b : Transformation G.X X := 𝟙 _ ≫ yonedaGrp.map f ≫ (pointsIso X).hom
  let e := (Units.mapEquiv (InternalEnd.atUnit X)).trans (Aut.unitsEndEquivAut X)
  change e (atParam (ofAction (toAction b)) (𝟙_ C) g) = _
  have h : ofAction (toAction b) = b := equivalence.right_inv b
  rw [h]
  rfl

end OMA.MO17742.Symmetry
end

section
/-!
# Endomorphisms preserving the internal multiplication

A parameterized family preserves multiplication when every generalized point of
the parameter gives a multiplication-preserving map on generalized points of X.
For X and X×X exponentiable, this imposes an equalizer condition on X^X.
-/

namespace OMA.MO17742.InternalGroupEnd

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed
open scoped MonObj
open OMA.MO17742.InternalEnd

universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

abbrev eval {X T S : C} (f : Family X T) (a : S ⟶ X) (t : S ⟶ T) := lift a t ≫ f.app

private theorem eval_product {X T S : C} (f g : Family X T) (a : S ⟶ X) (t : S ⟶ T) :
    eval (f*g) a t = eval f (eval g a t) t := by
  change lift a t ≫ lift g.app (snd X T) ≫ f.app = _
  rw [← Category.assoc, comp_lift, lift_snd]

private theorem eval_restrict {X S T U : C} (i : T ⟶ U) (f : Family X U) (a : S ⟶ X) (t : S ⟶ T) :
    eval (restrict X i f) a t = eval f a (t ≫ i) := by
  change lift a t ≫ X ◁ i ≫ f.app = _
  rw [← Category.assoc, lift_whiskerLeft]

/-- A parameterized family which is multiplicative at every generalized point. -/
def preserves {X T : C} [GrpObj X] (f : Family X T) : Prop :=
  ∀ (S : C) (a b : S ⟶ X) (t : S ⟶ T), eval f (a*b) t = eval f a t * eval f b t

/-- These endomorphisms form a monoid under pointwise composition. -/
def endomorphisms (X T : C) [GrpObj X] : Submonoid (Family X T) where
  carrier := preserves
  one_mem' := by
    intro S a b t
    change lift (a*b) t ≫ fst X T = (lift a t ≫ fst X T) * (lift b t ≫ fst X T)
    simp
  mul_mem' {f g} hf hg := by
    intro S a b t
    simp only [eval_product, hg S a b t, hf S (eval g a t) (eval g b t) t]

private def restrictEnd (X : C) [GrpObj X] {S T : C} (i : S ⟶ T) :
    endomorphisms X T →* endomorphisms X S :=
  ((restrict X i).comp (endomorphisms X T).subtype).codRestrict _ fun f => by
    intro U a b t
    change eval (restrict X i f.val) (a*b) t = eval (restrict X i f.val) a t * eval (restrict X i f.val) b t
    simp only [eval_restrict, f.property U a b (t ≫ i)]

def endPresheaf (X : C) [GrpObj X] : Cᵒᵖ ⥤ MonCat.{v} where
  obj T := MonCat.of (endomorphisms X T.unop)
  map i := MonCat.ofHom (restrictEnd X i.unop)
  map_id T := by
    ext f : 2
    apply Subtype.ext
    apply Family.ext
    change X ◁ 𝟙 _ ≫ _ = _
    simp
  map_comp i j := by
    ext f : 2
    apply Subtype.ext
    apply Family.ext
    change X ◁ (j.unop ≫ i.unop) ≫ _ = X ◁ j.unop ≫ X ◁ i.unop ≫ _
    simp

private abbrev arg₁ (X T : C) : (X ⊗ X) ⊗ T ⟶ X := fst _ _ ≫ fst X X
private abbrev arg₂ (X T : C) : (X ⊗ X) ⊗ T ⟶ X := fst _ _ ≫ snd X X
private abbrev param (X T : C) : (X ⊗ X) ⊗ T ⟶ T := snd _ _
private def before {X T : C} [GrpObj X] (f : Family X T) : (X ⊗ X) ⊗ T ⟶ X :=
  eval f (arg₁ X T * arg₂ X T) (param X T)
private def after {X T : C} [GrpObj X] (f : Family X T) : (X ⊗ X) ⊗ T ⟶ X :=
  eval f (arg₁ X T) (param X T) * eval f (arg₂ X T) (param X T)

private theorem eval_before {X T S : C} [GrpObj X] (f : Family X T) (a b : S ⟶ X) (t : S ⟶ T) :
    lift (lift a b) t ≫ before f = eval f (a*b) t := by
  simp [before, eval, ←Category.assoc, MonObj.comp_mul, arg₁, arg₂, param]

private theorem eval_after {X T S : C} [GrpObj X] (f : Family X T) (a b : S ⟶ X) (t : S ⟶ T) :
    lift (lift a b) t ≫ after f = eval f a t * eval f b t := by
  simp [after, eval, ←Category.assoc, MonObj.comp_mul, arg₁, arg₂, param]

private theorem preserves_iff {X T : C} [GrpObj X] (f : Family X T) : preserves f ↔ before f = after f := by
  constructor
  · intro h
    exact h _ _ _ _
  · intro h S a b t
    rw [← eval_before, h, eval_after]

private theorem param_whisker {X T U : C} (i : T ⟶ U) :
    (X ⊗ X) ◁ i = lift (lift (arg₁ X T) (arg₂ X T)) (param X T ≫ i) := by
  unfold arg₁ arg₂ param
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [whiskerLeft_fst, whiskerLeft_snd, lift_fst, lift_snd]

private theorem before_natural {X T U : C} [GrpObj X] (i : T ⟶ U) (f : Family X U) :
    (X ⊗ X) ◁ i ≫ before f = before (restrict X i f) := by
  rw [param_whisker, eval_before]
  exact (eval_restrict i f _ _).symm

private theorem after_natural {X T U : C} [GrpObj X] (i : T ⟶ U) (f : Family X U) :
    (X ⊗ X) ◁ i ≫ after f = after (restrict X i f) := by
  rw [param_whisker, eval_after]
  exact congrArg₂ (· * ·) (eval_restrict i f _ _).symm (eval_restrict i f _ _).symm

variable (X : C) [GrpObj X] [Closed X] [Closed (X ⊗ X)]

private def generic : Family X ((ihom X).obj X) := ⟨uncurry (𝟙 _)⟩

omit [GrpObj X] [Closed (X ⊗ X)] in
private theorem restrict_generic {T : C} (g : T ⟶ (ihom X).obj X) :
    restrict X g (generic X) = ⟨uncurry g⟩ := by
  apply Family.ext
  change X ◁ g ≫ uncurry (𝟙 _) = uncurry g
  simpa using (uncurry_natural_left g (𝟙 ((ihom X).obj X))).symm

private def preTest : (ihom X).obj X ⟶ (ihom (X ⊗ X)).obj X := curry (before (generic X))
private def postTest : (ihom X).obj X ⟶ (ihom (X ⊗ X)).obj X := curry (after (generic X))

private theorem equalizes_iff {T : C} (g : T ⟶ (ihom X).obj X) :
    g ≫ preTest X = g ≫ postTest X ↔ preserves (⟨uncurry g⟩ : Family X T) := by
  rw [preserves_iff, ← restrict_generic X g, ← before_natural, ← after_natural]
  change g ≫ curry _ = g ≫ curry _ ↔ _
  rw [← curry_natural_left, ← curry_natural_left]
  exact curry_injective.eq_iff

variable [HasEqualizers C]

/-- Internal endomorphisms preserving the group operation. -/
noncomputable abbrev endObject := equalizer (preTest X) (postTest X)

private noncomputable def fromPoint {T : C} (f : T ⟶ endObject X) : endomorphisms X T :=
  ⟨⟨uncurry (f ≫ equalizer.ι _ _)⟩, (equalizes_iff X _).mp (by
    rw [Category.assoc, equalizer.condition, ←Category.assoc])⟩

private noncomputable def toPoint {T : C} (f : endomorphisms X T) : T ⟶ endObject X :=
  equalizer.lift (curry f.val.app) ((equalizes_iff X _).mpr (by
    rw [uncurry_curry]
    exact f.property))

/-- The equalizer represents the monoid of parameterized group endomorphisms. -/
noncomputable def endRepresentable : (endPresheaf X ⋙ forget _).RepresentableBy (endObject X) where
  homEquiv := {
    toFun := fromPoint X
    invFun := toPoint X
    left_inv f := by
      apply equalizer.hom_ext
      exact (equalizer.lift_ι _ _).trans (curry_uncurry _)
    right_inv f := by
      apply Subtype.ext
      apply Family.ext
      change uncurry (toPoint X f ≫ equalizer.ι _ _) = _
      exact (congrArg (fun k => uncurry k) (equalizer.lift_ι _ _)).trans (uncurry_curry _)
  }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply Family.ext
    change uncurry ((f ≫ g) ≫ equalizer.ι _ _) = X ◁ f ≫ uncurry (g ≫ equalizer.ι _ _)
    rw [Category.assoc, uncurry_natural_left]

@[instance_reducible] noncomputable def groupEndMonoid : MonObj (endObject X) :=
  MonObj.ofRepresentableBy (endObject X) (endPresheaf X) (endRepresentable X)

end OMA.MO17742.InternalGroupEnd
end

section
/-!
# Global automorphisms of an internal group

A multiplication-preserving map between group objects preserves the identity.
At the terminal parameter, multiplication-preserving endomorphism families are
therefore exactly endomorphisms in the category of internal groups.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits OMA.MO17742.InternalUnits
open scoped MonObj

namespace OMA.MO17742.InternalGroupEnd

universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private theorem lift_terminal_eval {S X : C} (a : S ⟶ X) (t : S ⟶ 𝟙_ C)
    (f : InternalEnd.Family X (𝟙_ C)) :
    lift a t ≫ f.app = a ≫ InternalEnd.atUnit X f := by
  change _ = a ≫ (ρ_ X).inv ≫ f.app
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact toUnit_unique _ _

/-- The product equation on all generalized points characterizes maps of group objects. -/
private theorem postcomp_mul_iff {X : C} [GrpObj X] (f : X ⟶ X) :
    (∀ (S : C) (a b : S ⟶ X), (a*b) ≫ f = (a ≫ f)*(b ≫ f)) ↔ IsMonHom f := by
  constructor
  · intro h
    constructor
    · rw [MonObj.one_eq_one]
      have h1 := h (𝟙_ C) 1 1
      rw [one_mul] at h1
      let e := (1 : 𝟙_ C ⟶ X) ≫ f
      change e = 1
      apply mul_left_cancel (a := e)
      simpa only [mul_one] using h1.symm
    · rw [MonObj.mul_eq_mul, h]
      simp only [Hom.mul_def, lift_fst_comp_snd_comp,lift_fst_snd,Category.id_comp]
  · intro hf S a b
    exact MonObj.mul_comp a b f

theorem terminal_preserves_iff {X : C} [GrpObj X] (f : InternalEnd.Family X (𝟙_ C)) :
    f ∈ endomorphisms X (𝟙_ C) ↔ IsMonHom (InternalEnd.atUnit X f) := by
  change preserves f ↔ _
  simp only [preserves,eval,lift_terminal_eval]
  exact ⟨fun h => (postcomp_mul_iff _).mp (fun S a b => h S a b (toUnit _)),
    fun h S a b _ => (postcomp_mul_iff _).mpr h S a b⟩

/-- Global multiplicative families are endomorphisms of the bundled internal group. -/
def globalEndEquiv (X : C) [GrpObj X] :
    endomorphisms X (𝟙_ C) ≃* End (Grp.mk X) where
  toFun f := by
    let := (terminal_preserves_iff _).mp f.property
    exact Grp.ofHom (InternalEnd.atUnit X f.val)
  invFun f := ⟨(InternalEnd.atUnit X).symm f.hom.hom,
    (terminal_preserves_iff _).mpr (by rw [MulEquiv.apply_symm_apply]; infer_instance)⟩
  left_inv f := Subtype.ext ((InternalEnd.atUnit X).symm_apply_apply _)
  right_inv f := Grp.hom_ext _ _ ((InternalEnd.atUnit X).apply_symm_apply _)
  map_mul' f g := Grp.hom_ext _ _ ((InternalEnd.atUnit X).map_mul f.val g.val)

/-- The invertible global multiplicative families give the external automorphism group. -/
def globalAutEquiv (X : C) [GrpObj X] :
    (endomorphisms X (𝟙_ C))ˣ ≃* Aut (Grp.mk X) :=
  (Units.mapEquiv (globalEndEquiv X)).trans (Aut.unitsEndEquivAut (Grp.mk X))

/-- The global points of any internal group representing the presheaf of
invertible multiplicative families recover the automorphisms of X in Grp C. -/
def globalPointsEquivAut (X : C) [GrpObj X] (U : Grp C)
    (e : yonedaGrp.obj U ≅ endPresheaf X ⋙ MonCat.units) :
    (𝟙_ C ⟶ U.X) ≃* Aut (Grp.mk X) :=
  ((e.app (Opposite.op (𝟙_ C))).groupIsoToMulEquiv).trans (globalAutEquiv X)

/-- Any group object acting by automorphisms supplies a homomorphism on global points. -/
def globalPointsToAut (X : C) [GrpObj X] (G : Grp C)
    (e : yonedaGrp.obj G ⟶ endPresheaf X ⋙ MonCat.units) :
    (𝟙_ C ⟶ G.X) →* Aut (Grp.mk X) :=
  (globalAutEquiv X).toMonoidHom.comp (e.app (Opposite.op (𝟙_ C))).hom

variable (X : C) [GrpObj X] [Closed X] [Closed (X ⊗ X)] [HasEqualizers C]

noncomputable local instance : MonObj (endObject X) := groupEndMonoid X

/-- Internal units of the monoid of multiplicative endomorphisms of X. -/
noncomputable def automorphismGroup : Grp C :=
  letI := unitsGroup (endObject X)
  ⟨unitsObject (endObject X)⟩

/-- The constructed internal group represents invertible multiplicative endomorphism
families, naturally in the parameter. -/
noncomputable def automorphismPointsIso :
    yonedaGrp.obj (automorphismGroup X) ≅ endPresheaf X ⋙ MonCat.units :=
  (yonedaGrpObjIsoOfRepresentableBy (unitsObject (endObject X)) (unitPresheaf _)
    (InternalUnits.representable _)) ≪≫
  Functor.isoWhiskerRight (yonedaMonObjIsoOfRepresentableBy (endObject X) (endPresheaf X)
    (endRepresentable X)) MonCat.units

/-- Global points of the constructed group recover the external group of automorphisms. -/
noncomputable def automorphismGlobalPoints :
    (𝟙_ C ⟶ (automorphismGroup X).X) ≃* Aut (Grp.mk X) :=
  globalPointsEquivAut X _ (automorphismPointsIso X)

end OMA.MO17742.InternalGroupEnd
end

section
/-! Actions by automorphisms of an internal group are represented by its
internal automorphism group. A group action preserves the internal multiplication
when its action preserves products of generalized points for every parameter. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed Opposite
open scoped MonObj

namespace OMA.MO17742.GroupActions
open InternalEnd ActionFamilies
open InternalGroupEnd (endomorphisms endPresheaf automorphismGroup automorphismPointsIso)
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G X : C} [GrpObj G] [GrpObj X]

def Multiplicative (a : ModObj G X) : Prop :=
  ∀ (T : C) (g : T ⟶ G) (x y : T ⟶ X),
    lift g (x*y) ≫ a.smul = (lift g x ≫ a.smul) * (lift g y ≫ a.smul)

abbrev Actions (G X : C) [GrpObj G] [GrpObj X] := {a : ModObj G X // Multiplicative a}
abbrev Transformations (G X : C) [GrpObj G] [GrpObj X] := yonedaGrpObj G ⟶ endPresheaf X ⋙ MonCat.units

private def actionEnd (a : Actions G X) (T : C) : (T ⟶ G) →* endomorphisms X T :=
  (actionHom a.val T).codRestrict _ fun g => by
    intro S x y t
    change eval (acted a.val g) t (x*y) = eval (acted a.val g) t x * eval (acted a.val g) t y
    simpa only [eval_acted] using a.property S (t ≫ g) x y

def ofAction (a : Actions G X) : Transformations G X where
  app T := GrpCat.ofHom (actionEnd a T.unop).toHomUnits
  naturality {S T} i := by
    apply GrpCat.hom_ext
    ext g : 1
    change unop S ⟶ G at g
    apply Units.ext
    apply Subtype.ext
    change acted a.val (i.unop ≫ g) = restrict X i.unop (acted a.val g)
    apply ext_eval
    intro R t x
    rw [eval_restrict,eval_acted,eval_acted,Category.assoc]

def forgetful (X : C) [GrpObj X] : endPresheaf X ⋙ MonCat.units ⟶ autoFamilies X where
  app T := GrpCat.ofHom (Units.map (endomorphisms X T.unop).subtype)
  naturality {S T} i := by
    apply GrpCat.hom_ext
    ext f : 1
    apply Units.ext
    rfl

theorem forget_ofAction (a : Actions G X) :
    ofAction a ≫ forgetful X = ActionFamilies.ofAction a.val := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  ext g : 1
  apply Units.ext
  rfl

theorem forget_injective : Function.Injective
    (fun b : Transformations G X => b ≫ forgetful X) := by
  intro b c eq
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  ext g : 1
  apply Units.ext
  apply Subtype.ext
  exact congrArg Units.val (congr($(NatTrans.congr_app eq T) g))

def toAction (b : Transformations G X) : Actions G X := by
  refine ⟨ActionFamilies.toAction (b ≫ forgetful X), ?_⟩
  intro T g x y
  simp only [toAction_lift]
  let f : (endomorphisms X T)ˣ := (b.app (op T)).hom g
  exact f.val.property T x y (𝟙 T)

/-- Actions by group automorphisms correspond to transformations to invertible
families that preserve the group law. -/
def equivalence : Actions G X ≃ Transformations G X where
  toFun := ofAction
  invFun := toAction
  left_inv a := by
    apply Subtype.ext
    change ActionFamilies.toAction (ofAction a ≫ forgetful X) = a.val
    rw [forget_ofAction]
    exact ActionFamilies.equivalence.left_inv a.val
  right_inv b := by
    apply forget_injective
    change ofAction (toAction b) ≫ forgetful X = b ≫ forgetful X
    rw [forget_ofAction]
    exact ActionFamilies.equivalence.right_inv (b ≫ forgetful X)

variable (X : C) [GrpObj X] [Closed X] [Closed (X ⊗ X)] [HasEqualizers C]

/-- The automorphism group of an internal group represents actions on it by
group automorphisms. -/
noncomputable def actionsEquiv (G : Grp C) :
    (G ⟶ automorphismGroup X) ≃ Actions G.X X :=
  (yonedaGrpFullyFaithful.homEquiv (X := G) (Y := automorphismGroup X)).trans
    ((Iso.homCongr (Iso.refl _) (automorphismPointsIso X)).trans equivalence.symm)

/-- Restriction of a multiplication-preserving action corresponds to
precomposition of the classifying homomorphism. -/
theorem actions_natural {G H : Grp C} (k : H ⟶ G) (f : G ⟶ automorphismGroup X) :
    (actionsEquiv X H (k ≫ f)).val.smul = (k.hom.hom ▷ X) ≫ (actionsEquiv X G f).val.smul := by
  change point ((𝟙 _ ≫ yonedaGrp.map (k ≫ f) ≫ (automorphismPointsIso X).hom) ≫ forgetful X)
    (fst H.X X) (snd H.X X) = (k.hom.hom ▷ X) ≫
      point ((𝟙 _ ≫ yonedaGrp.map f ≫ (automorphismPointsIso X).hom) ≫ forgetful X)
        (fst G.X X) (snd G.X X)
  simp [point_natural]
  rfl

end OMA.MO17742.GroupActions
end

#print axioms OMA.MO17742.Symmetry.actionsEquiv
#print axioms OMA.MO17742.Symmetry.actions_natural
#print axioms OMA.MO17742.Symmetry.globalPoints
#print axioms OMA.MO17742.GroupActions.actionsEquiv
#print axioms OMA.MO17742.GroupActions.actions_natural
#print axioms OMA.MO17742.InternalGroupEnd.automorphismGlobalPoints
#print axioms OMA.MO17742.Symmetry.globalActionHom_classified
