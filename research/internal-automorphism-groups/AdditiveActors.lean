import Mathlib

/-!
# Translation actions in a preadditive cartesian category

The cartesian structure supplies an internal group object on every object of
a preadditive category. An internal group action on X is classified by its value
at the identity of X.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Preadditive
open scoped MonObj

namespace OMA.MO17742.AdditiveActors

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

/-- An action is determined by its restriction to the two summands of the
binary biproduct. -/
private theorem prod_ext {G X Y : C} {f g : G ⊗ X ⟶ Y}
    (l : lift (𝟙 G) 0 ≫ f = lift (𝟙 G) 0 ≫ g)
    (r : lift 0 (𝟙 X) ≫ f = lift 0 (𝟙 X) ≫ g) : f = g :=
  BinaryCofan.IsColimit.hom_ext
    (binaryBiconeIsBilimitOfLimitConeOfIsLimit (tensorProductIsBinaryProduct G X)).isColimit l r

/-- Pull back the addition action on X along a homomorphism f. -/
@[instance_reducible] def translation {G X : C} (f : G ⟶ X) : ModObj G X where
  smul := fst G X ≫ f + snd G X
  one_smul := by
    change (0 ▷ X) ≫ _ = (λ_ X).hom
    simp [leftUnitor_hom]
  mul_smul := by
    change ((fst G G + snd G G) ▷ X) ≫ _ =
      (α_ G G X).hom ≫ G ◁ (fst G X ≫ f + snd G X) ≫ (fst G X ≫ f + snd G X)
    simp [add_assoc]

/-- Evaluate at the additive identity in the object acted on. -/
def classifier {G X : C} (a : ModObj G X) : G ⟶ X :=
  lift (𝟙 G) 0 ≫ a.smul

theorem action_eq {G X : C} (a : ModObj G X) :
    a.smul = fst G X ≫ classifier a + snd G X := by
  apply prod_ext
  · simp [classifier]
  · let := a
    have unital := one_smul (M := X ⟶ G) (𝟙 X)
    simpa [Hom.smul_def,Hom.one_def] using unital

private theorem action_ext {G X : C} {a b : ModObj G X} (h : a.smul = b.smul) : a = b := by
  cases a
  cases b
  congr

/-- The object X, acting by addition, represents actions on X under restriction
along arbitrary maps in the preadditive category. -/
def actionsEquiv (G X : C) : (G ⟶ X) ≃ ModObj G X where
  toFun := translation
  invFun := classifier
  left_inv f := by
    change lift (𝟙 G) 0 ≫ (fst G X ≫ f + snd G X) = f
    simp
  right_inv a := by
    apply action_ext
    exact (action_eq a).symm

/-- A generalized element of the acting group preserves addition on generalized
elements of the target. Inverse group elements already provide inverse actions. -/
def AdditiveInPoint {G X : C} [MonObj G] (a : ModObj G X) : Prop :=
  ∀ (T : C) (g : T ⟶ G) (x y : T ⟶ X),
    lift g (x+y) ≫ a.smul = lift g x ≫ a.smul + lift g y ≫ a.smul

theorem additive_iff_trivial {G X : C} (a : ModObj G X) :
    AdditiveInPoint a ↔ a.smul = CartesianMonoidalCategory.snd G X := by
  constructor
  · intro h
    have hz := h G (𝟙 G) 0 0
    simp only [add_zero] at hz
    have noShift : classifier a = 0 := by
      change classifier a = classifier a + classifier a at hz
      exact add_left_cancel (show classifier a + 0 = classifier a + classifier a by simpa using hz) |>.symm
    simp [action_eq a, noShift]
  · intro trivial T g x y
    simp [trivial]

theorem translation_natural {A G X : C} (h : A ⟶ G) (f : G ⟶ X) :
    (translation (h ≫ f)).smul = (h ▷ X) ≫ (translation f).smul := by
  change fst A X ≫ h ≫ f + snd A X = (h ▷ X) ≫ (fst G X ≫ f + snd G X)
  simp

/-- The underlying ambient arrow of a morphism between the canonical internal
group objects, with inverse given by regarding any additive arrow as a group hom. -/
def groupHomEquiv (G X : C) : ((⟨G⟩ : Grp C) ⟶ (⟨X⟩ : Grp C)) ≃ (G ⟶ X) where
  toFun f := f.hom.hom
  invFun f := Grp.homMk'' f
  left_inv f := by ext; rfl
  right_inv _ := rfl

def actorEquiv (G X : C) :
    ((⟨G⟩ : Grp C) ⟶ (⟨X⟩ : Grp C)) ≃ ModObj G X :=
  (groupHomEquiv G X).trans (actionsEquiv G X)

private theorem unique_mul (G : C) (m : MonObj G) : m.mul = fst G G + snd G G := by
  let := m
  apply prod_ext
  · have h := MonObj.lift_comp_one_right (𝟙 G) (0 : G ⟶ 𝟙_ C)
    simpa using h
  · have h := MonObj.lift_comp_one_left (0 : G ⟶ 𝟙_ C) (𝟙 G)
    simpa using h

/-- All internal group structures on a given object coincide with its canonical
additive structure. -/
theorem unique_group (G : C) (a b : GrpObj G) : a = b :=
  GrpObj.ext a b (MonObj.ext a.toMonObj b.toMonObj
    ((unique_mul G a.toMonObj).trans (unique_mul G b.toMonObj).symm))

private abbrev canonical (G : C) : GrpObj G := inferInstance
abbrev canonicalGroup (G : C) : Grp C := ⟨G⟩

def actorForAll (A : Grp C) (X : C) :
    (A ⟶ (⟨X⟩ : Grp C)) ≃ ModObj A.X X := by
  cases A with
  | @mk G s =>
    have hs := unique_group G s (canonical G)
    subst s
    exact actorEquiv G X

private theorem trivial_action (G X : C) :
    (translation (0 : G ⟶ X)).smul = snd G X := by
  change fst G X ≫ 0 + snd G X = snd G X
  simp

/-- The unit object represents actions by automorphisms, since such actions are
all trivial on a preadditive category. -/
def automorphismActorEquiv (G X : C) :
    (canonicalGroup G ⟶ canonicalGroup (𝟙_ C)) ≃
      {a : ModObj G X // AdditiveInPoint a} :=
  (groupHomEquiv G (𝟙_ C)).trans {
    toFun := fun _ => ⟨translation 0, (additive_iff_trivial _).2 (trivial_action G X)⟩
    invFun := fun _ => toUnit _
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun a => Subtype.ext (action_ext ((trivial_action G X).trans
      ((additive_iff_trivial _).1 a.property).symm)) }

def automorphismActorForAll (A : Grp C) (X : C) :
    (A ⟶ canonicalGroup (𝟙_ C)) ≃
      {a : ModObj A.X X // AdditiveInPoint a} := by
  cases A with
  | @mk G s =>
    have hs := unique_group G s (canonical G)
    subst s
    exact automorphismActorEquiv G X

theorem globalPointsSubsingleton (X : C) : Subsingleton (𝟙_ C ⟶ X) :=
  ⟨fun f g => ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)).eq_of_src f g⟩

section IntegerWitness
attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

abbrev Z : AddCommGrpCat := AddCommGrpCat.of ℤ
private abbrev negZ : Aut Z := (AddEquiv.neg ℤ).toAddCommGrpIso

private theorem negZ_ne : negZ ≠ Iso.refl Z := by
  intro eq
  have h := congrArg (fun i : Aut Z => i.hom (1 : ℤ)) eq
  change -(1 : ℤ) = 1 at h
  norm_num at h

private theorem internal_ne :
    (Grp.mkIso (G := canonicalGroup Z) (H := canonicalGroup Z) negZ) ≠ Iso.refl _ := by
  intro eq
  have h := congrArg (fun i : Aut (canonicalGroup Z) => i.hom.hom.hom (1 : ℤ)) eq
  change -(1 : ℤ) = 1 at h
  norm_num at h

/-- The translation actor's global points cannot be identified with the
external automorphisms of the integer group in the category of abelian groups. -/
theorem global_points_not_external : ¬ Nonempty ((𝟙_ AddCommGrpCat ⟶ Z) ≃ Aut Z) := by
  rintro ⟨e⟩
  let := globalPointsSubsingleton Z
  let := e.surjective.subsingleton
  exact negZ_ne (Subsingleton.elim _ _)

/-- The actor for actions by group automorphisms is terminal, although the
integer internal group has both its identity and negation as automorphisms. -/
theorem global_points_not_internal_aut :
    ¬ Nonempty ((𝟙_ AddCommGrpCat.{0} ⟶ 𝟙_ AddCommGrpCat.{0}) ≃ Aut (canonicalGroup Z)) := by
  rintro ⟨e⟩
  let source : Subsingleton (𝟙_ AddCommGrpCat.{0} ⟶ 𝟙_ AddCommGrpCat.{0}) :=
    globalPointsSubsingleton _
  have target : Subsingleton (Aut (canonicalGroup Z)) := e.surjective.subsingleton
  exact internal_ne (target.elim _ _)

end IntegerWitness

#print axioms actorEquiv
#print axioms additive_iff_trivial
#print axioms actorForAll
#print axioms automorphismActorForAll
#print axioms global_points_not_external
#print axioms global_points_not_internal_aut

end OMA.MO17742.AdditiveActors
