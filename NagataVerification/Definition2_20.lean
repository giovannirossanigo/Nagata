import NagataVerification.FiberProductsAndGluing

set_option linter.style.header false

/-!
# Definition 2.20 — immersions

Open immersions are defined in the scheme category and proved
equivalent to identification with an open restriction over the target.
Affine morphisms are defined by affine inverse images, with identity and
composition proved. Closed immersions are described by affine quotient
presentations, and every surjective affine homomorphism gives one.
Definition2_20Affine verifies that the resulting inverse images of affine
opens are affine.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Open immersion in the category of pointed monoid schemes. -/
def IsOpenImmersion (f : X ⟶ Y) : Prop :=
  AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val

/-- A factorization of open immersions can be chosen with open first map. -/
theorem IsOpenImmersion.factor_through {j : Y ⟶ X} {f : Z ⟶ X}
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion j.val] [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val]
    (sub : Set.range f.val.hom.base ⊆ Set.range j.val.hom.base) :
    ∃ r : Z ⟶ Y, AlgebraicGeometry.SheafedSpace.IsOpenImmersion r.val ∧ r ≫ j = f := by
  let r := PointedMonoidSheafedSpace.openImmersionLift j.val f.val sub
  have hr : r ≫ j.val = f.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  exact ⟨⟨r, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (hr ▸ f.property)⟩,
    PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion _ _ _, Subtype.ext hr⟩

/-- An open immersion identifies its source with an open restriction, over the target. -/
theorem IsOpenImmersion.exists_iso_restrict (f : X ⟶ Y) (hf : IsOpenImmersion f) :
    ∃ (U : Opens Y.toSheafedSpace) (e : X ≅ Y.restrict U), e.hom ≫ Y.ofRestrict U = f := by
  let _ : AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val := hf
  let U := hf.base_open.functor.obj ⊤
  let g := Y.ofRestrict U
  have hr : Set.range f.val.hom.base = Set.range g.val.hom.base := by
    change Set.range f.val.hom.base = Set.range (Subtype.val : U → Y.toSheafedSpace)
    rw [Subtype.range_coe]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, trivial, rfl⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
  let e := AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoOfRangeEq
    f.val.hom g.val.hom hr
  refine ⟨U, isoOfSheafedSpaceIso (AlgebraicGeometry.SheafedSpace.isoMk e), ?_⟩
  apply Subtype.ext
  apply InducedCategory.hom_ext
  exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift_fac
    g.val.hom f.val.hom (le_of_eq hr)

/-- Identification with an actual open restriction implies open immersion. -/
theorem isOpenImmersion_of_iso_restrict (U : Opens Y.toSheafedSpace)
    (e : X ≅ Y.restrict U) : IsOpenImmersion (e.hom ≫ Y.ofRestrict U) := by
  have hi : CategoryTheory.IsIso e.hom.val := by
    change CategoryTheory.IsIso (forgetToSheafedSpace.map e.hom)
    infer_instance
  change AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    (e.hom.val ≫ (Y.ofRestrict U).val)
  exact AlgebraicGeometry.SheafedSpace.IsOpenImmersion.comp _ _

/-- The open-immersion predicate agrees with the manuscript's restricted-sheaf definition. -/
theorem isOpenImmersion_iff_exists_iso_restrict (f : X ⟶ Y) :
    IsOpenImmersion f ↔ ∃ (U : Opens Y.toSheafedSpace) (e : X ≅ Y.restrict U),
      e.hom ≫ Y.ofRestrict U = f := by
  constructor
  · exact IsOpenImmersion.exists_iso_restrict f
  · rintro ⟨U, e, rfl⟩
    exact isOpenImmersion_of_iso_restrict U e

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- An affine morphism has affine inverse images of all affine open subschemes. -/
def IsAffineMorphism (f : X ⟶ Y) : Prop :=
  ∀ U : Opens Y.toSheafedSpace, IsAffine (Y.restrict U) →
    IsAffine (X.restrict ((Opens.map f.val.hom.base).obj U))

/-- Identity morphisms are affine. -/
theorem isAffineMorphism_id (X : PointedMonoidScheme.{u}) : IsAffineMorphism (𝟙 X) :=
  fun _ h => h

/-- Affine morphisms compose. -/
theorem IsAffineMorphism.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsAffineMorphism f) (hg : IsAffineMorphism g) : IsAffineMorphism (f ≫ g) := by
  intro U hU
  exact hf ((Opens.map g.val.hom.base).obj U) (hg U hU)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits PointedMonoidSpectrum
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {T X Y : PointedMonoidScheme.{u}}

/-- Every affine open has affine inverse image, with a surjective structural
map on coordinates. The square specifies the entire inverse image over that open. -/
def IsClosedImmersion (f : X ⟶ Y) : Prop :=
  ∀ (A : PointedCommMonCat.{u}) (j : affine A ⟶ Y), AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    j.val → ∃ (B : PointedCommMonCat.{u}) (k : A →*₀ B) (l : affine B ⟶ X),
      Function.Surjective k ∧ IsPullback l (affineMap k) f j

/-- A surjective map of affine coordinates defines a closed immersion of schemes. -/
theorem affineMap_isClosedImmersion {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) (hk : Function.Surjective k) : IsClosedImmersion (affineMap k) := by
  intro C j _
  let t := coordinateMap j.val
  have e : affineMap t = j := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ j.property)
  refine ⟨.of (pointedPushout k t), pointedPushoutInr k t, affineMap (pointedPushoutInl k t),
    pointedPushoutInr_surjective _ _ hk, ?_⟩
  exact e ▸ affine_pushout_isPullback k t

/-- Equality on maps into a scheme is affine-locally cut out by a congruence.
This is the representable closed-diagonal condition, expressed on affine tests. -/
def HasClosedDiagonal (p : X ⟶ Y) : Prop :=
  ∀ (B : PointedCommMonCat.{u}) (f g : affine B ⟶ X), f ≫ p = g ≫ p →
    ∃ (C : PointedCommMonCat.{u}) (k : B →*₀ C), Function.Surjective k ∧
      affineMap k ≫ f = affineMap k ≫ g ∧ ∀ (T : PointedMonoidScheme.{u}) (t : T ⟶ affine B),
        t ≫ f = t ≫ g → ∃! l : T ⟶ affine C, l ≫ affineMap k = t

/-- In any scheme representing the relative self-product, the actual diagonal is
a closed immersion whenever the equality locus on every affine test is a quotient. -/
theorem HasClosedDiagonal.isClosedImmersion {p : X ⟶ Y} (h : HasClosedDiagonal p)
    {P : PointedMonoidScheme.{u}} (a b : P ⟶ X) (hp : IsPullback a b p p)
    (d : X ⟶ P) (ha : d ≫ a = 𝟙 X) (hb : d ≫ b = 𝟙 X) : IsClosedImmersion d := by
  intro A j _
  let f := j ≫ a
  let g := j ≫ b
  have w : f ≫ p = g ≫ p := (Category.assoc _ _ _).trans
    ((congrArg (j ≫ ·) hp.w).trans (Category.assoc _ _ _).symm)
  obtain ⟨C, k, hk, he, hl⟩ := h A f g w
  let v := affineMap k
  have wd : (v ≫ f) ≫ d = v ≫ j := by
    apply hp.hom_ext
    · simp only [Category.assoc, ha, Category.comp_id, f]
    · rw [Category.assoc, hb, Category.comp_id, Category.assoc]
      exact he
  refine ⟨C, k, v ≫ f, hk, IsPullback.of_isLimit' ⟨wd⟩ ?_⟩
  apply PullbackCone.isLimitAux'
  intro c
  have cf : c.snd ≫ f = c.fst := by
    change c.snd ≫ j ≫ a = _
    rw [← Category.assoc, ← c.condition, Category.assoc, ha, Category.comp_id]
  have cg : c.snd ≫ g = c.fst := by
    change c.snd ≫ j ≫ b = _
    rw [← Category.assoc, ← c.condition, Category.assoc, hb, Category.comp_id]
  let U := hl c.pt c.snd (cf.trans cg.symm)
  let l := U.choose
  have hv : l ≫ v = c.snd := U.choose_spec.1
  exact ⟨l, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hv).trans cf),
    hv, fun {_} _ eq => U.choose_spec.2 _ eq⟩

end NagataVerification.PointedMonoidScheme
