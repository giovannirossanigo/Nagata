import NagataVerification.Definition2_20

set_option linter.style.header false

/-!
# Definition 2.31 — schematic density

An open immersion is schematically dense if its map of structure sheaves is
injective on sections over every open. The affine test below allows the open
to be covered by maps from localizations with injective coordinate maps.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite TopologicalSpace PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- Sectionwise injectivity of the comparison to the direct image of the structure sheaf. -/
def InjectiveOnSections (f : X ⟶ Y) : Prop :=
  ∀ V : Opens Y.toSheafedSpace, Function.Injective (f.val.hom.c.app (op V))

/-- An open immersion with injective structure-sheaf comparison. -/
def IsSchematicallyDense (j : X ⟶ Y) : Prop := IsOpenImmersion j ∧ InjectiveOnSections j

private def agreeAfter (f : X ⟶ Y) (V : Opens Y.toSheafedSpace)
    (s t : Y.toSheafedSpace.presheaf.obj (op V)) : Prop :=
  f.val.hom.c.app (op V) s = f.val.hom.c.app (op V) t

private theorem agreeAfter_comp {f : X ⟶ Y} {V : Opens Y.toSheafedSpace}
    {s t : Y.toSheafedSpace.presheaf.obj (op V)} (h : agreeAfter f V s t) (l : Z ⟶ X) :
    agreeAfter (l ≫ f) V s t :=
  congrArg (l.val.hom.c.app (op ((Opens.map f.val.hom.base).obj V))) h

/-- Sectionwise injectivity is preserved by composition. -/
theorem InjectiveOnSections.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : InjectiveOnSections f)
    (hg : InjectiveOnSections g) : InjectiveOnSections (f ≫ g) := by
  intro V
  exact (hf ((Opens.map g.val.hom.base).obj V)).comp (hg V)

/-- Pullback by an isomorphism is injective on every open. -/
theorem injectiveOnSections_of_isIso (f : X ⟶ Y) [IsIso f] : InjectiveOnSections f := by
  intro V s t eq
  have h := agreeAfter_comp (show agreeAfter f V s t from eq) (inv f)
  rw [IsIso.inv_hom_id] at h
  exact h

private theorem affineMap_injectiveOnGlobalSections {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) (hk : Function.Injective k) :
    Function.Injective ((affineMap k).val.hom.c.app (op (⊤ : Opens (affine A).toSheafedSpace))) := by
  intro s t eq
  obtain ⟨a,rfl⟩ := coefficientSection_top_bijective.surjective s
  obtain ⟨b,rfl⟩ := coefficientSection_top_bijective.surjective t
  change affineSectionMap k ⊤ _ = affineSectionMap k ⊤ _ at eq
  simp only [affineSectionMap_coefficient] at eq
  exact congrArg (coefficientSection ⊤) (hk (coefficientSection_top_bijective.injective eq))

/-- Injective coordinate maps above affine charts detect schematic dominance,
including for sections over nonaffine opens. -/
theorem injectiveOnSections_of_affine_tests (f : X ⟶ Y)
    (test : ∀ (A : PointedCommMonCat.{u}) (i : affine A ⟶ Y), SheafedSpace.IsOpenImmersion i.val →
      ∃ (B : PointedCommMonCat.{u}) (k : A →*₀ B) (l : affine B ⟶ X),
        Function.Injective k ∧ l ≫ f = affineMap k ≫ i) : InjectiveOnSections f := by
  intro V s t eq
  apply TopCat.Presheaf.IsSheaf.section_ext Y.toSheafedSpace.IsSheaf
  intro x hx
  obtain ⟨A,i,hi,hit,sub⟩ := exists_affine_in_open Y V V.isOpen x hx
  obtain ⟨B,k,l,hk,fac⟩ := test A i hi
  let W := hi.base_open.functor.obj ⊤
  have hW : W ≤ V := by rintro _ ⟨z,_,rfl⟩; exact sub ⟨z,rfl⟩
  have hpre : (Opens.map i.val.hom.base).obj V = ⊤ :=
    top_unique (fun z _ => sub ⟨z,rfl⟩)
  have inj : Function.Injective ((affineMap k).val.hom.c.app (op ((Opens.map i.val.hom.base).obj V))) := by
    rw [hpre]; exact affineMap_injectiveOnGlobalSections k hk
  have H := agreeAfter_comp (show agreeAfter f V s t from eq) l
  rw [fac] at H
  have equ : i.val.hom.c.app (op V) s = i.val.hom.c.app (op V) t := inj H
  have : IsIso (i.val.hom.c.app (op W)) := hi.c_iso ⊤
  obtain ⟨z,hz⟩ := hit
  refine ⟨W,hW,⟨z,trivial,hz⟩,(ConcreteCategory.bijective_of_isIso (i.val.hom.c.app (op W))).injective ?_⟩
  exact (i.val.hom.c.naturality_apply (homOfLE hW).op s).trans
    ((congrArg (_ : _ → _) equ).trans (i.val.hom.c.naturality_apply (homOfLE hW).op t).symm)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
universe u
variable {X Y Z V : PointedMonoidScheme.{u}}

private theorem isIso_sections_of_subset (l : Z ⟶ X) [hl : SheafedSpace.IsOpenImmersion l.val]
    (D : Opens X.toSheafedSpace) (sub : (D : Set _) ⊆ Set.range l.val.hom.base) :
    IsIso (l.val.hom.c.app (op D)) := by
  have eq : hl.base_open.functor.obj ((Opens.map l.val.hom.base).obj D) = D :=
    SetLike.coe_injective (Set.image_preimage_eq_of_subset sub)
  exact eq ▸ hl.c_iso ((Opens.map l.val.hom.base).obj D)

/-- Injectivity of the structure-sheaf comparison is stable under open restriction. -/
theorem InjectiveOnSections.restrict_open {f : X ⟶ Y} (hf : InjectiveOnSections f)
    {j : V ⟶ Y} [hj : SheafedSpace.IsOpenImmersion j.val] {l : Z ⟶ X} {m : Z ⟶ V}
    (sq : IsPullback l m f j) : InjectiveOnSections m := by
  obtain ⟨hl,range⟩ := openPullback_properties sq
  intro W
  let D := hj.base_open.functor.obj W
  have eqD : (Opens.map j.val.hom.base).obj D = W := Opens.map_functor_eq' _ hj.base_open W
  have sub : ((Opens.map f.val.hom.base).obj D : Set _) ⊆ Set.range l.val.hom.base := by
    rw [range]
    rintro x ⟨y,_,hy⟩
    exact ⟨y,hy⟩
  have := isIso_sections_of_subset l ((Opens.map f.val.hom.base).obj D) sub
  have := hj.c_iso W
  rw [← eqD]
  intro s t eq
  obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.val.hom.c.app (op D))).surjective s
  obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.val.hom.c.app (op D))).surjective t
  have E : agreeAfter (m ≫ j) D a b := eq
  rw [← sq.w] at E
  have e := (ConcreteCategory.bijective_of_isIso (l.val.hom.c.app (op ((Opens.map f.val.hom.base).obj D)))).injective E
  exact congrArg (j.val.hom.c.app (op D)) (hf D e)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Sectionwise injectivity descends from any open cover of the target,
provided the comparison above each chart is injective on sections. -/
theorem injectiveOnSections_of_open_cover {ι : Type u} (f : X ⟶ Y) {U V : ι → PointedMonoidScheme.{u}}
    (o : ∀ i, U i ⟶ Y) [ho : ∀ i, SheafedSpace.IsOpenImmersion (o i).val]
    (cover : ∀ y : Y.toSheafedSpace, ∃ i, y ∈ Set.range (o i).val.hom.base)
    (a : ∀ i, V i ⟶ X) (b : ∀ i, V i ⟶ U i)
    (fac : ∀ i, a i ≫ f = b i ≫ o i) (dense : ∀ i, InjectiveOnSections (b i)) : InjectiveOnSections f := by
  intro W s t h
  apply TopCat.Presheaf.IsSheaf.section_ext Y.toSheafedSpace.IsSheaf
  intro y hy
  obtain ⟨i,x,hx⟩ := cover y
  let R := (Opens.map (o i).val.hom.base).obj W
  let N := (ho i).base_open.functor.obj R
  have sub : N ≤ W := by rintro _ ⟨z,hz,rfl⟩; exact hz
  have E := agreeAfter_comp (show agreeAfter f W s t from h) (a i)
  rw [fac i] at E
  have e : (o i).val.hom.c.app (op W) s = (o i).val.hom.c.app (op W) t := dense i R E
  have := (ho i).c_iso R
  refine ⟨N,sub,⟨x,?_,hx⟩,(ConcreteCategory.bijective_of_isIso ((o i).val.hom.c.app (op N))).injective ?_⟩
  · change (o i).val.hom.base x ∈ W; rwa [hx]
  · exact ((o i).val.hom.c.naturality_apply (homOfLE sub).op s).trans
      ((congrArg (_ : _ → _) e).trans ((o i).val.hom.c.naturality_apply (homOfLE sub).op t).symm)

end NagataVerification.PointedMonoidScheme
