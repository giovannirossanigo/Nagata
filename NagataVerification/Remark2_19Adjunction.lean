import NagataVerification.Construction2_30Geometry
import Mathlib.CategoryTheory.Adjunction.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits Opposite TopologicalSpace PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}} {A B : Type u}
  [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The contravariant functor of global sections. -/
noncomputable def globalSections : PointedMonoidScheme.{u}ᵒᵖ ⥤ PointedCommMonCat.{u} :=
  forgetToSheafedSpace.op ⋙ SheafedSpace.Γ

/-- Pullback of global sections along a scheme morphism. -/
noncomputable abbrev globalSectionMap (f : X ⟶ Y) :
    globalSections.obj (op Y) →*₀ globalSections.obj (op X) := globalSections.map f.op

@[simp] theorem globalSectionMap_comp {Z : PointedMonoidScheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    globalSectionMap (f ≫ g) = (globalSectionMap f).comp (globalSectionMap g) :=
  globalSections.map_comp g.op f.op

theorem globalCoefficientMap_comp (j : Y ⟶ X) (f : X ⟶ affine A) :
    globalCoefficientMap (j ≫ f) = (globalSectionMap j).comp (globalCoefficientMap f) := by
  ext a
  rfl

@[simp] theorem globalCoefficientMap_affineMap (h : A →*₀ B) :
    globalCoefficientMap (affineMap h) = (coefficientSection ⊤).comp h := by
  ext a
  exact affineSectionMap_coefficient h ⊤ a

/-- A morphism to an affine scheme is determined by the images of its coefficients. -/
theorem globalCoefficientMap_injective :
    Function.Injective (globalCoefficientMap (X := X) (A := A)) := by
  intro f g h
  apply hom_ext_affine_opens
  intro B j _
  have he : coordinateMap (j ≫ f).val = coordinateMap (j ≫ g).val := by
    change (globalSectionsEquiv (A := B)).symm.toMonoidWithZeroHom.comp
        (globalCoefficientMap (j ≫ f)) =
      (globalSectionsEquiv (A := B)).symm.toMonoidWithZeroHom.comp
        (globalCoefficientMap (j ≫ g))
    rw [globalCoefficientMap_comp,globalCoefficientMap_comp,h]
  exact (Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j ≫ f).property)).symm.trans
    ((congrArg affineMap he).trans
      (Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j ≫ g).property)))

private theorem sections_ext {s t : globalSections.obj (op X)}
    (h : ∀ x : X.toSheafedSpace, ∃ (V : PointedMonoidScheme.{u}) (i : V ⟶ X),
      SheafedSpace.IsOpenImmersion i.val ∧ x ∈ Set.range i.val.hom.base ∧
      globalSectionMap i s = globalSectionMap i t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext X.toSheafedSpace.IsSheaf
  intro x _
  obtain ⟨V,i,hi,⟨y,hy⟩,eq⟩ := h x
  let W := hi.base_open.functor.obj ⊤
  have : IsIso (i.val.hom.c.app (op W)) := hi.c_iso ⊤
  refine ⟨W,le_top,⟨y,trivial,hy⟩,
    (ConcreteCategory.bijective_of_isIso (i.val.hom.c.app (op W))).injective ?_⟩
  exact (i.val.hom.c.naturality_apply (homOfLE (show W ≤ ⊤ from le_top)).op s).trans
    ((congrArg (_ : _ → _) eq).trans
      (i.val.hom.c.naturality_apply (homOfLE (show W ≤ ⊤ from le_top)).op t).symm)

/-- Local affine maps associated to a homomorphism into global sections
agree on intersections and therefore glue to a morphism to the spectrum. -/
theorem globalCoefficientMap_surjective :
    Function.Surjective (globalCoefficientMap (X := X) (A := A)) := by
  intro h
  choose B j hj x hx using exists_affineChart X
  let k (i : X.toSheafedSpace) : A →*₀ B i :=
    (globalSectionsEquiv (A := B i)).symm.toMonoidWithZeroHom.comp
      ((globalSectionMap (j i)).comp h)
  let g (i : X.toSheafedSpace) := affineMap (k i)
  have coeff (i : X.toSheafedSpace) :
      globalCoefficientMap (g i) = (globalSectionMap (j i)).comp h := by
    rw [globalCoefficientMap_affineMap]
    apply MonoidWithZeroHom.ext
    intro a
    exact (globalSectionsEquiv (A := B i)).apply_symm_apply _
  have compat (i t : X.toSheafedSpace) :
      openBaseChangeFst (j i) (j t) ≫ g i = openBaseChangeSnd (j i) (j t) ≫ g t := by
    apply globalCoefficientMap_injective
    rw [globalCoefficientMap_comp,globalCoefficientMap_comp,coeff,coeff]
    rw [← MonoidWithZeroHom.comp_assoc,← MonoidWithZeroHom.comp_assoc,
      ← globalSectionMap_comp,← globalSectionMap_comp,(openBaseChange_isPullback (j i) (j t)).w]
  obtain ⟨f,hf,_⟩ := existsUnique_openCover_desc j (fun t => ⟨t,x t,hx t⟩) g compat
  refine ⟨f,?_⟩
  ext a
  apply sections_ext
  intro t
  refine ⟨affine (B t),j t,hj t,⟨x t,hx t⟩,?_⟩
  have eq := congrArg (fun v => globalCoefficientMap v a) (hf t)
  rw [globalCoefficientMap_comp,coeff] at eq
  exact eq

/-- The natural correspondence underlying the global-sections adjunction. -/
noncomputable def spectrumHomEquiv (X : PointedMonoidScheme.{u}) (A : PointedCommMonCat.{u}) :
    (X ⟶ affine A) ≃ (A ⟶ globalSections.obj (op X)) :=
  Equiv.ofBijective globalCoefficientMap ⟨globalCoefficientMap_injective,globalCoefficientMap_surjective⟩

/-- Global sections, viewed as a functor to the opposite category of monoids,
is left adjoint to the spectrum functor on all pointed monoid schemes. -/
noncomputable def globalSectionsSpectrumAdjunction :
    globalSections.rightOp ⊣ spectrumFunctor.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X A => {
      toFun := fun h => (spectrumHomEquiv X A.unop).symm h.unop
      invFun := fun g => ((spectrumHomEquiv X A.unop) g).op
      left_inv := fun h => by simp
      right_inv := fun g => by simp }
    homEquiv_naturality_left_symm := by
      intro X' X A f g
      apply Quiver.Hom.unop_inj
      exact globalCoefficientMap_comp f g
    homEquiv_naturality_right := by
      intro X A B f g
      apply globalCoefficientMap_injective
      change spectrumHomEquiv X B.unop ((spectrumHomEquiv X B.unop).symm _) = _
      rw [Equiv.apply_symm_apply]
      change _ = globalCoefficientMap (_ ≫ affineMap g.unop)
      rw [globalCoefficientMap_comp_affineMap]
      change _ = ((spectrumHomEquiv X A.unop) ((spectrumHomEquiv X A.unop).symm f.unop)).comp g.unop
      rw [Equiv.apply_symm_apply]
      rfl }

end NagataVerification.PointedMonoidScheme
