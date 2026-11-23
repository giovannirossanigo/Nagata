import NagataVerification.Lemma4_4
import NagataVerification.Definition2_21

set_option linter.style.header false

/-! # Pullback of an invertible ideal along a schematically dominant test

In preparing a strict transform, an invertible ideal can be pulled back to
a scheme where its local generator is a unit on a schematically dominant
test scheme. The generator remains cancellable on the entire source.
-/

namespace NagataVerification.PointedMonoidScheme

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace PointedMonoidSpectrum

universe u
variable {U T X : PointedMonoidScheme.{u}}

/-- If a schematically dominant map to an affine scheme factors through
a principal open, then the defining coefficient is cancellable. -/
theorem InjectiveOnSections.isLeftRegular_of_range_basicOpen
    {B : Type u} [CommMonoidWithZero B] {v : U ⟶ affine B} (dense : InjectiveOnSections v)
    (b : B) (unit : Set.range v.val.hom.base ⊆ basicOpen b) : IsLeftRegular b := by
  let loc := Localization.Away.monoidOf b
  let k := MonoidWithZeroHom.ofClass loc
  have hop : SheafedSpace.IsOpenImmersion (affineMap k).val :=
    principalLocalization_isOpenImmersion b loc
  have sub : Set.range v.val.hom.base ⊆ Set.range (affineMap k).val.hom.base := by
    intro p hp
    exact (Set.ext_iff.mp (principalLocalization_range b loc) p).mpr (unit hp)
  obtain ⟨l, fac⟩ := factor_through_open (affineMap k) v sub
  have inj : Function.Injective k := by
    intro x y eq
    apply coefficientSection_top_bijective.injective
    apply dense ⊤
    have pulled : (affineMap k).val.hom.c.app (op ⊤) (coefficientSection ⊤ x) =
        (affineMap k).val.hom.c.app (op ⊤) (coefficientSection ⊤ y) := by
      change affineSectionMap k ⊤ _ = affineSectionMap k ⊤ _
      simp only [affineSectionMap_coefficient, eq]
    have composed : (l ≫ affineMap k).val.hom.c.app (op ⊤) (coefficientSection ⊤ x) =
        (l ≫ affineMap k).val.hom.c.app (op ⊤) (coefficientSection ⊤ y) :=
      congrArg (l.val.hom.c.app (op ((Opens.map (affineMap k).val.hom.base).obj ⊤))) pulled
    let agree (g : U ⟶ affine B) :=
      g.val.hom.c.app (op ⊤) (coefficientSection ⊤ x) =
        g.val.hom.c.app (op ⊤) (coefficientSection ⊤ y)
    exact (congrArg agree fac).mp composed
  exact fun x y eq => (localizationMap_injective_iff_cancellable b loc).mp inj x y eq

namespace IdealSheaf

/-- An invertible ideal remains invertible after pullback if the composite
on a schematically dominant test factors through its unit locus. -/
theorem IsInvertible.extend_of_dense_unitLocus {I : IdealSheaf X} (hI : I.IsInvertible)
    (f : T ⟶ X) (u : U ⟶ T) (dense : InjectiveOnSections u)
    (unit : Set.range (u ≫ f).val.hom.base ⊆ I.unitLocus) : (I.extend f).IsInvertible := by
  intro x
  obtain ⟨A, o, ho, hx, free⟩ := hI (f.val.hom.base x)
  obtain ⟨B, j, hj, hit, sub⟩ := exists_affine_in_open T
    (f.val.hom.base ⁻¹' Set.range o.val.hom.base)
    (ho.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous) x hx
  obtain ⟨r, fac⟩ := factor_through_open o (j ≫ f)
    (by rintro _ ⟨p, rfl⟩; exact sub ⟨p, rfl⟩)
  let k := coordinateMap r.val
  have hk : affineMap k = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
  have over : affineMap k ≫ o = j ≫ f := (congrArg (· ≫ o) hk).trans fac
  obtain ⟨a, _, ha⟩ := (free_iff_exists_principal _).mp free
  have chartIdeal : (I.extend f).extend j = affineGenerated {k a} := by
    rw [← extend_comp, ← over, extend_comp, ha, affineGenerated_extend, Set.image_singleton]
  refine ⟨B, j, hj, hit, (free_iff_exists_principal _).mpr ⟨k a, ?_, chartIdeal⟩⟩
  let v := openBaseChangeSnd u j
  let w := openBaseChangeFst u j
  have sq : IsPullback w v u j := openBaseChange_isPullback u j
  apply (dense.restrict_open sq).isLeftRegular_of_range_basicOpen
  rintro _ ⟨z, rfl⟩
  have eq := congrArg (fun g : openBaseChange u j ⟶ T => f.val.hom.base (g.val.hom.base z)) sq.w
  have hn := unit ⟨w.val.hom.base z, rfl⟩
  have hm := mem_unitLocus_extend I (j ≫ f) (v.val.hom.base z) (eq ▸ hn)
  rw [extend_comp, chartIdeal] at hm
  intro h
  exact ((mem_vanishingLocus_affineGenerated {k a} _).mpr (Set.singleton_subset_iff.mpr h)) hm

end IdealSheaf
end NagataVerification.PointedMonoidScheme
