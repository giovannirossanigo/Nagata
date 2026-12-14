import NagataVerification.PointedMonoidSchemes

set_option linter.style.header false

/-!
# Lemma 2.23 — affine opens are principal

STATUS: formalized. Every nonempty affine open subscheme of an affine pointed
monoid scheme is isomorphic to a principal open over the ambient affine scheme.
The proof uses the actual restricted structure sheaf and scheme morphisms.
-/

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- An open image of a nonempty affine spectrum is principal. -/
theorem open_range_eq_basicOpen [Nontrivial B]
    (c : PointedMonoidSpectrum B → PointedMonoidSpectrum A)
    (hc : Continuous c) (ho : IsOpen (Set.range c)) :
    ∃ a : A, Set.range c = basicOpen a := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := principalOpen_basis.exists_subset_of_mem_open
    (Set.mem_range_self (maximalPoint (A := B))) ho
  have hfull := open_eq_univ_of_mem_maximalPoint (c ⁻¹' basicOpen a)
    ((isOpen_basicOpen a).preimage hc) ha
  refine ⟨a, Set.Subset.antisymm ?_ hsub⟩
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ c ⁻¹' basicOpen a := hfull.symm ▸ Set.mem_univ p
  exact hp

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Every nonempty affine open subscheme of an affine monoid scheme has principal image. -/
theorem affine_open_range_eq_basicOpen (W : PointedMonoidScheme.{u}) (hW : IsAffine W)
    (f : W ⟶ affine A) [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val]
    [Nonempty W.toSheafedSpace] :
    ∃ a : A, Set.range f.val.hom.base = PointedMonoidSpectrum.basicOpen a := by
  obtain ⟨B, ⟨e⟩⟩ := hW
  have he : Function.Surjective e.hom.val.hom.base := by
    intro w
    refine ⟨e.inv.val.hom.base w, ?_⟩
    exact congrArg (fun k : W ⟶ W => k.val.hom.base w) e.inv_hom_id
  have : Nontrivial B := by
    rcases subsingleton_or_nontrivial B with h | h
    · let _ := h
      obtain ⟨w⟩ := (inferInstance : Nonempty W.toSheafedSpace)
      obtain ⟨p, _⟩ := he w
      exact ((PointedMonoidSpectrum.spectrum_isEmpty_of_subsingleton (A := B)).false p).elim
    · exact h
  let c := f.val.hom.base ∘ e.hom.val.hom.base
  have hr : Set.range c = Set.range f.val.hom.base := he.range_comp _
  have ho : IsOpen (Set.range c) := by
    rw [hr]
    exact (inferInstance :
      AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val).base_open.isOpen_range
  obtain ⟨a, ha⟩ := PointedMonoidSpectrum.open_range_eq_basicOpen c
    (f.val.hom.base.hom.continuous.comp e.hom.val.hom.base.hom.continuous) ho
  exact ⟨a, hr.symm.trans ha⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Lemma 2.23, including the scheme isomorphism commuting with the ambient inclusion. -/
theorem affine_open_is_principal (W : PointedMonoidScheme.{u}) (hW : IsAffine W)
    (f : W ⟶ affine A) [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val]
    [Nonempty W.toSheafedSpace] :
    ∃ (a : A) (e : W ≅ principalOpen a), e.hom ≫ principalOpenInclusion a = f := by
  obtain ⟨a, ha⟩ := affine_open_range_eq_basicOpen W hW f
  let g := principalOpenInclusion a
  have hg : AlgebraicGeometry.SheafedSpace.IsOpenImmersion g.val := by
    dsimp [g]
    rw [principalOpenInclusion_underlying]
    exact AlgebraicGeometry.SheafedSpace.IsOpenImmersion.ofRestrict
      (PointedMonoidSpectrum.affineSheafedSpace A)
      (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A))
        ⟨PointedMonoidSpectrum.basicOpen a, PointedMonoidSpectrum.isOpen_basicOpen a⟩)
  have hr : Set.range g.val.hom.base = PointedMonoidSpectrum.basicOpen a := by
    dsimp [g]
    rw [principalOpenInclusion_underlying]
    exact Subtype.range_coe
  let e := AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoOfRangeEq
    f.val.hom g.val.hom (ha.trans hr.symm)
  refine ⟨a, isoOfSheafedSpaceIso (AlgebraicGeometry.SheafedSpace.isoMk e), ?_⟩
  apply Subtype.ext
  apply InducedCategory.hom_ext
  exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift_fac
    g.val.hom f.val.hom (le_of_eq (ha.trans hr.symm))

end NagataVerification.PointedMonoidScheme
