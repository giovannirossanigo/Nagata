import NagataVerification.Definition3_3

set_option linter.style.header false

/-!
# Definition 2.18 — quasi-compact and quasi-separated pointed monoid schemes

Quasi-separatedness can be tested on affine charts or on all quasi-compact
opens. For morphisms it suffices to test quasi-compactness on affine opens of
the target.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Quasi-compactness of the underlying space. -/
def IsQuasiCompactScheme (X : PointedMonoidScheme.{u}) : Prop :=
  IsCompact (Set.univ : Set X.toSheafedSpace)

/-- Intersections of affine opens are quasi-compact. -/
def IsQuasiSeparatedScheme (X : PointedMonoidScheme.{u}) : Prop :=
  ∀ (A B : PointedCommMonCat.{u}) (i : affine A ⟶ X) (j : affine B ⟶ X),
    SheafedSpace.IsOpenImmersion i.val → SheafedSpace.IsOpenImmersion j.val →
    IsCompact (Set.range i.val.hom.base ∩ Set.range j.val.hom.base)

/-- Every quasi-compact open is the union of finitely many affine charts. -/
theorem exists_finite_affine_cover (U : Set X.toSheafedSpace) (ho : IsOpen U) (hc : IsCompact U) :
    ∃ (A : U → PointedCommMonCat.{u}) (j : ∀ x, affine (A x) ⟶ X) (t : Finset U),
      (∀ x, SheafedSpace.IsOpenImmersion (j x).val) ∧
      U = ⋃ x ∈ t, Set.range (j x).val.hom.base := by
  classical
  choose A j hj hx hU using fun x : U => exists_affine_in_open X U ho x.val x.property
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => Set.range (j x).val.hom.base)
    (fun x => (hj x).base_open.isOpen_range) (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩, hx _⟩)
  exact ⟨A, j, t, hj, Set.Subset.antisymm ht
    (Set.iUnion_subset fun x => Set.iUnion_subset fun _ => hU x)⟩

theorem isCompact_range_affine {A : Type u} [CommMonoidWithZero A] (j : affine A ⟶ X) :
    IsCompact (Set.range j.val.hom.base) := by
  rw [← Set.image_univ]
  exact affineSpectrum_isCompact.image j.val.hom.base.hom.continuous

/-- Affine tests and arbitrary compact open tests define the same morphisms. -/
theorem isQuasiCompact_iff_affine_tests (f : X ⟶ Y) :
    IsQuasiCompact f ↔ ∀ (A : PointedCommMonCat.{u}) (j : affine A ⟶ Y),
      SheafedSpace.IsOpenImmersion j.val → IsCompact (f.val.hom.base ⁻¹' Set.range j.val.hom.base) := by
  refine ⟨fun h A j hj => h _ hj.base_open.isOpen_range (isCompact_range_affine j), ?_⟩
  intro h U ho hc
  obtain ⟨A, j, t, hj, eq⟩ := exists_finite_affine_cover U ho hc
  rw [eq, Set.preimage_iUnion₂]
  exact t.isCompact_biUnion fun x _ => h _ (j x) (hj x)

/-- On a quasi-separated scheme two quasi-compact opens have quasi-compact
intersection, by finite affine refinement of each open. -/
theorem IsQuasiSeparatedScheme.isCompact_inter (hX : IsQuasiSeparatedScheme X)
    {U V : Set X.toSheafedSpace} (hU : IsOpen U) (cU : IsCompact U)
    (hV : IsOpen V) (cV : IsCompact V) : IsCompact (U ∩ V) := by
  obtain ⟨A, i, s, hi, eU⟩ := exists_finite_affine_cover U hU cU
  obtain ⟨B, j, t, hj, eV⟩ := exists_finite_affine_cover V hV cV
  rw [eU, eV]
  simp only [Set.iUnion_inter, Set.inter_iUnion]
  exact t.isCompact_biUnion fun y _ => s.isCompact_biUnion fun x _ =>
    hX _ _ (i x) (j y) (hi x) (hj y)

end NagataVerification.PointedMonoidScheme
