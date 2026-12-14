import NagataVerification.Theorem4_18

set_option linter.style.header false

/-!
# The manuscript-facing statement of Nagata compactification

This restatement uses affine tests for quasi-compactness, as in Definition 2.27,
and spells out separatedness, universal closedness on congruence spaces, and
cancellation of a local defining element in the conclusion of Theorem 4.18.
It is a checked bridge to the implementation, not a proof that the informal
interpretation of every definition is correct. The definition comparison and
its review scope are recorded in the README.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u

/-- Theorem 4.18 with affine quasi-compactness tests and the geometric
conclusions written separately. No compactification, blowup tower, gluing
principle, valuation criterion, or finite affine presentation is an input. -/
theorem nagata_compactification_manuscript {X S : PointedMonoidScheme.{u}} (f : X ⟶ S)
    (separated : IsClosedImmersion (pullback.diagonal f))
    (finite_type_locally : LocallyOfFiniteType f)
    (quasi_compact : ∀ (A : PointedCommMonCat.{u}) (i : affine A ⟶ S),
      SheafedSpace.IsOpenImmersion i.val →
        IsCompact (f.val.hom.base ⁻¹' Set.range i.val.hom.base))
    (base_quasi_compact : IsCompact (Set.univ : Set S.toSheafedSpace))
    (base_quasi_separated : ∀ (A B : PointedCommMonCat.{u})
      (i : affine A ⟶ S) (j : affine B ⟶ S),
      SheafedSpace.IsOpenImmersion i.val → SheafedSpace.IsOpenImmersion j.val →
        IsCompact (Set.range i.val.hom.base ∩ Set.range j.val.hom.base)) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S),
      SheafedSpace.IsOpenImmersion j.val ∧ j ≫ p = f ∧
      (∀ (A : PointedCommMonCat.{u}) (i : affine A ⟶ Z),
        SheafedSpace.IsOpenImmersion i.val →
          IsCompact (j.val.hom.base ⁻¹' Set.range i.val.hom.base)) ∧
      IsClosedImmersion (pullback.diagonal p) ∧ LocallyOfFiniteType p ∧
      (∀ (A : PointedCommMonCat.{u}) (i : affine A ⟶ S),
        SheafedSpace.IsOpenImmersion i.val →
          IsCompact (p.val.hom.base ⁻¹' Set.range i.val.hom.base)) ∧
      (∀ (T P : PointedMonoidScheme.{u}) (g : T ⟶ S) (a : P ⟶ Z) (b : P ⟶ T),
        IsPullback a b p g → IsClosedMap (CongruencePoint.map b)) ∧
      (∀ z : Z.toSheafedSpace,
        ∃ (A : PointedCommMonCat.{u}) (i : affine A ⟶ Z) (t : A),
          SheafedSpace.IsOpenImmersion i.val ∧ z ∈ Set.range i.val.hom.base ∧
          (∀ a b : A, t * a = t * b → a = b) ∧
          i.val.hom.base ⁻¹' Set.range j.val.hom.base =
            PointedMonoidSpectrum.basicOpen t) := by
  have hf : OfFiniteType f :=
    ⟨finite_type_locally, (isQuasiCompact_iff_affine_tests f).mpr quasi_compact⟩
  obtain ⟨Z, j, p, hj, factorization, hp, hjqc, boundary⟩ :=
    nagata_compactification f ⟨inferInstance, separated⟩ hf
      base_quasi_compact base_quasi_separated
  obtain ⟨_, diagonal⟩ := hp.1
  exact ⟨Z, j, p, hj, factorization,
    (isQuasiCompact_iff_affine_tests j).mp hjqc, diagonal, hp.2.1.1,
    (isQuasiCompact_iff_affine_tests p).mp hp.2.1.2, hp.2.2.2, boundary⟩

end NagataVerification.PointedMonoidScheme
