import NagataVerification.Proposition4_1
import NagataVerification.Proposition4_17Complete
import NagataVerification.Proposition4_3Boundary

set_option linter.style.header false

/-!
# Theorem 4.18 — compactification with cancellable boundary

The binary compactification theorem supplies the gluing step for finite
affine induction. A final modification gives a cancellable boundary.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S : PointedMonoidScheme.{u}}

/-- Finite affine induction and boundary refinement reduce the general theorem
to the binary compactification proposition over the same base. -/
theorem compactification_with_cancellable_boundary_of_binary (f : X ⟶ S) (sep : IsSeparated f)
    (ft : OfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (binary : BinaryCompactification S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S)
      (hj : SheafedSpace.IsOpenImmersion j.val), j ≫ p = f ∧ IsProper p ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩ := by
  obtain ⟨Y,i,g,hi,_,hg,fac⟩ := compactification_of_binary_compactification f sep ft c qs binary
  have : SheafedSpace.IsOpenImmersion i.val := hi
  exact compactification_with_cancellable_boundary_of_compactification f i g fac hg ft.2 c qs

/-- Nagata compactification for separated finite-type morphisms of pointed
monoid schemes over a quasi-compact quasi-separated base. The open immersion
is quasi-compact and its complement is locally cut out by a cancellable element. -/
theorem nagata_compactification (f : X ⟶ S) (sep : IsSeparated f) (ft : OfFiniteType f)
    (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S)
      (hj : SheafedSpace.IsOpenImmersion j.val), j ≫ p = f ∧ IsProper p ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩ :=
  compactification_with_cancellable_boundary_of_binary f sep ft c qs (binaryCompactification S c qs)

/-- The existence characterization stated in the introduction. -/
theorem hasCompactification_iff (f : X ⟶ S) (c : IsQuasiCompactScheme S)
    (qs : IsQuasiSeparatedScheme S) :
    HasCompactification f ↔ IsSeparated f ∧ OfFiniteType f := by
  constructor
  · rintro ⟨Z, j, p, hj, hc, hp, fac⟩
    exact separated_finiteType_of_compactification j p hj hc hp fac
  · rintro ⟨sep, ft⟩
    obtain ⟨Z, j, p, hj, fac, hp, hc, _⟩ := nagata_compactification f sep ft c qs
    exact ⟨Z, j, p, hj, hc, hp, fac⟩

end NagataVerification.PointedMonoidScheme
