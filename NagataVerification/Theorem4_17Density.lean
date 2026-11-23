import NagataVerification.Theorem4_17
import NagataVerification.Remark2_22

set_option linter.style.header false

/-! # The schematically dense compactification in the introduction -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory AlgebraicGeometry
universe u
variable {X S : PointedMonoidScheme.{u}}

/-- The boundary conclusion of Theorem 4.17 gives injectivity of the structure-sheaf
restriction on every open of the compactification. -/
theorem exists_schematicallyDense_compactification (f : X ⟶ S) (sep : IsSeparated f)
    (ft : OfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S),
      j ≫ p = f ∧ IsSchematicallyDense j ∧ IsQuasiCompact j ∧ IsProper p := by
  obtain ⟨Z, j, p, hj, fac, hp, hc, h⟩ := nagata_compactification f sep ft c qs
  letI := hj
  exact ⟨Z, j, p, fac, HasCancellableBoundary.isSchematicallyDense j h, hc, hp⟩

end NagataVerification.PointedMonoidScheme
