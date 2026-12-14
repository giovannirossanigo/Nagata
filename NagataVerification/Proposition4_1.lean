import NagataVerification.Remark3_11

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {U X Y S : PointedMonoidScheme.{u}}

/-- Proposition 4.1. A compactification forces separation and finite type over any base. -/
theorem separated_finiteType_of_compactification {f : X ⟶ S} (j : X ⟶ Y) (p : Y ⟶ S)
    (hj : IsOpenImmersion j) (hc : IsQuasiCompact j) (hp : IsProper p) (fac : j ≫ p = f) :
    IsSeparated f ∧ OfFiniteType f := by
  have : SheafedSpace.IsOpenImmersion j.val := hj
  exact fac ▸ ⟨(isSeparated_of_mono j).comp hp.1, hp.2.1.comp_quasiCompact_open j hj hc⟩

end NagataVerification.PointedMonoidScheme
