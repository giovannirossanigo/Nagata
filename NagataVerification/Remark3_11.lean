import NagataVerification.Proposition3_10

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {U X Y S : PointedMonoidScheme.{u}}

/-- Source affine charts of an open immersion are also affine charts of its target. -/
theorem IsOpenImmersion.locallyOfFiniteType (j : U ⟶ X) (hj : IsOpenImmersion j) :
    LocallyOfFiniteType j := by
  have : SheafedSpace.IsOpenImmersion j.val := hj
  intro x
  obtain ⟨A,i,hi,y,hy⟩ := exists_affineChart U x
  let k := MonoidWithZeroHom.id A
  have eq : affineMap k = 𝟙 (affine A) := Subtype.ext affineSheafedSpaceMap_id
  exact ⟨A,A,i,i ≫ j,k,hi,inferInstanceAs (SheafedSpace.IsOpenImmersion (i.val ≫ j.val)),
    ⟨y,hy⟩,by rw [eq,Category.id_comp],monoidFiniteType_of_surjective k Function.surjective_id⟩

/-- Remark 3.11. Restricting a finite-type morphism to a quasi-compact open immersion
preserves finite type. -/
theorem OfFiniteType.comp_quasiCompact_open {f : X ⟶ S} (hf : OfFiniteType f) (j : U ⟶ X)
    (hj : IsOpenImmersion j) (hq : IsQuasiCompact j) : OfFiniteType (j ≫ f) :=
  OfFiniteType.comp ⟨hj.locallyOfFiniteType j,hq⟩ hf


end NagataVerification.PointedMonoidScheme
