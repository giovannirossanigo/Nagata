import NagataVerification.Construction2_39MProj

set_option linter.style.header false

/-! # The Rees projective spectrum as a scheme over the original affine base -/

namespace NagataVerification.ReesMonoid

open CategoryTheory PointedMonoidScheme
universe u
variable {A : Type u} [CommMonoidWithZero A] (S : Set A)

noncomputable section

/-- The original coefficients are exactly the degree-zero part of the Rees
monoid. Evaluation at z=1 is the explicit inverse on this homogeneous piece. -/
def baseEquiv : A ≃* (grading S).zeroPart where
  toFun := constantZeroPart S
  invFun x := evaluate S x.val
  left_inv := evaluate_constant S
  right_inv x := Subtype.ext ((homogeneous_zero_iff S).mp x.property)
  map_mul' := map_mul (constantZeroPart S)

@[simp] theorem baseEquiv_val (x : A) : (baseEquiv S x).val = constant S x := rfl

@[simp] theorem baseEquiv_symm_apply (x : (grading S).zeroPart) :
    (baseEquiv S).symm x = evaluate S x.val := rfl

/-- The Rees projective spectrum and the affine-base blowup are isomorphic
in the category of schemes over the original coefficient spectrum. -/
def relativeMProjBlowupIso :
    Over.mk (projectiveProjection S) ≅ Over.mk (affineBaseBlowupMap S) :=
  Over.isoMk (mProjBlowupIso S) (mProjBlowupIso_over S)

end
end NagataVerification.ReesMonoid
