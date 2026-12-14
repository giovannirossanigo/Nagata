import NagataVerification.Construction2_39Base
import NagataVerification.Construction2_39Geometry
import NagataVerification.MonoidGradingOverlap

set_option linter.style.header false

/-! # Compatibility of the projective Rees coordinates with the blowup gluing -/

namespace NagataVerification.ReesMonoid

variable {A : Type*} [CommMonoidWithZero A] (S : Set A)

private noncomputable abbrev ordinary (u : S) :=
  blowupChart (Localization.Away.monoidOf (u : A)) ⟨(u : A),Submonoid.mem_powers _⟩ S

/-- The chart comparison written directly in the grading API for MProj. -/
noncomputable def standardChartEquiv (u : S) :
    (grading S).DegreeZeroChart (gen S u) 1 ≃* ordinary S u :=
  (MulEquiv.submonoidCongr (degreeZeroChart_eq S u)).trans (degreeZeroEquiv S u)

private theorem map_normalized (u : S) (p : Term S)
    (x : (grading S).DegreeZeroChart (gen S u) 1)
    (hx : x.val = homogeneousFraction S u p) :
    ((standardChartEquiv S u x : ordinary S u) : Localization.Away (u : A)) =
      (Localization.Away.monoidOf (u : A)).mk' p.val.1
        ((⟨u.val,Submonoid.mem_powers _⟩ : Submonoid.powers (u : A)) ^ p.val.2.toAdd) := by
  have eq : (MulEquiv.submonoidCongr (degreeZeroChart_eq S u)) x =
      (homogeneousFraction S u).mrangeRestrict p := Subtype.ext hx
  exact (congrArg (fun y : degreeZero S u =>
    ((degreeZeroEquiv S u y : ordinary S u) : Localization.Away (u : A))) eq).trans
      (degreeZeroEquiv_fraction S u p)

/-- In particular the canonical homogeneous overlap element is exactly the
ordinary ratio defining the principal overlap in the glued blowup. -/
theorem standardChartEquiv_ratio (u v : S) :
    standardChartEquiv S u ((grading S).ratio (gen S u) (gen S v) 1 1 (homogeneous_gen S v)) =
      blowupChartRatio S u v := by
  apply Subtype.ext
  have h := map_normalized S u (genTerm S v)
    ((grading S).ratio (gen S u) (gen S v) 1 1 (homogeneous_gen S v)) (by
      change (Localization.Away.monoidOf _).mk' (_ ^ 1) _ =
        (Localization.Away.monoidOf _).mk' _ (_ ^ 1)
      simp only [pow_one])
  exact h.trans (by
    change (Localization.Away.monoidOf (u : A)).mk' v.val (_ ^ 1) = _
    rw [pow_one]
    rfl)

/-- The canonical map from coefficients to the homogeneous standard chart. -/
def coefficientInChart (u : S) : A →*₀ (grading S).DegreeZeroChart (gen S u) 1 where
  toFun a := ⟨MonoidGrading.awayHom (gen S u) (constant S a),
    0, constant S a, homogeneous_constant S a, by simp⟩
  map_zero' := Subtype.ext (by
    change MonoidGrading.awayHom (gen S u) (constant S 0) = 0
    rw [map_zero, map_zero])
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- The comparison with the fraction chart respects the entire base monoid. -/
theorem standardChartEquiv_coefficient (u : S) (a : A) :
    standardChartEquiv S u (coefficientInChart S u a) =
      blowupChartCoefficientMap (Localization.Away.monoidOf (u : A))
        ⟨(u : A), Submonoid.mem_powers _⟩ S a := by
  apply Subtype.ext
  have h := map_normalized S u (constantTerm S a) (coefficientInChart S u a) (by
    change _ = (Localization.Away.monoidOf (gen S u)).mk' _ (_ ^ 0)
    rw [pow_zero, Submonoid.LocalizationMap.mk'_one]
    rfl)
  exact h.trans (by
    change (Localization.Away.monoidOf (u : A)).mk' a (_ ^ 0) = _
    rw [pow_zero, Submonoid.LocalizationMap.mk'_one]
    rfl)

open CategoryTheory AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum

/-- On the affine generators the intersection in the global construction has
the same principal-open equation as the intersection in MProj. -/
theorem standardChart_overlap (u v : S) :
    (affineBaseBlowupChart S u).val.hom.base ⁻¹'
      Set.range (affineBaseBlowupChart S v).val.hom.base =
    (basicOpen (standardChartEquiv S u
      ((grading S).ratio (gen S u) (gen S v) 1 1 (homogeneous_gen S v))) : Set _) := by
  rw [standardChartEquiv_ratio]
  have h := (openPullback_properties (blowupChart_isPullback_overlap S u v)).2
  exact h.symm.trans (principalLocalization_range _ (Localization.Away.monoidOf _))

end NagataVerification.ReesMonoid
