import NagataVerification.GradedProjectiveQuotient
import NagataVerification.MProjStructure

set_option linter.style.header false

/-! # The projective morphism of a graded quotient over its coefficient map -/

namespace NagataVerification.MonoidGrading

open CategoryTheory PointedMonoidScheme
universe u
variable {R S : Type u} [CommMonoidWithZero R] [CommMonoidWithZero S]
    (G : MonoidGrading R) (H : MonoidGrading S) (q : R →*₀ S) (graded : G.PreservesDegree H q)

/-- Restrict a graded homomorphism to degree zero. -/
def mapZeroPart : G.zeroPart →*₀ H.zeroPart where
  toFun z := ⟨q z.val,graded z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

private theorem affine_comp {M N B : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [CommMonoidWithZero B] (f : M →*₀ N) (g : N →*₀ B) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_comp f g)

/-- The closed immersion of a graded quotient is over the induced map of
coefficient spectra. Its restriction to each chart is the localized quotient. -/
theorem mProj_closedImmersion_over (surj : Function.Surjective q) :
    ∃ m : H.mProj ⟶ G.mProj, IsClosedImmersion m ∧
      m ≫ G.mProjToBase = H.mProjToBase ≫ affineMap (G.mapZeroPart H q graded) ∧
      ∀ i : G.Positive, IsPullback (H.standardChart (G.mapPositive H q graded i))
        (affineMap (G.mapChart H q graded (s := i.val) rfl)) m (G.standardChart i) := by
  obtain ⟨m,closed,sq⟩ := G.mProj_closedImmersion_of_surjective H q graded surj
  refine ⟨m,closed,?_,sq⟩
  let b := fun i => H.standardChart (G.mapPositive H q graded i)
  have _ (i : G.Positive) : AlgebraicGeometry.SheafedSpace.IsOpenImmersion (b i).val :=
    inferInstanceAs (AlgebraicGeometry.SheafedSpace.IsOpenImmersion
      (H.standardChart (G.mapPositive H q graded i)).val)
  apply hom_ext_openCover b
  · intro x
    obtain ⟨s,hs⟩ := H.standardChart_covers x
    obtain ⟨i,hi⟩ := G.mapPositive_surjective H q graded surj s
    refine ⟨i,?_⟩
    change x ∈ Set.range (H.standardChart (G.mapPositive H q graded i)).val.hom.base
    rw [hi]; exact hs
  · intro i
    have coeff : (G.mapChart H q graded (s := i.val) rfl).comp (G.coefficient i.val) =
        (H.coefficient (G.mapTerm H q graded i.val)).comp (G.mapZeroPart H q graded) := by
      apply MonoidWithZeroHom.ext
      intro z
      apply Subtype.ext
      exact principalMap_coefficient q i.val.val.1 z.val
    change H.standardChart (G.mapPositive H q graded i) ≫ m ≫ _ =
      H.standardChart (G.mapPositive H q graded i) ≫ H.mProjToBase ≫ _
    rw [← Category.assoc,(sq i).w,Category.assoc,G.standardChart_toBase,
      ← Category.assoc (H.standardChart _),H.standardChart_toBase,
      ← affine_comp,← affine_comp,coeff]

end NagataVerification.MonoidGrading
