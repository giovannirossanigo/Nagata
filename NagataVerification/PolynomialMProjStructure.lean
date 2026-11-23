import NagataVerification.PolynomialMProj
import NagataVerification.MProjStructure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # The polynomial projective comparison over its coefficient monoid -/

namespace NagataVerification.HomogeneousPolynomial

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u
variable (A ι : Type u) [CommMonoidWithZero A] [Nonempty ι]

private theorem affine_comp {M N B : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [CommMonoidWithZero B] (f : M →*₀ N) (g : N →*₀ B) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- The isomorphism from the general polynomial MProj to the standard relative
projective atlas identifies their structure maps to the coefficient spectrum. -/
theorem exists_projectiveIso_over :
    ∃ e : (grading A ι).mProj ≅ ProjectiveSpace.relative ι (affine A),
      e.hom ≫ ProjectiveSpace.projection ι (affine A) =
        (grading A ι).mProjToBase ≫ affineMap (coefficientZeroPart A ι) ∧
      ∀ i : ι, (grading A ι).standardChart (variableIndex A ι i) ≫ e.hom =
        affineMap (toGradedChart A ι i) ≫ ProjectiveSpace.affineChart ι A i := by
  let G := grading A ι
  let b := fun i => G.standardChart (variableIndex A ι i)
  obtain ⟨e,he⟩ := exists_projectiveIso A ι
  refine ⟨e,?_,he⟩
  have _ (i : ι) : SheafedSpace.IsOpenImmersion (b i).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (G.standardChart (variableIndex A ι i)).val)
  apply hom_ext_openCover b (variableCharts_cover A ι)
  intro i
  have hc : (toGradedChart A ι i).comp (PolynomialPointedMonoid.coefficient A _) =
      (G.coefficient (variableTerm A ι i)).comp (coefficientZeroPart A ι) := by
    apply MonoidWithZeroHom.ext
    intro a
    apply Subtype.ext
    exact PolynomialPointedMonoid.eval_coefficient _ _ a
  change G.standardChart (variableIndex A ι i) ≫ e.hom ≫ _ =
    G.standardChart (variableIndex A ι i) ≫ G.mProjToBase ≫ _
  rw [← Category.assoc,he,Category.assoc,ProjectiveSpace.affineChart_over,
    ← Category.assoc (G.standardChart _),G.standardChart_toBase,
    ← affine_comp,← affine_comp,hc]

/-- The canonical structural morphism of actual polynomial MProj is proper. -/
theorem mProjToBase_isProper [Finite ι] : IsProper (grading A ι).mProjToBase := by
  obtain ⟨e,he,_⟩ := exists_projectiveIso_over A ι
  let f := (grading A ι).mProjToBase
  let k : PointedCommMonCat.of A ⟶ .of ((grading A ι).zeroPart) := coefficientZeroPart A ι
  let c := affineMap (coefficientZeroPart A ι)
  have : IsIso k := PointedCommMonCat.isIso_of_bijective k (coefficientZeroPart_bijective A ι)
  have : IsIso c := spectrumFunctor.map_isIso k.op
  have h : IsProper (f ≫ c) :=
    he ▸ (isClosedImmersion_of_isIso e.hom).isProper.comp (ProjectiveSpace.projection_isProper ι (affine A))
  have eq : (f ≫ c) ≫ inv c = f := by simp
  change IsProper f
  rw [← eq]
  exact h.comp (isClosedImmersion_of_isIso (inv c)).isProper

end NagataVerification.HomogeneousPolynomial
