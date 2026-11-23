import NagataVerification.PolynomialMProjStructure
import NagataVerification.Proposition4_3Projective

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Propositions 3.10 and 4.3 for the homogeneous prime spectrum

The relative space is the base change of the homogeneous prime spectrum of the
polynomial monoid over the field with one element. The standard-chart
construction identifies it over each base with the projective model used in
the proof of properness and the construction of affine compactifications.
-/

namespace NagataVerification.ProjectiveSpace

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u
variable (ι : Type u)

private abbrev Fone := PointedCommMonCat.fieldOne.{u}

/-- The absolute homogeneous prime spectrum of the polynomial monoid. -/
noncomputable abbrev polynomialMProj :=
  (HomogeneousPolynomial.grading Fone ι).mProj

/-- Projective space over any pointed monoid scheme, by base change of the
polynomial homogeneous prime spectrum over the field with one element. -/
noncomputable abbrev relativeMProj (S : PointedMonoidScheme.{u}) :=
  pullback (specFieldOneIsTerminal.from (polynomialMProj ι)) (specFieldOneIsTerminal.from S)

/-- The structural projection of the relative homogeneous prime spectrum. -/
noncomputable abbrev mProjProjection (S : PointedMonoidScheme.{u}) : relativeMProj ι S ⟶ S :=
  pullback.snd _ _

private noncomputable def absoluteMProjIso [Nonempty ι] : polynomialMProj ι ≅ absolute ι := by
  have hf : specFieldOneIsTerminal.from (affine Fone) = 𝟙 _ := specFieldOneIsTerminal.hom_ext _ _
  have : IsIso (specFieldOneIsTerminal.from (affine Fone)) := hf.symm ▸ inferInstance
  have : IsIso (toAbsolute ι (affine Fone)) :=
    (IsPullback.of_hasPullback (toPoint ι) (specFieldOneIsTerminal.from (affine Fone))).isIso_fst_of_isIso
  exact (HomogeneousPolynomial.exists_projectiveIso Fone ι).choose ≪≫ asIso (toAbsolute ι _)

/-- The chartwise polynomial comparison base-changes to an isomorphism over an arbitrary base. -/
noncomputable def mProjRelativeIso [Nonempty ι] (S : PointedMonoidScheme.{u}) :
    relativeMProj ι S ≅ relative ι S :=
  asIso (pullback.map (specFieldOneIsTerminal.from _) (specFieldOneIsTerminal.from S)
    (toPoint ι) (specFieldOneIsTerminal.from S) (absoluteMProjIso ι).hom (𝟙 S) (𝟙 _)
    (specFieldOneIsTerminal.hom_ext _ _) (specFieldOneIsTerminal.hom_ext _ _))

theorem mProjRelativeIso_over [Nonempty ι] (S : PointedMonoidScheme.{u}) :
    (mProjRelativeIso ι S).hom ≫ projection ι S = mProjProjection ι S := by
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  rw [pullback.lift_snd, Category.comp_id]

theorem mProjRelativeIso_inv_over [Nonempty ι] (S : PointedMonoidScheme.{u}) :
    (mProjRelativeIso ι S).inv ≫ mProjProjection ι S = projection ι S := by
  rw [← mProjRelativeIso_over, Iso.inv_hom_id_assoc]

/-- For an affine base, the homogeneous prime spectrum of A[T] recovers the
base change of the homogeneous prime spectrum over the field with one element.
The isomorphism identifies both the structural map and every variable chart. -/
theorem polynomialMProj_baseChange (A : Type u) [CommMonoidWithZero A] [Nonempty ι] :
    ∃ e : (HomogeneousPolynomial.grading A ι).mProj ≅ relativeMProj ι (affine A),
      e.hom ≫ mProjProjection ι (affine A) =
        (HomogeneousPolynomial.grading A ι).mProjToBase ≫
          affineMap (HomogeneousPolynomial.coefficientZeroPart A ι) ∧
      ∀ i : ι, (HomogeneousPolynomial.grading A ι).standardChart
          (HomogeneousPolynomial.variableIndex A ι i) ≫ e.hom =
        affineMap (HomogeneousPolynomial.toGradedChart A ι i) ≫ affineChart ι A i ≫
          (mProjRelativeIso ι (affine A)).inv := by
  obtain ⟨d,hd,hchart⟩ := HomogeneousPolynomial.exists_projectiveIso_over A ι
  refine ⟨d ≪≫ (mProjRelativeIso ι (affine A)).symm,?_,?_⟩
  · change (d.hom ≫ (mProjRelativeIso ι (affine A)).inv) ≫ mProjProjection ι (affine A) = _
    rw [Category.assoc, mProjRelativeIso_inv_over ι (affine A), hd]
  · intro i
    change _ ≫ d.hom ≫ _ = _
    rw [← Category.assoc, hchart, Category.assoc]
    rfl

/-- Finite-dimensional projective space, constructed from homogeneous primes, is proper. -/
theorem mProjProjection_isProper [Nonempty ι] [Finite ι] (S : PointedMonoidScheme.{u}) :
    IsProper (mProjProjection ι S) := by
  rw [← mProjRelativeIso_over ι S]
  exact (isClosedImmersion_of_isIso _).isProper.comp (projection_isProper ι S)

/-- Properness for a morphism locally admitting a closed embedding into the
relative homogeneous prime spectrum of a finite polynomial monoid. -/
theorem isProper_of_locally_mProj {X S : PointedMonoidScheme.{u}} (f : X ⟶ S)
    (h : HoldsOnTargetOpenCover (fun U V k => ∃ (n : ℕ) (c : U ⟶ relativeMProj (Coordinates.{u} n) V),
      IsClosedImmersion c ∧ c ≫ mProjProjection _ V = k) f) : IsProper f := by
  apply IsProper.of_targetOpenCover
  apply h.mono
  rintro U V k ⟨n,c,hc,rfl⟩
  exact hc.isProper.comp (mProjProjection_isProper _ _)

/-- The schematic closure of an affine of finite type in the explicit relative
polynomial homogeneous prime spectrum. The returned chart, closed embedding,
and quasi-compact schematically dense open realize the factorization over S. -/
theorem affine_mProj_compactification {S : PointedMonoidScheme.{u}} (qs : IsQuasiSeparatedScheme S)
    {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] (a : affine A ⟶ S)
    [SheafedSpace.IsOpenImmersion a.val] (k : A →*₀ B) (hk : MonoidFiniteType k) :
    ∃ (n : ℕ) (q : HomogeneousPolynomial.Chart A (Coordinates.{u} n) none →*₀ B)
      (o : affine (HomogeneousPolynomial.Chart A (Coordinates.{u} n) none) ⟶ relativeMProj (Coordinates.{u} n) S)
      (Z : PointedMonoidScheme.{u}) (j : affine B ⟶ Z) (c : Z ⟶ relativeMProj (Coordinates.{u} n) S),
      Function.Surjective q ∧ q.comp (PolynomialPointedMonoid.coefficient A _) = k ∧
      SheafedSpace.IsOpenImmersion o.val ∧ IsSchematicImage (affineMap q ≫ o) j c ∧
      IsClosedImmersion c ∧ IsSchematicallyDense j ∧ IsQuasiCompact j ∧
      IsProper (c ≫ mProjProjection _ S) ∧ j ≫ c ≫ mProjProjection _ S = affineMap k ≫ a := by
  obtain ⟨n,q,o,Z,j,c,hq,hk',ho,img,hc,dense,qj,_,fac⟩ :=
    affine_projective_compactification qs a k hk
  let e := mProjRelativeIso (Coordinates.{u} n) S
  have iso : IsIso e.inv.val := by
    change IsIso (forgetToSheafedSpace.map e.inv)
    infer_instance
  have open' : SheafedSpace.IsOpenImmersion (o ≫ e.inv).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (o.val ≫ e.inv.val))
  have closed' := hc.comp (isClosedImmersion_of_isIso e.inv)
  have eq : j ≫ c ≫ e.inv = affineMap q ≫ o ≫ e.inv := by
    rw [← Category.assoc, img.fac, Category.assoc]
  have over : e.inv ≫ mProjProjection _ S = projection _ S := mProjRelativeIso_inv_over _ S
  exact ⟨n,q,o ≫ e.inv,Z,j,c ≫ e.inv,hq,hk',open',eq ▸ dense.2.isSchematicImage _ closed',
    closed',dense,qj,closed'.isProper.comp (mProjProjection_isProper _ _),
    by rw [Category.assoc c, over, fac]⟩

end NagataVerification.ProjectiveSpace
