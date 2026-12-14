import NagataVerification.MProjSubatlas
import NagataVerification.AtlasRecognition
import NagataVerification.Construction2_39Comparison
import NagataVerification.Construction2_39Base

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The Rees projective spectrum is the affine-base blowup -/

namespace NagataVerification.ReesMonoid
open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {A : Type u} [CommMonoidWithZero A] (S : Set A)
noncomputable section

/-- A chosen ideal generator, as a degree-one homogeneous term in the Rees monoid. -/
def generatorTerm (i : S) : (grading S).Term :=
  ⟨(gen S i,Multiplicative.ofAdd 1),homogeneous_gen S i⟩

private theorem positive (i : S) : 0 < ((generatorTerm S i).val.2.toAdd) := Nat.zero_lt_one

theorem generator_cover (t : (grading S).Positive) (h : t.val.val.1 ≠ 0) :
    ∃ i : S, generatorTerm S i ∣ t.val := by
  obtain ⟨i,y,hy,fac⟩ := exists_generator_factor S h t.property t.val.property
  let w : (grading S).Term := ⟨(y,Multiplicative.ofAdd (t.val.val.2.toAdd-1)),hy⟩
  refine ⟨i,w,Subtype.ext (Prod.ext fac ?_)⟩
  apply Multiplicative.toAdd.injective
  change t.val.val.2.toAdd = 1 + (t.val.val.2.toAdd-1)
  have hp := t.property
  omega

/-- Degree-zero coefficients on an arbitrary homogeneous standard open. -/
def chartCoefficient (t : (grading S).Term) : A →*₀ MonoidGrading.Term.chart (grading S) t where
  toFun a := ⟨MonoidGrading.awayHom t.val.1 (constant S a),0,constant S a,
    by simpa using homogeneous_constant S a,by simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by change _ = 0; simp)

theorem chartCoefficient_restrict {s t : (grading S).Term} (h : s ∣ t) :
    ((grading S).termRestrict h).comp (chartCoefficient S s) = chartCoefficient S t :=
  MonoidWithZeroHom.ext (fun x => Subtype.ext (MonoidGrading.awayDvd_apply _ (constant S x)))

private instance : DecidableEq S := Classical.decEq _
private abbrev D := (grading S).diagram (generatorTerm S) (positive S)
private abbrev prodTerm (s : Finset S) := (grading S).product (generatorTerm S) s
private abbrev old (u : S) :=
  blowupChart (Localization.Away.monoidOf (u : A)) ⟨u.val,Submonoid.mem_powers _⟩ S
private abbrev coeff (u : S) :=
  blowupChartCoefficientMap (Localization.Away.monoidOf (u : A)) ⟨u.val,Submonoid.mem_powers _⟩ S

private def compareAlong (u : S) {t : (grading S).Term} (h : t = generatorTerm S u) :
    MonoidGrading.Term.chart (grading S) t ≃* old S u :=
  h.symm ▸ standardChartEquiv S u

private theorem compareAlong_coeff (u : S) {t : (grading S).Term} (h : t=generatorTerm S u) (a : A) :
    compareAlong S u h (chartCoefficient S t a) = coeff S u a := by
  subst t
  exact standardChartEquiv_coefficient S u a

private theorem compareAlong_ratio (u v : S) {t : (grading S).Term} (h : t=generatorTerm S u) :
    compareAlong S u h ((grading S).termRatio t (generatorTerm S v)) = blowupChartRatio S u v := by
  subst t
  exact standardChartEquiv_ratio S u v

private theorem singleton_eq (u : S) : prodTerm S {u} = generatorTerm S u := Finset.prod_singleton _ _

private abbrev equiv (u : S) := compareAlong S u (singleton_eq S u)
private abbrev reverse (u : S) : old S u →*₀ (D S).ring {u} := (equiv S u).symm.toMonoidWithZeroHom
private abbrev chartToOld (u : S) := affineMap (reverse S u) ≫ affineBaseBlowupChart S u

private theorem affine_comp {C B E : Type u} [CommMonoidWithZero C] [CommMonoidWithZero B]
    [CommMonoidWithZero E] (f : C →*₀ B) (g : B →*₀ E) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private instance iso_reverse (i : S) : IsIso (affineMap (reverse S i)) := by
  let r : PointedCommMonCat.of (old S i) ⟶ (D S).ring {i} := reverse S i
  have : IsIso r := PointedCommMonCat.isIso_of_bijective r (equiv S i).symm.bijective
  exact spectrumFunctor.map_isIso r.op

private instance open_old (i : S) : SheafedSpace.IsOpenImmersion (chartToOld S i).val := by
  have : IsIso (affineMap (reverse S i)).val :=
    inferInstanceAs (IsIso (forgetToSheafedSpace.map (affineMap (reverse S i))))
  exact inferInstanceAs (SheafedSpace.IsOpenImmersion
    ((affineMap (reverse S i)).val ≫ (affineBaseBlowupChart S i).val))

private theorem range_old (i : S) :
    Set.range (chartToOld S i).val.hom.base = Set.range (affineBaseBlowupChart S i).val.hom.base := by
  let c := affineMap (reverse S i)
  have surj : Function.Surjective c.val.hom.base := fun x =>
    ⟨(inv c).val.hom.base x,congrArg (fun k : affine (old S i) ⟶ _ => k.val.hom.base x) (IsIso.inv_hom_id c)⟩
  exact surj.range_comp _

private theorem reverse_coeff (i : S) :
    (reverse S i).comp (coeff S i) = chartCoefficient S (prodTerm S {i}) := by
  ext a
  apply (equiv S i).injective
  exact ((equiv S i).apply_symm_apply _).trans (compareAlong_coeff S i (singleton_eq S i) a).symm

theorem generatorChart_over (i : S) :
    chartToOld S i ≫ affineBaseBlowupMap S = affineMap (chartCoefficient S (prodTerm S {i})) := by
  rw [chartToOld,Category.assoc,affineBaseBlowupChart_over,← affine_comp,reverse_coeff]

private theorem regular (i : S) :
    IsLeftRegular (chartCoefficient S (prodTerm S {i}) i) := by
  intro x y he
  apply (equiv S i).injective
  apply blowupChart_generator_cancellable (Localization.Away.monoidOf (i : A))
    ⟨i.val,Submonoid.mem_powers _⟩ S
  simpa only [map_mul, compareAlong_coeff] using congrArg (equiv S i) he

private theorem divides (i j : S) :
    chartCoefficient S (prodTerm S {i}) i ∣ chartCoefficient S (prodTerm S {i}) j := by
  refine ⟨(equiv S i).symm (blowupChartRatio S i j), (equiv S i).injective ?_⟩
  rw [map_mul,(equiv S i).apply_symm_apply]
  exact (compareAlong_coeff S i (singleton_eq S i) _).trans
    ((blowupChartRatio_spec S i j).symm.trans
      (congrArg (· * blowupChartRatio S i j) (compareAlong_coeff S i (singleton_eq S i) _).symm))

private theorem overlaps (i j : S) : (chartToOld S i).val.hom.base ⁻¹' Set.range (chartToOld S j).val.hom.base ⊆
    ((D S).chart i).val.hom.base ⁻¹' Set.range ((D S).chart j).val.hom.base := by
  rw [range_old,← (openPullback_properties ((D S).overlapSquare i j)).2,(D S).overlapRange]
  have base := (openPullback_properties (blowupChart_isPullback_overlap S i j)).2.symm.trans
    (principalLocalization_range _ (Localization.Away.monoidOf _))
  change (affineMap (reverse S i)).val.hom.base ⁻¹'
    ((affineBaseBlowupChart S i).val.hom.base ⁻¹' Set.range (affineBaseBlowupChart S j).val.hom.base) ⊆ _
  rw [base]
  change (comap (reverse S i)) ⁻¹' basicOpen (blowupChartRatio S i j) ⊆ _
  rw [comap_preimage_basicOpen]
  have hv : reverse S i (blowupChartRatio S i j) = (D S).ratio i j :=
    (equiv S i).injective ((equiv S i).apply_symm_apply _ |>.trans (compareAlong_ratio S i j (singleton_eq S i)).symm)
  rw [hv]

private theorem compatible (i j : S) :
    (D S).overlapLeft i j ≫ chartToOld S i = (D S).overlapRight i j ≫ chartToOld S j := by
  let D' := D S
  let C := (D'.ring {i,j}).carrier
  let φ : A →*₀ C := chartCoefficient S (prodTerm S {i,j})
  have over (k : S) (hk : k ∈ ({i,j} : Finset S)) :
      affineMap (D'.res (Finset.singleton_subset_iff.mpr hk)) ≫ chartToOld S k ≫ affineBaseBlowupMap S =
        affineMap φ := by
    rw [generatorChart_over,← affine_comp]
    exact congrArg affineMap (chartCoefficient_restrict S
      ((grading S).product_dvd (generatorTerm S) (Finset.singleton_subset_iff.mpr hk)))
  have hi : i ∈ ({i,j} : Finset S) := Finset.mem_insert_self _ _
  have hj : j ∈ ({i,j} : Finset S) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let q := D'.res (Finset.singleton_subset_iff.mpr hi)
  have coeff_eq (x : A) : q (chartCoefficient S (prodTerm S {i}) x) = φ x :=
    DFunLike.congr_fun (chartCoefficient_restrict S
      ((grading S).product_dvd (generatorTerm S) (Finset.singleton_subset_iff.mpr hi))) x
  let l := D'.loc i {i,j} hi
  have hreg : IsLeftRegular (φ i) := by
    have h : l (chartCoefficient S (prodTerm S {i}) i) = φ i := (D'.loc_apply _ _ _ _).trans (coeff_eq _)
    rw [← h]
    exact (l.map_isRegular ((Commute.isRegular_iff (Commute.all _)).2 (regular S i))).left
  have hdiv (x : A) (hx : x ∈ S) : φ i ∣ φ x := by
    rw [← coeff_eq,← coeff_eq x]
    exact map_dvd q (divides S i ⟨x,hx⟩)
  apply (affineBaseBlowup_existsUnique_lift S i φ hreg hdiv).unique
  · rw [Category.assoc]
    exact over i hi
  · rw [Category.assoc]
    exact over j hj

/-- The scheme glued from the Rees generator charts coincides chartwise with the
affine-base blowup. This holds for all generating sets, including the empty set. -/
theorem exists_generatorDiagramIso :
    ∃ e : (D S).scheme ≅ affineBaseBlowup S, ∀ i, (D S).chart i ≫ e.hom = chartToOld S i := by
  refine exists_iso_of_common_atlas (D S).chart (chartToOld S) (D S).covers ?_ (overlaps S) ?_
  · intro x
    obtain ⟨i,z,hz⟩ := affineBaseBlowupChart_cover S x
    refine ⟨i,?_⟩
    rw [range_old]
    exact ⟨z,hz⟩
  · exact fun i j => ⟨_,_,_,(D S).overlapSquare i j,compatible S i j⟩

/-- Rees MProj agrees with the monoid-scheme blowup. -/
def mProjBlowupIso : (grading S).mProj ≅ affineBaseBlowup S :=
  ((grading S).mProjIsoOfGenerators (generatorTerm S) (positive S) (generator_cover S)).symm ≪≫
    (exists_generatorDiagramIso S).choose

private theorem compareAlong_restriction (i : S) {t : (grading S).Term} (h : t = generatorTerm S i) :
    ((grading S).termRestrict (dvd_of_eq h)).comp (compareAlong S i h).symm.toMonoidWithZeroHom =
      (standardChartEquiv S i).symm.toMonoidWithZeroHom := by
  subst t
  rw [(grading S).termRestrict_id]
  rfl

/-- On a generator chart the global isomorphism is the specified dehomogenization
of Rees fractions, followed by its standard blowup chart inclusion. -/
theorem mProjBlowupIso_chart (i : S) :
    (grading S).standardChart ⟨generatorTerm S i,positive S i⟩ ≫ (mProjBlowupIso S).hom =
      affineMap (standardChartEquiv S i).symm.toMonoidWithZeroHom ≫ affineBaseBlowupChart S i := by
  let G := grading S
  let e := G.mProjIsoOfGenerators (generatorTerm S) (positive S) (generator_cover S)
  have fac : e.hom ≫ (mProjBlowupIso S).hom = (exists_generatorDiagramIso S).choose.hom := by
    change e.hom ≫ e.inv ≫ _ = _
    simp
  have ch : G.selectedChart (generatorTerm S) (positive S) i ≫ e.hom =
      G.standardChart ⟨generatorTerm S i,positive S i⟩ :=
    G.mProjIsoOfGenerators_chart (generatorTerm S) (positive S) (generator_cover S) i
  rw [← ch,Category.assoc,fac,MonoidGrading.selectedChart,Category.assoc,
    (exists_generatorDiagramIso S).choose_spec i]
  change affineMap (G.termRestrict (dvd_of_eq (singleton_eq S i))) ≫
    affineMap (reverse S i) ≫ affineBaseBlowupChart S i = _
  rw [← Category.assoc,← affine_comp,compareAlong_restriction]

/-- The original coefficient monoid, identified with the zero-degree part
of the Rees monoid. -/
def constantZeroPart : A →*₀ (grading S).zeroPart where
  toFun a := ⟨constant S a,homogeneous_constant S a⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem constantZeroPart_bijective : Function.Bijective (constantZeroPart S) := by
  constructor
  · intro a b h
    exact congrArg (fun z : (grading S).zeroPart => evaluate S z.val) h
  · intro z
    exact ⟨evaluate S z.val,Subtype.ext ((homogeneous_zero_iff S).mp z.property)⟩

/-- The structural map of Rees MProj over the original affine base. -/
def projectiveProjection : (grading S).mProj ⟶ affine A :=
  (grading S).mProjToBase ≫ affineMap (constantZeroPart S)

private theorem family_over : (exists_generatorDiagramIso S).choose.hom ≫ affineBaseBlowupMap S =
    ((grading S).familyBase (generatorTerm S) (positive S) ≫ affineMap (grading S).zeroPartMap) ≫
      affineMap (constantZeroPart S) := by
  let G := grading S
  have base : G.zeroPartMap.comp (constantZeroPart S) = chartCoefficient S (1 : G.Term) :=
    MonoidWithZeroHom.ext (fun _ => Subtype.ext rfl)
  apply hom_ext_openCover (D S).chart (D S).covers
  intro i
  rw [← Category.assoc,(exists_generatorDiagramIso S).choose_spec i,generatorChart_over,
    Category.assoc,← affine_comp,base,← Category.assoc,G.chart_familyBase]
  change affineMap (chartCoefficient S _) = affineMap (G.chartRefinement
    (MonoidGrading.PowerDivides.of_dvd G (one_dvd (prodTerm S {i})))) ≫ affineMap _
  rw [G.chartRefinement_of_dvd (one_dvd (prodTerm S {i})),← affine_comp,
    chartCoefficient_restrict S (one_dvd (prodTerm S {i}))]

theorem mProjBlowupIso_over :
    (mProjBlowupIso S).hom ≫ affineBaseBlowupMap S = projectiveProjection S := by
  let e := (grading S).mProjIsoOfGenerators (generatorTerm S) (positive S) (generator_cover S)
  apply (cancel_epi e.hom).mp
  have h : e.hom ≫ (mProjBlowupIso S).hom = (exists_generatorDiagramIso S).choose.hom := by
    change e.hom ≫ e.inv ≫ _ = _
    simp
  rw [← Category.assoc,h,family_over,projectiveProjection,← Category.assoc]
  exact congrArg (· ≫ affineMap (constantZeroPart S))
    ((grading S).mProjIsoOfGenerators_toBase (generatorTerm S) (positive S) (generator_cover S)).symm

end
end NagataVerification.ReesMonoid

namespace NagataVerification.AffineBlowupCover

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme
universe u
variable {Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y} (D : AffineBlowupCover I)

/-- The prescribed affine Rees projective spectra form actual pullbacks of
the blowup and cover its entire source. -/
theorem isPullback_mProj (i : D.index) :
    IsPullback ((ReesMonoid.mProjBlowupIso (D.generators i)).hom ≫ D.inclusion i)
      (ReesMonoid.projectiveProjection (D.generators i)) D.blowupMap (D.incl i) := by
  let e := ReesMonoid.mProjBlowupIso (D.generators i)
  apply (D.isPullback i).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [e]
  · simpa only [Iso.symm_hom, Iso.refl_inv,Iso.refl_hom,Category.comp_id] using
      (show _ = e.inv ≫ ReesMonoid.projectiveProjection (D.generators i) by
        rw [← ReesMonoid.mProjBlowupIso_over]
        simp [e])
  · simp
  · simp

theorem mProj_covers (x : D.blowup.toSheafedSpace) :
    ∃ i, x ∈ Set.range ((ReesMonoid.mProjBlowupIso (D.generators i)).hom ≫
      D.inclusion i).val.hom.base := by
  obtain ⟨i,y,rfl⟩ := D.inclusion_covers x
  let e := ReesMonoid.mProjBlowupIso (D.generators i)
  refine ⟨i,e.inv.val.hom.base y,?_⟩
  exact congrArg (D.inclusion i).val.hom.base
    (congrArg (fun k : affineBaseBlowup (D.generators i) ⟶ _ => k.val.hom.base y) e.inv_hom_id)

end NagataVerification.AffineBlowupCover
