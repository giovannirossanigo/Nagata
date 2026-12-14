import NagataVerification.MProjLocalizationCharts
import NagataVerification.MProjSubatlas
import NagataVerification.AtlasRecognition
import NagataVerification.Definition2_20

set_option linter.style.header false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.MonoidGrading
open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
open TopologicalSpace
universe u
variable {R : Type u} [CommMonoidWithZero R] (G : MonoidGrading R)
variable (s : R) (hs : G.Homogeneous 0 s)
noncomputable section

private theorem localization_affine_comp {A B C : Type u}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f :=
  Subtype.ext (affineSheafedSpaceMap_comp f g)

abbrev localizedPositive (t : G.Positive) : (G.localizationGrading s hs).Positive :=
  ⟨G.localizationTerm s hs t.val,t.property⟩

/-- Every homogeneous fraction has a numerator of the same degree, and that
numerator differs from the fraction by a homogeneous unit of degree zero. -/
theorem localizationTerm_generates (t : (G.localizationGrading s hs).Positive)
    (_ht : t.val.val.1 ≠ 0) : ∃ i : G.Positive, G.localizationTerm s hs i.val ∣ t.val := by
  obtain ⟨m,a,ha,eq⟩ := (G.localizationGrading_homogeneous_iff s hs _ _).mp t.val.property
  let i : G.Positive := ⟨⟨(a,t.val.val.2),ha⟩,t.property⟩
  let v : (G.localizationGrading s hs).Term := ⟨(fraction s m 1,Multiplicative.ofAdd 0),
    (G.localizationGrading_homogeneous_iff s hs _ _).mpr
      ⟨m,1,G.homogeneous_one,fraction_spec s m 1⟩⟩
  refine ⟨i,v,Subtype.ext (Prod.ext ?_ (by simp [i,v,localizationTerm]))⟩
  change t.val.val.1 = awayHom s a * fraction s m 1
  have unit : IsUnit ((awayHom s s)^m) :=
    ((Localization.Away.monoidOf s).map_units ⟨s,Submonoid.mem_powers _⟩).pow m
  apply unit.isRegular.right
  dsimp only
  rw [eq,mul_assoc,fraction_spec,map_one,mul_one]

/-- The images of the original homogeneous charts cover the localized projective spectrum. -/
theorem localizedPositive_covers (x : (G.localizationGrading s hs).mProj.toSheafedSpace) :
    ∃ i : G.Positive, x ∈ Set.range
      ((G.localizationGrading s hs).standardChart (G.localizedPositive s hs i)).val.hom.base := by
  classical
  let H := G.localizationGrading s hs
  let p : G.Positive → H.Term := fun i => G.localizationTerm s hs i.val
  let pos : ∀ i, 0 < (p i).val.2.toAdd := fun i => i.property
  let e := H.mProjIsoOfGenerators p pos (G.localizationTerm_generates s hs)
  obtain ⟨i,z,hz⟩ := (H.diagram p pos).covers (e.inv.val.hom.base x)
  let d := H.termEqIso (s := H.product p {i}) (t := p i) (by simp [product])
  refine ⟨i,d.inv.val.hom.base z,?_⟩
  have fac := H.mProjIsoOfGenerators_chart p pos (G.localizationTerm_generates s hs) i
  have h := congrArg (fun f => f.val.hom.base (d.inv.val.hom.base z)) fac
  change (e.hom.val.hom.base ((H.diagram p pos).chart i |>.val.hom.base
    (d.hom.val.hom.base (d.inv.val.hom.base z)))) = _ at h
  have de : d.hom.val.hom.base (d.inv.val.hom.base z) = z :=
    congrArg (fun f => f.val.hom.base z) d.inv_hom_id
  have ee : e.hom.val.hom.base (e.inv.val.hom.base x) = x :=
    congrArg (fun f => f.val.hom.base x) e.inv_hom_id
  rw [de,hz,ee] at h
  exact h.symm

/-- The inverse image of the principal open D(s) in the degree-zero base. -/
def localizationOpen : Opens G.mProj.toSheafedSpace :=
  ⟨G.mProjToBase.val.hom.base ⁻¹' basicOpen (⟨s,hs⟩ : G.zeroPart),
    (isOpen_basicOpen (⟨s,hs⟩ : G.zeroPart)).preimage
      G.mProjToBase.val.hom.base.hom.continuous⟩

private def localizedChartToOriginal (i : G.Positive) :
    affine (Term.chart (G.localizationGrading s hs) (G.localizationTerm s hs i.val)) ⟶ G.mProj :=
  affineMap (G.localizationChartMap s hs i.val) ≫ G.standardChart i

private instance localizedChartMap_open (i : G.Positive) :
    SheafedSpace.IsOpenImmersion (affineMap (G.localizationChartMap s hs i.val)).val :=
  principalLocalization_isOpenImmersion _ (G.localizationChart s hs i.val)

private instance localizedChartToOriginal_open (i : G.Positive) :
    SheafedSpace.IsOpenImmersion (G.localizedChartToOriginal s hs i).val :=
  by
    letI := G.localizedChartMap_open s hs i
    change SheafedSpace.IsOpenImmersion
      ((affineMap (G.localizationChartMap s hs i.val)).val ≫ (G.standardChart i).val)
    infer_instance

private theorem localizedChartMap_range (i : G.Positive) :
    Set.range (affineMap (G.localizationChartMap s hs i.val)).val.hom.base =
      basicOpen (G.coefficient i.val ⟨s,hs⟩) :=
  principalLocalization_range _ (G.localizationChart s hs i.val)

private theorem localizationOpen_chart (i : G.Positive) :
    (G.standardChart i).val.hom.base ⁻¹' (G.localizationOpen s hs).carrier =
      basicOpen (G.coefficient i.val ⟨s,hs⟩) := by
  change (G.standardChart i ≫ G.mProjToBase).val.hom.base ⁻¹'
    basicOpen (⟨s,hs⟩ : G.zeroPart) = basicOpen (G.coefficient i.val ⟨s,hs⟩)
  rw [G.standardChart_toBase]
  exact comap_preimage_basicOpen _ _

private theorem localizedChartToOriginal_range (i : G.Positive) :
    Set.range (G.localizedChartToOriginal s hs i).val.hom.base =
      Set.range (G.standardChart i).val.hom.base ∩ (G.localizationOpen s hs).carrier := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    change (affineMap (G.localizationChartMap s hs i.val)).val.hom.base z ∈
      (G.standardChart i).val.hom.base ⁻¹' (G.localizationOpen s hs).carrier
    rw [G.localizationOpen_chart,← G.localizedChartMap_range]
    exact ⟨z,rfl⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have h : z ∈ basicOpen (G.coefficient i.val ⟨s,hs⟩) :=
      G.localizationOpen_chart s hs i ▸ hz
    rw [← G.localizedChartMap_range] at h
    obtain ⟨v,rfl⟩ := h
    exact ⟨v,rfl⟩

/-- Localization of a graded monoid in degree zero gives exactly the inverse
image of D(s) under the structure morphism of its projective spectrum. The
isomorphism restricts to the canonical localization map on every original chart. -/
theorem exists_mProjLocalizationIso :
    ∃ e : (G.localizationGrading s hs).mProj ≅ G.mProj.restrict (G.localizationOpen s hs),
      ∀ i : G.Positive,
        (G.localizationGrading s hs).standardChart (G.localizedPositive s hs i) ≫
          e.hom ≫ G.mProj.ofRestrict (G.localizationOpen s hs) =
            affineMap (G.localizationChartMap s hs i.val) ≫ G.standardChart i := by
  classical
  let H := G.localizationGrading s hs
  let W := G.localizationOpen s hs
  let j := G.mProj.ofRestrict W
  let a := fun i : G.Positive => H.standardChart (G.localizedPositive s hs i)
  let c := fun i : G.Positive => G.localizedChartToOriginal s hs i
  have sub (i : G.Positive) : Set.range (c i).val.hom.base ⊆ Set.range j.val.hom.base := by
    rw [G.localizedChartToOriginal_range]
    change _ ⊆ Set.range (Subtype.val : W → G.mProj.toSheafedSpace)
    rw [Subtype.range_coe]
    exact Set.inter_subset_right
  have factors (i : G.Positive) : ∃ b :
      affine (Term.chart H (G.localizationTerm s hs i.val)) ⟶ G.mProj.restrict W,
      SheafedSpace.IsOpenImmersion b.val ∧ b ≫ j = c i :=
    IsOpenImmersion.factor_through (sub i)
  choose b ob fac using factors
  letI (i : G.Positive) : SheafedSpace.IsOpenImmersion (b i).val := ob i
  have covB (y : (G.mProj.restrict W).toSheafedSpace) : ∃ i, y ∈ Set.range (b i).val.hom.base := by
    obtain ⟨i,hi⟩ := G.standardChart_covers y.val
    have hc : y.val ∈ Set.range (c i).val.hom.base :=
      (G.localizedChartToOriginal_range s hs i).symm ▸ ⟨hi,y.property⟩
    obtain ⟨z,hz⟩ := hc
    refine ⟨i,z,Subtype.ext ?_⟩
    exact (congrArg (fun f => f.val.hom.base z) (fac i)).trans hz
  have overlap (i k : G.Positive) :
      (b i).val.hom.base ⁻¹' Set.range (b k).val.hom.base ⊆
        (a i).val.hom.base ⁻¹' Set.range (a k).val.hom.base := by
    rintro z ⟨w,hw⟩
    have hz : (c i).val.hom.base z ∈ Set.range (G.standardChart k).val.hom.base := by
      have eq := congrArg j.val.hom.base hw
      have fi := congrArg (fun f => f.val.hom.base z) (fac i)
      have fk := congrArg (fun f => f.val.hom.base w) (fac k)
      have eq' : (c k).val.hom.base w = (c i).val.hom.base z := fk.symm.trans (eq.trans fi)
      have mem : (c i).val.hom.base z ∈ Set.range (c k).val.hom.base := ⟨w,eq'⟩
      rw [G.localizedChartToOriginal_range] at mem
      exact mem.1
    change z ∈ (H.standardChart (G.localizedPositive s hs i)).val.hom.base ⁻¹'
      Set.range (H.standardChart (G.localizedPositive s hs k)).val.hom.base
    rw [H.standardChart_overlapRange]
    change z ∈ basicOpen (H.termRatio (G.localizationTerm s hs i.val) (G.localizationTerm s hs k.val))
    rw [← G.localizationChartMap_ratio]
    have hz' : z ∈ comap (G.localizationChartMap s hs i.val) ⁻¹'
        ((G.standardChart i).val.hom.base ⁻¹' Set.range (G.standardChart k).val.hom.base) := hz
    rw [G.standardChart_overlapRange,comap_preimage_basicOpen] at hz'
    exact hz'
  have compat (i k : G.Positive) : ∃ (P : PointedMonoidScheme.{u})
      (l : P ⟶ affine (Term.chart H (G.localizationTerm s hs i.val)))
      (r : P ⟶ affine (Term.chart H (G.localizationTerm s hs k.val))),
      IsPullback l r (a i) (a k) ∧ l ≫ b i = r ≫ b k := by
    let ti := G.localizedPositive s hs i
    let tk := G.localizedPositive s hs k
    let l := affineMap (H.termRestrict (dvd_mul_right ti.val tk.val))
    let r := affineMap (H.termRestrict (dvd_mul_left tk.val ti.val))
    refine ⟨affine (Term.chart H (ti.val*tk.val)),l,r,
      H.pairSquare H.standardChart H.standardChart_overlap H.standardChart_overlapRange ti tk,?_⟩
    apply (cancel_mono j).mp
    rw [Category.assoc,Category.assoc,fac,fac]
    let q := affineMap (G.mapChart H (awayHom s) (G.localizationGrading_map s hs)
      (s := i.val*k.val) (v := ti.val*tk.val) (map_mul _ _ _))
    have left : l ≫ affineMap (G.localizationChartMap s hs i.val) =
        q ≫ affineMap (G.termRestrict (dvd_mul_right i.val k.val)) := by
      have eq := congrArg affineMap (G.mapChart_restrict H (awayHom s)
        (G.localizationGrading_map s hs) rfl (map_mul _ _ _)
        (dvd_mul_right i.val k.val) (dvd_mul_right ti.val tk.val))
      rw [localization_affine_comp,localization_affine_comp] at eq
      exact eq
    have right : r ≫ affineMap (G.localizationChartMap s hs k.val) =
        q ≫ affineMap (G.termRestrict (dvd_mul_left k.val i.val)) := by
      have eq := congrArg affineMap (G.mapChart_restrict H (awayHom s)
        (G.localizationGrading_map s hs) rfl (map_mul _ _ _)
        (dvd_mul_left k.val i.val) (dvd_mul_left tk.val ti.val))
      rw [localization_affine_comp,localization_affine_comp] at eq
      exact eq
    change l ≫ affineMap (G.localizationChartMap s hs i.val) ≫ G.standardChart i =
      r ≫ affineMap (G.localizationChartMap s hs k.val) ≫ G.standardChart k
    rw [← Category.assoc,← Category.assoc,left,right,Category.assoc,Category.assoc,G.standardChart_overlap]
  obtain ⟨e,he⟩ := exists_iso_of_common_atlas a b (G.localizedPositive_covers s hs) covB overlap compat
  refine ⟨e,fun i => ?_⟩
  rw [← Category.assoc,he]
  exact fac i

/-- The projective localization isomorphism, with its canonical chart maps. -/
def mProjLocalizationIso :
    (G.localizationGrading s hs).mProj ≅ G.mProj.restrict (G.localizationOpen s hs) :=
  (G.exists_mProjLocalizationIso s hs).choose

theorem mProjLocalizationIso_chart (i : G.Positive) :
    (G.localizationGrading s hs).standardChart (G.localizedPositive s hs i) ≫
      (G.mProjLocalizationIso s hs).hom ≫ G.mProj.ofRestrict (G.localizationOpen s hs) =
        affineMap (G.localizationChartMap s hs i.val) ≫ G.standardChart i :=
  (G.exists_mProjLocalizationIso s hs).choose_spec i

end
end NagataVerification.MonoidGrading
