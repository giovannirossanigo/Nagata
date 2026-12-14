import NagataVerification.Construction2_35Gluing
import NagataVerification.MonoidGradingOverlap

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The projective spectrum of an arbitrary graded pointed monoid

We use finite products of the homogeneous elements for the intersections of
standard affine charts. Restrictions do not depend on a factorization of
those products. The localizations from each chart therefore give a canonical
diagram, including its intersections of three or more charts.
-/

namespace NagataVerification.MonoidGrading

open CategoryTheory PointedMonoidSpectrum
universe u
variable {R : Type u} [CommMonoidWithZero R] (G : MonoidGrading R)
noncomputable section

/-- Homogeneous elements with chosen degree. The zero admits every degree. -/
def homogeneousTerms : Submonoid (R × Multiplicative ℕ) where
  carrier := {v | G.Homogeneous v.2.toAdd v.1}
  one_mem' := G.homogeneous_one
  mul_mem' hx hy := Homogeneous.mul G hx hy

abbrev Term := ↥G.homogeneousTerms
abbrev Term.element (t : G.Term) := t.val.1
abbrev Term.weight (t : G.Term) := t.val.2.toAdd
abbrev Term.chart (t : G.Term) := G.DegreeZeroChart t.val.1 t.val.2.toAdd

/-- Ring-free localization restriction for a denominator dividing another. -/
def awayDvd {x y : R} (h : x ∣ y) : Localization.Away x →*₀ Localization.Away y := by
  apply (Localization.Away.monoidOf x).lift₀ (awayHom y)
  have hu : IsUnit (awayHom y y) := (Localization.Away.monoidOf y).map_units ⟨y,Submonoid.mem_powers y⟩
  obtain ⟨w,hw⟩ := h
  have ux : IsUnit (awayHom y x) := isUnit_of_mul_isUnit_left (y := awayHom y w)
    (by rwa [← map_mul,←hw])
  rintro ⟨_,n,rfl⟩
  rw [map_pow]
  exact ux.pow _

theorem awayDvd_apply {x y : R} (h : x ∣ y) (r : R) :
    awayDvd h (awayHom x r) = awayHom y r :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf x) (g := (awayHom y).toMonoidHom) _ r

theorem away_hom_ext {x : R} {M : Type*} [CommMonoidWithZero M]
    {p q : Localization.Away x →*₀ M} (h : ∀ r, p (awayHom x r) = q (awayHom x r)) : p = q :=
  PointedMonoidSpectrum.localization_hom_ext (Localization.Away.monoidOf x) p q h

theorem element_dvd {s t : G.Term} (h : s ∣ t) : s.val.1 ∣ t.val.1 := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u.val.1,rfl⟩

/-- Canonical restriction on degree-zero fractions for a divisible pair
of homogeneous elements. -/
def termRestrict {s t : G.Term} (h : s ∣ t) : Term.chart G s →*₀ Term.chart G t where
  toFun z := ⟨awayDvd (G.element_dvd h) z.val, by
    obtain ⟨w,rfl⟩ := h
    have eq : awayDvd (G.element_dvd (show s ∣ s*w from dvd_mul_right _ _)) =
        awayRestrict s.val.1 w.val.1 := away_hom_ext (fun r => (awayDvd_apply _ r).trans (awayRestrict_base s.val.1 w.val.1 r).symm)
    rw [eq]
    exact (G.chartRestrict _ _ _ _ w.property z).property⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' z w := Subtype.ext (map_mul _ _ _)

theorem termRestrict_id (s : G.Term) : G.termRestrict (dvd_refl s) = MonoidWithZeroHom.id _ := by
  have eq : awayDvd (dvd_refl s.val.1) = MonoidWithZeroHom.id _ := away_hom_ext (awayDvd_apply _)
  exact MonoidWithZeroHom.ext (fun z => Subtype.ext (DFunLike.congr_fun eq z.val))

theorem termRestrict_comp {s t v : G.Term} (h : s ∣ t) (h' : t ∣ v) :
    (G.termRestrict h').comp (G.termRestrict h) = G.termRestrict (dvd_trans h h') := by
  have eq : (awayDvd (G.element_dvd h')).comp (awayDvd (G.element_dvd h)) =
    awayDvd (G.element_dvd (dvd_trans h h')) := away_hom_ext (by
      intro r
      simp only [MonoidWithZeroHom.comp_apply,awayDvd_apply])
  exact MonoidWithZeroHom.ext (fun z => Subtype.ext (DFunLike.congr_fun eq z.val))

/-- For a fixed denominator the transition ratio is multiplicative in
the second homogeneous term. -/
def termRatio (s : G.Term) : G.Term →* Term.chart G s where
  toFun t := G.ratio s.val.1 t.val.1 s.val.2.toAdd t.val.2.toAdd t.property
  map_one' := by
    apply Subtype.ext
    change (G.ratio s.val.1 1 s.val.2.toAdd 0 G.homogeneous_one).val = 1
    simpa only [pow_zero, mul_one,map_one,one_pow] using
      G.ratio_spec s.val.1 (1 : R) s.val.2.toAdd 0 G.homogeneous_one
  map_mul' t u := G.ratio_mul _ _ _ _ _ _ t.property u.property

theorem termRatio_self (s : G.Term) : G.termRatio s s = 1 :=
  G.ratio_self _ _ s.property

theorem termLoc (s w t : G.Term) (hd : 0 < s.val.2.toAdd) (eq : t = s*w) :
    ∃ l : Submonoid.LocalizationMap.AwayMap (G.termRatio s w) (Term.chart G t),
      ∀ z, l z = G.termRestrict (show s ∣ t from ⟨w,eq⟩) z := by
  subst t
  refine ⟨G.chartRestrict_isLocalization _ _ _ _ hd s.property w.property,fun z => ?_⟩
  refine (G.chartRestrict_isLocalization_apply _ _ _ _ hd s.property w.property z).trans ?_
  apply Subtype.ext
  have he : awayRestrict s.val.1 w.val.1 = awayDvd (G.element_dvd (dvd_mul_right s w)) :=
    away_hom_ext (fun r => (awayRestrict_base _ _ r).trans (awayDvd_apply _ r).symm)
  exact DFunLike.congr_fun he z.val

variable {J : Type u} [DecidableEq J] (p : J → G.Term)

abbrev product (s : Finset J) : G.Term := ∏ i ∈ s, p i

theorem product_dvd {s t : Finset J} (h : s ⊆ t) : G.product p s ∣ G.product p t :=
  ⟨G.product p (t \ s), (by
    change ∏ i ∈ t, p i = (∏ i ∈ s, p i) * ∏ i ∈ t \ s, p i
    rw [mul_comm, Finset.prod_sdiff h])⟩

private theorem exists_finite_localization (pos : ∀ i, 0 < (p i).val.2.toAdd)
    (i : J) (t : Finset J) (hi : i ∈ t) :
    ∃ l : Submonoid.LocalizationMap.AwayMap
      (∏ j ∈ t, G.termRatio (G.product p {i}) (p j)) (Term.chart G (G.product p t)),
      ∀ z, l z = G.termRestrict (G.product_dvd p (Finset.singleton_subset_iff.mpr hi)) z := by
  let s := G.product p {i}
  let w := G.product p (t \ {i})
  have fac : G.product p t = s*w := by
    dsimp only [product,s,w]
    rw [mul_comm, Finset.prod_sdiff (Finset.singleton_subset_iff.mpr hi)]
  have d : 0 < s.val.2.toAdd := by simpa only [s,product,Finset.prod_singleton] using pos i
  obtain ⟨l,hl⟩ := G.termLoc s w _ d fac
  have eq : (∏ j ∈ t, G.termRatio s (p j)) = G.termRatio s w := by
    rw [← map_prod]
    change G.termRatio s (G.product p t) = _
    rw [fac,map_mul,G.termRatio_self,one_mul]
  rw [eq]
  exact ⟨l, hl⟩

/-- The canonical finite-intersection coordinate diagram of any family
of positive-degree homogeneous elements. -/
def diagram (pos : ∀ i, 0 < (p i).val.2.toAdd) : HomogeneousChartDiagram J where
  ring s := PointedCommMonCat.of (Term.chart G (G.product p s))
  res h := G.termRestrict (G.product_dvd p h)
  res_id _ := G.termRestrict_id _
  res_comp h h' := G.termRestrict_comp (G.product_dvd p h) (G.product_dvd p h')
  ratio i j := G.termRatio (G.product p {i}) (p j)
  loc i t hi := (G.exists_finite_localization p pos i t hi).choose
  loc_apply i t hi := (G.exists_finite_localization p pos i t hi).choose_spec

/-- Index the standard cover by all positive-degree homogeneous terms. -/
abbrev Positive := {t : G.Term // 0 < t.val.2.toAdd}

/-- The degree-zero coefficient monoid of a graded pointed monoid. -/
def zeroPart : Submonoid R where
  carrier := {x | G.Homogeneous 0 x}
  one_mem' := G.homogeneous_one
  mul_mem' hx hy := show G.Homogeneous (0+0) _ from Homogeneous.mul G hx hy

instance : CommMonoidWithZero G.zeroPart where
  __ := (G.zeroPart).toCommMonoid
  zero := ⟨0,G.homogeneous_zero 0⟩
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)

/-- The coefficient map into the chart localized at the unit of degree zero. -/
def zeroPartMap : G.zeroPart →*₀ G.DegreeZeroChart 1 0 where
  toFun x := ⟨awayHom 1 x.val,0,x.val,x.property,by simp⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

theorem zeroPartMap_bijective : Function.Bijective G.zeroPartMap := by
  constructor
  · intro x y h
    have eq : awayHom (1 : R) x.val = awayHom 1 y.val := congrArg Subtype.val h
    obtain ⟨⟨r,n,rfl⟩,he⟩ := (Localization.Away.monoidOf (1 : R)).exists_of_eq eq
    apply Subtype.ext
    simpa using he
  · rintro ⟨z,n,x,hx,hz⟩
    have homogeneous : G.Homogeneous 0 x := by simpa using hx
    refine ⟨⟨x,homogeneous⟩, Subtype.ext ?_⟩
    change awayHom (1 : R) x = z
    simpa using hz.symm

/-- The empty intersection supplies exactly the degree-zero coefficient monoid. -/
def zeroPartEquiv : G.zeroPart ≃* G.DegreeZeroChart 1 0 :=
  MulEquiv.ofBijective G.zeroPartMap G.zeroPartMap_bijective

private noncomputable instance : DecidableEq G.Positive := Classical.decEq _

/-- The standard chart family with every positive homogeneous term as an index. -/
def standardDiagram : HomogeneousChartDiagram G.Positive :=
  G.diagram Subtype.val Subtype.property

/-- MProj assembled from all homogeneous positive-degree localizations. -/
def mProj : PointedMonoidScheme.{u} := G.standardDiagram.scheme

theorem singletonTerm (i : G.Positive) : G.product Subtype.val {i} = i.val := Finset.prod_singleton _ _

private theorem affine_comp {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    PointedMonoidScheme.affineMap (g.comp f) = PointedMonoidScheme.affineMap g ≫ PointedMonoidScheme.affineMap f :=
  Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- Equal homogeneous terms give the canonical coordinate-spectrum isomorphism. -/
def termEqIso {s t : G.Term} (h : s = t) :
    PointedMonoidScheme.affine (Term.chart G t) ≅ PointedMonoidScheme.affine (Term.chart G s) where
  hom := PointedMonoidScheme.affineMap (G.termRestrict (dvd_of_eq h))
  inv := PointedMonoidScheme.affineMap (G.termRestrict (dvd_of_eq h.symm))
  hom_inv_id := by
    rw [← affine_comp,G.termRestrict_comp,G.termRestrict_id]
    exact Subtype.ext affineSheafedSpaceMap_id
  inv_hom_id := by
    rw [← affine_comp,G.termRestrict_comp,G.termRestrict_id]
    exact Subtype.ext affineSheafedSpaceMap_id

/-- The actual affine coordinate spectrum of a homogeneous standard chart. -/
def standardChart (i : G.Positive) : PointedMonoidScheme.affine (Term.chart G i.val) ⟶ G.mProj :=
  (G.termEqIso (G.singletonTerm i)).hom ≫ G.standardDiagram.chart i

instance standardChart_open (i : G.Positive) : AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    (G.standardChart i).val := by
  have : IsIso (G.termEqIso (G.singletonTerm i)).hom.val :=
    inferInstanceAs (IsIso (PointedMonoidScheme.forgetToSheafedSpace.map (G.termEqIso (G.singletonTerm i)).hom))
  exact inferInstanceAs (AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    ((G.termEqIso (G.singletonTerm i)).hom.val ≫ (G.standardDiagram.chart i).val))

private theorem standardChart_range (i : G.Positive) : Set.range (G.standardChart i).val.hom.base =
    Set.range (G.standardDiagram.chart i).val.hom.base := by
  let e := G.termEqIso (G.singletonTerm i)
  have surj : Function.Surjective e.hom.val.hom.base :=
    fun x => ⟨e.inv.val.hom.base x, congrArg (fun k : PointedMonoidScheme.affine (Term.chart G (G.product Subtype.val {i})) ⟶ _ => k.val.hom.base x) e.inv_hom_id⟩
  exact surj.range_comp _

theorem standardChart_covers (p : G.mProj.toSheafedSpace) : ∃ i, p ∈ Set.range (G.standardChart i).val.hom.base := by
  obtain ⟨i, hi⟩ := G.standardDiagram.covers p
  exact ⟨i, G.standardChart_range i ▸ hi⟩

/-- The pullback to one standard chart of the open defined by another is
the ordinary principal open of their homogeneous ratio. -/
theorem standardChart_overlapRange (i j : G.Positive) :
    (G.standardChart i).val.hom.base ⁻¹' Set.range (G.standardChart j).val.hom.base =
      basicOpen (G.termRatio i.val j.val) := by
  rw [G.standardChart_range j]
  let D := G.standardDiagram
  let e := G.termEqIso (G.singletonTerm i)
  change e.hom.val.hom.base ⁻¹' ((D.chart i).val.hom.base ⁻¹' Set.range (D.chart j).val.hom.base) = _
  rw [← (PointedMonoidScheme.openPullback_properties (D.overlapSquare i j)).2,D.overlapRange]
  change (comap (G.termRestrict (dvd_of_eq (G.singletonTerm i)))) ⁻¹'
    basicOpen (G.termRatio (G.product Subtype.val {i}) j.val) = _
  rw [comap_preimage_basicOpen]
  congr 1
  have eq : ∀ (s t : G.Term) (h : s=t), G.termRestrict (dvd_of_eq h) (G.termRatio s j.val) =
      G.termRatio t j.val := by rintro s _ rfl; rw [G.termRestrict_id]; rfl
  exact eq _ _ (G.singletonTerm i)

/-- The two restrictions from the chart at the product st define the same
point of MProj, including the repeated-index case. -/
theorem standardChart_overlap (i j : G.Positive) :
    PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_right i.val j.val)) ≫ G.standardChart i =
    PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_left j.val i.val)) ≫ G.standardChart j := by
  let D := G.standardDiagram
  let h : G.product Subtype.val {i,j} ∣ i.val*j.val := by
    by_cases eq : i=j
    · subst j
      simpa only [product,Finset.insert_eq_of_mem (Finset.mem_singleton_self i),Finset.prod_singleton]
        using dvd_mul_right i.val i.val
    · simp [product,eq]
  let l := PointedMonoidScheme.affineMap (G.termRestrict h)
  have first : PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_right i.val j.val)) ≫
      G.standardChart i = l ≫ D.overlapLeft i j ≫ D.chart i := by
    have mem : ({i} : Finset G.Positive) ⊆ {i,j} := by simp
    change PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_right i.val j.val)) ≫
      PointedMonoidScheme.affineMap (G.termRestrict (dvd_of_eq (G.singletonTerm i))) ≫ D.chart i =
      PointedMonoidScheme.affineMap (G.termRestrict h) ≫
        PointedMonoidScheme.affineMap (G.termRestrict (G.product_dvd Subtype.val mem)) ≫ D.chart i
    simp only [← Category.assoc,← affine_comp,G.termRestrict_comp]
  have second : PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_left j.val i.val)) ≫
      G.standardChart j = l ≫ D.overlapRight i j ≫ D.chart j := by
    have mem : ({j} : Finset G.Positive) ⊆ {i,j} := by simp
    change PointedMonoidScheme.affineMap (G.termRestrict (dvd_mul_left j.val i.val)) ≫
      PointedMonoidScheme.affineMap (G.termRestrict (dvd_of_eq (G.singletonTerm j))) ≫ D.chart j =
      PointedMonoidScheme.affineMap (G.termRestrict h) ≫
        PointedMonoidScheme.affineMap (G.termRestrict (G.product_dvd Subtype.val mem)) ≫ D.chart j
    simp only [← Category.assoc,← affine_comp,G.termRestrict_comp]
  exact first.trans ((congrArg (l ≫ ·) (D.overlapSquare i j).w).trans second.symm)

private theorem emptyRing : G.standardDiagram.ring ∅ = PointedCommMonCat.of (G.DegreeZeroChart 1 0) := by
  change PointedCommMonCat.of (Term.chart G (∏ j ∈ (∅ : Finset G.Positive), j.val)) = _
  rw [Finset.prod_empty]
  rfl

/-- The natural morphism MProj(R) to the affine spectrum of R₀. -/
def mProjToBase : G.mProj ⟶ PointedMonoidScheme.affine G.zeroPart :=
  G.standardDiagram.toBase ≫
    eqToHom (congrArg (fun v : PointedCommMonCat => PointedMonoidScheme.affine v) G.emptyRing) ≫
    PointedMonoidScheme.affineMap G.zeroPartMap

end
end NagataVerification.MonoidGrading
