import NagataVerification.Construction2_35MProj
import NagataVerification.GradedQuotient

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # A graded quotient gives a closed immersion of projective spectra -/

namespace NagataVerification.MonoidGrading

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {R S : Type u} [CommMonoidWithZero R] [CommMonoidWithZero S]
    (G : MonoidGrading R) (H : MonoidGrading S) (q : R →*₀ S) (graded : G.PreservesDegree H q)
noncomputable section

/-- The map of homogeneous elements retains their chosen degree, including at zero. -/
def mapTerm : G.Term →* H.Term where
  toFun t := ⟨(q t.val.1,t.val.2), graded t.property⟩
  map_one' := Subtype.ext (Prod.ext (map_one q) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (map_mul q x.val.1 y.val.1) rfl)

abbrev mapPositive (s : G.Positive) : H.Positive := ⟨G.mapTerm H q graded s.val,s.property⟩

theorem mapPositive_surjective (hq : Function.Surjective q) :
    Function.Surjective (G.mapPositive H q graded) := by
  rintro ⟨⟨⟨y,d⟩,hy⟩,hd⟩
  obtain ⟨x,hx,rfl⟩ := G.exists_homogeneous_preimage H q graded hq hy
  exact ⟨⟨⟨(x,d),hx⟩,hd⟩,rfl⟩

/-- The graded chart map, with an explicitly identified image denominator. -/
def mapChart {s : G.Term} {v : H.Term} (e : G.mapTerm H q graded s = v) :
    Term.chart G s →*₀ Term.chart H v := by
  subst v
  exact G.degreeZeroMap H q graded s.val.1 s.val.2.toAdd

theorem mapChart_surjective {s : G.Term} {v : H.Term} (e : G.mapTerm H q graded s = v)
    (hq : Function.Surjective q) : Function.Surjective (G.mapChart H q graded e) := by
  subst v
  exact G.degreeZeroMap_surjective H q graded hq _ _

/-- Homogeneous restriction commutes with maps of graded monoids. -/
theorem mapChart_restrict {s t : G.Term} {u v : H.Term}
    (eu : G.mapTerm H q graded s = u) (ev : G.mapTerm H q graded t = v)
    (h : s ∣ t) (k : u ∣ v) :
    (H.termRestrict k).comp (G.mapChart H q graded eu) =
      (G.mapChart H q graded ev).comp (G.termRestrict h) := by
  subst u v
  apply MonoidWithZeroHom.ext
  intro x
  apply Subtype.ext
  have eq : (awayDvd (H.element_dvd k)).comp (principalMap q s.val.1) =
      (principalMap q t.val.1).comp (awayDvd (G.element_dvd h)) := by
    apply away_hom_ext
    intro r
    change awayDvd (H.element_dvd k) (principalMap q _ (awayHom _ r)) =
      principalMap q _ (awayDvd (G.element_dvd h) (awayHom _ r))
    exact (congrArg (awayDvd (H.element_dvd k)) (principalMap_coefficient q s.val.1 r)).trans
      ((awayDvd_apply (H.element_dvd k) (q r)).trans
        ((principalMap_coefficient q t.val.1 r).symm.trans
          (congrArg (principalMap q t.val.1) (awayDvd_apply (G.element_dvd h) r)).symm))
  exact DFunLike.congr_fun eq x.val

/-- A homogeneous ratio maps to the corresponding ratio of the images. -/
theorem mapChart_ratio (s t : G.Term) :
    G.mapChart H q graded (s := s) rfl (G.termRatio s t) =
      H.termRatio (G.mapTerm H q graded s) (G.mapTerm H q graded t) := by
  apply Subtype.ext
  let d := s.val.2.toAdd
  let e := t.val.2.toAdd
  have u : IsUnit ((awayHom (q s.val.1) (q s.val.1)) ^ e) :=
    ((Localization.Away.monoidOf (q s.val.1)).map_units ⟨_,Submonoid.mem_powers _⟩).pow e
  apply u.isRegular.right
  change principalMap q s.val.1 (G.ratio s.val.1 t.val.1 d e t.property).val *
      (awayHom (q s.val.1) (q s.val.1)) ^ e =
    (H.ratio (q s.val.1) (q t.val.1) d e (graded t.property)).val * (awayHom (q s.val.1) (q s.val.1)) ^ e
  rw [H.ratio_spec]
  simpa only [map_mul,map_pow,principalMap_coefficient] using
    congrArg (principalMap q s.val.1) (G.ratio_spec s.val.1 t.val.1 d e t.property)

private theorem affine_comp {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- The compatibility of the two restriction maps to a product chart. -/
def PairCompatible {Y : PointedMonoidScheme.{u}}
    (a : ∀ s : G.Positive, affine (Term.chart G s.val) ⟶ Y) : Prop :=
  ∀ i j : G.Positive, affineMap (G.termRestrict (s := i.val) (t := i.val*j.val) (dvd_mul_right _ _)) ≫ a i =
    affineMap (G.termRestrict (s := j.val) (t := i.val*j.val) (dvd_mul_left _ _)) ≫ a j

/-- Intersections of the chosen charts have the ordinary distinguished-open domains. -/
def HasRatioDomains {Y : PointedMonoidScheme.{u}}
    (a : ∀ s : G.Positive, affine (Term.chart G s.val) ⟶ Y) : Prop :=
  ∀ i j, (a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base = basicOpen (G.termRatio i.val j.val)

theorem pairSquare {Y : PointedMonoidScheme.{u}}
    (a : ∀ s : G.Positive, affine (Term.chart G s.val) ⟶ Y)
    [∀ s, SheafedSpace.IsOpenImmersion (a s).val] (compat : G.PairCompatible a)
    (domain : G.HasRatioDomains a) (i j : G.Positive) :
    IsPullback (affineMap (G.termRestrict (dvd_mul_right i.val j.val)))
      (affineMap (G.termRestrict (dvd_mul_left j.val i.val))) (a i) (a j) := by
  obtain ⟨l,hl⟩ := G.termLoc i.val j.val (i.val*j.val) i.property rfl
  have eq : G.termRestrict (dvd_mul_right i.val j.val) = MonoidWithZeroHom.ofClass l :=
    MonoidWithZeroHom.ext (fun z => (hl z).symm)
  have ho : SheafedSpace.IsOpenImmersion (affineMap (G.termRestrict (dvd_mul_right i.val j.val))).val :=
    eq ▸ principalLocalization_isOpenImmersion _ l
  apply isPullback_of_open_range (compat i j)
  rw [domain,eq]
  exact principalLocalization_range _ l

/-- For genuine homogeneous chart atlases, a graded surjection constructs
the global closed immersion and its specified cartesian chart squares. -/
theorem exists_quotient_closedImmersion (hq : Function.Surjective q)
    {X Y : PointedMonoidScheme.{u}}
    (a : ∀ s : G.Positive, affine (Term.chart G s.val) ⟶ Y)
    (b : ∀ s : H.Positive, affine (Term.chart H s.val) ⟶ X)
    [∀ s, SheafedSpace.IsOpenImmersion (a s).val] [∀ s, SheafedSpace.IsOpenImmersion (b s).val]
    (ca : ∀ y : Y.toSheafedSpace, ∃ s, y ∈ Set.range (a s).val.hom.base)
    (cb : ∀ x : X.toSheafedSpace, ∃ s, x ∈ Set.range (b s).val.hom.base)
    (compatA : G.PairCompatible a) (compatB : H.PairCompatible b)
    (domA : G.HasRatioDomains a) (domB : H.HasRatioDomains b) :
    ∃ m : X ⟶ Y, IsClosedImmersion m ∧ ∀ i : G.Positive,
      IsPullback (b (G.mapPositive H q graded i)) (affineMap (G.mapChart H q graded (s := i.val) rfl)) m (a i) := by
  let f := G.mapPositive H q graded
  let u := G.mapTerm H q graded
  let v := fun i : G.Positive => G.mapChart H q graded (s := i.val) rfl
  let b' := fun i : G.Positive => b (f i)
  have _ (i : G.Positive) : SheafedSpace.IsOpenImmersion (b' i).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (b (f i)).val)
  have covers (x : X.toSheafedSpace) : ∃ i, x ∈ Set.range (b' i).val.hom.base := by
    obtain ⟨s,hs⟩ := cb x
    obtain ⟨i,hi⟩ := G.mapPositive_surjective H q graded hq s
    refine ⟨i,?_⟩
    change x ∈ Set.range (b (G.mapPositive H q graded i)).val.hom.base
    rw [hi]; exact hs
  apply exists_closedImmersion_of_affine_quotient_cover (ι := G.Positive)
    (A := fun i => .of (Term.chart G i.val)) (B := fun i => .of (Term.chart H (u i.val))) a b' ca covers v
    (fun i => G.mapChart_surjective H q graded rfl hq)
  · intro i j
    let left := H.termRestrict (dvd_mul_right (u i.val) (u j.val))
    let right := H.termRestrict (dvd_mul_left (u j.val) (u i.val))
    let c := G.mapChart H q graded (s := i.val * j.val) (map_mul u i.val j.val)
    have hl : left.comp (v i) = c.comp (G.termRestrict (dvd_mul_right i.val j.val)) :=
      G.mapChart_restrict H q graded rfl _ _ _
    have hr : right.comp (v j) = c.comp (G.termRestrict (dvd_mul_left j.val i.val)) :=
      G.mapChart_restrict H q graded rfl _ _ _
    refine ⟨_,affineMap left,affineMap right,H.pairSquare b compatB domB (f i) (f j),?_⟩
    rw [← Category.assoc,← Category.assoc,← affine_comp (v i) left,← affine_comp (v j) right,hl,hr,
      affine_comp _ c,affine_comp _ c,Category.assoc,Category.assoc,compatA]
  · intro i j
    change comap (v i) ⁻¹' ((a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base) =
      (b (f i)).val.hom.base ⁻¹' Set.range (b (f j)).val.hom.base
    rw [domA,domB,comap_preimage_basicOpen]
    exact congrArg basicOpen (G.mapChart_ratio H q graded i.val j.val)

/-- A surjective graded homomorphism induces a closed immersion of the projective
spectra obtained by gluing all positive homogeneous charts. Each standard affine
pullback is the surjective homomorphism on degree-zero localizations. -/
theorem mProj_closedImmersion_of_surjective (hq : Function.Surjective q) :
    ∃ m : H.mProj ⟶ G.mProj, IsClosedImmersion m ∧ ∀ i : G.Positive,
      IsPullback (H.standardChart (G.mapPositive H q graded i))
        (affineMap (G.mapChart H q graded (s := i.val) rfl)) m (G.standardChart i) :=
  G.exists_quotient_closedImmersion H q graded hq G.standardChart H.standardChart
    G.standardChart_covers H.standardChart_covers G.standardChart_overlap H.standardChart_overlap
    G.standardChart_overlapRange H.standardChart_overlapRange

end
end NagataVerification.MonoidGrading
