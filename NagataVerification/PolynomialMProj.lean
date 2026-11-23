import NagataVerification.PolynomialGrading
import NagataVerification.GradedProjectiveQuotient
import NagataVerification.Proposition3_10

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Comparison with the projective spectrum of the polynomial monoid

The degree-one variables cover the projective spectrum indexed by all positive
homogeneous elements. The resulting coordinate chart presentations identify it
with the standard polynomial atlas used to prove properness and compactification.
-/

namespace NagataVerification.HomogeneousPolynomial

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry MonoidGrading
universe u
variable (A ι : Type u) [CommMonoidWithZero A]
noncomputable section

abbrev variableTerm (i : ι) : (grading A ι).Term :=
  ⟨(PolynomialPointedMonoid.var A i,Multiplicative.ofAdd 1),homogeneous_var A ι i⟩

abbrev variableIndex (i : ι) : (grading A ι).Positive := ⟨variableTerm A ι i,Nat.zero_lt_one⟩

/-- A positive-degree monomial is divisible by one of its variables, as a
homogeneous term with degree. The zero homogeneous terms are included. -/
theorem exists_variable_divisor [Nonempty ι] (s : (grading A ι).Positive) :
    ∃ i, variableTerm A ι i ∣ s.val := by
  let d := s.val.val.2.toAdd
  have hd : 0 < d := s.property
  by_cases h : s.val.val.1 = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    let w : (grading A ι).Term := ⟨(0,Multiplicative.ofAdd (d-1)),
      (grading A ι).homogeneous_zero _⟩
    refine ⟨i,w,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change s.val.val.1 = PolynomialPointedMonoid.var A i * 0
      rw [h,mul_zero]
    · change d = 1+(d-1)
      omega
  obtain ⟨a,w,hw,eq⟩ := exists_word_of_homogeneous A ι s.val.property h
  change w.length = d at hw
  cases w with
  | nil => simp at hw; omega
  | cons i w =>
    let t : (grading A ι).Term := ⟨(PolynomialPointedMonoid.coefficient A ι a *
      (w.map (PolynomialPointedMonoid.var A)).prod,Multiplicative.ofAdd w.length),homogeneous_word A ι a w⟩
    refine ⟨i,t,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change s.val.val.1 = PolynomialPointedMonoid.var A i *
        (PolynomialPointedMonoid.coefficient A ι a * (w.map (PolynomialPointedMonoid.var A)).prod)
      rw [← eq]
      simp only [List.map_cons,List.prod_cons]
      ac_rfl
    · change d = 1+w.length
      simp only [List.length_cons] at hw
      omega

theorem variableCharts_cover [Nonempty ι] (x : (grading A ι).mProj.toSheafedSpace) :
    ∃ i, x ∈ Set.range ((grading A ι).standardChart (variableIndex A ι i)).val.hom.base := by
  let G := grading A ι
  obtain ⟨s,p,rfl⟩ := G.standardChart_covers x
  obtain ⟨i,w,hw⟩ := exists_variable_divisor A ι s
  have fac : G.termRatio s.val (variableTerm A ι i) * G.termRatio s.val w = 1 := by
    rw [← map_mul,← hw,G.termRatio_self]
  have hp : p ∈ basicOpen (G.termRatio s.val (variableTerm A ι i)) := by
    intro hn
    apply p.one_notMem
    rw [← fac,mul_comm]
    exact p.asIdeal.mul_mem _ hn
  exact ⟨i,(Set.ext_iff.mp (G.standardChart_overlapRange s (variableIndex A ι i)) p).mpr hp⟩

/-- The explicit ratio in the polynomial presentation represents the genuine homogeneous
fraction of the two degree-one generators. -/
theorem toGradedChart_ratio (i j : ι) :
    toGradedChart A ι i (ratio A ι i j) =
      (grading A ι).termRatio (variableTerm A ι i) (variableTerm A ι j) := by
  let f := PolynomialPointedMonoid.var A i
  let g := PolynomialPointedMonoid.var A j
  apply Subtype.ext
  have unit : IsUnit (MonoidGrading.awayHom f f) :=
    (localization A ι i).map_units ⟨_,Submonoid.mem_powers _⟩
  apply unit.isRegular.left
  change toLocalization A ι i f * inclusion A ι i (ratio A ι i j) =
    toLocalization A ι i f * ((grading A ι).ratio f g 1 1 (homogeneous_var A ι j)).val
  rw [inclusion_ratio,fraction_spec]
  simpa only [pow_one,mul_comm] using ((grading A ι).ratio_spec f g 1 1 (homogeneous_var A ι j)).symm

end
end NagataVerification.HomogeneousPolynomial

namespace NagataVerification.ProjectiveSpace

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {A B ι : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

private theorem affine_comp' {M N L : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [CommMonoidWithZero L] (f : M →*₀ N) (g : N →*₀ L) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem mapAway_exists {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    (t : M) (p : M →*₀ N) (hu : IsUnit (p t)) :
    ∃ l : Localization.Away t →*₀ N, l.comp (awayHom t) = p := by
  have h (s : Submonoid.powers t) : IsUnit (p s) := by
    obtain ⟨n,hn⟩ := s.property
    rw [← hn,map_pow]
    exact hu.pow _
  exact ⟨(Localization.Away.monoidOf t).lift₀ p h,MonoidWithZeroHom.ext (fun x =>
    Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf t) (g := p.toMonoidHom) h x)⟩

/-- The homogeneous ratio relations exactly detect equality on affine tests
meeting two standard polynomial charts. -/
theorem affineChart_eq_of_ratio {i j : ι} (p : HomogeneousPolynomial.Chart A ι i →*₀ B)
    (q : HomogeneousPolynomial.Chart A ι j →*₀ B)
    (hc : p.comp (PolynomialPointedMonoid.coefficient A _) =
      q.comp (PolynomialPointedMonoid.coefficient A _))
    (hr : ∀ k, p (HomogeneousPolynomial.ratio A ι i j) * q (HomogeneousPolynomial.ratio A ι j k) =
      p (HomogeneousPolynomial.ratio A ι i k)) :
    affineMap p ≫ affineChart ι A i = affineMap q ≫ affineChart ι A j := by
  let t := HomogeneousPolynomial.ratio A ι i j
  have hu : IsUnit (p t) := isUnit_of_mul_isUnit_left (y := q (HomogeneousPolynomial.ratio A ι j i))
    (by change IsUnit (p (HomogeneousPolynomial.ratio A ι i j) * _); rw [hr,HomogeneousPolynomial.ratio_self,map_one]; exact isUnit_one)
  obtain ⟨l,hl⟩ := mapAway_exists t p hu
  have hlv (x) : l (awayHom t x) = p x := DFunLike.congr_fun hl x
  have hq : l.comp (chartSubstitution ι A i j) = q := by
    apply PolynomialPointedMonoid.hom_ext (A := A) (ι := {k : ι // k ≠ j})
    · apply MonoidWithZeroHom.ext
      intro a
      change l (PolynomialPointedMonoid.eval _ _ (PolynomialPointedMonoid.coefficient _ _ a)) = _
      rw [PolynomialPointedMonoid.eval_coefficient]
      exact (hlv _).trans (DFunLike.congr_fun hc a)
    · intro k
      apply hu.isRegular.left
      have h₁ := congrArg l (substitution_var ι A i j k)
      change l (awayHom t t * _) = l (awayHom t _) at h₁
      rw [map_mul,hlv,hlv] at h₁
      have h₂ := hr k.val
      rw [HomogeneousPolynomial.ratio_other A ι j k.property] at h₂
      exact h₁.trans h₂.symm
  rw [← hl,← hq,affine_comp' _ l,affine_comp' _ l,Category.assoc,Category.assoc,
    (affineChart_isPullback ι A i j).w]

end NagataVerification.ProjectiveSpace

namespace NagataVerification.HomogeneousPolynomial

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum MonoidGrading
universe u
variable (A ι : Type u) [CommMonoidWithZero A]
noncomputable section

private abbrev productTerm (i j : ι) := variableTerm A ι i * variableTerm A ι j
private abbrev pairRing (i j : ι) := Term.chart (grading A ι) (productTerm A ι i j)

private abbrev fromLeft (i j : ι) : Chart A ι i →*₀ pairRing A ι i j :=
  ((grading A ι).termRestrict (dvd_mul_right (variableTerm A ι i) (variableTerm A ι j))).comp
    (toGradedChart A ι i)

private abbrev fromRight (i j : ι) : Chart A ι j →*₀ pairRing A ι i j :=
  ((grading A ι).termRestrict (dvd_mul_left (variableTerm A ι j) (variableTerm A ι i))).comp
    (toGradedChart A ι j)

/-- The coordinate equations in a double homogeneous localization, before
identifying the resulting charts with the independent polynomial atlas. -/
private theorem pair_compatible (i j : ι) :
    (fromLeft A ι i j).comp (PolynomialPointedMonoid.coefficient A _) =
        (fromRight A ι i j).comp (PolynomialPointedMonoid.coefficient A _) ∧
      ∀ k, fromLeft A ι i j (ratio A ι i j) * fromRight A ι i j (ratio A ι j k) =
        fromLeft A ι i j (ratio A ι i k) := by
  let G := grading A ι
  let x := PolynomialPointedMonoid.var A i
  let y := PolynomialPointedMonoid.var A j
  let f := x*y
  let d₁ := G.element_dvd (dvd_mul_right (variableTerm A ι i) (variableTerm A ι j))
  let d₂ := G.element_dvd (dvd_mul_left (variableTerm A ι j) (variableTerm A ι i))
  have lambda (c : A) (k : ι) : inclusion A ι k (PolynomialPointedMonoid.coefficient A _ c) =
      MonoidGrading.awayHom (PolynomialPointedMonoid.var A k) (PolynomialPointedMonoid.coefficient A ι c) :=
    PolynomialPointedMonoid.eval_coefficient _ _ c
  have left (k : ι) : MonoidGrading.awayHom f x * (fromLeft A ι i j (ratio A ι i k)).val =
      MonoidGrading.awayHom f (PolynomialPointedMonoid.var A k) := by
    change MonoidGrading.awayHom f x * awayDvd d₁ (inclusion A ι i (ratio A ι i k)) = _
    rw [inclusion_ratio]
    have eq := congrArg (awayDvd d₁) (fraction_spec A ι i k)
    change awayDvd d₁ (MonoidGrading.awayHom x x * fraction A ι i k) =
      awayDvd d₁ (MonoidGrading.awayHom x _) at eq
    rw [map_mul] at eq
    exact (congrArg (· * awayDvd d₁ (fraction A ι i k)) (awayDvd_apply d₁ x)).symm.trans
      (eq.trans (awayDvd_apply d₁ (PolynomialPointedMonoid.var A k)))
  have right (k : ι) : MonoidGrading.awayHom f y * (fromRight A ι i j (ratio A ι j k)).val =
      MonoidGrading.awayHom f (PolynomialPointedMonoid.var A k) := by
    change MonoidGrading.awayHom f y * awayDvd d₂ (inclusion A ι j (ratio A ι j k)) = _
    rw [inclusion_ratio]
    have eq := congrArg (awayDvd d₂) (fraction_spec A ι j k)
    change awayDvd d₂ (MonoidGrading.awayHom y y * fraction A ι j k) =
      awayDvd d₂ (MonoidGrading.awayHom y _) at eq
    rw [map_mul] at eq
    exact (congrArg (· * awayDvd d₂ (fraction A ι j k)) (awayDvd_apply d₂ y)).symm.trans
      (eq.trans (awayDvd_apply d₂ (PolynomialPointedMonoid.var A k)))
  constructor
  · apply MonoidWithZeroHom.ext
    intro a
    apply Subtype.ext
    change awayDvd d₁ (inclusion A ι i (PolynomialPointedMonoid.coefficient _ _ a)) =
      awayDvd d₂ (inclusion A ι j (PolynomialPointedMonoid.coefficient _ _ a))
    rw [lambda,lambda,awayDvd_apply,awayDvd_apply]
  · intro k
    apply Subtype.ext
    have u : IsUnit (MonoidGrading.awayHom f x) := isUnit_of_mul_isUnit_left (y := MonoidGrading.awayHom f y)
      (by rw [← map_mul]; exact (Localization.Away.monoidOf f).map_units ⟨_,Submonoid.mem_powers _⟩)
    apply u.isRegular.left
    change MonoidGrading.awayHom f x *
        ((fromLeft A ι i j (ratio A ι i j)).val * (fromRight A ι i j (ratio A ι j k)).val) =
      MonoidGrading.awayHom f x * (fromLeft A ι i j (ratio A ι i k)).val
    rw [← mul_assoc,left,left]
    exact right k

private theorem affine_comp'' {M N L : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [CommMonoidWithZero L] (f : M →*₀ N) (g : N →*₀ L) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- The two projective models have isomorphic standard chart maps and the same
scheme-theoretic intersections. -/
theorem exists_projectiveComparison [Nonempty ι] :
    ∃ m : (grading A ι).mProj ⟶ ProjectiveSpace.relative ι (affine A),
      IsClosedImmersion m ∧ ∀ i,
        IsPullback ((grading A ι).standardChart (variableIndex A ι i))
          (affineMap (toGradedChart A ι i)) m (ProjectiveSpace.affineChart ι A i) := by
  let G := grading A ι
  let a := ProjectiveSpace.affineChart ι A
  let b := fun i => G.standardChart (variableIndex A ι i)
  have _ (i : ι) : SheafedSpace.IsOpenImmersion (b i).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (G.standardChart (variableIndex A ι i)).val)
  apply exists_closedImmersion_of_affine_quotient_cover (ι := ι)
    (A := fun i => .of (Chart A ι i)) (B := fun i => .of (Term.chart G (variableTerm A ι i)))
    a b (ProjectiveSpace.affineChart_cover ι A)
    (variableCharts_cover A ι) (toGradedChart A ι) (fun i => (toGradedChart_bijective A ι i).2)
  · intro i j
    let vi := variableIndex A ι i
    let vj := variableIndex A ι j
    let sq := G.pairSquare G.standardChart G.standardChart_overlap G.standardChart_overlapRange vi vj
    refine ⟨_,_,_,sq,?_⟩
    rw [← Category.assoc,← Category.assoc,← affine_comp'',← affine_comp'']
    exact ProjectiveSpace.affineChart_eq_of_ratio (fromLeft A ι i j) (fromRight A ι i j)
      (pair_compatible A ι i j).1 (pair_compatible A ι i j).2
  · intro i j
    change comap (toGradedChart A ι i) ⁻¹' ((a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base) =
      ((G.standardChart (variableIndex A ι i)).val.hom.base ⁻¹'
        Set.range (G.standardChart (variableIndex A ι j)).val.hom.base)
    rw [show (a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base = basicOpen (ratio A ι i j) from
      ProjectiveSpace.affineChart_overlap ι A i j,G.standardChart_overlapRange,comap_preimage_basicOpen,
      toGradedChart_ratio]

end
end NagataVerification.HomogeneousPolynomial

namespace NagataVerification.HomogeneousPolynomial

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum MonoidGrading
universe u
variable (A ι : Type u) [CommMonoidWithZero A]
noncomputable section

/-- The polynomial MProj constructed from all positive-degree elements is
isomorphic to the explicit projective model used in Propositions 3.10 and 4.3.
The comparison on a homogeneous chart is the degree-zero localization map. -/
theorem exists_projectiveIso [Nonempty ι] :
    ∃ e : (grading A ι).mProj ≅ ProjectiveSpace.relative ι (affine A), ∀ i : ι,
      (grading A ι).standardChart (variableIndex A ι i) ≫ e.hom =
        affineMap (toGradedChart A ι i) ≫ ProjectiveSpace.affineChart ι A i := by
  let a := ProjectiveSpace.affineChart ι A
  let b := fun i => (grading A ι).standardChart (variableIndex A ι i)
  let c := fun i => affineMap (toGradedChart A ι i)
  have hc (i : ι) : IsIso (c i) := by
    let f : PointedCommMonCat.of (Chart A ι i) ⟶ .of (Term.chart (grading A ι) (variableTerm A ι i)) :=
      toGradedChart A ι i
    have : IsIso f := PointedCommMonCat.isIso_of_bijective f (toGradedChart_bijective A ι i)
    exact spectrumFunctor.map_isIso f.op
  obtain ⟨m,closed,sq⟩ := exists_projectiveComparison A ι
  have : Mono m := closed.mono
  let g := fun i => inv (c i) ≫ b i
  have gf (i : ι) : g i ≫ m = a i := by
    change (inv (c i) ≫ b i) ≫ m = a i
    rw [Category.assoc,(sq i).w]
    exact IsIso.inv_hom_id_assoc _ _
  have _ (i : ι) : SheafedSpace.IsOpenImmersion (a i).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (ProjectiveSpace.affineChart ι A i).val)
  obtain ⟨d,hd,_⟩ := existsUnique_openCover_desc a (ProjectiveSpace.affineChart_cover ι A) g (by
    intro i j
    apply (cancel_mono m).mp
    rw [Category.assoc _ (g i) m,Category.assoc _ (g j) m,gf i,gf j]
    exact (openBaseChange_isPullback (a i) (a j)).w)
  have dm : d ≫ m = 𝟙 _ := by
    apply hom_ext_openCover a (ProjectiveSpace.affineChart_cover ι A)
    intro i
    rw [← Category.assoc,hd,gf,Category.comp_id]
  exact ⟨⟨m,d,(cancel_mono m).mp (by rw [Category.assoc,dm,Category.comp_id,Category.id_comp]),dm⟩,
    fun i => (sq i).w⟩

/-- The degree-zero part of a polynomial monoid is exactly its coefficient monoid. -/
def coefficientZeroPart : A →*₀ (grading A ι).zeroPart where
  toFun a := ⟨PolynomialPointedMonoid.coefficient A ι a,homogeneous_coefficient A ι a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem coefficientZeroPart_bijective : Function.Bijective (coefficientZeroPart A ι) := by
  constructor
  · intro a b eq
    have ha : PolynomialPointedMonoid.coefficient A ι a = PolynomialPointedMonoid.coefficient A ι b :=
      congrArg Subtype.val eq
    simpa only [PolynomialPointedMonoid.eval_coefficient,MonoidWithZeroHom.id_apply] using
      congrArg (PolynomialPointedMonoid.eval (MonoidWithZeroHom.id A) (fun _ : ι => 1)) ha
  · intro x
    by_cases z : x.val = 0
    · exact ⟨0,Subtype.ext ((map_zero _).trans z.symm)⟩
    obtain ⟨a,w,hw,he⟩ := exists_word_of_homogeneous A ι x.property z
    cases w with
    | nil =>
      refine ⟨a,Subtype.ext ?_⟩
      change PolynomialPointedMonoid.coefficient A ι a = x.val
      simpa using he
    | cons _ _ => simp at hw

end
end NagataVerification.HomogeneousPolynomial
