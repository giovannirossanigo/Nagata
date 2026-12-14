import NagataVerification.Definition2_3
import NagataVerification.Lemma4_4
import NagataVerification.Proposition3_10

set_option linter.style.header false

/-!
# A proper ambient scheme for affine compactification

The special fiber of the blowup of the monomial origin has a standard open
isomorphic to affine space. Its properness follows by base change from the
actual Rees blowup.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- The spectrum of the initial pointed monoid is a terminal pointed monoid scheme. -/
noncomputable def specFieldOneIsTerminal : IsTerminal (affine PointedCommMonCat.fieldOne.{u}) := by
  let F := affine PointedCommMonCat.fieldOne.{u}
  have unique {T : PointedMonoidScheme.{u}} (f g : T ⟶ F) : f = g := by
    apply hom_ext_affine_opens
    intro A i _
    let a := coordinateMap (i ≫ f).val
    let b := coordinateMap (i ≫ g).val
    have e : a = b := PointedCommMonCat.fieldOneIsInitial.hom_ext (Y := A) _ _
    have ha : affineMap a = i ≫ f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (i ≫ f).property)
    have hb : affineMap b = i ≫ g := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (i ≫ g).property)
    exact ha.symm.trans ((congrArg affineMap e).trans hb)
  have ex (T : PointedMonoidScheme.{u}) : Nonempty (T ⟶ F) := by
    choose A j hj x hx using exists_affineChart T
    let k := fun t : T.toSheafedSpace => affineMap (show PointedCommMonCat.fieldOne →*₀ A t from
      PointedCommMonCat.fieldOneIsInitial.to (A t))
    obtain ⟨m,_,_⟩ := existsUnique_openCover_desc j (fun t => ⟨t,x t,hx t⟩) k (fun _ _ => unique _ _)
    exact ⟨m⟩
  exact IsTerminal.ofUniqueHom (fun T => (ex T).some) (fun _ _ => unique _ _)

/-- Finite Rees blowups over an affine base are proper, using their actual affine charts. -/
theorem affineBaseBlowup_isProper {A : Type u} [CommMonoidWithZero A] (S : Set A) (hs : S.Finite) :
    IsProper (affineBaseBlowupMap S) := by
  have qc : IsQuasiCompact (affineBaseBlowupMap S) := affineBaseBlowup_isCompact_preimage_of_isOpen S hs
  have val : HasValuativeExistence (affineBaseBlowupMap S) := by
    intro R K _ _ e he b a eq
    let φ := coordinateMap b.val
    have hφ : affineMap φ = b := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ b.property)
    rw [← hφ] at eq ⊢
    exact (affineBaseBlowup_valuative_existsUnique S e hs he.injective he.total φ a eq).exists
  refine ⟨(affineBaseBlowup_hasClosedDiagonal S).isSeparated _,⟨?_,qc⟩,val.isUniversallyClosed qc⟩
  intro x
  obtain ⟨i,z,hz⟩ := affineBaseBlowupChart_cover S x
  refine ⟨.of A,.of _,affineBaseBlowupChart S i,𝟙 _,_,inferInstance,
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine A).toSheafedSpace)),⟨z,hz⟩,?_,
    blowupChartCoefficientMap_finiteType S i hs⟩
  simpa only [Category.comp_id] using affineBaseBlowupChart_over S i

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.MonomialBlowup

open CategoryTheory Limits PointedMonoidScheme FreePointedMonoid
universe u
variable (ι : Type u)

private abbrev A := FreePointedMonoid (Option ι)
private abbrev variableSet : Set (A ι) := Set.range FreePointedMonoid.var
private abbrev zeroIndex : variableSet ι := ⟨FreePointedMonoid.var none,⟨none,rfl⟩⟩
private abbrev tailIndex (i : ι) : variableSet ι := ⟨FreePointedMonoid.var (some i),⟨some i,rfl⟩⟩
private abbrev denominator : A ι := FreePointedMonoid.var none
private abbrev loc := Localization.Away.monoidOf (denominator ι)
private abbrev Chart := blowupChart (loc ι) ⟨denominator ι,Submonoid.mem_powers _⟩ (variableSet ι)
private abbrev coeff : A ι →*₀ Chart ι :=
  blowupChartCoefficientMap (loc ι) ⟨denominator ι,Submonoid.mem_powers _⟩ (variableSet ι)
private noncomputable abbrev ratio (i : ι) : Chart ι := blowupChartRatio (variableSet ι) (zeroIndex ι) (tailIndex ι i)

/-- In the distinguished Rees chart each old variable is the distinguished
coefficient times its new ratio. -/
private theorem ratio_spec (i : ι) :
    coeff ι (denominator ι) * ratio ι i = coeff ι (FreePointedMonoid.var (some i)) :=
  blowupChartRatio_spec (variableSet ι) (zeroIndex ι) (tailIndex ι i)

private def homogenize : A ι →*₀ A ι :=
  FreePointedMonoid.eval (fun i => match i with
    | none => denominator ι
    | some j => denominator ι * FreePointedMonoid.var (some j))

private theorem homogenize_zero : homogenize ι (denominator ι) = denominator ι :=
  FreePointedMonoid.eval_var _ _

private theorem homogenize_tail (i : ι) :
    homogenize ι (FreePointedMonoid.var (some i)) = denominator ι * FreePointedMonoid.var (some i) :=
  FreePointedMonoid.eval_var _ _

private theorem lift_exists :
    ∃! l : Chart ι →*₀ A ι, l.comp (coeff ι) = homogenize ι := by
  apply blowupChart_existsUnique_lift
  · rw [homogenize_zero]; exact var_regular none
  · rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact dvd_refl _
    | some i => rw [homogenize_zero,homogenize_tail]; exact dvd_mul_right _ _

private noncomputable def chartToPolynomial : Chart ι →*₀ A ι := (lift_exists ι).choose

private theorem chartToPolynomial_coeff (a : A ι) :
    chartToPolynomial ι (coeff ι a) = homogenize ι a := DFunLike.congr_fun (lift_exists ι).choose_spec.1 a

private theorem chartToPolynomial_ratio (i : ι) :
    chartToPolynomial ι (ratio ι i) = FreePointedMonoid.var (some i) := by
  apply var_regular (none : Option ι)
  have h := congrArg (chartToPolynomial ι) (ratio_spec ι i)
  simpa only [map_mul,chartToPolynomial_coeff,homogenize_zero,homogenize_tail] using h

private noncomputable def chartFromPolynomial : A ι →*₀ Chart ι :=
  FreePointedMonoid.eval (fun i => match i with
    | none => coeff ι (denominator ι)
    | some j => ratio ι j)

private theorem chartFromPolynomial_coeff :
    (chartFromPolynomial ι).comp (homogenize ι) = coeff ι := by
  apply FreePointedMonoid.hom_ext
  intro i
  cases i with
  | none => exact (congrArg (chartFromPolynomial ι) (homogenize_zero ι)).trans (FreePointedMonoid.eval_var _ _)
  | some i =>
    change chartFromPolynomial ι (homogenize ι (FreePointedMonoid.var (some i))) = _
    rw [homogenize_tail,map_mul]
    simpa only [chartFromPolynomial,denominator,FreePointedMonoid.eval_var] using ratio_spec ι i

private theorem polynomialInverse :
    (chartToPolynomial ι).comp (chartFromPolynomial ι) = MonoidWithZeroHom.id _ := by
  apply FreePointedMonoid.hom_ext
  intro i
  cases i with
  | none =>
    change chartToPolynomial ι (FreePointedMonoid.eval _ (FreePointedMonoid.var _)) = _
    rw [FreePointedMonoid.eval_var]
    exact (chartToPolynomial_coeff ι _).trans (homogenize_zero ι)
  | some i =>
    change chartToPolynomial ι (FreePointedMonoid.eval _ (FreePointedMonoid.var _)) = _
    rw [FreePointedMonoid.eval_var]
    exact chartToPolynomial_ratio ι i

private theorem chartInverse :
    (chartFromPolynomial ι).comp (chartToPolynomial ι) = MonoidWithZeroHom.id _ := by
  apply blowupChart_hom_ext (denominator ι) (loc ι) (variableSet ι) (coeff ι)
    (fun a b h => blowupChart_generator_cancellable _ _ _ a b h)
  · apply MonoidWithZeroHom.ext
    intro a
    change chartFromPolynomial ι (chartToPolynomial ι (coeff ι a)) = _
    rw [chartToPolynomial_coeff]
    exact DFunLike.congr_fun (chartFromPolynomial_coeff ι) a
  · rfl

end NagataVerification.MonomialBlowup

namespace NagataVerification.MonomialBlowup

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u
variable (ι : Type u)

private abbrev F := PointedCommMonCat.fieldOne.{u}
private abbrev scalar (B : Type u) [CommMonoidWithZero B] : F →*₀ B :=
  PointedCommMonCat.fieldOneIsInitial.to (.of B)
private abbrev origin : A ι →*₀ F := FreePointedMonoid.eval (fun _ => 0)
private abbrev variableAtZero : A ι →*₀ FreePointedMonoid ι := FreePointedMonoid.eval (fun i => match i with
  | none => 0 | some j => FreePointedMonoid.var j)
private noncomputable abbrev specialize : Chart ι →*₀ FreePointedMonoid ι :=
  (variableAtZero ι).comp (chartToPolynomial ι)

private theorem specialize_ratio (i : ι) : specialize ι (ratio ι i) = FreePointedMonoid.var i := by
  change variableAtZero ι (chartToPolynomial ι (ratio ι i)) = _
  rw [chartToPolynomial_ratio]
  exact FreePointedMonoid.eval_var _ _

private theorem specialize_zero : specialize ι (coeff ι (denominator ι)) = 0 := by
  change variableAtZero ι (chartToPolynomial ι (coeff ι (denominator ι))) = 0
  rw [chartToPolynomial_coeff,homogenize_zero]
  exact FreePointedMonoid.eval_var _ _

private theorem fiber_comm : (specialize ι).comp (coeff ι) = (scalar _).comp (origin ι) := by
  apply FreePointedMonoid.hom_ext
  intro i
  change variableAtZero ι (chartToPolynomial ι (coeff ι (FreePointedMonoid.var i))) =
    scalar _ (origin ι (FreePointedMonoid.var i))
  rw [chartToPolynomial_coeff,FreePointedMonoid.eval_var,map_zero]
  cases i with
  | none => rw [show homogenize ι (FreePointedMonoid.var none) = denominator ι from homogenize_zero ι]
            exact FreePointedMonoid.eval_var _ _
  | some i =>
    rw [homogenize_tail,map_mul,show variableAtZero ι (denominator ι) = 0 from
      FreePointedMonoid.eval_var _ _,zero_mul]

/-- The distinguished open in the fiber over the origin is affine space.
The pushout is checked against arbitrary pointed coefficient monoids. -/
private theorem fiber_pushout : @IsPushout PointedCommMonCat _ (.of (A ι)) (.of (Chart ι)) F
    (.of (FreePointedMonoid ι)) (coeff ι) (origin ι) (specialize ι) (scalar _) := by
  apply IsPushout.of_isColimit' ⟨fiber_comm ι⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let v := fun i : ι => (s.inl : Chart ι →*₀ s.pt) (ratio ι i)
  let l := FreePointedMonoid.eval v
  have hz : (s.inl : Chart ι →*₀ s.pt) (coeff ι (denominator ι)) = 0 := by
    have e := DFunLike.congr_fun (show (s.inl : Chart ι →*₀ s.pt).comp (coeff ι) =
      (s.inr : F →*₀ s.pt).comp (origin ι) from s.condition) (denominator ι)
    exact e.trans ((congrArg (s.inr : F →*₀ s.pt) (FreePointedMonoid.eval_var _ none)).trans (map_zero _))
  have eq : l.comp (specialize ι) = (s.inl : Chart ι →*₀ s.pt) := by
    have h : (l.comp (specialize ι)).comp (chartFromPolynomial ι) =
        (s.inl : Chart ι →*₀ s.pt).comp (chartFromPolynomial ι) := by
      apply FreePointedMonoid.hom_ext
      intro i
      cases i with
      | none =>
        change l (specialize ι (FreePointedMonoid.eval _ (FreePointedMonoid.var none))) =
          (s.inl : Chart ι →*₀ s.pt) (FreePointedMonoid.eval _ (FreePointedMonoid.var none))
        rw [FreePointedMonoid.eval_var]
        exact (congrArg l (specialize_zero ι)).trans ((map_zero l).trans hz.symm)
      | some i =>
        change l (specialize ι (FreePointedMonoid.eval _ (FreePointedMonoid.var (some i)))) =
          (s.inl : Chart ι →*₀ s.pt) (FreePointedMonoid.eval _ (FreePointedMonoid.var (some i)))
        rw [FreePointedMonoid.eval_var]
        exact (congrArg l (specialize_ratio ι i)).trans (FreePointedMonoid.eval_var _ _)
    apply MonoidWithZeroHom.ext
    intro x
    have inv := DFunLike.congr_fun (chartInverse ι) x
    change chartFromPolynomial ι (chartToPolynomial ι x) = x at inv
    exact (congrArg (l.comp (specialize ι)) inv).symm.trans
      ((DFunLike.congr_fun h (chartToPolynomial ι x)).trans (congrArg (s.inl : Chart ι →*₀ s.pt) inv))
  refine ⟨l,eq,PointedCommMonCat.fieldOneIsInitial.hom_ext _ _,?_⟩
  intro m hm _
  apply FreePointedMonoid.hom_ext
  intro i
  exact (congrArg (m : FreePointedMonoid ι →*₀ s.pt) (specialize_ratio ι i)).symm.trans
    ((DFunLike.congr_fun (show (m : FreePointedMonoid ι →*₀ s.pt).comp (specialize ι) = s.inl from hm)
      (ratio ι i)).trans (FreePointedMonoid.eval_var v i).symm)

/-- A proper ambient scheme containing absolute affine space as a standard
open, obtained as the fiber of a proper blowup. -/
theorem exists_proper_ambient_for_affineSpace [Finite ι] :
    ∃ (P : PointedMonoidScheme.{u}) (o : affine (FreePointedMonoid ι) ⟶ P) (p : P ⟶ affine F),
      SheafedSpace.IsOpenImmersion o.val ∧ IsProper p ∧ o ≫ p = affineMap (scalar _) := by
  let S := variableSet ι
  let f := affineBaseBlowupMap S
  let g := affineMap (origin ι)
  let sq := IsPullback.of_hasPullback f g
  let c := affineBaseBlowupChart S (zeroIndex ι)
  have hp := (affineBaseBlowup_isProper S (Set.finite_range _)).baseChange sq
  have idF : SheafedSpace.IsOpenImmersion (𝟙 (affine F) : affine F ⟶ _).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine F).toSheafedSpace))
  have idA : SheafedSpace.IsOpenImmersion (𝟙 (affine (A ι)) : affine (A ι) ⟶ _).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine (A ι)).toSheafedSpace))
  have localSq := affine_isPullback_of_isPushout _ _ _ _ (fiber_pushout ι)
  obtain ⟨m,hm,mb,_⟩ := chartProduct_open sq c (𝟙 (affine F)) (𝟙 (affine (A ι)))
    (affineMap (coeff ι)) g (by rw [Category.comp_id]; exact affineBaseBlowupChart_over _ _)
    (by simp) localSq
  exact ⟨_,m,pullback.snd f g,hm,hp,mb.trans (Category.comp_id _)⟩

end NagataVerification.MonomialBlowup

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {S : PointedMonoidScheme.{u}}

/-- Over an affine open of the base, the polynomial affine space embeds as
an open subscheme of the base change of the proper monomial blowup fiber. -/
theorem exists_proper_ambient_for_polynomial_chart (ι : Type u) [Finite ι]
    {A : Type u} [CommMonoidWithZero A] (i : affine A ⟶ S) [SheafedSpace.IsOpenImmersion i.val] :
    ∃ (P : PointedMonoidScheme.{u}) (j : affine (PolynomialPointedMonoid A ι) ⟶ P) (p : P ⟶ S),
      SheafedSpace.IsOpenImmersion j.val ∧ IsProper p ∧ j ≫ p = affineMap (PolynomialPointedMonoid.coefficient A ι) ≫ i := by
  obtain ⟨Q,o,q,ho,hq,eq⟩ := MonomialBlowup.exists_proper_ambient_for_affineSpace ι
  let F := PointedCommMonCat.fieldOne.{u}
  let s := specFieldOneIsTerminal.from S
  let a : F →*₀ A := PointedCommMonCat.fieldOneIsInitial.to (.of A)
  let t : F →*₀ FreePointedMonoid ι := PointedCommMonCat.fieldOneIsInitial.to (.of (FreePointedMonoid ι))
  have : SheafedSpace.IsOpenImmersion (𝟙 (affine F) : affine F ⟶ _).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine F).toSheafedSpace))
  let sq := IsPullback.of_hasPullback q s
  obtain ⟨j,hj,fac,_⟩ := chartProduct_open sq o i (𝟙 (affine F)) (affineMap t) (affineMap a)
    (by rw [Category.comp_id]; exact eq) (specFieldOneIsTerminal.hom_ext _ _) (affine_pushout_isPullback a t).flip
  exact ⟨_,j,pullback.snd q s,hj,hq.baseChange sq,fac⟩

end NagataVerification.PointedMonoidScheme
