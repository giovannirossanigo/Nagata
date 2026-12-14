import Mathlib.Data.Fintype.Powerset
import NagataVerification.Theorem3_15

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# The idempotent double and the separatedness test

Take the product of two copies of the two-element pointed monoid. Glue two
copies of its affine spectrum along the union of the principal opens of the
two orthogonal idempotents. The fold has a unique lift in every valuation
square. Its diagonal has closed image on congruence spaces, whereas the
pullback over the cross chart is the nonaffine overlap.
-/

namespace NagataVerification.PointedMonoidScheme.OpenDouble

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
variable {X V : PointedMonoidScheme.{0}} (o : V ⟶ X) [SheafedSpace.IsOpenImmersion o.val]

private abbrev pair (X V : PointedMonoidScheme.{0}) : Bool → Bool → PointedMonoidScheme.{0}
  | false,false | true,true => X
  | false,true | true,false => V

private def inc : (i j : Bool) → (pair X V i j).toSheafedSpace ⟶ X.toSheafedSpace
  | false,false | true,true => 𝟙 _
  | false,true | true,false => o.val

private instance (i j : Bool) : SheafedSpace.IsOpenImmersion (inc o i j) := by
  cases i <;> cases j <;> dsimp [inc] <;> infer_instance

private def swap (i j : Bool) : (pair X V i j).toSheafedSpace ⟶ (pair X V j i).toSheafedSpace := by
  cases i <;> cases j <;> exact 𝟙 _

omit [SheafedSpace.IsOpenImmersion o.val] in
private theorem swap_inc (i j) : swap (X := X) (V := V) i j ≫ inc o j i = inc o i j := by
  cases i <;> cases j <;> exact Category.id_comp _

private noncomputable def cycle (i j k : Bool) :
    pullback (inc o i j) (inc o i k) ⟶ pullback (inc o j k) (inc o j i) := by
  cases i <;> cases j <;> cases k
  · exact 𝟙 _
  · exact (pullbackSymmetry _ _).hom
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact pullback.lift (pullback.fst _ _ ≫ o.val) (pullback.fst _ _) (Category.comp_id _)
  · exact pullback.lift (pullback.fst _ _ ≫ o.val) (pullback.fst _ _) (Category.comp_id _)
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact (pullbackSymmetry _ _).hom
  · exact 𝟙 _

private theorem cycle_snd (i j k : Bool) : cycle o i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ swap i j := by
  cases i <;> cases j <;> cases k <;> simp only [cycle,swap,Category.comp_id,Category.id_comp]
  all_goals first | exact (fst_eq_snd_of_mono_eq _).symm | exact pullback.lift_snd _ _ _

private noncomputable abbrev projection (i j k : Bool) := pullback.fst (inc o i j) (inc o i k) ≫ inc o i j

private theorem cycle_projection (i j k : Bool) : cycle o i j k ≫ projection o j k i = projection o i j k := by
  dsimp only [projection]
  rw [pullback.condition,← Category.assoc,cycle_snd,Category.assoc,swap_inc]

private noncomputable def data : SheafedSpace.GlueData PointedCommMonCat.{0} where
  J := Bool
  U _ := X.toSheafedSpace
  V p := (pair X V p.1 p.2).toSheafedSpace
  f := inc o
  f_id i := by cases i <;> exact inferInstanceAs (IsIso (𝟙 X.toSheafedSpace))
  t := swap
  t_id i := by cases i <;> rfl
  t' := cycle o
  t_fac := cycle_snd o
  cocycle i j k := by
    apply (cancel_mono (projection o i j k)).mp
    simp only [Category.assoc,cycle_projection,Category.id_comp]
  f_open := inferInstance

/-- Two copies of a pointed monoid scheme glued along the same open. -/
noncomputable def scheme := glue (data o) (fun _ => X) (fun _ => Iso.refl _)

noncomputable def chart (b : Bool) : X ⟶ scheme o := glueι (data o) (fun _ => X) (fun _ => Iso.refl _) b

instance (b) : SheafedSpace.IsOpenImmersion (chart o b).val := glueι_isOpenImmersion (data o) (fun _ => X) (fun _ => Iso.refl _) b

theorem cover (x : (scheme o).toSheafedSpace) : ∃ b y, (chart o b).val.hom.base y = x :=
  glueι_jointly_surjective (data o) (fun _ => X) (fun _ => Iso.refl _) x

private theorem compatible (i j : Bool) :
    (data o).f i j ≫ (Iso.refl _).inv ≫ (𝟙 X : X ⟶ X).val =
    (data o).t i j ≫ (data o).f j i ≫ (Iso.refl _).inv ≫ (𝟙 X : X ⟶ X).val := by
  change inc o i j ≫ 𝟙 _ ≫ 𝟙 _ = swap i j ≫ inc o j i ≫ 𝟙 _ ≫ 𝟙 _
  simpa only [Category.comp_id] using (swap_inc o i j).symm

noncomputable def fold : scheme o ⟶ X := glueDesc (data o) (fun _ => X) (fun _ => Iso.refl _) X (fun _ => 𝟙 _) (compatible o)

theorem chart_fold (i : Bool) : chart o i ≫ fold o = 𝟙 X := glueι_glueDesc (data o) (fun _ => X) (fun _ => Iso.refl _) X (fun _ => 𝟙 X) (compatible o) i

theorem overlap : IsPullback o o (chart o false) (chart o true) := by
  let D := data o
  have comm : o ≫ chart o false = o ≫ chart o true := by
    apply Subtype.ext
    have h := D.toGlueData.glue_condition false true
    change o.val ≫ (𝟙 _ ≫ D.toGlueData.ι false) = o.val ≫ (𝟙 _ ≫ D.toGlueData.ι true)
    change 𝟙 V.toSheafedSpace ≫ o.val ≫ D.toGlueData.ι true = o.val ≫ D.toGlueData.ι false at h
    simpa only [Category.id_comp] using h.symm
  apply IsPullback.of_isLimit' ⟨comm⟩
  apply PullbackCone.isLimitAux'
  intro c
  have cond : c.fst.val ≫ D.toGlueData.ι false = c.snd.val ≫ D.toGlueData.ι true := by
    have h := congrArg Subtype.val c.condition
    change c.fst.val ≫ (𝟙 _ ≫ D.toGlueData.ι false) = c.snd.val ≫ (𝟙 _ ≫ D.toGlueData.ι true) at h
    simpa only [Category.id_comp] using h
  obtain ⟨l,hl,hr⟩ := PullbackCone.IsLimit.lift' (D.vPullbackConeIsLimit false true) c.fst.val c.snd.val cond
  have left : l ≫ o.val = c.fst.val := hl
  have right : l ≫ o.val = c.snd.val := by
    change l ≫ 𝟙 V.toSheafedSpace ≫ o.val = c.snd.val at hr
    exact (congrArg (l ≫ ·) (Category.id_comp o.val)).symm.trans hr
  let m : c.pt ⟶ V := ⟨l,PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (left ▸ c.fst.property)⟩
  have hm : m ≫ o = c.fst := Subtype.ext left
  refine ⟨m,hm,Subtype.ext right,?_⟩
  intro n h _
  exact (cancel_mono o).mp (h.trans hm.symm)

end NagataVerification.PointedMonoidScheme.OpenDouble
namespace NagataVerification.PointedMonoidScheme.OpenDouble

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
variable {X V : PointedMonoidScheme.{0}} (o : V ⟶ X) [SheafedSpace.IsOpenImmersion o.val]

private theorem affine_lands_in_chart {B : Type} [CommMonoidWithZero B] [Nontrivial B]
    (a : affine B ⟶ scheme o) : ∃ i, (a ≫ fold o) ≫ chart o i = a := by
  obtain ⟨i,y,hy⟩ := cover o (a.val.hom.base maximalPoint)
  obtain ⟨l,hl⟩ := affine_factors_open a (chart o i) ⟨y,hy⟩
  have h : a ≫ fold o = l := by rw [← hl,Category.assoc,chart_fold,Category.comp_id]
  exact ⟨i,(congrArg (· ≫ chart o i) h).trans hl⟩

theorem valuativeExistence : HasValuativeExistence (fold o) := by
  intro R K _ _ e _ b a w
  obtain ⟨i,hi⟩ := affine_lands_in_chart o a
  exact ⟨b ≫ chart o i,by rw [Category.assoc,chart_fold,Category.comp_id],
    by rw [← Category.assoc,← w,hi]⟩

/-- Valuations cannot distinguish the two charts of the double when the
overlap already satisfies valuative existence over the base. -/
theorem valuativeUniqueness (hv : HasValuativeExistence o) : HasValuativeUniqueness (fold o) := by
  intro R K _ _ e he l m base generic
  have : Nontrivial R := he.nontrivial
  obtain ⟨i,hl⟩ := affine_lands_in_chart o l
  obtain ⟨j,hm⟩ := affine_lands_in_chart o m
  let b := m ≫ fold o
  rw [base] at hl
  have cross (h : (affineMap e ≫ b) ≫ chart o false = (affineMap e ≫ b) ≫ chart o true) :
      b ≫ chart o false = b ≫ chart o true := by
    obtain ⟨a,ha,_⟩ := (overlap o).exists_lift _ _ h
    obtain ⟨t,ht,_⟩ := hv _ _ e he b a ha
    rw [← ht,Category.assoc,(overlap o).w,Category.assoc]
  have h : (affineMap e ≫ b) ≫ chart o i = (affineMap e ≫ b) ≫ chart o j := by
    exact (Category.assoc _ _ _).trans ((congrArg (affineMap e ≫ ·) hl).trans
      (generic.trans (((congrArg (affineMap e ≫ ·) hm).symm).trans (Category.assoc _ _ _).symm)))
  apply hl.symm.trans
  apply Eq.trans _ hm
  cases i <;> cases j
  · rfl
  · exact cross h
  · exact (cross h.symm).symm
  · rfl

/-- Over an affine base, separatedness of the double would force the open
overlap to be affine, by pulling back the diagonal to the cross chart. -/
theorem affine_overlap_of_separated {A : Type} [CommMonoidWithZero A] (j : V ⟶ affine A)
    [SheafedSpace.IsOpenImmersion j.val] (sep : IsSeparated (fold j)) : IsAffine V := by
  obtain ⟨B,k,hk,eq,initial⟩ := sep.hasClosedDiagonal (.of A) (chart j false) (chart j true)
    ((chart_fold j false).trans (chart_fold j true).symm)
  obtain ⟨r,hr,_⟩ := initial V j (overlap j).w
  obtain ⟨s,hs,_⟩ := (overlap j).exists_lift _ _ eq
  have : Mono (affineMap k) := (affineMap_isClosedImmersion k hk).mono
  exact ⟨B,⟨⟨s,r,(cancel_mono (affineMap k)).mp (by rw [Category.assoc,hr,hs,Category.id_comp]),
    (cancel_mono j).mp (by rw [Category.assoc,hs,hr,Category.id_comp])⟩⟩⟩

end NagataVerification.PointedMonoidScheme.OpenDouble
namespace NagataVerification.PointedMonoidScheme.IdempotentDouble

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum

private abbrev F := PointedCommMonCat.fieldOne.{0}
private abbrev A := F × F
private abbrev e : A := (1,0)
private abbrev d : A := (0,1)
private def W : Opens (affine A).toSheafedSpace :=
  ⟨basicOpen e ∪ basicOpen d,(isOpen_basicOpen e).union (isOpen_basicOpen d)⟩
private noncomputable abbrev o := (affine A).ofRestrict W

private def fst : A →*₀ F where
  toFun := Prod.fst
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

private def snd : A →*₀ F where
  toFun := Prod.snd
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem overlap_not_affine : ¬ IsAffine ((affine A).restrict W) := by
  let p := comap fst maximalPoint
  let q := comap snd maximalPoint
  have hp : p ∈ W := Or.inl (show ¬ ¬ IsUnit (1 : F) from not_not_intro isUnit_one)
  have hq : q ∈ W := Or.inr (show ¬ ¬ IsUnit (1 : F) from not_not_intro isUnit_one)
  have hm : maximalPoint (A := A) ∉ W := by
    rintro (he | hd)
    · exact he (fun h => not_isUnit_zero (Prod.isUnit_iff.mp h).2)
    · exact hd (fun h => not_isUnit_zero (Prod.isUnit_iff.mp h).1)
  have : Nonempty ((affine A).restrict W).toSheafedSpace := ⟨⟨p,hp⟩⟩
  intro h
  obtain ⟨a,ha⟩ := affine_open_range_eq_basicOpen _ h o
  have eq : W.carrier = basicOpen a := (Subtype.range_coe (s := W.carrier)).symm.trans ha
  have h1 : p ∈ basicOpen a := by rw [← eq]; exact hp
  have h2 : q ∈ basicOpen a := by rw [← eq]; exact hq
  apply hm
  change maximalPoint ∈ W.carrier
  rw [eq]
  exact not_not_intro (Prod.isUnit_iff.mpr ⟨not_not.mp h1,not_not.mp h2⟩)

/-- The open union used for the idempotent double, in the affine spectrum
of the product of the two unit fields. -/
abbrev idempotentOverlap := W

/-- Neither of the two distinguished points can be the closed point of an
affine spectrum containing both. -/
theorem idempotentOverlap_not_affine : ¬ IsAffine ((affine A).restrict idempotentOverlap) :=
  overlap_not_affine

/-- Along any valuation-monoid test, a nonzero idempotent at the generic point
is already the unit over the whole valuation monoid. -/
private theorem overlap_valuative : HasValuativeExistence o := by
  intro R K _ _ ι hι b a eq
  have : Nontrivial R := hι.nontrivial
  let k := coordinateMap b.val
  have kb : affineMap k = b := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ b.property)
  rw [← kb] at eq ⊢
  have hit : (affineMap k).val.hom.base ((affineMap ι).val.hom.base maximalPoint) ∈ W :=
    (congrArg (fun m : affine K ⟶ affine A => m.val.hom.base maximalPoint) eq) ▸
      (a.val.hom.base maximalPoint).property
  have regular (t : A) (square : t * t = t) (h : ¬¬ IsUnit (ι (k t))) : IsUnit (k t) := by
    have nz := (not_not.mp h).ne_zero
    have mul := congrArg (fun x : A => ι (k x)) square
    simp only [map_mul] at mul
    have one : ι (k t) = 1 := mul_left_cancel₀ nz (mul.trans (mul_one _).symm)
    exact (hι.injective (one.trans (map_one ι).symm)) ▸ isUnit_one
  have closed : (affineMap k).val.hom.base maximalPoint ∈ W := by
    rcases hit with he | hd
    · exact Or.inl (not_not_intro (regular e (by decide) he))
    · exact Or.inr (not_not_intro (regular d (by decide) hd))
  obtain ⟨l,hl⟩ := affine_factors_open (affineMap k) o ⟨⟨_,closed⟩,rfl⟩
  exact ⟨l,hl,(cancel_mono o).mp (by rw [Category.assoc,hl,eq])⟩

/-- The fold of the specified idempotent double has all the valuative lifts,
is quasi-separated and of finite type, and fails separatedness. -/
theorem idempotent_double_properties :
    let f := OpenDouble.fold ((affine A).ofRestrict idempotentOverlap)
    OfFiniteType f ∧ IsQuasiSeparated f ∧
      HasValuativeExistence f ∧ HasValuativeUniqueness f ∧ ¬ IsSeparated f := by
  let T := OpenDouble.scheme o
  let fold := OpenDouble.fold o
  have : Finite F := inferInstanceAs (Finite (Option PUnit))
  have : Finite (PointedMonoidSpectrum A) := Finite.of_injective
    (fun p : PointedMonoidSpectrum A => (p.asIdeal : Set A))
    (fun _ _ h => PointedMonoidSpectrum.ext (SetLike.coe_injective h))
  have : Finite T.toSheafedSpace := Finite.of_surjective
    (fun p : Bool × PointedMonoidSpectrum A => (OpenDouble.chart o p.1).val.hom.base p.2)
    (fun x => by obtain ⟨i,y,hy⟩ := OpenDouble.cover o x; exact ⟨⟨i,y⟩,hy⟩)
  have qc {Y : PointedMonoidScheme.{0}} (f : T ⟶ Y) : IsQuasiCompact f :=
    fun _ _ _ => (Set.toFinite _).isCompact
  have ft : LocallyOfFiniteType fold := by
    intro x
    obtain ⟨i,y,hy⟩ := OpenDouble.cover o x
    refine ⟨.of A,.of A,OpenDouble.chart o i,𝟙 _,MonoidWithZeroHom.id _,inferInstance,
      inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine A).toSheafedSpace)),⟨y,hy⟩,?_,
      monoidFiniteType_of_surjective _ Function.surjective_id⟩
    rw [OpenDouble.chart_fold,Category.comp_id]
    exact Subtype.ext affineSheafedSpaceMap_id.symm
  exact ⟨⟨ft,qc _⟩,⟨inferInstance,qc _⟩,OpenDouble.valuativeExistence o,
    OpenDouble.valuativeUniqueness o overlap_valuative,fun s => overlap_not_affine (OpenDouble.affine_overlap_of_separated o s)⟩

/-- A finite-type quasi-separated morphism with existence and uniqueness in
all valuation diagrams whose diagonal is not a closed immersion. -/
theorem exists_valuative_counterexample :
    ∃ (T S : PointedMonoidScheme.{0}) (f : T ⟶ S), OfFiniteType f ∧ IsQuasiSeparated f ∧
      HasValuativeExistence f ∧ HasValuativeUniqueness f ∧ ¬ IsSeparated f :=
  ⟨_,_,_,idempotent_double_properties⟩

/-- In particular, quasi-separatedness and closedness of the diagonal image on
congruence spaces do not imply that the scheme diagonal is a closed immersion. -/
theorem exists_closed_diagonal_image_not_separated :
    ∃ (T S : PointedMonoidScheme.{0}) (f : T ⟶ S), OfFiniteType f ∧ IsQuasiSeparated f ∧
      IsClosed (Set.range (CongruencePoint.map (pullback.diagonal f))) ∧ ¬ IsSeparated f := by
  obtain ⟨T,S,f,ft,qs,_,uniq,ns⟩ := exists_valuative_counterexample
  exact ⟨T,S,f,ft,qs,uniq.isClosed_diagonal_range qs,ns⟩

/-- The same finite-type quasi-separated map has a unique lift for every
valuation square and fails the properness conclusion of Theorem 3.15(3). -/
theorem exists_unique_valuative_lifts_not_proper :
    ∃ (T S : PointedMonoidScheme.{0}) (f : T ⟶ S), OfFiniteType f ∧ IsQuasiSeparated f ∧
      (∀ (R K : Type) [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K), IsValuationIn e →
        ∀ (b : affine R ⟶ S) (a : affine K ⟶ T), a ≫ f = affineMap e ≫ b →
          ∃! l : affine R ⟶ T, l ≫ f = b ∧ affineMap e ≫ l = a) ∧ ¬ IsProper f := by
  obtain ⟨T,S,f,ft,qs,ex,uniq,ns⟩ := exists_valuative_counterexample
  refine ⟨T,S,f,ft,qs,?_,fun p => ns p.1⟩
  intro R K _ _ e he b a eq
  obtain ⟨l,hl,hg⟩ := ex _ _ e he b a eq
  exact ⟨l,⟨hl,hg⟩,fun m hm => uniq _ _ e he m l (hm.1.trans hl.symm) (hm.2.trans hg.symm)⟩

end NagataVerification.PointedMonoidScheme.IdempotentDouble
