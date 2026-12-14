import NagataVerification.Construction2_35
import NagataVerification.Proposition4_3Ambient
import NagataVerification.Construction2_30Gluing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Proposition 3.17 — polynomial projective space and properness

We construct the projective atlas on the fiber of the monomial origin blowup.
Its chart at a variable is the polynomial monoid on the remaining ratios, with
the usual transition functions. Relative projective space is its base change.
-/

namespace NagataVerification.ProjectiveSpace

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u
variable (ι : Type u)

abbrev Variables := FreePointedMonoid ι
abbrev center : Set (Variables ι) := Set.range FreePointedMonoid.var
abbrev index (i : ι) : center ι := ⟨FreePointedMonoid.var i,⟨i,rfl⟩⟩
abbrev freeChart (i : ι) := FreePointedMonoid {j : ι // j ≠ i}
private abbrev loc (i : ι) := Localization.Away.monoidOf (FreePointedMonoid.var i)
private abbrev Rees (i : ι) := blowupChart (loc ι i) ⟨_,Submonoid.mem_powers _⟩ (center ι)
private abbrev coeff (i : ι) : Variables ι →*₀ Rees ι i :=
  blowupChartCoefficientMap (loc ι i) ⟨_,Submonoid.mem_powers _⟩ (center ι)
private noncomputable abbrev r (i j : ι) : Rees ι i := blowupChartRatio (center ι) (index ι i) (index ι j)
private abbrev F := PointedCommMonCat.fieldOne.{u}
abbrev scalar (B : Type u) [CommMonoidWithZero B] : F →*₀ B :=
  PointedCommMonCat.fieldOneIsInitial.to (.of B)
abbrev origin : Variables ι →*₀ F := FreePointedMonoid.eval (fun _ => 0)

/-- The coordinate named by an arbitrary variable in the distinguished chart. -/
noncomputable def ratio (i j : ι) : freeChart ι i := by
  classical
  exact if h : j = i then 1 else FreePointedMonoid.var ⟨j,h⟩

private noncomputable def tail (i j : ι) : Variables ι := by
  classical
  exact if j = i then 1 else FreePointedMonoid.var j

private noncomputable def homogenize (i : ι) : Variables ι →*₀ Variables ι :=
  FreePointedMonoid.eval (fun j => FreePointedMonoid.var i * tail ι i j)

private theorem hom_self (i : ι) : homogenize ι i (FreePointedMonoid.var i) = FreePointedMonoid.var i := by
  classical simp [homogenize,FreePointedMonoid.eval_var,tail]

private theorem chart_lift (i : ι) :
    ∃! l : Rees ι i →*₀ Variables ι, l.comp (coeff ι i) = homogenize ι i := by
  apply blowupChart_existsUnique_lift
  · rw [hom_self]; exact FreePointedMonoid.var_regular i
  · rintro _ ⟨j,rfl⟩
    rw [hom_self]
    exact ⟨tail ι i j,FreePointedMonoid.eval_var _ _⟩

private noncomputable def dehom (i : ι) : Rees ι i →*₀ Variables ι := (chart_lift ι i).choose

private theorem dehom_coeff (i : ι) (a : Variables ι) :
    dehom ι i (coeff ι i a) = homogenize ι i a := DFunLike.congr_fun (chart_lift ι i).choose_spec.1 a

private theorem dehom_ratio (i j : ι) : dehom ι i (r ι i j) = tail ι i j := by
  apply FreePointedMonoid.var_regular i
  have eq := congrArg (dehom ι i) (blowupChartRatio_spec (center ι) (index ι i) (index ι j))
  change dehom ι i (coeff ι i (FreePointedMonoid.var i) * r ι i j) = dehom ι i (coeff ι i _) at eq
  rw [map_mul,dehom_coeff,hom_self,dehom_coeff] at eq
  exact eq.trans (FreePointedMonoid.eval_var _ _)

private noncomputable def setZero (i : ι) : Variables ι →*₀ freeChart ι i := by
  classical
  exact FreePointedMonoid.eval (fun j => if h : j = i then 0 else FreePointedMonoid.var ⟨j,h⟩)

private noncomputable abbrev specialize (i : ι) : Rees ι i →*₀ freeChart ι i :=
  (setZero ι i).comp (dehom ι i)

private theorem specialize_ratio (i j : ι) : specialize ι i (r ι i j) = ratio ι i j := by
  classical
  change setZero ι i (dehom ι i (r ι i j)) = _
  rw [dehom_ratio]
  by_cases h : j=i
  · simp [tail,ratio,h]
  · simp [tail,ratio,h,setZero,FreePointedMonoid.eval_var]

private theorem fiber_comm (i : ι) :
    (specialize ι i).comp (coeff ι i) = (scalar _).comp (origin ι) := by
  classical
  apply FreePointedMonoid.hom_ext
  intro j
  change setZero ι i (dehom ι i (coeff ι i (FreePointedMonoid.var j))) = scalar _ (origin ι (FreePointedMonoid.var j))
  rw [dehom_coeff]
  simp [homogenize,FreePointedMonoid.eval_var,setZero,origin]

private theorem r_self (i : ι) : r ι i i = 1 := by
  apply blowupChart_generator_cancellable (loc ι i) ⟨_, Submonoid.mem_powers _⟩ (center ι)
  exact (blowupChartRatio_spec (center ι) (index ι i) (index ι i)).trans (mul_one _).symm

/-- All affine charts of the special fiber, computed as pushouts of pointed monoids. -/
private theorem fiber_pushout (i : ι) : @IsPushout PointedCommMonCat _ (.of (Variables ι)) (.of (Rees ι i)) F
    (.of (freeChart ι i)) (coeff ι i) (origin ι) (specialize ι i) (scalar _) := by
  classical
  apply IsPushout.of_isColimit' ⟨fiber_comm ι i⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let v (j : {j : ι // j ≠ i}) := (s.inl : Rees ι i →*₀ s.pt) (r ι i j)
  let l := FreePointedMonoid.eval v
  have scalarEq : l.comp (scalar _) = (s.inr : F →*₀ s.pt) :=
    PointedCommMonCat.fieldOneIsInitial.hom_ext (Y := s.pt) _ _
  have eq : l.comp (specialize ι i) = (s.inl : Rees ι i →*₀ s.pt) := by
    apply MonoidWithZeroHom.ext
    intro x
    have hx : x ∈ Submonoid.closure (Set.range (coeff ι i) ∪ Set.range (blowupChartRatio (center ι) (index ι i))) := by
      exact (blowupChart_generators (center ι) (index ι i)).symm ▸ Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem a ha =>
      rcases ha with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · change l (specialize ι i (coeff ι i a)) = s.inl (coeff ι i a)
        exact (congrArg l (DFunLike.congr_fun (fiber_comm ι i) a)).trans
          ((DFunLike.congr_fun scalarEq (origin ι a)).trans
            (DFunLike.congr_fun (show (s.inl : Rees ι i →*₀ s.pt).comp (coeff ι i) =
              (s.inr : F →*₀ s.pt).comp (origin ι) from s.condition) a).symm)
      · obtain ⟨a,j,rfl⟩ := a
        change l (specialize ι i (r ι i j)) = (s.inl : Rees ι i →*₀ s.pt) (r ι i j)
        rw [specialize_ratio]
        by_cases h : j = i
        · subst j; simp [ratio,r_self]
        · simp only [ratio,dite_eq_right h]
          exact FreePointedMonoid.eval_var _ _
    | one => simp
    | mul a b _ _ ha hb => simp only [map_mul,ha,hb]
  refine ⟨l,eq,scalarEq,?_⟩
  intro m hm _
  apply FreePointedMonoid.hom_ext
  intro j
  have eqj : specialize ι i (r ι i j) = FreePointedMonoid.var j := by
    simpa only [ratio,dite_eq_right j.property] using specialize_ratio ι i j
  exact (congrArg (m : freeChart ι i →*₀ s.pt) eqj).symm.trans
    ((DFunLike.congr_fun (show (m : freeChart ι i →*₀ s.pt).comp (specialize ι i) = s.inl from hm)
      (r ι i j)).trans (FreePointedMonoid.eval_var v j).symm)

/-- The monomial blowup fiber used as an explicit presentation of the polynomial
projective atlas. The charts and their intersections are identified below. -/
noncomputable abbrev absolute :=
  pullback (affineBaseBlowupMap (center ι)) (affineMap (origin ι))

noncomputable abbrev toBlowup :
    absolute ι ⟶ affineBaseBlowup (center ι) := pullback.fst _ _

noncomputable abbrev toPoint : absolute ι ⟶ affine F := pullback.snd _ _

private theorem liftChart {C : Type*} [Category C] {U V W X B T : C}
    {f : X ⟶ B} {g : T ⟶ B} {a : W ⟶ X} {b : W ⟶ T}
    (sq : IsPullback a b f g) (c : V ⟶ T) {x : U ⟶ X} {y : U ⟶ V}
    (outer : IsPullback x y f (c ≫ g)) :
    ∃ m : U ⟶ W, IsPullback m y b c ∧ m ≫ a = x := by
  let m := sq.lift x (y ≫ c) (by rw [outer.w,Category.assoc])
  have ma : m ≫ a = x := sq.lift_fst _ _ _
  have mb : m ≫ b = y ≫ c := sq.lift_snd _ _ _
  exact ⟨m,IsPullback.of_right (ma ▸ outer) mb sq,ma⟩

private theorem absoluteChart_exists (i : ι) :
    ∃ o : affine (freeChart ι i) ⟶ absolute ι,
      IsPullback o (affineMap (specialize ι i)) (toBlowup ι) (affineBaseBlowupChart (center ι) (index ι i)) ∧
      o ≫ toPoint ι = affineMap (scalar _) := by
  apply liftChart (IsPullback.of_hasPullback _ _).flip
  rw [affineBaseBlowupChart_over]
  exact (affine_isPullback_of_isPushout _ _ _ _ (fiber_pushout ι i)).flip

/-- The standard affine chart at the homogeneous variable indexed by `i`. -/
noncomputable def absoluteChart (i : ι) : affine (freeChart ι i) ⟶ absolute ι :=
  (absoluteChart_exists ι i).choose

private theorem absoluteChart_square (i : ι) :
    IsPullback (absoluteChart ι i) (affineMap (specialize ι i)) (toBlowup ι)
      (affineBaseBlowupChart (center ι) (index ι i)) :=
  (absoluteChart_exists ι i).choose_spec.1

theorem absoluteChart_over (i : ι) : absoluteChart ι i ≫ toPoint ι = affineMap (scalar _) :=
  (absoluteChart_exists ι i).choose_spec.2

instance (i : ι) : SheafedSpace.IsOpenImmersion (absoluteChart ι i).val :=
  (openPullback_properties (absoluteChart_square ι i)).1

theorem absoluteChart_range (i : ι) : Set.range (absoluteChart ι i).val.hom.base =
    (toBlowup ι).val.hom.base ⁻¹' Set.range (affineBaseBlowupChart (center ι) (index ι i)).val.hom.base :=
  (openPullback_properties (absoluteChart_square ι i)).2

theorem absoluteChart_cover (x : (absolute ι).toSheafedSpace) :
    ∃ i : ι, x ∈ Set.range (absoluteChart ι i).val.hom.base := by
  obtain ⟨⟨_,⟨i,rfl⟩⟩,y,hy⟩ := affineBaseBlowupChart_cover (center ι) ((toBlowup ι).val.hom.base x)
  exact ⟨i,(absoluteChart_range ι i).symm ▸ ⟨y,hy⟩⟩

abbrev awayHom {M : Type u} [CommMonoidWithZero M] (t : M) : M →*₀ Localization.Away t :=
  MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)

private theorem awayRange {M : Type u} [CommMonoidWithZero M] (t : M) :
    Set.range (spectrumContinuousMap (awayHom t)) = basicOpen t :=
  principalLocalization_range t (Localization.Away.monoidOf t)

/-- Two homogeneous charts meet in the principal open where their ratio is invertible. -/
theorem absoluteChart_overlap (i j : ι) :
    (absoluteChart ι i).val.hom.base ⁻¹' Set.range (absoluteChart ι j).val.hom.base =
      basicOpen (ratio ι i j) := by
  rw [absoluteChart_range]
  change (absoluteChart ι i ≫ toBlowup ι).val.hom.base ⁻¹' _ = _
  rw [(absoluteChart_square ι i).w]
  have hr := (openPullback_properties (blowupChart_isPullback_overlap (center ι) (index ι i) (index ι j))).2
  change (affineMap (specialize ι i)).val.hom.base ⁻¹'
    ((affineBaseBlowupChart (center ι) (index ι i)).val.hom.base ⁻¹' _) = _
  rw [← hr]
  change comap (specialize ι i) ⁻¹' Set.range (spectrumContinuousMap (awayHom (r ι i j))) = _
  rw [awayRange, comap_preimage_basicOpen, specialize_ratio]

private theorem affine_comp {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem affine_inj {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    {f g : A →*₀ B} (h : affineMap f = affineMap g) : f = g :=
  affineSheafedSpaceMap_injective (congrArg Subtype.val h)

/-- Coordinates of two presentations of the same point with values in any
affine test scheme satisfy the homogeneous change-of-denominator formula. -/
theorem changeDenominator {B : Type u} [CommMonoidWithZero B] {i j : ι}
    (p : freeChart ι i →*₀ B) (q : freeChart ι j →*₀ B)
    (eq : affineMap p ≫ absoluteChart ι i = affineMap q ≫ absoluteChart ι j) (k : ι) :
    p (ratio ι i j) * q (ratio ι j k) = p (ratio ι i k) := by
  let a := awayHom (r ι i j)
  let b := (blowupChartPairTransition (center ι) (index ι j) (index ι i)).comp (awayHom (r ι j i))
  let left := p.comp (specialize ι i)
  let right := q.comp (specialize ι j)
  have w : affineMap left ≫ affineBaseBlowupChart (center ι) (index ι i) =
      affineMap right ≫ affineBaseBlowupChart (center ι) (index ι j) := by
    change affineMap (p.comp _) ≫ _ = affineMap (q.comp _) ≫ _
    rw [affine_comp (specialize ι i) p,affine_comp (specialize ι j) q,Category.assoc,Category.assoc,
      ← (absoluteChart_square ι i).w,← (absoluteChart_square ι j).w,
      ← Category.assoc,eq,Category.assoc]
  obtain ⟨m,ma,mb⟩ := (blowupChart_isPullback_overlap (center ι) (index ι i) (index ι j)).exists_lift
    (affineMap left) (affineMap right) w
  let l := coordinateMap m.val
  have lm : affineMap l = m := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ m.property)
  have pa : l.comp a = left := affine_inj (by rw [affine_comp,lm]; exact ma)
  have pb : l.comp b = right := affine_inj (by rw [affine_comp,lm]; exact mb)
  have ha (v : ι) : l (a (r ι i v)) = p (ratio ι i v) :=
    (DFunLike.congr_fun pa (r ι i v)).trans (congrArg p (specialize_ratio ι i v))
  have hb (v : ι) : l (b (r ι j v)) = q (ratio ι j v) :=
    (DFunLike.congr_fun pb (r ι j v)).trans (congrArg q (specialize_ratio ι j v))
  have formula : a (r ι i j) * b (r ι j k) = a (r ι i k) :=
    blowupChartOverlap_ratio_change (center ι) (index ι i) (index ι j) (index ι k)
  simpa only [map_mul,ha,hb] using congrArg l formula

private theorem awayOpen {M : Type u} [CommMonoidWithZero M] (t : M) :
    SheafedSpace.IsOpenImmersion (affineMap (awayHom t)).val :=
  principalLocalization_isOpenImmersion t (Localization.Away.monoidOf t)

/-- The scheme-theoretic intersection is the actual principal localization;
the second coordinate map is determined by the usual projective ratio formula. -/
theorem absoluteChart_transition (i j : ι) :
    ∃ h : freeChart ι j →*₀ Localization.Away (ratio ι i j),
      IsPullback (affineMap (awayHom (ratio ι i j))) (affineMap h)
        (absoluteChart ι i) (absoluteChart ι j) ∧
      ∀ k, awayHom (ratio ι i j) (ratio ι i j) * h (ratio ι j k) =
        awayHom (ratio ι i j) (ratio ι i k) := by
  let l := awayHom (ratio ι i j)
  let m := affineMap l ≫ absoluteChart ι i
  have hl : SheafedSpace.IsOpenImmersion (affineMap l).val := awayOpen _
  have hr : Set.range (affineMap l).val.hom.base =
      (absoluteChart ι i).val.hom.base ⁻¹' Set.range (absoluteChart ι j).val.hom.base :=
    (awayRange (ratio ι i j)).trans (absoluteChart_overlap ι i j).symm
  obtain ⟨s,hs⟩ := factor_through_open (absoluteChart ι j) m (by
    rintro _ ⟨x,rfl⟩
    exact (Set.ext_iff.mp hr _).mp ⟨x,rfl⟩)
  let h := coordinateMap s.val
  have he : affineMap h = s := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ s.property)
  have eq : affineMap l ≫ absoluteChart ι i = affineMap h ≫ absoluteChart ι j := by rw [he,hs]
  exact ⟨h,isPullback_of_open_range eq hr,changeDenominator ι l h eq⟩

/-- Polynomial projective space over a pointed monoid scheme. -/
noncomputable abbrev relative (S : PointedMonoidScheme.{u}) :=
  pullback (toPoint ι) (specFieldOneIsTerminal.from S)

noncomputable abbrev toAbsolute (S : PointedMonoidScheme.{u}) : relative ι S ⟶ absolute ι :=
  pullback.fst _ _

noncomputable abbrev projection (S : PointedMonoidScheme.{u}) : relative ι S ⟶ S :=
  pullback.snd _ _

/-- Relative projective space commutes with arbitrary changes of base. -/
theorem baseChange {S T : PointedMonoidScheme.{u}} (f : T ⟶ S) :
    ∃ k : relative ι T ⟶ relative ι S, IsPullback k (projection ι T) (projection ι S) f ∧
      k ≫ toAbsolute ι S = toAbsolute ι T := by
  apply liftChart (IsPullback.of_hasPullback _ _)
  rw [specFieldOneIsTerminal.hom_ext (f ≫ _) (specFieldOneIsTerminal.from T)]
  exact IsPullback.of_hasPullback _ _

private theorem affineChart_exists (A : Type u) [CommMonoidWithZero A] (i : ι) :
    ∃ o : affine (HomogeneousPolynomial.Chart A ι i) ⟶ relative ι (affine A),
      IsPullback o (affineMap (pointedPushoutInr (scalar A) (scalar (freeChart ι i))))
        (toAbsolute ι (affine A)) (absoluteChart ι i) ∧
      o ≫ projection ι (affine A) = affineMap (PolynomialPointedMonoid.coefficient A _) := by
  apply liftChart (IsPullback.of_hasPullback _ _).flip
  rw [absoluteChart_over, specFieldOneIsTerminal.hom_ext (specFieldOneIsTerminal.from _) (affineMap (scalar A))]
  exact affine_pushout_isPullback (scalar A) (scalar (freeChart ι i))

noncomputable def affineChart (A : Type u) [CommMonoidWithZero A] (i : ι) :
    affine (HomogeneousPolynomial.Chart A ι i) ⟶ relative ι (affine A) :=
  (affineChart_exists ι A i).choose

abbrev monomialPart (A : Type u) [CommMonoidWithZero A] (i : ι) :
    freeChart ι i →*₀ HomogeneousPolynomial.Chart A ι i :=
  pointedPushoutInr (scalar A) (scalar (freeChart ι i))

theorem monomialPart_ratio (A : Type u) [CommMonoidWithZero A] (i j : ι) :
    monomialPart ι A i (ratio ι i j) = HomogeneousPolynomial.ratio A ι i j := by
  classical
  by_cases h : j = i
  · subst j; simp [ratio]
  · simp only [ratio,dite_eq_right h,HomogeneousPolynomial.ratio_other A ι i h]
    rfl

theorem affineChart_square (A : Type u) [CommMonoidWithZero A] (i : ι) :
    IsPullback (affineChart ι A i) (affineMap (monomialPart ι A i))
      (toAbsolute ι (affine A)) (absoluteChart ι i) :=
  (affineChart_exists ι A i).choose_spec.1

theorem affineChart_over (A : Type u) [CommMonoidWithZero A] (i : ι) :
    affineChart ι A i ≫ projection ι (affine A) =
      affineMap (PolynomialPointedMonoid.coefficient A _) :=
  (affineChart_exists ι A i).choose_spec.2

instance (A : Type u) [CommMonoidWithZero A] (i : ι) :
    SheafedSpace.IsOpenImmersion (affineChart ι A i).val :=
  (openPullback_properties (affineChart_square ι A i)).1

theorem affineChart_cover (A : Type u) [CommMonoidWithZero A]
    (x : (relative ι (affine A)).toSheafedSpace) :
    ∃ i, x ∈ Set.range (affineChart ι A i).val.hom.base := by
  obtain ⟨i,hi⟩ := absoluteChart_cover ι ((toAbsolute ι _).val.hom.base x)
  exact ⟨i,((openPullback_properties (affineChart_square ι A i)).2).symm ▸ hi⟩

theorem affineChart_overlap (A : Type u) [CommMonoidWithZero A] (i j : ι) :
    (affineChart ι A i).val.hom.base ⁻¹' Set.range (affineChart ι A j).val.hom.base =
      basicOpen (HomogeneousPolynomial.ratio A ι i j) := by
  rw [(openPullback_properties (affineChart_square ι A j)).2]
  change (affineChart ι A i ≫ toAbsolute ι _).val.hom.base ⁻¹'
    Set.range (absoluteChart ι j).val.hom.base = _
  rw [(affineChart_square ι A i).w]
  change comap (monomialPart ι A i) ⁻¹' ((absoluteChart ι i).val.hom.base ⁻¹'
    Set.range (absoluteChart ι j).val.hom.base) = basicOpen (HomogeneousPolynomial.ratio A ι i j)
  rw [absoluteChart_overlap,comap_preimage_basicOpen,monomialPart_ratio]

/-- Over a general coefficient monoid, changing homogeneous coordinates
preserves every coefficient and obeys the same ratio formula. -/
theorem affineChart_changeDenominator {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    {i j : ι} (p : HomogeneousPolynomial.Chart A ι i →*₀ B)
    (q : HomogeneousPolynomial.Chart A ι j →*₀ B)
    (eq : affineMap p ≫ affineChart ι A i = affineMap q ≫ affineChart ι A j) :
    p.comp (PolynomialPointedMonoid.coefficient A _) =
        q.comp (PolynomialPointedMonoid.coefficient A _) ∧
      ∀ k, p (HomogeneousPolynomial.ratio A ι i j) * q (HomogeneousPolynomial.ratio A ι j k) =
        p (HomogeneousPolynomial.ratio A ι i k) := by
  constructor
  · apply affine_inj
    rw [affine_comp _ p,affine_comp _ q,← affineChart_over,← affineChart_over,
      ← Category.assoc,eq,Category.assoc]
  · have eqabs : affineMap (p.comp (monomialPart ι A i)) ≫ absoluteChart ι i =
        affineMap (q.comp (monomialPart ι A j)) ≫ absoluteChart ι j := by
      rw [affine_comp _ p,affine_comp _ q,Category.assoc,Category.assoc,
        ← (affineChart_square ι A i).w,← (affineChart_square ι A j).w,
        ← Category.assoc,eq,Category.assoc]
    intro k
    simpa only [MonoidWithZeroHom.comp_apply,monomialPart_ratio] using
      changeDenominator ι _ _ eqabs k

/-- The actual scheme-theoretic chart intersection with both coordinate maps
is the localization at `Tⱼ/Tᵢ`, preserving coefficients and changing ratios. -/
theorem affineChart_transition (A : Type u) [CommMonoidWithZero A] (i j : ι) :
    ∃ h : HomogeneousPolynomial.Chart A ι j →*₀ Localization.Away (HomogeneousPolynomial.ratio A ι i j),
      IsPullback (affineMap (awayHom (HomogeneousPolynomial.ratio A ι i j))) (affineMap h)
        (affineChart ι A i) (affineChart ι A j) ∧
      (awayHom (HomogeneousPolynomial.ratio A ι i j)).comp (PolynomialPointedMonoid.coefficient A _) =
        h.comp (PolynomialPointedMonoid.coefficient A _) ∧
      ∀ k, awayHom (HomogeneousPolynomial.ratio A ι i j) (HomogeneousPolynomial.ratio A ι i j) *
          h (HomogeneousPolynomial.ratio A ι j k) =
        awayHom (HomogeneousPolynomial.ratio A ι i j) (HomogeneousPolynomial.ratio A ι i k) := by
  let l := awayHom (HomogeneousPolynomial.ratio A ι i j)
  let m := affineMap l ≫ affineChart ι A i
  have hl : SheafedSpace.IsOpenImmersion (affineMap l).val := awayOpen _
  have hr : Set.range (affineMap l).val.hom.base =
      (affineChart ι A i).val.hom.base ⁻¹' Set.range (affineChart ι A j).val.hom.base :=
    (awayRange _).trans (affineChart_overlap ι A i j).symm
  obtain ⟨s,hs⟩ := factor_through_open (affineChart ι A j) m (by
    rintro _ ⟨x,rfl⟩
    exact (Set.ext_iff.mp hr _).mp ⟨x,rfl⟩)
  let h := coordinateMap s.val
  have he : affineMap h = s := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ s.property)
  have eq : affineMap l ≫ affineChart ι A i = affineMap h ≫ affineChart ι A j := by rw [he,hs]
  exact ⟨h,isPullback_of_open_range eq hr,affineChart_changeDenominator ι l h eq⟩

private noncomputable def denominatorUnit {M : Type u} [CommMonoidWithZero M] (t : M) :
    (Localization.Away t)ˣ :=
  ((Localization.Away.monoidOf t).map_units ⟨t,Submonoid.mem_powers t⟩).unit

private theorem denominatorUnit_spec {M : Type u} [CommMonoidWithZero M] (t : M) :
    (denominatorUnit t : Localization.Away t) = awayHom t t :=
  IsUnit.unit_spec _

/-- The canonical overlap homomorphism, given independently of the geometric
atlas by the substitution `Tₖ/Tⱼ ↦ (Tₖ/Tᵢ)/(Tⱼ/Tᵢ)` with fixed coefficients. -/
noncomputable def chartSubstitution (A : Type u) [CommMonoidWithZero A] (i j : ι) :
    HomogeneousPolynomial.Chart A ι j →*₀ Localization.Away (HomogeneousPolynomial.ratio A ι i j) :=
  let t := HomogeneousPolynomial.ratio A ι i j
  PolynomialPointedMonoid.eval ((awayHom t).comp (PolynomialPointedMonoid.coefficient A _))
    (fun k => ↑((denominatorUnit t)⁻¹) * awayHom t (HomogeneousPolynomial.ratio A ι i k.val))

theorem substitution_var (A : Type u) [CommMonoidWithZero A] (i j : ι) (k : {k : ι // k ≠ j}) :
    let t := HomogeneousPolynomial.ratio A ι i j
    awayHom t t * chartSubstitution ι A i j (PolynomialPointedMonoid.var A k) =
      awayHom t (HomogeneousPolynomial.ratio A ι i k.val) := by
  dsimp only
  unfold chartSubstitution
  rw [PolynomialPointedMonoid.eval_var,← mul_assoc,← denominatorUnit_spec]
  simp

/-- The independently defined polynomial substitution is the second projection
of the intersection of two standard opens as pointed monoid schemes. -/
theorem affineChart_isPullback (A : Type u) [CommMonoidWithZero A] (i j : ι) :
    IsPullback (affineMap (awayHom (HomogeneousPolynomial.ratio A ι i j)))
      (affineMap (chartSubstitution ι A i j)) (affineChart ι A i) (affineChart ι A j) := by
  obtain ⟨h,sq,hc,hr⟩ := affineChart_transition ι A i j
  have e : h = chartSubstitution ι A i j := by
    apply PolynomialPointedMonoid.hom_ext (A := A) (ι := {k : ι // k ≠ j})
      (B := Localization.Away (HomogeneousPolynomial.ratio A ι i j)) (p := h)
    · exact hc.symm.trans (MonoidWithZeroHom.ext (PolynomialPointedMonoid.eval_coefficient _ _)).symm
    · intro k
      let t := HomogeneousPolynomial.ratio A ι i j
      have unit : IsUnit (awayHom t t) := denominatorUnit_spec t ▸ (denominatorUnit t).isUnit
      apply unit.isRegular.left
      have eq := hr k.val
      rw [HomogeneousPolynomial.ratio_other A ι j k.property] at eq
      exact eq.trans (substitution_var ι A i j k).symm
  exact e ▸ sq

/-- The scheme over an affine base satisfies the gluing universal property
for the polynomial homogeneous charts and their explicit coordinate substitutions. -/
theorem affineChart_gluing (A : Type u) [CommMonoidWithZero A] {Y : PointedMonoidScheme.{u}}
    (g : ∀ i, affine (HomogeneousPolynomial.Chart A ι i) ⟶ Y)
    (compatible : ∀ i j, affineMap (awayHom (HomogeneousPolynomial.ratio A ι i j)) ≫ g i =
      affineMap (chartSubstitution ι A i j) ≫ g j) :
    ∃! m : relative ι (affine A) ⟶ Y, ∀ i, affineChart ι A i ≫ m = g i := by
  apply existsUnique_openCover_desc (affineChart ι A) (affineChart_cover ι A) g
  intro i j
  let op := openBaseChange_isPullback (affineChart ι A i) (affineChart ι A j)
  obtain ⟨m,ma,mb⟩ := (affineChart_isPullback ι A i j).exists_lift _ _ op.w
  rw [← ma,← mb,Category.assoc,Category.assoc,compatible]

/-- The chart above any affine open of the base carries exactly the polynomial
homogeneous degree-zero coordinates of Construction 2.35. -/
theorem standardChart {S : PointedMonoidScheme.{u}} {A : Type u} [CommMonoidWithZero A]
    (i : ι) (a : affine A ⟶ S) [SheafedSpace.IsOpenImmersion a.val] :
    ∃ o : affine (HomogeneousPolynomial.Chart A ι i) ⟶ relative ι S,
      SheafedSpace.IsOpenImmersion o.val ∧
      o ≫ projection ι S = affineMap (PolynomialPointedMonoid.coefficient A _) ≫ a ∧
      o ≫ toAbsolute ι S = affineMap (pointedPushoutInr (scalar A) (scalar (freeChart ι i))) ≫ absoluteChart ι i ∧
      Set.range o.val.hom.base = (toAbsolute ι S).val.hom.base ⁻¹' Set.range (absoluteChart ι i).val.hom.base ∩
        (projection ι S).val.hom.base ⁻¹' Set.range a.val.hom.base := by
  obtain ⟨c,sc,cp⟩ := affineChart_exists ι A i
  obtain ⟨k,sk,ka⟩ := baseChange ι a
  obtain ⟨hc,cr⟩ := openPullback_properties sc
  obtain ⟨hk,kr⟩ := openPullback_properties sk
  refine ⟨c ≫ k,inferInstanceAs (SheafedSpace.IsOpenImmersion (c.val ≫ k.val)),
    ?_,?_,Set.ext (fun x => ⟨?_,?_⟩)⟩
  · rw [Category.assoc,sk.w,← Category.assoc,cp]
  · rw [Category.assoc,ka,sc.w]
  · rintro ⟨y,rfl⟩
    refine ⟨?_,kr ▸ ⟨c.val.hom.base y,rfl⟩⟩
    change (k ≫ toAbsolute ι S).val.hom.base (c.val.hom.base y) ∈ Set.range (absoluteChart ι i).val.hom.base
    rw [ka]
    exact Set.ext_iff.mp cr (c.val.hom.base y) |>.mp ⟨y,rfl⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨v,rfl⟩ := kr.symm ▸ ha
    change (k ≫ toAbsolute ι S).val.hom.base v ∈ Set.range (absoluteChart ι i).val.hom.base at hx
    rw [ka] at hx
    obtain ⟨w,hw⟩ := (Set.ext_iff.mp cr v).mpr hx
    exact ⟨w,congrArg k.val.hom.base hw⟩

/-- Numbered homogeneous charts over affine opens cover the whole relative projective space. -/
theorem standardChart_cover {S : PointedMonoidScheme.{u}} (x : (relative ι S).toSheafedSpace) :
    ∃ (A : PointedCommMonCat.{u}) (a : affine A ⟶ S) (i : ι)
      (o : affine (HomogeneousPolynomial.Chart A ι i) ⟶ relative ι S),
      SheafedSpace.IsOpenImmersion a.val ∧ SheafedSpace.IsOpenImmersion o.val ∧
      o ≫ projection ι S = affineMap (PolynomialPointedMonoid.coefficient A _) ≫ a ∧
      x ∈ Set.range o.val.hom.base := by
  obtain ⟨A,a,ha,hx⟩ := exists_affineChart S ((projection ι S).val.hom.base x)
  obtain ⟨i,hi⟩ := absoluteChart_cover ι ((toAbsolute ι S).val.hom.base x)
  obtain ⟨o,ho,op,_,hr⟩ := standardChart ι i a
  exact ⟨A,a,i,o,ha,ho,op,hr.symm ▸ ⟨hi,hx⟩⟩

/-- Proposition 3.17, first statement. A finite family of homogeneous variables
gives a proper projective-space projection over every base. -/
theorem projection_isProper [Finite ι] (S : PointedMonoidScheme.{u}) : IsProper (projection ι S) :=
  ((affineBaseBlowup_isProper (center ι) (Set.finite_range _)).baseChange
    (IsPullback.of_hasPullback _ _)).baseChange (IsPullback.of_hasPullback _ _)

/-- Proposition 3.17, second statement, with factorization into genuine
relative projective space on each member of a target open cover. -/
theorem isProper_of_locally_projective {X S : PointedMonoidScheme.{u}} (f : X ⟶ S)
    (h : HoldsOnTargetOpenCover (fun U V k => ∃ (n : ℕ) (c : U ⟶ relative (Option (ULift.{u} (Fin n))) V),
      IsClosedImmersion c ∧ c ≫ projection _ V = k) f) : IsProper f := by
  apply IsProper.of_targetOpenCover
  apply h.mono
  rintro U V k ⟨n,c,hc,rfl⟩
  exact hc.isProper.comp (projection_isProper _ _)

end NagataVerification.ProjectiveSpace
