import NagataVerification.Definition2_27
import NagataVerification.Lemma2_23
import NagataVerification.Definition3_9
import Mathlib.CategoryTheory.MorphismProperty.Limits

set_option linter.style.header false

/-!
# Proposition 3.10 — finite type, separation, and properness

Finite type, separatedness, and properness are stable under composition and arbitrary
base change and descend along target open covers. Closed immersions are proper.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y Z T P : PointedMonoidScheme.{u}}

private theorem affine_comp {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem affine_id (A : Type u) [CommMonoidWithZero A] :
    affineMap (MonoidWithZeroHom.id A) = 𝟙 (affine A) := Subtype.ext affineSheafedSpaceMap_id

private theorem empty_affine_test (f : X ⟶ Y) (A : PointedCommMonCat.{u}) [Subsingleton A]
    (d : affine A ⟶ Y) :
    ∃ (B : PointedCommMonCat.{u}) (k : A →*₀ B) (l : affine B ⟶ X),
      Function.Surjective k ∧ IsPullback l (affineMap k) f d := by
  obtain ⟨l⟩ := emptyAffine_exists_hom (B := A) X
  refine ⟨A, MonoidWithZeroHom.id A, l, Function.surjective_id, ?_⟩
  rw [affine_id]
  apply isPullback_of_affine_tests _ _ _ _ (emptyAffine_hom_ext _ _)
  intro C a b _
  let k := coordinateMap b.val
  have eq := congrArg k (Subsingleton.elim (0 : A) 1)
  have : Subsingleton C := subsingleton_of_zero_eq_one ((map_zero k).symm.trans (eq.trans (map_one k)))
  exact ⟨b, ⟨emptyAffine_hom_ext _ _, Category.comp_id _⟩, fun m _ => emptyAffine_hom_ext _ _⟩

/-- Closed immersions admit affine quotient presentations after pullback by any
affine test map. A nonempty affine test factors into a chart about its maximal point. -/
theorem IsClosedImmersion.affine_test {f : X ⟶ Y} (hf : IsClosedImmersion f)
    (A : PointedCommMonCat.{u}) (d : affine A ⟶ Y) :
    ∃ (B : PointedCommMonCat.{u}) (k : A →*₀ B) (l : affine B ⟶ X),
      Function.Surjective k ∧ IsPullback l (affineMap k) f d := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact empty_affine_test f A d
  | inr _ =>
    obtain ⟨C, i, hi, y, hy⟩ := exists_affineChart Y (d.val.hom.base maximalPoint)
    obtain ⟨u, hu⟩ := affine_factors_open d i ⟨y,hy⟩
    obtain ⟨E, q, l, hq, sq⟩ := hf C i hi
    let k := coordinateMap u.val
    have hk : affineMap k = u := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ u.property)
    have sq' := (affine_pushout_isPullback q k).paste_horiz sq
    rw [hk, hu] at sq'
    exact ⟨.of (pointedPushout q k), pointedPushoutInr q k, _,
      pointedPushoutInr_surjective _ _ hq, sq'⟩

theorem IsClosedImmersion.baseChange {f : X ⟶ Y} (hf : IsClosedImmersion f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : IsClosedImmersion b := by
  intro A j _
  obtain ⟨B,k,l,hk,outer⟩ := hf.affine_test A (j ≫ g)
  exact ⟨B,k,_,hk,outer.of_right' sq⟩

theorem IsClosedImmersion.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsClosedImmersion f) (hg : IsClosedImmersion g) : IsClosedImmersion (f ≫ g) := by
  intro A j hj
  obtain ⟨B,k,o,hk,sq⟩ := hg A j hj
  obtain ⟨C,r,l,hr,above⟩ := hf.affine_test B o
  exact ⟨C,r.comp k,l,hr.comp hk,affine_comp k r ▸ above.paste_vert sq⟩

theorem isClosedImmersion_of_isIso (f : X ⟶ Y) [IsIso f] : IsClosedImmersion f := by
  intro A j _
  refine ⟨A,MonoidWithZeroHom.id A,j ≫ inv f,Function.surjective_id,?_⟩
  rw [affine_id]
  apply IsPullback.of_vert_isIso
  constructor
  simp

private abbrev closedImmersions : MorphismProperty PointedMonoidScheme.{u} := @IsClosedImmersion

private instance : closedImmersions.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

private instance : closedImmersions.{u}.IsStableUnderBaseChange where
  of_isPullback sq hf := hf.baseChange sq

private instance : closedImmersions.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f _ => isClosedImmersion_of_isIso f)

private theorem separated_iff_diagonal (f : X ⟶ Y) :
    IsSeparated f ↔ closedImmersions.diagonal f := ⟨fun ⟨_,h⟩ => h, fun h => ⟨inferInstance,h⟩⟩

theorem IsSeparated.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSeparated f) (hg : IsSeparated g) :
    IsSeparated (f ≫ g) := (separated_iff_diagonal _).mpr (closedImmersions.diagonal.comp_mem _ _
      ((separated_iff_diagonal _).mp hf) ((separated_iff_diagonal _).mp hg))

theorem IsSeparated.baseChange {f : X ⟶ Y} (hf : IsSeparated f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : IsSeparated b :=
  (separated_iff_diagonal _).mpr (closedImmersions.diagonal.of_isPullback sq
    ((separated_iff_diagonal _).mp hf))

theorem IsQuasiCompact.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsQuasiCompact f)
    (hg : IsQuasiCompact g) : IsQuasiCompact (f ≫ g) :=
  fun _ hU cU => hf _ (hU.preimage g.val.hom.base.hom.continuous) (hg _ hU cU)

theorem IsUniversallyClosed.baseChange {f : X ⟶ Y} (hf : IsUniversallyClosed f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : IsUniversallyClosed b := by
  refine ⟨fun _ _ => inferInstance, ?_⟩
  intro S Q i l r outer
  exact hf.2 _ _ _ _ _ (outer.paste_horiz sq)

theorem IsUniversallyClosed.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsUniversallyClosed f) (hg : IsUniversallyClosed g) : IsUniversallyClosed (f ≫ g) := by
  refine ⟨fun _ _ => inferInstance, ?_⟩
  intro S Q j l r sq
  let sq' := IsPullback.of_hasPullback g j
  have a := sq.of_bot' sq'
  have h := hf.2 _ _ _ _ _ a
  have k := hg.2 _ _ _ _ _ sq'
  have eq := sq'.lift_snd (l ≫ f) r (by rw [Category.assoc,sq.w])
  rw [← eq]
  rw [show CongruencePoint.map (_ ≫ _) = CongruencePoint.map (pullback.snd g j) ∘
      CongruencePoint.map (sq'.lift (l ≫ f) r _) from funext (CongruencePoint.map_comp _ _)]
  exact k.comp h

end NagataVerification.PointedMonoidScheme

namespace NagataVerification

universe u
variable {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]

theorem monoidFiniteType_iff_finite_set (f : A →*₀ B) :
    MonoidFiniteType f ↔ ∃ S : Set B, S.Finite ∧ Submonoid.closure (Set.range f ∪ S) = ⊤ := by
  classical
  constructor
  · rintro ⟨r,v,h⟩
    exact ⟨_,Set.finite_range v,h⟩
  · rintro ⟨S,hs,h⟩
    let _ := hs.fintype
    let e := (Fintype.equivFin S).symm
    have eq : Set.range (fun i => (e i).val) = S := by
      ext x
      refine ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property, fun hx => ?_⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    exact ⟨_,fun i => (e i).val,by rw [eq]; exact h⟩

theorem monoidFiniteType_of_surjective (f : A →*₀ B) (hf : Function.Surjective f) :
    MonoidFiniteType f := by
  apply (monoidFiniteType_iff_finite_set f).mpr
  exact ⟨∅, Set.finite_empty, top_unique (fun x _ => Submonoid.subset_closure (Or.inl (hf x)))⟩

theorem MonoidFiniteType.comp {f : A →*₀ B} {g : B →*₀ C}
    (hf : MonoidFiniteType f) (hg : MonoidFiniteType g) : MonoidFiniteType (g.comp f) := by
  obtain ⟨S, hS, eS⟩ := (monoidFiniteType_iff_finite_set _).mp hf
  obtain ⟨T, hT, eT⟩ := (monoidFiniteType_iff_finite_set _).mp hg
  let M := Submonoid.closure (Set.range (g.comp f) ∪ (g '' S ∪ T))
  have all : (⊤ : Submonoid B) ≤ M.comap g.toMonoidHom := by
    rw [← eS]
    apply Submonoid.closure_le.mpr
    rintro _ (⟨a,rfl⟩ | hb)
    · exact Submonoid.subset_closure (Or.inl ⟨a,rfl⟩)
    · exact Submonoid.subset_closure (Or.inr (Or.inl ⟨_,hb,rfl⟩))
  refine (monoidFiniteType_iff_finite_set _).mpr ⟨_, (hS.image g).union hT, top_unique ?_⟩
  rw [← eT]
  apply Submonoid.closure_le.mpr
  rintro _ (⟨b,rfl⟩ | ht)
  · exact all (show b ∈ (⊤ : Submonoid B) from trivial)
  · exact Submonoid.subset_closure (Or.inr (Or.inr ht))

theorem monoidFiniteType_away (t : A) (f : Submonoid.LocalizationMap.AwayMap t B) :
    MonoidFiniteType (MonoidWithZeroHom.ofClass f) := by
  obtain ⟨v,hv⟩ := f.map_units ⟨t,Submonoid.mem_powers t⟩
  let M := Submonoid.closure (Set.range f ∪ {v.inv})
  refine (monoidFiniteType_iff_finite_set _).mpr ⟨{v.inv}, Set.finite_singleton _, top_unique ?_⟩
  intro x _
  obtain ⟨a,n,hh⟩ := exists_power_denominator t f x
  have eq : f a * v.inv ^ n = x := by
    rw [← hh,map_pow,← hv,mul_assoc,← mul_pow,v.val_inv,one_pow,mul_one]
  exact eq ▸ M.mul_mem (Submonoid.subset_closure (Or.inl ⟨a,rfl⟩))
    (M.pow_mem (Submonoid.subset_closure (Or.inr (Set.mem_singleton _))) n)

/-- Finite generation passes to the other leg of a pushout of pointed monoids. -/
theorem MonoidFiniteType.pushout {f : A →*₀ B} (hf : MonoidFiniteType f) (g : A →*₀ C) :
    MonoidFiniteType (pointedPushoutInr f g) := by
  obtain ⟨S, hS, eS⟩ := (monoidFiniteType_iff_finite_set _).mp hf
  let l := pointedPushoutInl f g
  let r := pointedPushoutInr f g
  let M := Submonoid.closure (Set.range r ∪ l '' S)
  have all : (⊤ : Submonoid B) ≤ M.comap l.toMonoidHom := by
    rw [← eS]
    apply Submonoid.closure_le.mpr
    rintro _ (⟨a,rfl⟩ | hb)
    · exact Submonoid.subset_closure (Or.inl ⟨g a,(DFunLike.congr_fun (pointedPushout_comm f g) a).symm⟩)
    · exact Submonoid.subset_closure (Or.inr ⟨_,hb,rfl⟩)
  refine (monoidFiniteType_iff_finite_set _).mpr ⟨l '' S, hS.image l, top_unique ?_⟩
  intro x _
  obtain ⟨b,c,eq⟩ := pointedPushout_exists_pair f g x
  exact eq ▸ M.mul_mem (all (show b ∈ (⊤ : Submonoid B) from trivial))
    (Submonoid.subset_closure (Or.inl ⟨c,rfl⟩))

end NagataVerification

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

private theorem affineMap_inj {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    {k l : A →*₀ B} (h : affineMap k = affineMap l) : k = l :=
  affineSheafedSpaceMap_injective (congrArg Subtype.val h)

/-- An open immersion between affine pointed monoid schemes is of finite type in coordinates. -/
theorem monoidFiniteType_of_affineOpen {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) [SheafedSpace.IsOpenImmersion (affineMap k).val] : MonoidFiniteType k := by
  cases subsingleton_or_nontrivial B with
  | inl _ => exact monoidFiniteType_of_surjective k (fun _ => ⟨1, Subsingleton.elim _ _⟩)
  | inr _ =>
    have : Nonempty (affine B).toSheafedSpace := ⟨maximalPoint⟩
    obtain ⟨a, e, he⟩ := affine_open_is_principal (affine B) (isAffine_affine B) (affineMap k)
    let t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf a)
    let q := e ≪≫ (principalOpenIso a (Localization.Away.monoidOf a)).symm
    have hq : q.hom ≫ affineMap t = affineMap k := (Category.assoc _ _ _).trans he
    let g := coordinateMap q.inv.val
    let h := coordinateMap q.hom.val
    have hg : affineMap g = q.inv := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ q.inv.property)
    have hh : affineMap h = q.hom := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ q.hom.property)
    have inv : h.comp g = MonoidWithZeroHom.id B := by
      apply affineMap_inj
      rw [affine_comp,hg,hh,q.hom_inv_id,affine_id]
    have hk : h.comp t = k := affineMap_inj (by rw [affine_comp,hh,hq])
    rw [← hk]
    exact (monoidFiniteType_away a (Localization.Away.monoidOf a)).comp
      (monoidFiniteType_of_surjective h (fun b => ⟨g b, DFunLike.congr_fun inv b⟩))

private theorem chart_factor {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (j : affine A ⟶ X) (i : affine B ⟶ X) [SheafedSpace.IsOpenImmersion j.val]
    [SheafedSpace.IsOpenImmersion i.val] (sub : Set.range j.val.hom.base ⊆ Set.range i.val.hom.base) :
    ∃ k : B →*₀ A, affineMap k ≫ i = j ∧ MonoidFiniteType k := by
  let r := PointedMonoidSheafedSpace.openImmersionLift i.val j.val sub
  have hr : r ≫ i.val = j.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  have loc := PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion r i.val (hr ▸ j.property)
  have co := affineSheafedSpaceMap_coordinateMap r loc
  let k := coordinateMap r
  have : SheafedSpace.IsOpenImmersion (affineMap k).val := by
    change SheafedSpace.IsOpenImmersion (affineSheafedSpaceMap (coordinateMap r))
    exact co.symm ▸ PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion i.val j.val sub
  exact ⟨k,Subtype.ext ((congrArg (· ≫ i.val) co).trans hr),monoidFiniteType_of_affineOpen k⟩

private theorem chart_map {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (d : affine A ⟶ X) (i : affine B ⟶ X) [SheafedSpace.IsOpenImmersion i.val]
    (sub : Set.range d.val.hom.base ⊆ Set.range i.val.hom.base) :
    ∃ k : B →*₀ A, affineMap k ≫ i = d := by
  obtain ⟨l,hl⟩ := factor_through_open i d sub
  exact ⟨coordinateMap l.val,(congrArg (· ≫ i) (Subtype.ext (affineSheafedSpaceMap_coordinateMap _ l.property))).trans hl⟩

private theorem full_range_at_maximal {A : Type u} [CommMonoidWithZero A] [Nontrivial A]
    (d : affine A ⟶ X) {U : Set X.toSheafedSpace} (hU : IsOpen U)
    (h : d.val.hom.base maximalPoint ∈ U) : Set.range d.val.hom.base ⊆ U := by
  rintro _ ⟨x,rfl⟩
  exact Set.eq_univ_iff_forall.mp (open_eq_univ_of_mem_maximalPoint _
    (hU.preimage d.val.hom.base.hom.continuous) h) x

/-- The relative finite generation test holds for every compatible pair of affine opens. -/
theorem LocallyOfFiniteType.affine_pair {f : X ⟶ Y} (hf : LocallyOfFiniteType f)
    {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (j : affine A ⟶ X) (i : affine B ⟶ Y) [SheafedSpace.IsOpenImmersion j.val]
    [hi : SheafedSpace.IsOpenImmersion i.val] (k : B →*₀ A) (w : j ≫ f = affineMap k ≫ i) :
    MonoidFiniteType k := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact monoidFiniteType_of_surjective k (fun _ => ⟨1, Subsingleton.elim _ _⟩)
  | inr _ =>
    obtain ⟨C,D,u,v,h,hu,hv,xu,w0,hh⟩ := hf (j.val.hom.base maximalPoint)
    obtain ⟨r,hr,fr⟩ := chart_factor j u (full_range_at_maximal j hu.base_open.isOpen_range xu)
    let y := (j ≫ f).val.hom.base maximalPoint
    have yi : y ∈ Set.range i.val.hom.base := by
      dsimp [y]; rw [w]; exact ⟨_,rfl⟩
    have yv : y ∈ Set.range v.val.hom.base := by
      dsimp [y]; rw [← hr, Category.assoc, w0]; exact ⟨_,rfl⟩
    obtain ⟨E,l,hl,yl,sub⟩ := exists_affine_in_open Y _ 
      (hi.base_open.isOpen_range.inter hv.base_open.isOpen_range) y ⟨yi,yv⟩
    obtain ⟨p,hp,fp⟩ := chart_factor l i (fun _ hx => (sub hx).1)
    obtain ⟨c,hc,_⟩ := chart_factor l v (fun _ hx => (sub hx).2)
    obtain ⟨b,hb⟩ := chart_map (j ≫ f) l (full_range_at_maximal _ hl.base_open.isOpen_range yl)
    have eq : b.comp c = r.comp h := by
      apply affineMap_inj
      apply (cancel_mono v).mp
      rw [affine_comp,affine_comp,Category.assoc, hc, hb,Category.assoc, ← w0, ← Category.assoc, hr]
    have fb := monoidFiniteType_of_factor (r.comp h) c b (DFunLike.congr_fun eq) (hh.comp fr)
    have eq' : b.comp p = k := by
      apply affineMap_inj
      apply (cancel_mono i).mp
      rw [affine_comp,Category.assoc,hp,hb,w]
    exact eq' ▸ fp.comp fb

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y Z T P : PointedMonoidScheme.{u}}

private theorem exists_chart_over {f : X ⟶ Y} (x : X.toSheafedSpace)
    {B : PointedCommMonCat.{u}} (i : affine B ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (hx : f.val.hom.base x ∈ Set.range i.val.hom.base) :
    ∃ (A : PointedCommMonCat.{u}) (j : affine A ⟶ X) (k : B →*₀ A),
      SheafedSpace.IsOpenImmersion j.val ∧ x ∈ Set.range j.val.hom.base ∧ j ≫ f = affineMap k ≫ i := by
  obtain ⟨A,j,hj,hx',sub⟩ := exists_affine_in_open X _
    (hi.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous) x hx
  obtain ⟨k,hk⟩ := chart_map (j ≫ f) i (by rintro _ ⟨z,rfl⟩; exact sub ⟨z,rfl⟩)
  exact ⟨A,j,k,hj,hx',hk.symm⟩

theorem LocallyOfFiniteType.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : LocallyOfFiniteType f) (hg : LocallyOfFiniteType g) : LocallyOfFiniteType (f ≫ g) := by
  intro x
  obtain ⟨C,i,hi,z,hz⟩ := exists_affineChart Z ((f ≫ g).val.hom.base x)
  obtain ⟨B,j,k,hj,hit,hk⟩ := exists_chart_over (f := g) (f.val.hom.base x) i ⟨z,hz⟩
  obtain ⟨A,l,r,hl,hx,hr⟩ := exists_chart_over (f := f) x j hit
  refine ⟨C,A,l,i,r.comp k,hl,hi,hx,?_,(hg.affine_pair j i k hk).comp (hf.affine_pair l j r hr)⟩
  rw [affine_comp,← Category.assoc,hr,Category.assoc,hk,Category.assoc]

theorem OfFiniteType.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : OfFiniteType f) (hg : OfFiniteType g) :
    OfFiniteType (f ≫ g) := ⟨hf.1.comp hg.1,hf.2.comp hg.2⟩

theorem IsProper.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsProper f) (hg : IsProper g) :
    IsProper (f ≫ g) := ⟨hf.1.comp hg.1,hf.2.1.comp hg.2.1,hf.2.2.comp hg.2.2⟩

/-- The product of two open charts over a common open is an open chart of
the global fiber product. -/
theorem chartProduct_open {U V W Q : PointedMonoidScheme.{u}}
    {f : X ⟶ Y} {g : T ⟶ Y} {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g)
    (i : U ⟶ X) (j : V ⟶ T) (o : W ⟶ Y)
    [hi : SheafedSpace.IsOpenImmersion i.val] [hj : SheafedSpace.IsOpenImmersion j.val]
    [ho : SheafedSpace.IsOpenImmersion o.val] (l : U ⟶ W) (r : V ⟶ W)
    (el : i ≫ f = l ≫ o) (er : j ≫ g = r ≫ o)
    {u : Q ⟶ U} {v : Q ⟶ V} (localSquare : IsPullback u v l r) :
    ∃ m : Q ⟶ P, SheafedSpace.IsOpenImmersion m.val ∧ m ≫ b = v ≫ j ∧
      Set.range m.val.hom.base =
        a.val.hom.base ⁻¹' Set.range i.val.hom.base ∩ b.val.hom.base ⁻¹' Set.range j.val.hom.base := by
  obtain ⟨m,ma,mb,range⟩ := chartProduct_range sq i j o l r el er localSquare
  let N : Opens P.toSheafedSpace := ⟨_, (hi.base_open.isOpen_range.preimage
    a.val.hom.base.hom.continuous).inter (hj.base_open.isOpen_range.preimage b.val.hom.base.hom.continuous)⟩
  let n := P.ofRestrict N
  obtain ⟨s,hs⟩ := factor_through_open n m (by rw [range]; intro x hx; exact ⟨⟨x,hx⟩,rfl⟩)
  obtain ⟨i',ei⟩ := factor_through_open i (n ≫ a) (by rintro _ ⟨z,rfl⟩; exact z.property.1)
  obtain ⟨j',ej⟩ := factor_through_open j (n ≫ b) (by rintro _ ⟨z,rfl⟩; exact z.property.2)
  have compat : i' ≫ l = j' ≫ r := by
    apply (cancel_mono o).mp
    rw [Category.assoc,Category.assoc,← el,← er,← Category.assoc,ei,Category.assoc,sq.w,
      ← Category.assoc,← ej,Category.assoc]
  obtain ⟨d,du,dv⟩ := localSquare.exists_lift i' j' compat
  have dm : d ≫ m = n := sq.hom_ext (by rw [Category.assoc,ma,← Category.assoc,du,ei])
    (by rw [Category.assoc,mb,← Category.assoc,dv,ej])
  have : Mono m := ⟨fun x y eq => localSquare.hom_ext ((cancel_mono i).mp (by
    rw [Category.assoc, Category.assoc, ← ma, ← Category.assoc, eq, Category.assoc]))
    ((cancel_mono j).mp (by rw [Category.assoc, Category.assoc, ← mb, ← Category.assoc, eq, Category.assoc]))⟩
  let e : Q ≅ P.restrict N := ⟨s,d,(cancel_mono m).mp (by rw [Category.assoc,dm,hs,Category.id_comp]),
    (cancel_mono n).mp (by rw [Category.assoc,hs,dm,Category.id_comp])⟩
  have : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
  refine ⟨m,?_,mb,range⟩
  rw [← hs]
  exact inferInstanceAs (SheafedSpace.IsOpenImmersion (e.hom.val ≫ (P.ofRestrict N).val))

theorem LocallyOfFiniteType.baseChange {f : X ⟶ Y} (hf : LocallyOfFiniteType f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : LocallyOfFiniteType b := by
  intro z
  obtain ⟨B,A,i,o,k,hi,ho,hx,el,hk⟩ := hf (a.val.hom.base z)
  have y : g.val.hom.base (b.val.hom.base z) ∈ Set.range o.val.hom.base := by
    obtain ⟨w,hw⟩ := hx
    change (b ≫ g).val.hom.base z ∈ _
    rw [← sq.w]
    change f.val.hom.base (a.val.hom.base z) ∈ _
    rw [← hw]
    change (i ≫ f).val.hom.base w ∈ _
    rw [el]; exact ⟨_,rfl⟩
  obtain ⟨C,j,r,hj,ht,er⟩ := exists_chart_over (f := g) (b.val.hom.base z) o y
  obtain ⟨m,hm,mb,range⟩ := chartProduct_open sq i j o (affineMap k) (affineMap r)
    el er (affine_pushout_isPullback k r)
  exact ⟨C,.of (pointedPushout k r),m,j,pointedPushoutInr k r,hm,hj,range.symm ▸ ⟨hx,ht⟩,mb,hk.pushout r⟩

theorem OfFiniteType.baseChange {f : X ⟶ Y} (hf : OfFiniteType f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : OfFiniteType b :=
  ⟨hf.1.baseChange sq,hf.2.baseChange sq⟩

theorem IsProper.baseChange {f : X ⟶ Y} (hf : IsProper f) {g : T ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g) : IsProper b :=
  ⟨hf.1.baseChange sq,hf.2.1.baseChange sq,hf.2.2.baseChange sq⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Closed immersions are monomorphisms. On each affine test, the quotient
map on coordinates forces uniqueness of a section of the pullback. -/
theorem IsClosedImmersion.mono {f : X ⟶ Y} (hf : IsClosedImmersion f) : Mono f := by
  constructor
  intro T m n e
  apply hom_ext_affine_opens
  intro A j _
  let a := j ≫ m
  let b := j ≫ n
  have eq : a ≫ f = b ≫ f := by simp only [a,b,Category.assoc,e]
  obtain ⟨C,k,i,hk,sq⟩ := hf.affine_test A (a ≫ f)
  obtain ⟨r,ri,rk⟩ := sq.exists_lift a (𝟙 _) (by simp)
  obtain ⟨s,si,sk⟩ := sq.exists_lift b (𝟙 _) (by simpa using eq.symm)
  let p := coordinateMap r.val
  let q := coordinateMap s.val
  have hp : affineMap p = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
  have hq : affineMap q = s := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ s.property)
  have h : p.comp k = q.comp k := affineMap_inj (by rw [affine_comp,affine_comp,hp,hq,rk,sk])
  have eq' : p = q := by ext c; obtain ⟨x,rfl⟩ := hk c; exact DFunLike.congr_fun h x
  exact ri.symm.trans ((congrArg (· ≫ i) (hp.symm.trans ((congrArg affineMap eq').trans hq))).trans si)

theorem isSeparated_of_mono (f : X ⟶ Y) [Mono f] : IsSeparated f := by
  apply HasClosedDiagonal.isSeparated
  intro B a b eq
  refine ⟨B,MonoidWithZeroHom.id B,Function.surjective_id,?_,?_⟩
  · rw [(cancel_mono f).mp eq]
  · intro T t _
    rw [affine_id]
    exact ⟨t,Category.comp_id _,fun l hl => (Category.comp_id l).symm.trans hl⟩

/-- A closed immersion is separated and of finite type, and is closed on
congruence spaces after every base change. -/
theorem IsClosedImmersion.isProper {f : X ⟶ Y} (hf : IsClosedImmersion f) : IsProper f := by
  have : Mono f := hf.mono
  refine ⟨isSeparated_of_mono f,⟨?_,hf.isQuasiCompact⟩,fun _ _ => inferInstance,?_⟩
  · intro x
    obtain ⟨A,j,hj,y,hy⟩ := exists_affineChart Y (f.val.hom.base x)
    obtain ⟨B,k,i,hk,sq⟩ := hf A j hj
    obtain ⟨hi,hr⟩ := openPullback_properties sq
    exact ⟨A,B,i,j,k,hi,hj,hr.symm ▸ ⟨y,hy⟩,sq.w,monoidFiniteType_of_surjective k hk⟩
  · intro T P g a b sq
    exact (CongruencePoint.isClosedEmbedding_map (hf.baseChange sq)).isClosedMap

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y Z T P : PointedMonoidScheme.{u}}

/-- Each target point has an open neighborhood on whose inverse image the morphism
has the specified property. The pullback square may be any chosen presentation. -/
def HoldsOnTargetOpenCover (M : MorphismProperty PointedMonoidScheme.{u}) (f : X ⟶ Y) : Prop :=
  ∀ y : Y.toSheafedSpace, ∃ (U V : PointedMonoidScheme.{u}) (o : U ⟶ Y) (l : V ⟶ X) (k : V ⟶ U),
    SheafedSpace.IsOpenImmersion o.val ∧ y ∈ Set.range o.val.hom.base ∧ IsPullback l k f o ∧ M k

theorem HoldsOnTargetOpenCover.of_global {M : MorphismProperty PointedMonoidScheme.{u}}
    {f : X ⟶ Y} (hf : M f) : HoldsOnTargetOpenCover M f := fun y =>
  ⟨Y,X,𝟙 Y,𝟙 X,f,inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 Y.toSheafedSpace)),
    ⟨y,rfl⟩,IsPullback.id_horiz f,hf⟩

private theorem preimage_open_image_eq {U V : PointedMonoidScheme.{u}} {f : X ⟶ Y} {o : U ⟶ Y}
    {l : V ⟶ X} {k : V ⟶ U} [ho : SheafedSpace.IsOpenImmersion o.val] (sq : IsPullback l k f o)
    (D : Set U.toSheafedSpace) :
    f.val.hom.base ⁻¹' (o.val.hom.base '' D) = l.val.hom.base '' (k.val.hom.base ⁻¹' D) := by
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    have r : x ∈ Set.range l.val.hom.base := (openPullback_properties sq).2.symm ▸ ⟨y,eq⟩
    obtain ⟨z,rfl⟩ := r
    refine ⟨z,?_,rfl⟩
    have e := congrArg (fun m : V ⟶ Y => m.val.hom.base z) sq.w
    change k.val.hom.base z ∈ D
    exact (ho.base_open.injective (eq.trans e)) ▸ hy
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,hz,(congrArg (fun m : V ⟶ Y => m.val.hom.base z) sq.w).symm⟩

/-- Affine closed-quotient presentations descend from any target open cover. -/
theorem IsClosedImmersion.of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (@IsClosedImmersion) f) : IsClosedImmersion f := by
  intro A j _
  cases subsingleton_or_nontrivial A with
  | inl _ => exact empty_affine_test f A j
  | inr _ =>
    obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H (j.val.hom.base maximalPoint)
    obtain ⟨r,hr⟩ := affine_factors_open j o hit
    obtain ⟨B,q,a,hq,localSq⟩ := IsClosedImmersion.affine_test hk A r
    exact ⟨B,q,a ≫ l,hq,hr ▸ localSq.paste_horiz sq⟩

theorem IsQuasiCompact.of_targetOpenCover {f : X ⟶ Y} (H : HoldsOnTargetOpenCover (@IsQuasiCompact) f) :
    IsQuasiCompact f := by
  apply (isQuasiCompact_iff_affine_tests f).mpr
  intro A j hj
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have eq : Set.range j.val.hom.base = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x,_⟩
      exact (spectrum_isEmpty_of_subsingleton (A := A)).false x
    rw [eq,Set.preimage_empty]
    exact isCompact_empty
  | inr _ =>
    obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H (j.val.hom.base maximalPoint)
    obtain ⟨r,hr⟩ := affine_factors_open j o hit
    have sub : Set.range j.val.hom.base ⊆ Set.range o.val.hom.base := by
      rw [← hr]; rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
    let t := PointedMonoidSheafedSpace.openImmersionLift o.val j.val sub
    have et : t ≫ o.val = j.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
    have e : r.val = t := (cancel_mono o.val).mp ((congrArg Subtype.val hr).trans et.symm)
    have hop : SheafedSpace.IsOpenImmersion r.val :=
      e ▸ PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion o.val j.val sub
    have rg : Set.range j.val.hom.base = o.val.hom.base '' Set.range r.val.hom.base := by
      rw [← hr]; exact (Set.range_comp o.val.hom.base r.val.hom.base)
    rw [rg,preimage_open_image_eq sq]
    exact (hk _ hop.base_open.isOpen_range (isCompact_range_affine r)).image l.val.hom.base.hom.continuous

theorem LocallyOfFiniteType.of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (@LocallyOfFiniteType) f) : LocallyOfFiniteType f := by
  intro x
  obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H (f.val.hom.base x)
  obtain ⟨hl,hr⟩ := openPullback_properties sq
  obtain ⟨z,hz⟩ : x ∈ Set.range l.val.hom.base := hr.symm ▸ hit
  obtain ⟨B,A,i,j,r,hi,hj,hz',fac,hfg⟩ := hk z
  obtain ⟨a,ha⟩ := hz'
  refine ⟨B,A,i ≫ l,j ≫ o,r,
    inferInstanceAs (SheafedSpace.IsOpenImmersion (i.val ≫ l.val)),
    inferInstanceAs (SheafedSpace.IsOpenImmersion (j.val ≫ o.val)),⟨a,(congrArg l.val.hom.base ha).trans hz⟩,?_,hfg⟩
  rw [Category.assoc,sq.w,← Category.assoc,fac,Category.assoc]

theorem HoldsOnTargetOpenCover.mono {M N : MorphismProperty PointedMonoidScheme.{u}}
    (h : ∀ {U V : PointedMonoidScheme.{u}} {k : U ⟶ V}, M k → N k) {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover M f) : HoldsOnTargetOpenCover N f := by
  intro y
  obtain ⟨U,V,o,l,k,ho,hy,sq,hk⟩ := H y
  exact ⟨U,V,o,l,k,ho,hy,sq,h hk⟩

theorem OfFiniteType.of_targetOpenCover {f : X ⟶ Y} (H : HoldsOnTargetOpenCover (@OfFiniteType) f) :
    OfFiniteType f := ⟨LocallyOfFiniteType.of_targetOpenCover (H.mono (fun h => h.1)),
      IsQuasiCompact.of_targetOpenCover (H.mono (fun h => h.2))⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- A closed diagonal represents the equality locus on every affine test. -/
theorem IsSeparated.hasClosedDiagonal {f : X ⟶ Y} (hf : IsSeparated f) : HasClosedDiagonal f := by
  obtain ⟨_,hd⟩ := hf
  intro A a b ab
  let t := pullback.lift a b ab
  obtain ⟨C,k,i,hk,sq⟩ := hd.affine_test A t
  have one : i = affineMap k ≫ a := by
    simpa only [Category.assoc,pullback.diagonal_fst,Category.comp_id,t,pullback.lift_fst] using
      congrArg (· ≫ pullback.fst f f) sq.w
  have two : i = affineMap k ≫ b := by
    simpa only [Category.assoc,pullback.diagonal_snd,Category.comp_id,t,pullback.lift_snd] using
      congrArg (· ≫ pullback.snd f f) sq.w
  refine ⟨C,k,hk,one.symm.trans two,?_⟩
  intro T l eq
  have compat : (l ≫ a) ≫ pullback.diagonal f = l ≫ t := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,
        t,pullback.lift_fst,pullback.lift_snd,eq]
  obtain ⟨m,hm,hk'⟩ := sq.exists_lift _ _ compat
  refine ⟨m,hk',fun n hn => sq.hom_ext ?_ (hn.trans hk'.symm)⟩
  rw [hm,one,← Category.assoc,hn]

theorem IsSeparated.of_targetOpenCover {f : X ⟶ Y} (H : HoldsOnTargetOpenCover (@IsSeparated) f) :
    IsSeparated f := by
  apply HasClosedDiagonal.isSeparated
  intro A a b eq
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    refine ⟨A,MonoidWithZeroHom.id A,Function.surjective_id,?_,?_⟩
    · rw [emptyAffine_hom_ext a b]
    · have id : affineMap (MonoidWithZeroHom.id A) = 𝟙 _ := Subtype.ext affineSheafedSpaceMap_id
      rw [id]
      intro T t _
      exact ⟨t,Category.comp_id _,fun l hl => (Category.comp_id l).symm.trans hl⟩
  | inr _ =>
    obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H ((a ≫ f).val.hom.base maximalPoint)
    obtain ⟨r,hr⟩ := affine_factors_open (a ≫ f) o hit
    obtain ⟨s,sl,sk⟩ := sq.exists_lift a r hr.symm
    obtain ⟨t,tl,tk⟩ := sq.exists_lift b r (eq.symm.trans hr.symm)
    have hl := (openPullback_properties sq).1
    obtain ⟨C,q,hq,qs,uniq⟩ := IsSeparated.hasClosedDiagonal hk A s t (sk.trans tk.symm)
    refine ⟨C,q,hq,?_,?_⟩
    · rw [← sl,← tl,← Category.assoc,qs,Category.assoc]
    · intro T d e
      apply uniq
      apply (cancel_mono l).mp
      rwa [Category.assoc,Category.assoc,sl,tl]

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y T P : PointedMonoidScheme.{u}}

/-- A closed image can be tested after open restriction on the congruence space. -/
private theorem isClosedMap_of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (fun _ _ k => IsClosedMap (CongruencePoint.map k)) f) :
    IsClosedMap (CongruencePoint.map f) := by
  intro F hF
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H p.point
  have hr : p ∈ Set.range (CongruencePoint.map o) := by
    rw [CongruencePoint.range_map_openImmersion]; exact hit
  obtain ⟨y,rfl⟩ := hr
  let W := CongruencePoint.map o ⁻¹' (CongruencePoint.map f '' F)ᶜ
  have hW : IsOpen W := by
    change IsOpen ((CongruencePoint.map o ⁻¹' (CongruencePoint.map f '' F))ᶜ)
    rw [CongruencePoint.chart_preimage_image sq]
    exact (hk _ (hF.preimage (CongruencePoint.continuous_map l))).isOpen_compl
  have hop := (CongruencePoint.isOpenEmbedding_map o).isOpenMap W hW
  exact Filter.mem_of_superset (hop.mem_nhds (show CongruencePoint.map o y ∈
    CongruencePoint.map o '' W from ⟨y,hp,rfl⟩)) (Set.image_preimage_subset _ _)

theorem IsUniversallyClosed.of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (@IsUniversallyClosed) f) : IsUniversallyClosed f := by
  refine ⟨fun _ _ => inferInstance,?_⟩
  intro T P g a b sq
  apply isClosedMap_of_targetOpenCover
  intro x
  obtain ⟨U,V,o,l,k,ho,hit,loc,hk⟩ := H (g.val.hom.base x)
  let t := openBaseChangeFst g o
  let r := openBaseChangeSnd g o
  have s := openBaseChange_isPullback g o
  let R := pullback k r
  let m : R ⟶ _ := pullback.fst k r
  let n : R ⟶ _ := pullback.snd k r
  have pb : IsPullback m n k r := IsPullback.of_hasPullback k r
  have outer := pb.paste_horiz loc
  rw [← s.w] at outer
  have inner := outer.of_right' sq
  exact ⟨_, R,t,_,n,inferInstanceAs (SheafedSpace.IsOpenImmersion (openBaseChangeFst g o).val),
    (openPullback_properties s).2.symm ▸ hit,inner,(hk.2 _ _ _ _ _ pb)⟩

theorem IsProper.of_targetOpenCover {f : X ⟶ Y} (H : HoldsOnTargetOpenCover (@IsProper) f) :
    IsProper f := ⟨IsSeparated.of_targetOpenCover (H.mono (fun h => h.1)),
      OfFiniteType.of_targetOpenCover (H.mono (fun h => h.2.1)),
      IsUniversallyClosed.of_targetOpenCover (H.mono (fun h => h.2.2))⟩

end NagataVerification.PointedMonoidScheme
