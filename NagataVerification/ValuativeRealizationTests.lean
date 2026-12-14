import NagataVerification.ValuativeRealizationValuation
import NagataVerification.Theorem3_15

set_option linter.style.header false

/-! # Testing arbitrary valuation monoids by valuation rings -/

namespace NagataVerification.IsValuationIn.FieldRealization

open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {R K k : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] [Field k]
variable {e : R →*₀ K} (D : FieldRealization e k)

abbrev inclusion : D.O →*₀ D.F := D.O.subtype.toMonoidWithZeroHom

def integralMap : R →*₀ D.O where
  toFun r := ⟨D.φ (e r), (D.integral (e r)).mpr ⟨r,rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)

theorem integralMap_square : D.inclusion.comp D.integralMap = D.φ.comp e := rfl

theorem integralMap_isLocal (h : IsValuationIn e) : IsLocalHom D.integralMap := by
  constructor
  intro x hx
  obtain ⟨y,eq⟩ := isUnit_iff_exists_inv.mp hx
  have eq' : D.φ (e x) * (y : D.F) = 1 := congrArg Subtype.val eq
  have nx : e x ≠ 0 := by intro n; simpa [n] using eq'
  have inv : (D.φ (e x))⁻¹ = (y : D.F) := inv_eq_of_mul_eq_one_right eq'
  have mem : D.φ (e x)⁻¹ ∈ D.O := by rw [map_inv₀,inv]; exact y.property
  obtain ⟨v,hv⟩ := (D.integral (e x)⁻¹).mp mem
  refine isUnit_iff_exists_inv.mpr ⟨v,h.injective ?_⟩
  rw [map_mul,hv,mul_inv_cancel₀ nx,map_one]

theorem lift_coordinates (h : IsValuationIn e) {C : Type u} [CommMonoidWithZero C]
    (g : C →*₀ K) (m : C →*₀ D.O) (w : D.φ.comp g = D.inclusion.comp m) :
    ∃ l : C →*₀ R, e.comp l = g ∧ D.integralMap.comp l = m := by
  have mem (t : C) : g t ∈ Set.range e := by
    apply (D.integral _).mp
    have eq : D.φ (g t) = (m t : D.F) := DFunLike.congr_fun w t
    rw [eq]
    exact (m t).property
  choose v hv using mem
  let l : C →*₀ R :=
    { toFun := v
      map_zero' := h.injective (by rw [hv, g.map_zero, e.map_zero])
      map_one' := h.injective (by rw [hv, g.map_one, e.map_one])
      map_mul' x y := h.injective (by rw [hv, e.map_mul, hv, hv, g.map_mul]) }
  refine ⟨l, MonoidWithZeroHom.ext hv, ?_⟩
  apply MonoidWithZeroHom.ext
  intro t
  apply Subtype.ext
  change D.φ (e (v t)) = (m t : D.F)
  rw [hv]
  exact DFunLike.congr_fun w t

private theorem comp_affine {A B C : Type u} [CommMonoidWithZero A]
    [CommMonoidWithZero B] [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f :=
  Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem map_coords {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : affine B ⟶ affine A) : affineMap (coordinateMap f.val) = f :=
  Subtype.ext (affineSheafedSpaceMap_coordinateMap _ f.property)

private theorem local_center {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [Nontrivial A] [Nontrivial B] (f : A →*₀ B) [IsLocalHom f] :
    (affineMap f).val.hom.base maximalPoint = maximalPoint := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  exact fun x => not_congr (isUnit_map_iff f x)

theorem spectrum_square :
    affineMap D.φ ≫ affineMap e = affineMap D.inclusion ≫ affineMap D.integralMap := by
  rw [← comp_affine, ← comp_affine, D.integralMap_square]

private theorem lift_to_scheme (h : IsValuationIn e) {X : PointedMonoidScheme.{u}}
    (a : affine K ⟶ X) (b : affine D.O ⟶ X) (w : affineMap D.φ ≫ a = affineMap D.inclusion ≫ b) :
    ∃ l : affine R ⟶ X, affineMap e ≫ l = a ∧ affineMap D.integralMap ≫ l = b := by
  obtain ⟨C,j,hj,t,ht⟩ := exists_affineChart X (b.val.hom.base maximalPoint)
  obtain ⟨b',hb'⟩ := affine_factors_open b j ⟨t,ht⟩
  have φlocal : IsLocalHom D.φ := by
    constructor
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    simp at hx
  have center := local_center D.φ
  have eq := congrArg (fun q : affine D.F ⟶ X => q.val.hom.base maximalPoint) w
  change a.val.hom.base ((affineMap D.φ).val.hom.base maximalPoint) =
    b.val.hom.base ((affineMap D.inclusion).val.hom.base maximalPoint) at eq
  rw [center] at eq
  have hit : a.val.hom.base maximalPoint ∈ Set.range j.val.hom.base := by
    rw [eq, ← hb']
    exact ⟨_, rfl⟩
  obtain ⟨a',ha'⟩ := affine_factors_open a j hit
  let g := coordinateMap a'.val
  let m := coordinateMap b'.val
  have eq' : D.φ.comp g = D.inclusion.comp m := by
    apply affineSheafedSpaceMap_injective
    apply congrArg Subtype.val (show affineMap (D.φ.comp g) = affineMap (D.inclusion.comp m) from ?_)
    rw [comp_affine,comp_affine,map_coords,map_coords]
    apply (cancel_mono j).mp
    simpa only [Category.assoc,ha',hb'] using w
  obtain ⟨l,el,il⟩ := D.lift_coordinates h g m eq'
  refine ⟨affineMap l ≫ j,?_,?_⟩
  · rw [← Category.assoc,← comp_affine,el,map_coords,ha']
  · rw [← Category.assoc,← comp_affine,il,map_coords,hb']

private theorem eq_lift (h : IsValuationIn e) {X : PointedMonoidScheme.{u}}
    (l m : affine R ⟶ X) (g : affineMap e ≫ l = affineMap e ≫ m)
    (w : affineMap D.integralMap ≫ l = affineMap D.integralMap ≫ m) : l = m := by
  have := h.nontrivial
  have := D.integralMap_isLocal h
  have closed := congrArg (fun q : affine D.O ⟶ X => q.val.hom.base maximalPoint) w
  change l.val.hom.base ((affineMap D.integralMap).val.hom.base maximalPoint) =
    m.val.hom.base ((affineMap D.integralMap).val.hom.base maximalPoint) at closed
  rw [local_center] at closed
  obtain ⟨C,j,hj,t,ht⟩ := exists_affineChart X (l.val.hom.base maximalPoint)
  obtain ⟨a,ha⟩ := affine_factors_open l j ⟨t,ht⟩
  obtain ⟨b,hb⟩ := affine_factors_open m j ⟨t,ht.trans closed⟩
  have eq : e.comp (coordinateMap a.val) = e.comp (coordinateMap b.val) := by
    apply affineSheafedSpaceMap_injective
    apply congrArg Subtype.val (show affineMap _ = affineMap _ from ?_)
    rw [comp_affine,comp_affine,map_coords,map_coords]
    apply (cancel_mono j).mp
    simpa only [Category.assoc,ha,hb] using g
  have eq' : coordinateMap a.val = coordinateMap b.val :=
    MonoidWithZeroHom.ext fun t => h.injective (DFunLike.congr_fun eq t)
  rw [← ha,← hb, ← map_coords a,← map_coords b,eq']

/-- A pointed valuation spectrum is the pushout of its generic spectrum and
the spectrum of the multiplicative valuation ring, along the fraction field. -/
theorem spectrum_isPushout (h : IsValuationIn e) :
    IsPushout (affineMap D.φ) (affineMap D.inclusion) (affineMap e) (affineMap D.integralMap) := by
  apply IsPushout.of_isColimit' ⟨D.spectrum_square⟩
  apply PushoutCocone.isColimitAux'
  intro c
  let H := D.lift_to_scheme h c.inl c.inr c.condition
  obtain ⟨ha,hb⟩ := H.choose_spec
  refine ⟨H.choose,ha,hb,?_⟩
  intro m ma mb
  exact D.eq_lift h _ _ (ma.trans ha.symm) (mb.trans hb.symm)

end NagataVerification.IsValuationIn.FieldRealization

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits
universe u
variable {X Y : PointedMonoidScheme.{u}} (k : Type u) [Field k]

/-- Existence tested on multiplicative monoids of all valuation rings
containing the coefficient field inside their fraction field. -/
def MultiplicativeRingExistence (f : X ⟶ Y) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] (O : ValuationSubring F),
    (∀ c : k, algebraMap k F c ∈ O) →
    ∀ (b : affine O ⟶ Y) (a : affine F ⟶ X),
      a ≫ f = affineMap O.subtype.toMonoidWithZeroHom ≫ b →
        ∃ l : affine O ⟶ X, l ≫ f = b ∧ affineMap O.subtype.toMonoidWithZeroHom ≫ l = a

/-- Uniqueness tested on the same valuation rings. -/
def MultiplicativeRingUniqueness (f : X ⟶ Y) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] (O : ValuationSubring F),
    (∀ c : k, algebraMap k F c ∈ O) →
    ∀ (l m : affine O ⟶ X), l ≫ f = m ≫ f →
      affineMap O.subtype.toMonoidWithZeroHom ≫ l = affineMap O.subtype.toMonoidWithZeroHom ≫ m →
        l = m

private theorem subtype_valuation {F : Type u} [Field F] (O : ValuationSubring F) :
    IsValuationIn O.subtype.toMonoidWithZeroHom :=
  ⟨Subtype.val_injective, fun a _ => (O.mem_or_inv_mem a).imp (fun h => ⟨⟨_,h⟩,rfl⟩)
    (fun h => ⟨⟨_,h⟩,rfl⟩)⟩

/-- All abstract valuation monoids are detected by multiplicative
valuation-ring tests over any prescribed field. -/
theorem valuativeExistence_iff_multiplicativeRing (f : X ⟶ Y) :
    HasValuativeExistence f ↔ MultiplicativeRingExistence k f := by
  constructor
  · intro hv F _ _ O _
    exact hv O F O.subtype.toMonoidWithZeroHom (subtype_valuation O)
  · intro hr R K _ _ e he b a w
    let D := he.fieldRealization e k
    have ringSquare : (affineMap D.φ ≫ a) ≫ f =
        affineMap D.inclusion ≫ affineMap D.integralMap ≫ b := by
      rw [Category.assoc,w,← Category.assoc,D.spectrum_square,Category.assoc]
    obtain ⟨p,pb,pa⟩ := hr D.F D.O D.scalars _ _ ringSquare
    have square := D.spectrum_isPushout he
    obtain ⟨l,la,lp⟩ := square.exists_desc a p pa.symm
    refine ⟨l, square.hom_ext ?_ ?_, la⟩
    · rw [← Category.assoc,la,w]
    · rw [← Category.assoc,lp,pb]

theorem valuativeUniqueness_iff_multiplicativeRing (f : X ⟶ Y) :
    HasValuativeUniqueness f ↔ MultiplicativeRingUniqueness k f := by
  constructor
  · intro hv F _ _ O _
    exact hv O F O.subtype.toMonoidWithZeroHom (subtype_valuation O)
  · intro hr R K _ _ e he l m base generic
    let D := he.fieldRealization e k
    apply (D.spectrum_isPushout he).hom_ext generic
    apply hr D.F D.O D.scalars
    · rw [Category.assoc,Category.assoc,base]
    · change affineMap D.inclusion ≫ affineMap D.integralMap ≫ l =
          affineMap D.inclusion ≫ affineMap D.integralMap ≫ m
      rw [← Category.assoc,← D.spectrum_square,Category.assoc,generic,← Category.assoc,
        D.spectrum_square,Category.assoc]

end NagataVerification.PointedMonoidScheme
