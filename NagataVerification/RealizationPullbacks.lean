import NagataVerification.RealizationProperties

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Realization preserves fiber products and separated morphisms

Reduce first to affine opens of one factor. Its map factors through an
affine of the base. Restrict the other factor over that affine and cover it
by affine opens. The remaining square is the affine tensor-product formula.
-/

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open PointedMonoidScheme PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {X Y S : PointedMonoidScheme.{u}}

/-- The realization chart maps in their functorial presentations. -/
noncomputable def geometricCover (X : PointedMonoidScheme.{u}) : (realize k X).OpenCover where
  I₀ := Chart X
  X i := realize k (affine i.alg)
  f i := realizeMap k i.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro y
      obtain ⟨i,hi,_⟩ := Chart.exists_inside (⊤ : Opens X.toSheafedSpace) (support k y) trivial
      obtain ⟨x,hx⟩ := (realizeMap_range_iff k i.ι y).mpr ((i.mem_iff _).mp hi)
      exact ⟨i,x,hx⟩
    · exact fun i => realizeMap_isOpenImmersion k i.ι

/-- The functorial affine comparison is canonical also for the empty affine. -/
theorem toAffine_isIso (A : PointedCommMonCat.{u}) : IsIso (toAffine k A) := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    let : Subsingleton (PointedMonoidAlgebra k A) := algebra_subsingleton k A
    let : IsEmpty (affineScheme k A) := inferInstanceAs (IsEmpty (PrimeSpectrum (PointedMonoidAlgebra k A)))
    let : IsEmpty (realize k (affine A)) := ⟨fun x =>
      (spectrum_isEmpty_of_subsingleton (A := A)).false (support k x)⟩
    infer_instance
  | inr h => exact (affineComparison k A).isIso_hom

theorem toAffine_naturality {A B : PointedCommMonCat.{u}} (f : affine A ⟶ affine B) :
    realizeMap k f ≫ toAffine k B = toAffine k A ≫ aff k f := by
  apply colimit.hom_ext
  intro i
  change chartι k i ≫ _ = chartι k i ≫ _
  rw [← Category.assoc, realizeMap_chart, fromAffine_toAffine, ← Category.assoc, toAffine_chart,
    ← aff_comp]

private def PreservesAt (f : X ⟶ S) (g : Y ⟶ S) : Prop :=
  ∀ {P : PointedMonoidScheme.{u}} {l : P ⟶ X} {r : P ⟶ Y}, IsPullback l r f g →
    IsPullback (realizeMap k l) (realizeMap k r) (realizeMap k f) (realizeMap k g)

private theorem preservesAt_of_one {f : X ⟶ S} {g : Y ⟶ S} {P : PointedMonoidScheme.{u}}
    {l : P ⟶ X} {r : P ⟶ Y} (s : IsPullback l r f g)
    (h : IsPullback (realizeMap k l) (realizeMap k r) (realizeMap k f) (realizeMap k g)) :
    PreservesAt k f g := by
  intro Q a b sq
  let e := s.isoIsPullback X Y sq
  apply h.of_iso ((functor k).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (Category.comp_id _).trans <| (congrArg ((functor k).map)
      (s.isoIsPullback_hom_fst X Y sq)).symm.trans ((functor k).map_comp e.hom a)
  · exact (Category.comp_id _).trans <| (congrArg ((functor k).map)
      (s.isoIsPullback_hom_snd X Y sq)).symm.trans ((functor k).map_comp e.hom b)
  · simp
  · simp

private theorem preservesAt_affine {A B C : PointedCommMonCat.{u}}
    (f : affine B ⟶ affine A) (g : affine C ⟶ affine A) : PreservesAt k f g := by
  let a := coordinateMap f.val
  let b := coordinateMap g.val
  have ea : affineMap a = f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ f.property)
  have eb : affineMap b = g := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ g.property)
  rw [← ea, ← eb]
  apply preservesAt_of_one k (affine_pushout_isPullback a b)
  let D := PointedCommMonCat.of (pointedPushout a b)
  let l := pointedPushoutInl a b
  let r := pointedPushoutInr a b
  have h : IsPullback (aff k (A := D) (B := B) (affineMap l)) (aff k (A := D) (B := C) (affineMap r))
      (aff k (A := B) (B := A) (affineMap a)) (aff k (A := C) (B := A) (affineMap b)) := by
    simp only [aff_affineMap]
    exact PointedMonoidAlgebra.specMap_isPullback k a b
  let E (T : PointedCommMonCat.{u}) := @asIso _ _ _ _ (toAffine k T) (toAffine_isIso k T)
  apply h.of_iso (E D).symm (E B).symm (E C).symm (E A).symm <;>
    change _ ≫ (E _).inv = (E _).inv ≫ _ <;>
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] <;>
    exact (toAffine_naturality k _).symm

private theorem preservesAt_cover (f : X ⟶ S) (g : Y ⟶ S)
    (h : ∀ i : Chart X, PreservesAt k (i.ι ≫ f) g) : PreservesAt k f g := by
  intro P l r sq
  apply Scheme.isPullback_of_openCover _ _ _ _ (geometricCover k X)
  intro i
  let m := openBaseChangeFst l i.ι
  let n := openBaseChangeSnd l i.ι
  have b := openBaseChange_isPullback l i.ι
  have b' := realizeMap_openPullback k b
  have a := h i (b.paste_horiz sq.flip).flip
  change IsPullback (realizeMap k n) (realizeMap k (m ≫ r)) (realizeMap k (i.ι ≫ f)) _ at a
  have rm : realizeMap k (m ≫ r) = realizeMap k m ≫ realizeMap k r := (functor k).map_comp _ _
  have rf : realizeMap k (i.ι ≫ f) = realizeMap k i.ι ≫ realizeMap k f := (functor k).map_comp _ _
  rw [rm, rf] at a
  apply a.of_iso b'.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (Category.comp_id _).trans b'.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans <| (congrArg (· ≫ realizeMap k r)
      b'.isoPullback_hom_fst.symm).trans (Category.assoc _ _ _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem preservesAt_flip {f : X ⟶ S} {g : Y ⟶ S} (h : PreservesAt k f g) :
    PreservesAt k g f := fun s => (h s.flip).flip

private theorem preservesAt_affine_base {A B : PointedCommMonCat.{u}} (f : affine B ⟶ affine A)
    (g : Y ⟶ affine A) : PreservesAt k f g :=
  preservesAt_flip k (preservesAt_cover k g f (fun i => preservesAt_affine k (i.ι ≫ g) f))

private theorem preservesAt_affine_left {B : PointedCommMonCat.{u}} [Nontrivial B]
    (f : affine B ⟶ S) (g : Y ⟶ S) : PreservesAt k f g := by
  obtain ⟨i,a,fac⟩ := exists_chart_factor f
  let l := openBaseChangeFst g i.ι
  let r := openBaseChangeSnd g i.ι
  have s := openBaseChange_isPullback g i.ι
  have sr := realizeMap_openPullback k s
  let m := pullback.fst a r
  let n := pullback.snd a r
  have b : IsPullback m n a r := .of_hasPullback a r
  have br := preservesAt_affine_base k a r b
  rw [← fac]
  apply preservesAt_of_one k ((b.flip.paste_horiz s).flip)
  have e := (br.flip.paste_horiz sr).flip
  have nl : realizeMap k (n ≫ l) = realizeMap k n ≫ realizeMap k l := (functor k).map_comp _ _
  have ai : realizeMap k (a ≫ i.ι) = realizeMap k a ≫ realizeMap k i.ι := (functor k).map_comp _ _
  exact nl.symm ▸ ai.symm ▸ e

/-- Realization preserves every fiber product of pointed monoid schemes. -/
theorem realizeMap_isPullback {f : X ⟶ S} {g : Y ⟶ S} {P : PointedMonoidScheme.{u}}
    {l : P ⟶ X} {r : P ⟶ Y} (sq : IsPullback l r f g) :
    IsPullback (realizeMap k l) (realizeMap k r) (realizeMap k f) (realizeMap k g) :=
  preservesAt_cover k f g (fun i => preservesAt_affine_left k (i.ι ≫ f) g) sq

end NagataVerification.Realization

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry
open PointedMonoidScheme
universe u
variable (k : Type u) [CommRing k] {X Y : PointedMonoidScheme.{u}}

/-- The realized diagonal identifies, by the fiber-product comparison, with
the closed immersion obtained by realizing the original diagonal. -/
theorem realizeMap_isSeparated (f : X ⟶ Y) (h : PointedMonoidScheme.IsSeparated f) :
    AlgebraicGeometry.IsSeparated (realizeMap k f) := by
  obtain ⟨hp, hd⟩ := h
  have := realizeMap_isClosedImmersion k _ hd
  let F := realizeMap k f
  let d := pullback.diagonal f
  have b := realizeMap_isPullback k (IsPullback.of_hasPullback f f)
  have eq : realizeMap k d ≫ b.isoPullback.hom = pullback.diagonal F := by
    apply pullback.hom_ext
    · rw [Category.assoc, b.isoPullback_hom_fst, pullback.diagonal_fst]
      exact ((functor k).map_comp _ _).symm.trans
        ((congrArg ((functor k).map) (pullback.diagonal_fst f)).trans ((functor k).map_id X))
    · rw [Category.assoc, b.isoPullback_hom_snd, pullback.diagonal_snd]
      exact ((functor k).map_comp _ _).symm.trans
        ((congrArg ((functor k).map) (pullback.diagonal_snd f)).trans ((functor k).map_id X))
  constructor
  rw [← eq]
  infer_instance

end NagataVerification.Realization

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry
universe u
variable (k : Type u) [CommRing k]

/-- Pullback preservation in the category of ordinary schemes. -/
instance functor_preservesPullbacks : PreservesLimitsOfShape WalkingCospan (functor k) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ =>
    ⟨pullback f g, _, _, IsPullback.of_hasPullback f g,
      realizeMap_isPullback k (IsPullback.of_hasPullback f g)⟩

/-- The same preservation statement for the actual functor to schemes over k. -/
instance overFunctor_preservesPullbacks : PreservesLimitsOfShape WalkingCospan (overFunctor k) := by
  let G := Over.forget (Spec (CommRingCat.of k))
  have : PreservesLimitsOfShape WalkingCospan (overFunctor k ⋙ G) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (functor k))
  exact preservesLimitsOfShape_of_reflects_of_preserves (overFunctor k) G

end NagataVerification.Realization
