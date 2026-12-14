import NagataVerification.PointedMonoidSchemes
import NagataVerification.MonoidPushouts

set_option linter.style.header false

/-!
# the construction of fiber products and gluing — affine fiber products and descent of morphisms

STATUS: the affine fiber-product formula holds for all scheme tests, and
morphisms descend along arbitrary open covers. Gluing the affine products gives
fiber products for arbitrary pointed monoid schemes.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Morphisms from a monoid scheme form a sheaf for any open cover. Compatibility
is equality on the scheme-theoretic intersections of the chosen opens. -/
theorem existsUnique_openCover_desc {T X : PointedMonoidScheme.{u}} {ι : Type u}
    {U : ι → PointedMonoidScheme.{u}} (j : ∀ i, U i ⟶ T)
    [∀ i, SheafedSpace.IsOpenImmersion (j i).val]
    (hc : ∀ x : T.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base) (g : ∀ i, U i ⟶ X)
    (compat : ∀ i k, openBaseChangeFst (j i) (j k) ≫ g i = openBaseChangeSnd (j i) (j k) ≫ g k) :
    ∃! f : T ⟶ X, ∀ i, j i ≫ f = g i := by
  let b := fun i => (j i).val
  have _ (i) : SheafedSpace.IsOpenImmersion (b i) := inferInstanceAs
    (SheafedSpace.IsOpenImmersion (j i).val)
  obtain ⟨m, hm, hu⟩ := PointedMonoidSheafedSpace.existsUnique_openCover_desc b hc
    (fun i => (g i).val) (fun i k => congrArg Subtype.val (compat i k))
  have hloc := PointedMonoidSheafedSpace.isLocal_of_jointly_surjective
    (fun i => (U i).toSheafedSpace) b hc m (fun i => (hm i).symm ▸ (g i).property)
  exact ⟨⟨m, hloc⟩, fun i => Subtype.ext (hm i), fun _ h =>
    Subtype.ext (hu _ (fun i => congrArg Subtype.val (h i)))⟩

theorem hom_ext_openCover {T X : PointedMonoidScheme.{u}} {ι : Type u}
    {U : ι → PointedMonoidScheme.{u}} (j : ∀ i, U i ⟶ T)
    [∀ i, SheafedSpace.IsOpenImmersion (j i).val]
    (hc : ∀ x : T.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base)
    (f g : T ⟶ X) (h : ∀ i, j i ≫ f = j i ≫ g) : f = g := by
  have comp (i k : ι) : openBaseChangeFst (j i) (j k) ≫ j i ≫ f =
      openBaseChangeSnd (j i) (j k) ≫ j k ≫ f :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (openBaseChange_isPullback (j i) (j k)).w).trans (Category.assoc _ _ _))
  exact (existsUnique_openCover_desc j hc (fun i => j i ≫ f) comp).unique (fun _ => rfl)
    (fun i => (h i).symm)

/-- It suffices to verify the pullback property against affine pointed monoid
schemes. Local fillers agree on all affine refinements of chart intersections. -/
theorem isPullback_of_affine_tests {P X Y S : PointedMonoidScheme.{u}} (a : P ⟶ X) (b : P ⟶ Y)
    (f : X ⟶ S) (g : Y ⟶ S) (comm : a ≫ f = b ≫ g)
    (h : ∀ (B : PointedCommMonCat.{u}) (l : affine B ⟶ X) (r : affine B ⟶ Y),
      l ≫ f = r ≫ g → ∃! m : affine B ⟶ P, m ≫ a = l ∧ m ≫ b = r) :
    IsPullback a b f g := by
  apply IsPullback.of_isLimit' ⟨comm⟩
  apply PullbackCone.isLimitAux'
  intro c
  choose B j hj y hy using exists_affineChart c.pt
  have hc (x : c.pt.toSheafedSpace) : ∃ i, x ∈ Set.range (j i).val.hom.base := ⟨x, y x, hy x⟩
  have w (i : c.pt.toSheafedSpace) : (j i ≫ c.fst) ≫ f = (j i ≫ c.snd) ≫ g :=
    (Category.assoc _ _ _).trans ((congrArg (j i ≫ ·) c.condition).trans
      (Category.assoc _ _ _).symm)
  let q i := (h (B i) _ _ (w i)).choose
  have hq i : q i ≫ a = j i ≫ c.fst ∧ q i ≫ b = j i ≫ c.snd :=
    (h (B i) _ _ (w i)).choose_spec.1
  have compat (i k : c.pt.toSheafedSpace) :
      openBaseChangeFst (j i) (j k) ≫ q i = openBaseChangeSnd (j i) (j k) ≫ q k := by
    let L := openBaseChangeFst (j i) (j k)
    let R := openBaseChangeSnd (j i) (j k)
    have hLR : L ≫ j i = R ≫ j k := (openBaseChange_isPullback (j i) (j k)).w
    apply hom_ext_affine_opens
    intro D d _
    let z := d ≫ L ≫ j i
    have zz : z = d ≫ R ≫ j k := congrArg (d ≫ ·) hLR
    have wz : (z ≫ c.fst) ≫ f = (z ≫ c.snd) ≫ g :=
      (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) c.condition).trans
        (Category.assoc _ _ _).symm)
    apply (h D _ _ wz).unique
    · change (d ≫ L ≫ q i) ≫ a = z ≫ c.fst ∧ (d ≫ L ≫ q i) ≫ b = z ≫ c.snd
      simp only [z, Category.assoc, (hq i).1, (hq i).2, and_self]
    · change (d ≫ R ≫ q k) ≫ a = z ≫ c.fst ∧ (d ≫ R ≫ q k) ≫ b = z ≫ c.snd
      rw [zz]
      simp only [Category.assoc, (hq k).1, (hq k).2, and_self]
  let l := (existsUnique_openCover_desc j hc q compat).choose
  have hl i : j i ≫ l = q i := (existsUnique_openCover_desc j hc q compat).choose_spec.1 i
  refine ⟨l, hom_ext_openCover j hc _ _ (fun i => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) (hl i)).trans (hq i).1)),
    hom_ext_openCover j hc _ _ (fun i => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) (hl i)).trans (hq i).2)), ?_⟩
  intro n hn₁ hn₂
  apply hom_ext_openCover j hc
  intro i
  exact ((h (B i) _ _ (w i)).unique
    ⟨(Category.assoc _ _ _).trans (congrArg (j i ≫ ·) hn₁),
     (Category.assoc _ _ _).trans (congrArg (j i ≫ ·) hn₂)⟩ (hq i)).trans (hl i).symm

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits PointedMonoidSpectrum
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R B C : Type u} [CommMonoidWithZero R] [CommMonoidWithZero B] [CommMonoidWithZero C]

private theorem affine_coord_comp {E : Type u} [CommMonoidWithZero E] (f : R →*₀ B)
    (k : affine E ⟶ affine B) :
    coordinateMap (k ≫ affineMap f).val = (coordinateMap k.val).comp f := by
  apply affineSheafedSpaceMap_injective
  rw [affineSheafedSpaceMap_coordinateMap _ (k ≫ affineMap f).property,
    affineSheafedSpaceMap_comp, affineSheafedSpaceMap_coordinateMap _ k.property]
  rfl

private theorem affineMap_comp {E : Type u} [CommMonoidWithZero E] (f : R →*₀ B) (g : B →*₀ E) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem affineMap_coordinates {E : Type u} [CommMonoidWithZero E]
    (h : affine E ⟶ affine R) : affineMap (coordinateMap h.val) = h :=
  Subtype.ext (affineSheafedSpaceMap_coordinateMap _ h.property)

/-- A quotient of coordinate monoids gives a monomorphism on affine schemes,
including when tested against nonaffine schemes. -/
theorem affineMap_mono_of_surjective (f : R →*₀ B) (hf : Function.Surjective f) :
    Mono (affineMap f) where
  right_cancellation {Z} g h eq := by
    apply hom_ext_affine_opens
    intro C j _
    have w : (j ≫ g) ≫ affineMap f = (j ≫ h) ≫ affineMap f :=
      (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) eq).trans (Category.assoc _ _ _).symm)
    have ek : coordinateMap (j ≫ g).val = coordinateMap (j ≫ h).val :=
      (MonoidWithZeroHom.cancel_right hf).mp ((affine_coord_comp f _).symm.trans
        ((congrArg (fun q : affine C ⟶ affine R => coordinateMap q.val) w).trans
          (affine_coord_comp f _)))
    exact (affineMap_coordinates _).symm.trans ((congrArg affineMap ek).trans
      (affineMap_coordinates _))

/-- Spectrum carries any algebraic pushout square to a fiber product square
in the category of all pointed monoid schemes. -/
theorem affine_isPullback_of_isPushout {D : Type u} [CommMonoidWithZero D] (f : R →*₀ B)
    (g : R →*₀ C) (a : B →*₀ D) (b : C →*₀ D)
    (H : @IsPushout PointedCommMonCat _ (.of R) (.of B) (.of C) (.of D) f g a b) :
    IsPullback (affineMap a) (affineMap b) (affineMap f) (affineMap g) := by
  have w : a.comp f = b.comp g := H.w
  refine isPullback_of_affine_tests _ _ _ _
    ((affineMap_comp f a).symm.trans ((congrArg affineMap w).trans (affineMap_comp g b))) ?_
  intro E l r eq
  let x := coordinateMap l.val
  let y := coordinateMap r.val
  have xy : x.comp f = y.comp g := (affine_coord_comp f l).symm.trans
    ((congrArg (fun m : affine E ⟶ affine R => coordinateMap m.val) eq).trans
      (affine_coord_comp g r))
  let z : D →*₀ E := H.desc (W := E) x y xy
  have za : z.comp a = x := H.inl_desc x y xy
  have zb : z.comp b = y := H.inr_desc x y xy
  refine ⟨affineMap z, ⟨(affineMap_comp a z).symm.trans
      ((congrArg affineMap za).trans (affineMap_coordinates l)), (affineMap_comp b z).symm.trans
      ((congrArg affineMap zb).trans (affineMap_coordinates r))⟩, ?_⟩
  intro m hm
  let t := coordinateMap m.val
  have h₁ : t.comp a = z.comp a := (affine_coord_comp a m).symm.trans
    ((congrArg (fun q : affine E ⟶ affine B => coordinateMap q.val) hm.1).trans za.symm)
  have h₂ : t.comp b = z.comp b := (affine_coord_comp b m).symm.trans
    ((congrArg (fun q : affine E ⟶ affine C => coordinateMap q.val) hm.2).trans zb.symm)
  have htz : t = z := @IsPushout.hom_ext PointedCommMonCat _ _ _ _ _ _ _ _ _ H E t z h₁ h₂
  exact (affineMap_coordinates m).symm.trans (congrArg affineMap htz)

/-- The affine fiber product has the balanced quotient as coordinate monoid. -/
theorem affine_pushout_isPullback (f : R →*₀ B) (g : R →*₀ C) :
    IsPullback (affineMap (pointedPushoutInl f g)) (affineMap (pointedPushoutInr f g))
      (affineMap f) (affineMap g) :=
  affine_isPullback_of_isPushout f g _ _ (pointedPushout_isPushout f g)

end NagataVerification.PointedMonoidScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe d
variable {X S T : PointedMonoidScheme.{d}}

/-- A cover of the first factor on which a fixed base change exists. -/
private structure PullbackAtlas (f : X ⟶ S) (g : T ⟶ S) where
  index : Type d
  chart : index → PointedMonoidScheme.{d}
  incl : ∀ i, chart i ⟶ X
  isOpen : ∀ i, SheafedSpace.IsOpenImmersion (incl i).val
  covers : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (incl i).val.hom.base
  piece : index → PointedMonoidScheme.{d}
  projection : ∀ i, piece i ⟶ chart i
  other : ∀ i, piece i ⟶ T
  localSquare : ∀ i, IsPullback (projection i) (other i) (incl i ≫ f) g

namespace PullbackAtlas

variable {f : X ⟶ S} {g : T ⟶ S} (D : PullbackAtlas f g)
attribute [local instance] PullbackAtlas.isOpen

private noncomputable abbrev baseMap (i : D.index) := D.projection i ≫ D.incl i

private theorem piece_ext {Q : PointedMonoidScheme.{d}} (i : D.index) (a b : Q ⟶ D.piece i)
    (h : a ≫ D.baseMap i = b ≫ D.baseMap i) (h' : a ≫ D.other i = b ≫ D.other i) : a = b := by
  apply (D.localSquare i).hom_ext _ h'
  apply (cancel_mono (D.incl i)).mp
  simpa only [Category.assoc] using h

private noncomputable abbrev pair (i j : D.index) := openBaseChange (D.baseMap i) (D.incl j)
private noncomputable abbrev left (i j : D.index) := openBaseChangeFst (D.baseMap i) (D.incl j)
private noncomputable abbrev right (i j : D.index) := openBaseChangeSnd (D.baseMap i) (D.incl j)
private noncomputable abbrev pairBase (i j : D.index) := D.left i j ≫ D.baseMap i
private theorem square (i j : D.index) :
    IsPullback (D.left i j) (D.right i j) (D.baseMap i) (D.incl j) := openBaseChange_isPullback _ _

private theorem change_compat (i j : D.index) :
    D.right i j ≫ D.incl j ≫ f = (D.left i j ≫ D.other i) ≫ g := by
  rw [← Category.assoc, ← (D.square i j).w,Category.assoc,Category.assoc]
  change D.left i j ≫ (D.projection i ≫ D.incl i) ≫ f = _
  rw [Category.assoc, (D.localSquare i).w,Category.assoc]

private noncomputable abbrev changePiece (i j : D.index) :=
  (D.localSquare j).lift (D.right i j) (D.left i j ≫ D.other i) (D.change_compat i j)

private theorem changePiece_over (i j : D.index) :
    D.changePiece i j ≫ D.baseMap j = D.pairBase i j := by
  change D.changePiece i j ≫ D.projection j ≫ D.incl j = _
  rw [← Category.assoc, changePiece, (D.localSquare j).lift_fst]
  exact (D.square i j).w.symm

private noncomputable def transition (i j : D.index) : D.pair i j ⟶ D.pair j i :=
  (D.square j i).lift (D.changePiece i j) (D.left i j ≫ D.projection i)
    ((D.changePiece_over i j).trans (Category.assoc _ _ _).symm)

private theorem transition_over (i j : D.index) :
    D.transition i j ≫ D.pairBase j i = D.pairBase i j :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.baseMap j) ((D.square j i).lift_fst _ _ _)).trans (D.changePiece_over i j))

private theorem transition_other (i j : D.index) :
    D.transition i j ≫ D.left j i ≫ D.other j = D.left i j ≫ D.other i := by
  rw [← Category.assoc, transition, (D.square j i).lift_fst, changePiece,
    (D.localSquare j).lift_snd]

private theorem pair_ext {Q : PointedMonoidScheme.{d}} (i j : D.index) (a b : Q ⟶ D.pair i j)
    (h : a ≫ D.pairBase i j = b ≫ D.pairBase i j)
    (h' : a ≫ D.left i j ≫ D.other i = b ≫ D.left i j ≫ D.other i) : a = b := by
  apply (cancel_mono (D.left i j)).mp
  apply D.piece_ext i
  · simpa only [Category.assoc] using h
  · simpa only [Category.assoc] using h'

private theorem transition_self (i : D.index) : D.transition i i = 𝟙 _ := by
  apply D.pair_ext i i
  · rw [D.transition_over, Category.id_comp]
  · rw [D.transition_other, Category.id_comp]

private theorem left_self_iso (i : D.index) : IsIso (D.left i i).val := by
  let a := (D.square i i).lift (𝟙 _) (D.projection i) (Category.id_comp _)
  have h₁ : a ≫ D.left i i = 𝟙 _ := (D.square i i).lift_fst _ _ _
  have h₂ : D.left i i ≫ a = 𝟙 _ := by
    apply (cancel_mono (D.left i i)).mp
    rw [Category.assoc, h₁, Category.comp_id, Category.id_comp]
  exact ⟨⟨a.val, congrArg Subtype.val h₂, congrArg Subtype.val h₁⟩⟩

private noncomputable abbrev triple (i j k : D.index) := openBaseChange (D.left i j) (D.left i k)
private noncomputable abbrev fst (i j k : D.index) := openBaseChangeFst (D.left i j) (D.left i k)
private noncomputable abbrev snd (i j k : D.index) := openBaseChangeSnd (D.left i j) (D.left i k)
private noncomputable abbrev tripleBase (i j k : D.index) := D.fst i j k ≫ D.pairBase i j
private theorem tripleSquare (i j k : D.index) :
    IsPullback (D.fst i j k) (D.snd i j k) (D.left i j) (D.left i k) :=
  openBaseChange_isPullback _ _

private theorem tripleOverThird (i j k : D.index) :
    D.tripleBase i j k = (D.snd i j k ≫ D.right i k) ≫ D.incl k := by
  calc
    _ = (D.fst i j k ≫ D.left i j) ≫ D.baseMap i := (Category.assoc _ _ _).symm
    _ = (D.snd i j k ≫ D.left i k) ≫ D.baseMap i :=
      congrArg (· ≫ D.baseMap i) (D.tripleSquare i j k).w
    _ = _ := (Category.assoc _ _ _).trans
      ((congrArg (D.snd i j k ≫ ·) (D.square i k).w).trans (Category.assoc _ _ _).symm)

private noncomputable def cycle (i j k : D.index) : D.triple i j k ⟶ D.triple j k i := by
  let h := D.fst i j k ≫ D.transition i j
  let a := h ≫ D.left j i
  have over : a ≫ D.baseMap j = D.tripleBase i j k := by
    change ((D.fst i j k ≫ D.transition i j) ≫ D.left j i) ≫ _ = _
    rw [Category.assoc, Category.assoc]
    exact congrArg (D.fst i j k ≫ ·) (D.transition_over i j)
  let q := (D.square j k).lift a (D.snd i j k ≫ D.right i k) (over.trans (D.tripleOverThird i j k))
  exact (D.tripleSquare j k i).lift q h ((D.square j k).lift_fst _ _ _)

private theorem cycle_fac (i j k : D.index) :
    D.cycle i j k ≫ D.snd j k i = D.fst i j k ≫ D.transition i j :=
  (D.tripleSquare j k i).lift_snd _ _ _

private theorem cycle_projection {Z : PointedMonoidScheme.{d}} (p : ∀ i, D.piece i ⟶ Z)
    (hp : ∀ i j, D.transition i j ≫ D.left j i ≫ p j = D.left i j ≫ p i) (i j k : D.index) :
    D.cycle i j k ≫ D.fst j k i ≫ D.left j k ≫ p j = D.fst i j k ≫ D.left i j ≫ p i := by
  have h := congrArg (· ≫ p j) (D.tripleSquare j k i).w
  have he : D.fst j k i ≫ D.left j k ≫ p j = D.snd j k i ≫ D.left j i ≫ p j :=
    by simpa only [Category.assoc] using h
  rw [he,← Category.assoc,D.cycle_fac,Category.assoc,hp]

private theorem cycle_cocycle (i j k : D.index) :
    D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j = 𝟙 _ := by
  have cyc {Z : PointedMonoidScheme.{d}} (p : ∀ i, D.piece i ⟶ Z)
      (hp : ∀ i j, D.transition i j ≫ D.left j i ≫ p j = D.left i j ≫ p i) :
      (D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j) ≫ D.fst i j k ≫ D.left i j ≫ p i =
        D.fst i j k ≫ D.left i j ≫ p i := by
    simp only [Category.assoc]
    rw [D.cycle_projection p hp, D.cycle_projection p hp, D.cycle_projection p hp]
  apply (cancel_mono (D.fst i j k)).mp
  apply D.pair_ext i j
  · simpa only [pairBase, Category.assoc, Category.id_comp] using cyc D.baseMap D.transition_over
  · simpa only [Category.assoc, Category.id_comp] using cyc D.other D.transition_other

private noncomputable def glueData : SheafedSpace.GlueData PointedCommMonCat.{d} where
  J := D.index
  U i := (D.piece i).toSheafedSpace
  V ij := (D.pair ij.1 ij.2).toSheafedSpace
  f i j := (D.left i j).val
  f_id := D.left_self_iso
  t i j := (D.transition i j).val
  t_id i := congrArg Subtype.val (D.transition_self i)
  t' i j k := (D.cycle i j k).val
  t_fac i j k := congrArg Subtype.val (D.cycle_fac i j k)
  cocycle i j k := congrArg Subtype.val (D.cycle_cocycle i j k)
  f_open i j := inferInstanceAs (SheafedSpace.IsOpenImmersion (D.left i j).val)

/-- The scheme obtained by gluing the local pullbacks. -/
private noncomputable def product : PointedMonoidScheme.{d} :=
  PointedMonoidScheme.glue D.glueData D.piece (fun _ => Iso.refl _)

/-- The open inclusion of a member of the pullback cover. -/
private noncomputable def inclusion (i : D.index) : D.piece i ⟶ D.product :=
  PointedMonoidScheme.glueι D.glueData D.piece (fun _ => Iso.refl _) i

private instance inclusion_open (i : D.index) : SheafedSpace.IsOpenImmersion (D.inclusion i).val :=
  PointedMonoidScheme.glueι_isOpenImmersion _ _ _ _

private theorem inclusion_covers (x : D.product.toSheafedSpace) :
    ∃ i, x ∈ Set.range (D.inclusion i).val.hom.base :=
  PointedMonoidScheme.glueι_jointly_surjective D.glueData D.piece (fun _ => Iso.refl _) x

private noncomputable def desc {Z : PointedMonoidScheme.{d}} (p : ∀ i, D.piece i ⟶ Z)
    (hp : ∀ i j, D.transition i j ≫ D.left j i ≫ p j = D.left i j ≫ p i) : D.product ⟶ Z :=
  glueDesc D.glueData D.piece (fun _ => Iso.refl _) Z p (fun i j => by
    simp only [Iso.refl_inv]
    exact congrArg Subtype.val (hp i j).symm)

private theorem incl_desc {Z : PointedMonoidScheme.{d}} (p : ∀ i, D.piece i ⟶ Z)
    (hp : ∀ i j, D.transition i j ≫ D.left j i ≫ p j = D.left i j ≫ p i) (i : D.index) :
    D.inclusion i ≫ D.desc p hp = p i := glueι_glueDesc _ _ _ _ _ _ _

private noncomputable abbrev first := D.desc D.baseMap D.transition_over
private noncomputable abbrev second := D.desc D.other D.transition_other
private theorem glued_transition (i j : D.index) :
    D.left i j ≫ D.inclusion i = D.transition i j ≫ D.left j i ≫ D.inclusion j := by
  apply Subtype.ext
  have H := D.glueData.toGlueData.glue_condition i j
  change (D.left i j).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι i =
    (D.transition i j).val ≫ (D.left j i).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι j
  simp only [Category.id_comp]
  exact H.symm


private theorem inclusion_range (i : D.index) : Set.range (D.inclusion i).val.hom.base =
    D.first.val.hom.base ⁻¹' Set.range (D.incl i).val.hom.base := by
  have fac j : D.inclusion j ≫ D.first = D.baseMap j := D.incl_desc _ _ j
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(D.projection i).val.hom.base a,
      (congrArg (fun m : D.piece i ⟶ X => m.val.hom.base a) (fac i)).symm⟩
  · obtain ⟨j,a,rfl⟩ := D.inclusion_covers x
    intro h
    have hit : (D.baseMap j).val.hom.base a ∈ Set.range (D.incl i).val.hom.base :=
      (congrArg (fun m : D.piece j ⟶ X => m.val.hom.base a) (fac j)) ▸ h
    have hr : a ∈ Set.range (D.left j i).val.hom.base := by
      rw [(openPullback_properties (D.square j i)).2]
      exact hit
    obtain ⟨z,rfl⟩ := hr
    exact ⟨(D.transition j i ≫ D.left i j).val.hom.base z,
      (congrArg (fun m : D.pair j i ⟶ D.product => m.val.hom.base z) (D.glued_transition j i)).symm⟩

private theorem product_isPullback : IsPullback D.first D.second f g := by
  have fac₁ i : D.inclusion i ≫ D.first = D.baseMap i := D.incl_desc _ _ _
  have fac₂ i : D.inclusion i ≫ D.second = D.other i := D.incl_desc _ _ _
  apply isPullback_of_affine_tests
  · apply glue_hom_ext D.glueData D.piece (fun _ => Iso.refl _)
    intro i
    change D.inclusion i ≫ D.first ≫ f = D.inclusion i ≫ D.second ≫ g
    rw [← Category.assoc,fac₁,← Category.assoc,fac₂]
    exact (Category.assoc _ _ _).trans (D.localSquare i).w
  · intro B l r eq
    cases subsingleton_or_nontrivial B with
    | inl h =>
      obtain ⟨m⟩ := emptyAffine_exists_hom (B := B) D.product
      exact ⟨m,⟨emptyAffine_hom_ext _ _, emptyAffine_hom_ext _ _⟩,fun _ _ => emptyAffine_hom_ext _ _⟩
    | inr h =>
      obtain ⟨i,hi⟩ := D.covers (l.val.hom.base PointedMonoidSpectrum.maximalPoint)
      obtain ⟨l',el⟩ := affine_factors_open l (D.incl i) hi
      have w : l' ≫ D.incl i ≫ f = r ≫ g := by rw [← Category.assoc,el,eq]
      obtain ⟨t,ta,tb⟩ := (D.localSquare i).exists_lift l' r w
      have t₁ : t ≫ D.baseMap i = l := by change t ≫ D.projection i ≫ D.incl i = l; rw [← Category.assoc,ta,el]
      refine ⟨t ≫ D.inclusion i, ⟨by rw [Category.assoc,fac₁,t₁], by rw [Category.assoc,fac₂,tb]⟩, ?_⟩
      rintro n ⟨ha,hb⟩
      have hr : Set.range n.val.hom.base ⊆ Set.range (D.inclusion i).val.hom.base := by
        rw [D.inclusion_range]
        rintro _ ⟨z,rfl⟩
        exact ⟨l'.val.hom.base z, congrArg (fun m : affine B ⟶ X => m.val.hom.base z)
          (el.trans ha.symm)⟩
      obtain ⟨s,hs⟩ := factor_through_open (D.inclusion i) n hr
      have h₁ : s ≫ D.baseMap i = l := by rw [← fac₁,← Category.assoc,hs,ha]
      have h₂ : s ≫ D.other i = r := by rw [← fac₂,← Category.assoc,hs,hb]
      have st := D.piece_ext i s t (h₁.trans t₁.symm) (h₂.trans tb.symm)
      exact hs.symm.trans (congrArg (· ≫ D.inclusion i) st)

end PullbackAtlas

/-- A pullback can be constructed on an open cover of its first factor. -/
theorem hasPullback_of_open_cover (f : X ⟶ S) (g : T ⟶ S)
    {ι : Type d} (U : ι → PointedMonoidScheme.{d}) (j : ∀ i, U i ⟶ X)
    (hj : ∀ i, SheafedSpace.IsOpenImmersion (j i).val)
    (cover : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base)
    (localPB : ∀ i, HasPullback (j i ≫ f) g) : HasPullback f g := by
  let D : PullbackAtlas f g :=
    ⟨ι,U,j,hj,cover,fun i => pullback (j i ≫ f) g,fun _ => pullback.fst _ _,
      fun _ => pullback.snd _ _,fun i => IsPullback.of_hasPullback (j i ≫ f) g⟩
  exact D.product_isPullback.hasPullback


private theorem hasPullback_over_affine {A B : PointedCommMonCat.{d}}
    (f : X ⟶ affine A) (g : affine B ⟶ affine A) : HasPullback f g := by
  choose C j hj hx using exists_affineChart X
  refine hasPullback_of_open_cover f g (fun x => affine (C x)) j hj
    (fun x => ⟨x,hx x⟩) (fun x => ?_)
  let u := PointedMonoidSpectrum.coordinateMap (j x ≫ f).val
  let v := PointedMonoidSpectrum.coordinateMap g.val
  have eu : affineMap u = j x ≫ f := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap (j x ≫ f).val (j x ≫ f).property)
  have ev : affineMap v = g := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap g.val g.property)
  rw [← eu,← ev]
  exact (affine_pushout_isPullback u v).hasPullback

/-- Every pair of pointed monoid schemes over the same base admits a fiber product. -/
theorem hasPullback_of_schemes (f : X ⟶ S) (g : T ⟶ S) : HasPullback f g := by
  classical
  choose A j hj hy using exists_affineChart S
  let W (x : X.toSheafedSpace) := f.val.hom.base ⁻¹' Set.range (j (f.val.hom.base x)).val.hom.base
  have hW (x : X.toSheafedSpace) : IsOpen (W x) :=
    (hj _).base_open.isOpen_range.preimage f.val.hom.base.hom.continuous
  choose B i hi hx hs using fun x : X.toSheafedSpace =>
    exists_affine_in_open X (W x) (hW x) x (hy (f.val.hom.base x))
  apply hasPullback_of_open_cover f g (fun x => affine (B x)) i hi (fun x => ⟨x,hx x⟩)
  intro x
  let y := f.val.hom.base x
  have im : Set.range (i x ≫ f).val.hom.base ⊆ Set.range (j y).val.hom.base := by
    rintro _ ⟨z,rfl⟩
    exact hs x ⟨z,rfl⟩
  obtain ⟨l,hl⟩ := factor_through_open (j y) _ im
  let a := openBaseChangeFst g (j y)
  let b := openBaseChangeSnd g (j y)
  have right : IsPullback a b g (j y) := openBaseChange_isPullback _ _
  have := hasPullback_over_affine b l
  have left := IsPullback.of_hasPullback b l
  have entire := (left.paste_horiz right).flip.hasPullback
  exact hl ▸ entire

instance : HasPullbacks PointedMonoidScheme.{d} := by
  have {A B C : PointedMonoidScheme.{d}} {a : A ⟶ C} {b : B ⟶ C} : HasLimit (cospan a b) :=
    hasPullback_of_schemes a b
  exact hasPullbacks_of_hasLimit_cospan _

end NagataVerification.PointedMonoidScheme
