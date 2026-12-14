import NagataVerification.Lemma2_34
import NagataVerification.Construction2_30Localization

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
# Construction 2.30 — gluing schematic images

The image pieces over an open affine cover are closed in their charts. Their
dense source maps force unique transitions on the overlaps, even when those
overlaps are nonaffine.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite PointedMonoidSpectrum
universe u
variable {X Y Z P U : PointedMonoidScheme.{u}}

/-- For a commuting square with open horizontal maps the image of the top
inclusion characterizes the inverse image square. -/
theorem isPullback_of_open_range {f : X ⟶ Y} {o : U ⟶ Y} {l : P ⟶ X} {q : P ⟶ U}
    [ho : SheafedSpace.IsOpenImmersion o.val] [hl : SheafedSpace.IsOpenImmersion l.val]
    (fac : l ≫ f = q ≫ o) (range : Set.range l.val.hom.base = f.val.hom.base ⁻¹' Set.range o.val.hom.base) :
    IsPullback l q f o := by
  apply IsPullback.of_isLimit' ⟨fac⟩
  apply PullbackCone.isLimitAux'
  intro c
  have sub : Set.range c.fst.val.hom.base ⊆ Set.range l.val.hom.base := by
    rw [range]
    rintro _ ⟨x,rfl⟩
    exact ⟨c.snd.val.hom.base x,(congrArg (fun v : c.pt ⟶ Y => v.val.hom.base x) c.condition).symm⟩
  let H := factor_through_open l c.fst sub
  let m := H.choose
  have hm : m ≫ l = c.fst := H.choose_spec
  refine ⟨m,hm,(cancel_mono o).mp ?_,?_⟩
  · change (m ≫ q) ≫ o = _
    rw [Category.assoc,← fac,← Category.assoc,hm,c.condition]
  · intro n hn _
    exact (cancel_mono l).mp (hn.trans hm.symm)

/-- Closed local images equipped with dominant maps from the restrictions of the original source. -/
private structure ImageCover (f : X ⟶ Y) where
  index : Type u
  base : index → PointedMonoidScheme.{u}
  incl : ∀ i, base i ⟶ Y
  isOpen : ∀ i, SheafedSpace.IsOpenImmersion (incl i).val
  covers : ∀ y : Y.toSheafedSpace, ∃ i, y ∈ Set.range (incl i).val.hom.base
  piece : index → PointedMonoidScheme.{u}
  projection : ∀ i, piece i ⟶ base i
  closed : ∀ i, IsClosedImmersion (projection i)
  lift : ∀ i, @openBaseChange _ _ _ f (incl i) (isOpen i) ⟶ piece i
  fac : ∀ i, lift i ≫ projection i = @openBaseChangeSnd _ _ _ f (incl i) (isOpen i)
  dense : ∀ i, InjectiveOnSections (lift i)

namespace ImageCover

variable {f : X ⟶ Y} (D : ImageCover f)
attribute [local instance] ImageCover.isOpen

private noncomputable abbrev baseMap (i : D.index) := D.projection i ≫ D.incl i
private noncomputable abbrev pair (i j : D.index) := openBaseChange (D.baseMap i) (D.incl j)
private noncomputable abbrev left (i j : D.index) := openBaseChangeFst (D.baseMap i) (D.incl j)
private noncomputable abbrev right (i j : D.index) := openBaseChangeSnd (D.baseMap i) (D.incl j)
private noncomputable abbrev pairBase (i j : D.index) := D.left i j ≫ D.baseMap i
private theorem square (i j : D.index) :
    IsPullback (D.left i j) (D.right i j) (D.baseMap i) (D.incl j) := openBaseChange_isPullback _ _

private instance (i : D.index) : Mono (D.projection i) := (D.closed i).mono

private theorem change_exists (i j : D.index) :
    ∃! l : D.pair i j ⟶ D.piece j, l ≫ D.projection j = D.right i j := by
  let a := openBaseChangeFst (D.lift i) (D.left i j)
  let b := openBaseChangeSnd (D.lift i) (D.left i j)
  have pb := openBaseChange_isPullback (D.lift i) (D.left i j)
  have h := (D.dense i).restrict_open pb
  let s := openBaseChange_isPullback f (D.incl i)
  have eq : (a ≫ openBaseChangeFst f (D.incl i)) ≫ f = (b ≫ D.right i j) ≫ D.incl j := by
    rw [Category.assoc,s.w,← D.fac,← Category.assoc,← Category.assoc,pb.w]
    simp only [Category.assoc]
    exact congrArg (b ≫ ·) (D.square i j).w
  let pb' := openBaseChange_isPullback f (D.incl j)
  obtain ⟨n,_,nr⟩ := pb'.exists_lift _ _ eq
  exact h.factor_closed _ _ (D.closed j) (n ≫ D.lift j) (by rw [Category.assoc,D.fac,nr])

private noncomputable def changePiece (i j : D.index) := (D.change_exists i j).choose
private theorem changePiece_over (i j : D.index) :
    D.changePiece i j ≫ D.baseMap j = D.pairBase i j :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.incl j) (D.change_exists i j).choose_spec.1).trans
    (D.square i j).w.symm)

private noncomputable def transition (i j : D.index) : D.pair i j ⟶ D.pair j i :=
  (D.square j i).lift (D.changePiece i j) (D.left i j ≫ D.projection i)
    ((D.changePiece_over i j).trans (Category.assoc _ _ _).symm)

private theorem transition_over (i j : D.index) :
    D.transition i j ≫ D.pairBase j i = D.pairBase i j :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.baseMap j) ((D.square j i).lift_fst _ _ _)).trans (D.changePiece_over i j))

private theorem transition_self (i : D.index) : D.transition i i = 𝟙 _ := by
  apply (cancel_mono (D.pairBase i i)).mp
  rw [D.transition_over,Category.id_comp]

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

private theorem cycle_over (i j k : D.index) :
    D.cycle i j k ≫ D.tripleBase j k i = D.tripleBase i j k := by
  have h := congrArg (· ≫ D.baseMap j) (D.tripleSquare j k i).w
  calc
    _ = D.cycle i j k ≫ D.snd j k i ≫ D.pairBase j i := congrArg (D.cycle i j k ≫ ·)
      (by simpa only [Category.assoc] using h)
    _ = (D.fst i j k ≫ D.transition i j) ≫ D.pairBase j i :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.pairBase j i) (D.cycle_fac i j k))
    _ = _ := (Category.assoc _ _ _).trans (congrArg (D.fst i j k ≫ ·) (D.transition_over i j))

private theorem cycle_cocycle (i j k : D.index) :
    D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j = 𝟙 _ := by
  apply (cancel_mono (D.tripleBase i j k)).mp
  simp only [Category.assoc,Category.id_comp,D.cycle_over]

private noncomputable def glueData : SheafedSpace.GlueData PointedCommMonCat.{u} where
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

/-- The scheme obtained by gluing the image pieces. -/
private noncomputable def imageScheme : PointedMonoidScheme.{u} :=
  PointedMonoidScheme.glue D.glueData D.piece (fun _ => Iso.refl _)

/-- Inclusion of the imageScheme of one member of the base cover. -/
private noncomputable def inclusion (i : D.index) : D.piece i ⟶ D.imageScheme :=
  PointedMonoidScheme.glueι D.glueData D.piece (fun _ => Iso.refl _) i

private instance inclusion_open (i : D.index) : SheafedSpace.IsOpenImmersion (D.inclusion i).val :=
  PointedMonoidScheme.glueι_isOpenImmersion _ _ _ _

private theorem inclusion_covers (x : D.imageScheme.toSheafedSpace) :
    ∃ i, x ∈ Set.range (D.inclusion i).val.hom.base :=
  PointedMonoidScheme.glueι_jointly_surjective D.glueData D.piece (fun _ => Iso.refl _) x

private theorem base_compatible (i j : D.index) :
    D.glueData.f i j ≫ (Iso.refl _).inv ≫ (D.baseMap i).val =
      D.glueData.t i j ≫ D.glueData.f j i ≫ (Iso.refl _).inv ≫ (D.baseMap j).val := by
  simp only [Iso.refl_inv]
  exact congrArg Subtype.val (D.transition_over i j).symm

/-- The structural morphism to the original scheme. -/
private noncomputable def imageMap : D.imageScheme ⟶ Y :=
  PointedMonoidScheme.glueDesc D.glueData D.piece (fun _ => Iso.refl _) Y D.baseMap
    D.base_compatible

private theorem inclusion_over (i : D.index) : D.inclusion i ≫ D.imageMap = D.baseMap i :=
  PointedMonoidScheme.glueι_glueDesc _ _ _ _ _ _ _

private theorem glued_transition (i j : D.index) :
    D.left i j ≫ D.inclusion i = D.transition i j ≫ D.left j i ≫ D.inclusion j := by
  apply Subtype.ext
  have H := D.glueData.toGlueData.glue_condition i j
  change (D.left i j).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι i =
    (D.transition i j).val ≫ (D.left j i).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι j
  simp only [Category.id_comp]
  exact H.symm


private theorem inclusion_range (i : D.index) : Set.range (D.inclusion i).val.hom.base =
    D.imageMap.val.hom.base ⁻¹' Set.range (D.incl i).val.hom.base := by
  have fac j : D.inclusion j ≫ D.imageMap = D.baseMap j := D.inclusion_over j
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(D.projection i).val.hom.base a,
      (congrArg (fun m : D.piece i ⟶ Y => m.val.hom.base a) (fac i)).symm⟩
  · obtain ⟨j,a,rfl⟩ := D.inclusion_covers x
    intro h
    have hit : (D.baseMap j).val.hom.base a ∈ Set.range (D.incl i).val.hom.base :=
      (congrArg (fun m : D.piece j ⟶ Y => m.val.hom.base a) (fac j)) ▸ h
    have hr : a ∈ Set.range (D.left j i).val.hom.base := by
      rw [(openPullback_properties (D.square j i)).2]
      exact hit
    obtain ⟨z,rfl⟩ := hr
    exact ⟨(D.transition j i ≫ D.left i j).val.hom.base z,
      (congrArg (fun m : D.pair j i ⟶ D.imageScheme => m.val.hom.base z) (D.glued_transition j i)).symm⟩


private theorem localPresentation (i : D.index) :
    IsPullback (D.inclusion i) (D.projection i) D.imageMap (D.incl i) :=
  isPullback_of_open_range (D.inclusion_over i) (D.inclusion_range i)

private theorem imageMap_closed : IsClosedImmersion D.imageMap := by
  apply IsClosedImmersion.of_targetOpenCover
  intro y
  obtain ⟨i,hit⟩ := D.covers y
  exact ⟨_,_,D.incl i,D.inclusion i,D.projection i,D.isOpen i,hit,D.localPresentation i,D.closed i⟩

private theorem sourceLift : ∃ l : X ⟶ D.imageScheme, l ≫ D.imageMap = f := by
  have : Mono D.imageMap := D.imageMap_closed.mono
  apply ExistsUnique.exists
  apply existsUnique_lift_of_affine_opens
  intro A j _
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    obtain ⟨l⟩ := emptyAffine_exists_hom (B := A) D.imageScheme
    exact ⟨l,emptyAffine_hom_ext _ _,fun _ _ => emptyAffine_hom_ext _ _⟩
  | inr _ =>
    obtain ⟨i,hit⟩ := D.covers ((j ≫ f).val.hom.base maximalPoint)
    obtain ⟨r,rr⟩ := affine_factors_open (j ≫ f) (D.incl i) hit
    obtain ⟨v,_,vr⟩ := (openBaseChange_isPullback f (D.incl i)).exists_lift j r rr.symm
    have eq : (v ≫ D.lift i ≫ D.inclusion i) ≫ D.imageMap = j ≫ f := by
      simp only [Category.assoc,D.inclusion_over,baseMap]
      rw [← Category.assoc (D.lift i),D.fac,← Category.assoc,vr,rr]
    exact ⟨_,eq,fun n hn => (cancel_mono D.imageMap).mp (hn.trans eq.symm)⟩

private theorem represents :
    ∃ l : X ⟶ D.imageScheme, IsSchematicImage f l D.imageMap ∧ InjectiveOnSections l := by
  obtain ⟨l,hl⟩ := D.sourceLift
  have hc := D.imageMap_closed
  have : Mono D.imageMap := hc.mono
  have over (i : D.index) : openBaseChangeFst f (D.incl i) ≫ l = D.lift i ≫ D.inclusion i := by
    apply (cancel_mono D.imageMap).mp
    rw [Category.assoc,hl,(openBaseChange_isPullback f (D.incl i)).w,Category.assoc,D.inclusion_over]
    change _ = D.lift i ≫ D.projection i ≫ D.incl i
    rw [← Category.assoc,D.fac]
  have dom := injectiveOnSections_of_open_cover l D.inclusion D.inclusion_covers
    (fun i => openBaseChangeFst f (D.incl i)) D.lift over D.dense
  have img := dom.isSchematicImage D.imageMap hc
  rw [hl] at img
  exact ⟨l,img,dom⟩

end ImageCover

/-- For a quasi-compact morphism, the affine kernel quotients glue to a
schematic image on the actual target. The map from the source to this closed
subscheme is injective on sections over every open. -/
theorem exists_schematicImage (f : X ⟶ Y) (hc : IsQuasiCompact f) :
    ∃ (Z : PointedMonoidScheme.{u}) (l : X ⟶ Z) (i : Z ⟶ Y),
      IsSchematicImage f l i ∧ InjectiveOnSections l := by
  choose A j hj x hx using exists_affineChart Y
  let H := fun y : Y.toSheafedSpace => openBaseChangeSnd f (j y)
  have compact (y : Y.toSheafedSpace) : IsQuasiCompactScheme (openBaseChange f (j y)) := by
    let sq := openBaseChange_isPullback f (j y)
    obtain ⟨ho,r⟩ := openPullback_properties sq
    change IsCompact Set.univ
    rw [ho.base_open.isEmbedding.isCompact_iff,Set.image_univ,r]
    exact hc _ (hj y).base_open.isOpen_range (isCompact_range_affine (j y))
  choose lift img dom using fun y => exists_schematicImage_affine_with_injective_sections (H y) (compact y)
  let D : ImageCover f := {
    index := Y.toSheafedSpace
    base := fun y => affine (A y)
    incl := j
    isOpen := hj
    covers := fun y => ⟨y,x y,hx y⟩
    piece := fun y => affine (Con.ker (globalCoefficientMap (H y))).Quotient
    projection := fun y => affineMap (congruenceQuotientMap (Con.ker (globalCoefficientMap (H y))))
    closed := fun y => (img y).closed
    lift := lift
    fac := fun y => (img y).fac
    dense := dom }
  obtain ⟨l,img',dom'⟩ := D.represents
  exact ⟨D.imageScheme,l,D.imageMap,img',dom'⟩

/-- Restricting a dominant closed factorization to any open gives a
schematic image on that open, compatibly with the original factorization. -/
theorem schematicImage_open_restriction {B C : PointedMonoidScheme.{u}}
    {l : X ⟶ Z} (hl : InjectiveOnSections l) {i : Z ⟶ Y} (hi : IsClosedImmersion i)
    {o : U ⟶ Y} [SheafedSpace.IsOpenImmersion o.val] {a : B ⟶ Z} {k : B ⟶ U}
    (outer : IsPullback a k i o) {b : C ⟶ X} {m : C ⟶ B} (inner : IsPullback b m l a) :
    IsSchematicImage (m ≫ k) m k := by
  have := (openPullback_properties outer).1
  exact (hl.restrict_open inner).isSchematicImage k (hi.baseChange outer)




end NagataVerification.PointedMonoidScheme
