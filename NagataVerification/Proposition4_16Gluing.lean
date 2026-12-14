import NagataVerification.Lemma4_14Towers
import NagataVerification.Proposition4_16Models
import NagataVerification.Proposition4_9
import NagataVerification.Corollary4_10
import NagataVerification.Proposition4_17Overlap

set_option linter.style.header false

/-! # Proposition 4.16 — separated gluing with a cancellable boundary

The overlap is the common schematic-image refinement of the two open strict
transforms. Its map to the relative product is a closed immersion. This gives
separatedness directly on the diagonal charts of the gluing.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
variable {S U X Y Z H : PointedMonoidScheme.{u}}

private abbrev openRange (a : U ⟶ X) (ha : SheafedSpace.IsOpenImmersion a.val) :
    Opens X.toSheafedSpace := ⟨Set.range a.val.hom.base, ha.base_open.isOpen_range⟩

private theorem compact_range_of_source (u : U ⟶ X) (c : IsQuasiCompactScheme U) :
    IsCompact (Set.range u.val.hom.base) := by
  simpa only [Set.image_univ] using c.image u.val.hom.base.hom.continuous

/-- The modifications, open immersions, and compatible maps over the base in
the separated gluing. The common open is the precise range of either lift. -/
structure SeparatedGluing (f : X ⟶ S) (g : Y ⟶ S) (a : U ⟶ X) (b : U ⟶ Y)
    [ha : SheafedSpace.IsOpenImmersion a.val] [hb : SheafedSpace.IsOpenImmersion b.val] where
  leftModel : PointedMonoidScheme.{u}
  rightModel : PointedMonoidScheme.{u}
  glued : PointedMonoidScheme.{u}
  left : leftModel ⟶ X
  right : rightModel ⟶ Y
  leftModification : IsModificationPreserving ⟨Set.range a.val.hom.base, ha.base_open.isOpen_range⟩ left
  rightModification : IsModificationPreserving ⟨Set.range b.val.hom.base, hb.base_open.isOpen_range⟩ right
  leftOpen : leftModel ⟶ glued
  rightOpen : rightModel ⟶ glued
  leftOpenImmersion : SheafedSpace.IsOpenImmersion leftOpen.val
  rightOpenImmersion : SheafedSpace.IsOpenImmersion rightOpen.val
  cover : ∀ x : glued.toSheafedSpace, x ∈ Set.range leftOpen.val.hom.base ∨ x ∈ Set.range rightOpen.val.hom.base
  leftLift : U ⟶ leftModel
  rightLift : U ⟶ rightModel
  leftSquare : IsPullback leftLift (𝟙 _) left a
  rightSquare : IsPullback rightLift (𝟙 _) right b
  agree : leftLift ≫ leftOpen = rightLift ≫ rightOpen
  map : glued ⟶ S
  left_over : leftOpen ≫ map = left ≫ f
  right_over : rightOpen ≫ map = right ≫ g
  separated : IsSeparated map
  finiteType : OfFiniteType map
  commonOpen : Opens glued.toSheafedSpace
  commonOpen_eq : commonOpen.carrier = Set.range (leftLift ≫ leftOpen).val.hom.base
  boundary : HasCancellableBoundary glued commonOpen

private structure Transform (g : X ⟶ Y) (W : Opens Y.toSheafedSpace) (V : Opens X.toSheafedSpace) where
  ambient : PointedMonoidScheme.{u}
  p : ambient ⟶ Y
  source : PointedMonoidScheme.{u}
  i : source ⟶ pullback g p
  closed : IsClosedImmersion i
  ambientTower : IsModificationPreserving W p
  sourceTower : IsModificationPreserving V (i ≫ pullback.fst g p)
  inclusion_open : SheafedSpace.IsOpenImmersion (i ≫ pullback.snd g p).val
  boundary : HasCancellableBoundary ambient ((Opens.map p.val.hom.base).obj W)
  preimage : (Opens.map g.val.hom.base).obj W = V

private theorem exists_transform (g : X ⟶ Y) (a : U ⟶ Y) [ha : SheafedSpace.IsOpenImmersion a.val]
    (u : U ⟶ X) [hu : SheafedSpace.IsOpenImmersion u.val] (sq : IsPullback u (𝟙 _) g a)
    (dense : InjectiveOnSections u) (sep : IsSeparated g) (ft : OfFiniteType g)
    (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y) (cU : IsQuasiCompactScheme U) :
    Nonempty (Transform g (openRange a ha) (openRange u hu)) := by
  obtain ⟨B, p, T, j, i, hp, boundary, st, oi⟩ :=
    exists_open_strictTransform_modification_of_open g sep ft qc qs a cU u sq
  have pre : (Opens.map g.val.hom.base).obj (openRange a ha) = openRange u hu :=
    SetLike.coe_injective (openPullback_properties sq).2.symm
  have qa := qs.isQuasiCompact_open a (compact_range_of_source a cU)
  have tower := st.isModificationPreserving hp u sq dense (qa.baseChange sq.flip) (fun _ h => h)
  exact ⟨⟨B, p, T, i, st.image.closed, hp, pre ▸ tower, oi, boundary, pre⟩⟩

private structure Refined {W : Opens Y.toSheafedSpace} {V : Opens X.toSheafedSpace}
    {g : X ⟶ Y} (M : Transform g W V) (h : H ⟶ M.source) where
  model : PointedMonoidScheme.{u}
  p : model ⟶ M.ambient
  j : H ⟶ model
  tower : IsModificationPreserving ((Opens.map M.p.val.hom.base).obj W) p
  square : IsPullback j h p (M.i ≫ pullback.snd _ _)
  isOpen : SheafedSpace.IsOpenImmersion j.val

private theorem exists_refined {g : X ⟶ Y} {W : Opens Y.toSheafedSpace} {V : Opens X.toSheafedSpace}
    (M : Transform g W V) (h : H ⟶ M.source)
    (tower : IsModificationPreserving ((Opens.map (M.i ≫ pullback.fst _ _).val.hom.base).obj V) h)
    (cX : IsQuasiCompactScheme X) (cY : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (cw : IsCompact W.carrier) : Nonempty (Refined M h) := by
  let j := M.i ≫ pullback.snd g M.p
  let s := M.i ≫ pullback.fst g M.p
  let A := (Opens.map M.p.val.hom.base).obj W
  have eq : j ≫ M.p = s ≫ g := by simp only [j, s, Category.assoc, pullback.condition]
  have pre : (Opens.map j.val.hom.base).obj A = (Opens.map s.val.hom.base).obj V := by
    calc _ = (Opens.map s.val.hom.base).obj ((Opens.map g.val.hom.base).obj W) :=
            SetLike.coe_injective (congrArg (fun m : M.source ⟶ Y => m.val.hom.base ⁻¹' W.carrier) eq)
      _ = _ := congrArg (fun O => (Opens.map s.val.hom.base).obj O) M.preimage
  have oj : SheafedSpace.IsOpenImmersion j.val := M.inclusion_open
  have ambientProper := M.ambientTower.proper_and_isoOver.1
  have sourceProper := M.sourceTower.proper_and_isoOver.1
  obtain ⟨B, p, k, hp, sk, ok⟩ := IsModificationPreserving.exists_extension_from_open j
    (sourceProper.2.1.2.source cX) (ambientProper.2.1.2.source cY)
    (ambientProper.1.isQuasiSeparated.source qs) A (ambientProper.2.1.2 _ W.isOpen cw) (pre ▸ tower)
  exact ⟨⟨B, p, k, hp, sk, ok⟩⟩

private theorem square_of_lift {p : Z ⟶ Y} {W : Opens Y.toSheafedSpace} (hp : IsIsoOver p W)
    {a : U ⟶ Y} (sub : Set.range a.val.hom.base ⊆ W) (l : U ⟶ Z) (fac : l ≫ p = a) :
    IsPullback l (𝟙 _) p a := by
  obtain ⟨j, sj⟩ := hp
  obtain ⟨b, hb⟩ := factor_through_open (Y.ofRestrict W) a
    (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, sub ⟨x, rfl⟩⟩, rfl⟩)
  have sq : IsPullback (b ≫ j) (𝟙 U) p a := by
    simpa only [hb] using (IsPullback.id_vert b).paste_horiz sj
  obtain ⟨r, rj, ri⟩ := sq.exists_lift l (𝟙 U) (fac.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at ri
  rw [ri, Category.id_comp] at rj
  exact rj ▸ sq

private theorem refined_square {g : X ⟶ Y} {a : U ⟶ Y} [ha : SheafedSpace.IsOpenImmersion a.val]
    {V : Opens X.toSheafedSpace} (M : Transform g (openRange a ha) V)
    {h : H ⟶ M.source} (R : Refined M h) (d : U ⟶ H) (u : U ⟶ X)
    (fac : d ≫ h ≫ M.i ≫ pullback.fst g M.p = u) (ug : u ≫ g = a) :
    IsPullback (d ≫ R.j) (𝟙 _) (R.p ≫ M.p) a := by
  apply square_of_lift (M.ambientTower.comp R.tower).proper_and_isoOver.2 (fun _ hy => hy)
  calc (d ≫ R.j) ≫ R.p ≫ M.p = d ≫ (R.j ≫ R.p) ≫ M.p := by simp only [Category.assoc]
    _ = d ≫ h ≫ M.i ≫ pullback.snd g M.p ≫ M.p := by rw [R.square.w]; simp only [Category.assoc]
    _ = (d ≫ h ≫ M.i ≫ pullback.fst g M.p) ≫ g := by simp only [Category.assoc, pullback.condition]
    _ = a := by rw [fac, ug]

private theorem refined_boundary {g : X ⟶ Y} {a : U ⟶ Y} [ha : SheafedSpace.IsOpenImmersion a.val]
    {V : Opens X.toSheafedSpace} (M : Transform g (openRange a ha) V)
    {h : H ⟶ M.source} (R : Refined M h) (l : U ⟶ R.model)
    (sq : IsPullback l (𝟙 _) (R.p ≫ M.p) a) :
    HasCancellableBoundary R.model (openRange l (openPullback_properties sq).1) := by
  have eq : openRange l (openPullback_properties sq).1 =
      (Opens.map R.p.val.hom.base).obj ((Opens.map M.p.val.hom.base).obj (openRange a ha)) :=
    SetLike.coe_injective (openPullback_properties sq).2
  rw [eq]
  exact R.tower.hasCancellableBoundary M.boundary

private theorem new_closed_overlap {A B P Q : PointedMonoidScheme.{u}}
    (f : P ⟶ S) (g : Q ⟶ S) (p : A ⟶ P) (q : B ⟶ Q)
    (a : H ⟶ A) (b : H ⟶ B) (sA : IsSeparated (p ≫ f)) (sB : IsSeparated (q ≫ g))
    (old : H ⟶ pullback f g) (h : IsClosedImmersion old)
    (left : a ≫ p = old ≫ pullback.fst _ _) (right : b ≫ q = old ≫ pullback.snd _ _) :
    ∃ fac : a ≫ p ≫ f = b ≫ q ≫ g, IsClosedImmersion (pullback.lift a b fac) := by
  have fac : a ≫ p ≫ f = b ≫ q ≫ g := by
    rw [← Category.assoc, left, Category.assoc, pullback.condition, ← Category.assoc, ← right,
      Category.assoc]
  let d := pullback.fst (p ≫ f) (q ≫ g)
  let e := pullback.snd (p ≫ f) (q ≫ g)
  let w := pullback.lift (d ≫ p) (e ≫ q)
    (by simpa only [Category.assoc] using (pullback.condition (f := p ≫ f) (g := q ≫ g)))
  let t := pullback.lift a b fac
  have eq : t ≫ w = old := by
    apply pullback.hom_ext
    · simpa only [t, w, d, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using left
    · simpa only [t, w, e, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc] using right
  have over : w ≫ pullback.snd f g ≫ g = e ≫ q ≫ g := by
    simp only [w, pullback.lift_snd_assoc, Category.assoc]
  exact ⟨fac, closed_mixed_graph_after_refinement (p ≫ f) (q ≫ g) sA sB _ w over t (eq ▸ h)⟩

private theorem closed_lift_congr {A B : PointedMonoidScheme.{u}}
    (a : H ⟶ A) (b : H ⟶ B) {f f' : A ⟶ S} {g g' : B ⟶ S}
    (hf : f = f') (hg : g = g') (w : a ≫ f = b ≫ g) (w' : a ≫ f' = b ≫ g')
    (h : IsClosedImmersion (pullback.lift a b w)) : IsClosedImmersion (pullback.lift a b w') := by
  subst f'
  subst g'
  exact h

/-- Proposition 4.16. The modifications admit a separated finite-type gluing
which agrees on the original open and has cancellable boundary there. -/
theorem exists_separated_gluing (f : X ⟶ S) (g : Y ⟶ S) (sf : IsSeparated f) (ft : OfFiniteType f)
    (sg : IsSeparated g) (gt : OfFiniteType g) (cS : IsQuasiCompactScheme S)
    (qs : IsQuasiSeparatedScheme S) (a : U ⟶ X) (b : U ⟶ Y)
    [ha : SheafedSpace.IsOpenImmersion a.val] [hb : SheafedSpace.IsOpenImmersion b.val]
    (cU : IsQuasiCompactScheme U) (over : a ≫ f = b ≫ g) : Nonempty (SeparatedGluing f g a b) := by
  let A := openRange a ha
  let B := openRange b hb
  have ca : IsCompact A.carrier := compact_range_of_source a cU
  have cb : IsCompact B.carrier := compact_range_of_source b cU
  have cX := ft.2.source cS
  have cY := gt.2.source cS
  have qsX := sf.isQuasiSeparated.source qs
  have qsY := sg.isQuasiSeparated.source qs
  obtain ⟨C, u, z, im, du, sx, tx, sy, ty, ux, uy⟩ :=
    exists_common_graph_closure f g sf ft sg gt a b (qsY.isQuasiCompact_open b cb) over
  have ou : SheafedSpace.IsOpenImmersion u.val := du.1
  let V := openRange u ou
  let x := z ≫ pullback.fst f g
  let y := z ≫ pullback.snd f g
  have cC := tx.2.source cX
  obtain ⟨L⟩ := exists_transform x a u ux du.2 sx tx cX qsX cU
  obtain ⟨R⟩ := exists_transform y b u uy du.2 sy ty cY qsY cU
  let m := L.i ≫ pullback.fst x L.p
  let n := R.i ≫ pullback.fst y R.p
  obtain ⟨e, eu⟩ := exists_open_iso_of_range u V rfl
  have invu : e.inv ≫ u = C.ofRestrict V := by rw [← eu]; simp
  have denseV : InjectiveOnSections (C.ofRestrict V) :=
    invu ▸ (injectiveOnSections_of_isIso e.inv).comp du.2
  have qcV : IsQuasiCompact (C.ofRestrict V) :=
    invu ▸ (isClosedImmersion_of_isIso e.inv).isQuasiCompact.comp
      ((qsX.isQuasiCompact_open a ca).baseChange ux.flip)
  obtain ⟨H, j, i, image, _, sj, leftTower, rightTower⟩ :=
    exists_common_schematicImage_modification denseV qcV L.sourceTower R.sourceTower
  let hL := i ≫ pullback.fst m n
  let hR := i ≫ pullback.snd m n
  let d := e.hom ≫ j
  have hm : d ≫ hL ≫ m = u := by
    have v : j ≫ hL ≫ m = C.ofRestrict V := by
      simpa only [Category.id_comp] using sj.w
    change (e.hom ≫ j) ≫ hL ≫ m = u
    rw [Category.assoc, v, eu]
  have hn : d ≫ hR ≫ n = u := by
    simpa only [hL, hR, Category.assoc, pullback.condition] using hm
  obtain ⟨L'⟩ := exists_refined L hL leftTower cC cX qsX ca
  obtain ⟨R'⟩ := exists_refined R hR rightTower cC cY qsY cb
  have ol : SheafedSpace.IsOpenImmersion L'.j.val := L'.isOpen
  have or' : SheafedSpace.IsOpenImmersion R'.j.val := R'.isOpen
  let p := L'.p ≫ L.p
  let q := R'.p ≫ R.p
  have hp := L.ambientTower.comp L'.tower
  have hq := R.ambientTower.comp R'.tower
  have pp := hp.proper_and_isoOver.1
  have pq := hq.proper_and_isoOver.1
  let l := d ≫ L'.j
  let r := d ≫ R'.j
  have sl : IsPullback l (𝟙 _) p a :=
    refined_square L L' d u hm (by simpa only [Category.id_comp] using ux.w)
  have sr : IsPullback r (𝟙 _) q b :=
    refined_square R R' d u hn (by simpa only [Category.id_comp] using uy.w)
  have oL : SheafedSpace.IsOpenImmersion l.val := (openPullback_properties sl).1
  have oR : SheafedSpace.IsOpenImmersion r.val := (openPullback_properties sr).1
  have boundL := refined_boundary L L' l sl
  have boundR := refined_boundary R R' r sr
  obtain ⟨old, closed, lold, rold⟩ := closed_mixed_graph_of_common_schematic_image f g L.p R.p z
    im.closed L.i R.i L.closed R.closed i j image
  have ea : L'.j ≫ L'.p = old ≫ pullback.fst _ _ := L'.square.w.trans (by
    simpa only [hL, Category.assoc] using lold.symm)
  have eb : R'.j ≫ R'.p = old ≫ pullback.snd _ _ := R'.square.w.trans (by
    simpa only [hR, Category.assoc] using rold.symm)
  have sL : IsSeparated (p ≫ f) := pp.1.comp sf
  have sR : IsSeparated (q ≫ g) := pq.1.comp sg
  obtain ⟨w, hw⟩ := new_closed_overlap (L.p ≫ f) (R.p ≫ g) L'.p R'.p L'.j R'.j
    (by simpa only [p, Category.assoc] using sL) (by simpa only [q, Category.assoc] using sR)
    old closed ea eb
  have eq : L'.j ≫ p ≫ f = R'.j ≫ q ≫ g := by simpa only [p, q, Category.assoc] using w
  let k := pullback.lift L'.j R'.j eq
  have hk : IsClosedImmersion k := closed_lift_congr L'.j R'.j (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm w eq hw
  let W := BinaryOpenGluing.scheme L'.j R'.j
  let il := BinaryOpenGluing.inl L'.j R'.j
  let ir := BinaryOpenGluing.inr L'.j R'.j
  let t := BinaryOpenGluing.desc L'.j R'.j (p ≫ f) (q ≫ g) eq
  have agree : l ≫ il = r ≫ ir := by
    simpa only [l, r, Category.assoc] using congrArg (d ≫ ·) (BinaryOpenGluing.overlap L'.j R'.j).w
  refine ⟨{
    leftModel := L'.model, rightModel := R'.model, glued := W,
    left := p, right := q, leftModification := hp, rightModification := hq,
    leftOpen := il, rightOpen := ir, leftOpenImmersion := inferInstance, rightOpenImmersion := inferInstance,
    cover := BinaryOpenGluing.cover L'.j R'.j,
    leftLift := l, rightLift := r, leftSquare := sl, rightSquare := sr, agree := agree,
    map := t,
    left_over := BinaryOpenGluing.inl_desc _ _ _ _ _, right_over := BinaryOpenGluing.inr_desc _ _ _ _ _,
    separated := BinaryOpenGluing.isSeparated_desc _ _ _ _ eq sL sR k hk
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    finiteType := BinaryOpenGluing.ofFiniteType_desc _ _ _ _ eq (pp.2.1.comp ft) (pq.2.1.comp gt),
    commonOpen := _, commonOpen_eq := rfl,
    boundary := BinaryOpenGluing.hasCancellableBoundary_common_open L'.j R'.j l r agree boundL boundR
  }⟩

end NagataVerification.PointedMonoidScheme
