import NagataVerification.Lemma4_14
import NagataVerification.Construction2_30Gluing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! # Restriction and base change of Rees blowups in Lemma 4.14 -/

namespace NagataVerification.AffineBlowupCover

open PointedMonoidScheme PointedMonoidScheme.IdealSheaf CategoryTheory Limits AlgebraicGeometry
universe u
variable {Y Z : PointedMonoidScheme.{u}}

/-- A chosen affine presentation of the ideal gives the actual restriction of
its global blowup, independently of the atlas used to construct the blowup. -/
theorem exists_isPullback_affinePresentation {J : IdealSheaf Y} (D : AffineBlowupCover J)
    {A : Type u} [CommMonoidWithZero A] (o : affine A ⟶ Y)
    [SheafedSpace.IsOpenImmersion o.val] (S : Set A) (present : J.extend o = affineGenerated S) :
    ∃ v : affineBaseBlowup S ⟶ D.blowup,
      IsPullback v (affineBaseBlowupMap S) D.blowupMap o := by
  let p := D.blowupMap
  let q := affineBaseBlowupMap S
  let r := openBaseChangeFst p o
  let s := openBaseChangeSnd p o
  have pb : IsPullback r s p o := openBaseChange_isPullback p o
  have hq : (J.extend (q ≫ o)).IsInvertible := by
    rw [extend_comp, present]
    exact (affineBaseBlowup_terminal S).1
  obtain ⟨v, hv, _⟩ := D.blowup_terminal _ _ hq
  let a := pb.lift v q hv
  have ar : a ≫ r = v := pb.lift_fst _ _ _
  have as' : a ≫ s = q := pb.lift_snd _ _ _
  have hr : (J.extend (r ≫ p)).IsInvertible := by
    rw [extend_comp]
    exact D.blowup_invertible.extend_open r
  have hs : ((affineGenerated S).extend s).IsInvertible := by
    rw [← present, ← extend_comp, ← pb.w]
    exact hr
  obtain ⟨b, hb, _⟩ := (affineBaseBlowup_terminal S).2 _ _ hs
  have bv : b ≫ v = r := (D.blowup_terminal _ _ hr).unique
    (by rw [Category.assoc, hv, ← Category.assoc, hb, ← pb.w]) rfl
  have ab : a ≫ b = 𝟙 _ :=
    ((affineBaseBlowup_terminal S).2 _ _ (affineBaseBlowup_terminal S).1).unique
    (by rw [Category.assoc, hb, as']) (Category.id_comp _)
  refine ⟨v, IsPullback.of_isLimit' ⟨hv⟩ ?_⟩
  apply PullbackCone.isLimitAux'
  intro c
  let h := pb.lift c.fst c.snd c.condition
  have h₁ : h ≫ r = c.fst := pb.lift_fst _ _ _
  have h₂ : h ≫ s = c.snd := pb.lift_snd _ _ _
  refine ⟨h ≫ b, (Category.assoc h b v).trans ((congrArg (h ≫ ·) bv).trans h₁),
    (Category.assoc h b q).trans ((congrArg (h ≫ ·) hb).trans h₂), ?_⟩
  intro m em₁ em₂
  have ma : m ≫ a = h := pb.hom_ext
    ((Category.assoc m a r).trans ((congrArg (m ≫ ·) ar).trans (em₁.trans h₁.symm)))
    ((Category.assoc m a s).trans ((congrArg (m ≫ ·) as').trans (em₂.trans h₂.symm)))
  change m = h ≫ b
  exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) ab.symm).trans
    ((Category.assoc m a b).symm.trans (congrArg (· ≫ b) ma)))


/-- The blowup of an extended ideal embeds as a closed subscheme of the
base-changed blowup, over an arbitrary morphism of pointed monoid schemes. -/
theorem isClosedImmersion_lift_baseChange {I : IdealSheaf Z}
    (D : AffineBlowupCover I) (g : Y ⟶ Z) (E : AffineBlowupCover (I.extend g))
    (v : E.blowup ⟶ D.blowup) (hv : E.blowupMap ≫ g = v ≫ D.blowupMap) :
    IsClosedImmersion (pullback.lift E.blowupMap v hv) := by
  let sq := IsPullback.of_hasPullback g D.blowupMap
  let l := pullback.lift E.blowupMap v hv
  have lf : l ≫ pullback.fst _ _ = E.blowupMap := pullback.lift_fst _ _ _
  have ls : l ≫ pullback.snd _ _ = v := pullback.lift_snd _ _ _
  apply IsClosedImmersion.of_targetOpenCover (f := l)
  intro z
  let y := (pullback.fst g D.blowupMap).val.hom.base z
  obtain ⟨j, hit⟩ := D.covers (g.val.hom.base y)
  let o := D.incl j
  let S := D.generators j
  have ho : SheafedSpace.IsOpenImmersion o.val := D.isOpen j
  obtain ⟨B, i, hi, yi, sub⟩ := exists_affine_in_open Y _
    (ho.base_open.isOpen_range.preimage g.val.hom.base.hom.continuous) y hit
  obtain ⟨r, hr⟩ := factor_through_open o (i ≫ g)
    (by rintro _ ⟨x, rfl⟩; exact sub ⟨x, rfl⟩)
  let k := PointedMonoidSpectrum.coordinateMap r.val
  have kr : affineMap k = r :=
    Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap _ r.property)
  have ko : affineMap k ≫ o = i ≫ g := (congrArg (· ≫ o) kr).trans hr
  have present : (I.extend g).extend i = affineGenerated (k '' S) := by
    rw [← extend_comp, ← ko, extend_comp, D.presents j, affineGenerated_extend]
  obtain ⟨jE, eSq⟩ := E.exists_isPullback_affinePresentation i (k '' S) present
  let f := affineBaseBlowupMap S
  let f' := affineBaseBlowupMap (k '' S)
  let d := affineBaseBlowupMapOfImage S k
  let q := IsPullback.of_hasPullback (affineMap k) f
  let u := pullback.fst (affineMap k) f
  let t := pullback.snd (affineMap k) f
  let d' := pullback.lift f' d (affineBaseBlowupMapOfImage_over S k).symm
  have du : d' ≫ u = f' := pullback.lift_fst _ _ _
  have dt : d' ≫ t = d := pullback.lift_snd _ _ _
  have outer : IsPullback (t ≫ D.inclusion j) u D.blowupMap (i ≫ g) := by
    rw [← ko]
    exact q.flip.paste_horiz (D.isPullback j)
  have w : (u ≫ i) ≫ g = (t ≫ D.inclusion j) ≫ D.blowupMap :=
    (Category.assoc u i g).trans outer.w.symm
  let m := sq.lift (u ≫ i) (t ≫ D.inclusion j) w
  have mf : m ≫ pullback.fst _ _ = u ≫ i := sq.lift_fst _ _ _
  have ms : m ≫ pullback.snd _ _ = t ≫ D.inclusion j := sq.lift_snd _ _ _
  have mSq : IsPullback m u (pullback.fst _ _) i :=
    (ms ▸ outer : IsPullback (m ≫ pullback.snd _ _) u D.blowupMap (i ≫ g)).of_right mf sq.flip
  obtain ⟨hm, rm⟩ := openPullback_properties mSq
  have jEv : jE ≫ v = d ≫ D.inclusion j := by
    have h : (I.extend (f' ≫ i ≫ g)).IsInvertible := by
      rw [← Category.assoc, extend_comp, extend_comp, present]
      exact (affineBaseBlowup_terminal (k '' S)).1
    apply (D.blowup_terminal _ _ h).unique
    · rw [Category.assoc, ← hv, ← Category.assoc, eSq.w, Category.assoc]
    · rw [Category.assoc, (D.isPullback j).w, ← Category.assoc,
        affineBaseBlowupMapOfImage_over, Category.assoc, ko]
  have comm : jE ≫ l = d' ≫ m := sq.hom_ext
    (by rw [Category.assoc, lf, Category.assoc, mf, ← Category.assoc, du, eSq.w])
    (by rw [Category.assoc, ls, Category.assoc, ms, ← Category.assoc, dt, jEv])
  have localSq : IsPullback jE d' l m :=
    ((du ▸ lf ▸ eSq : IsPullback jE (d' ≫ u) (l ≫ pullback.fst _ _) i)).of_bot comm mSq
  exact ⟨_, _, m, jE, d', hm, rm.symm ▸ yi, localSq,
    affineBaseBlowup_isClosedImmersion_baseChange k S⟩

end NagataVerification.AffineBlowupCover
