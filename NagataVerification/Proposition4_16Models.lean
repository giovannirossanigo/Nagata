import NagataVerification.Proposition4_9Chart
import NagataVerification.Definition2_27Geometry

set_option linter.style.header false

/-! # Extending boundary modifications from an open subscheme

A finite tower of blowups on a quasi-compact open subscheme extends to a
finite tower on a quasi-compact, quasi-separated ambient scheme. The tower
agrees with the original one by open base change and preserves the prescribed
smaller open.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
variable {X Y Z U : PointedMonoidScheme.{u}}

/-- Blowups defined by their terminal property commute with restriction to
an open subscheme for any finite affine presentations of the two ideals. -/
theorem exists_open_blowup_comparison {J : IdealSheaf Y} {I : IdealSheaf X}
    (E : AffineBlowupCover J) (i : X ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (D : AffineBlowupCover I) (ext : J.extend i = I) :
    ∃ j : D.blowup ⟶ E.blowup, IsPullback j D.blowupMap E.blowupMap i ∧
      SheafedSpace.IsOpenImmersion j.val := by
  let r := openBaseChangeFst E.blowupMap i
  let s := openBaseChangeSnd E.blowupMap i
  let pb := openBaseChange_isPullback E.blowupMap i
  have dv : (J.extend (D.blowupMap ≫ i)).IsInvertible := by
    rw [IdealSheaf.extend_comp, ext]
    exact D.blowup_invertible
  obtain ⟨j, hj, _⟩ := E.blowup_terminal _ _ dv
  have rv : (J.extend (r ≫ E.blowupMap)).IsInvertible := by
    rw [IdealSheaf.extend_comp]
    exact E.blowup_invertible.extend_open r
  have sv : (I.extend s).IsInvertible := by
    rw [← ext, ← IdealSheaf.extend_comp, ← pb.w]
    exact rv
  obtain ⟨c, cs, _⟩ := D.blowup_terminal _ _ sv
  have cj : c ≫ j = r := by
    apply (E.blowup_terminal _ _ rv).unique
    · rw [Category.assoc, hj, ← Category.assoc, cs]
      exact pb.w.symm
    · rfl
  let d := pb.lift j D.blowupMap hj
  have dr : d ≫ r = j := pb.lift_fst _ _ _
  have ds : d ≫ s = D.blowupMap := pb.lift_snd _ _ _
  have dc : d ≫ c = 𝟙 _ := by
    apply (D.blowup_terminal _ _ D.blowup_invertible).unique
    · rw [Category.assoc, cs, ds]
    · exact Category.id_comp _
  have cd : c ≫ d = 𝟙 _ := by
    apply pb.hom_ext
    · rw [Category.assoc, dr, cj, Category.id_comp]
    · rw [Category.assoc, ds, cs, Category.id_comp]
  let e : D.blowup ≅ openBaseChange E.blowupMap i := ⟨d, c, dc, cd⟩
  have h : IsPullback j D.blowupMap E.blowupMap i := by
    apply IsPullback.of_iso_pullback ⟨hj⟩ (e ≪≫ pb.isoPullback)
    · simpa only [Iso.trans_hom, Category.assoc, pb.isoPullback_hom_fst] using dr
    · simpa only [Iso.trans_hom, Category.assoc, pb.isoPullback_hom_snd] using ds
  exact ⟨j, h, (openPullback_properties h).1⟩

/-- A finite tower on a quasi-compact open extends to the whole scheme, keeping
a specified quasi-compact open fixed even where it extends outside this chart. -/
theorem IsModificationPreserving.exists_extension_from_open
    (i : X ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (cX : IsQuasiCompactScheme X) (cY : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) {r : Z ⟶ X}
    (hr : IsModificationPreserving ((Opens.map i.val.hom.base).obj W) r) :
    ∃ (B : PointedMonoidScheme.{u}) (p : B ⟶ Y) (j : Z ⟶ B),
      IsModificationPreserving W p ∧ IsPullback j r p i ∧ SheafedSpace.IsOpenImmersion j.val := by
  induction hr with
  | id => exact ⟨Y, 𝟙 _, i, .id, IsPullback.id_vert i, hi⟩
  | @iso A T r prev e ih =>
    obtain ⟨B, p, j, hp, sq, _⟩ := ih
    have above : IsPullback (e.hom ≫ j) e.hom (𝟙 B) j :=
      IsPullback.of_vert_isIso ⟨by simp⟩
    have h : IsPullback (e.hom ≫ j) (e.hom ≫ r) p i := by
      simpa only [Category.id_comp] using above.paste_vert sq
    exact ⟨B, p, e.hom ≫ j, hp, h, (openPullback_properties h).1⟩
  | @blowup A r prev J D fin unit ih =>
    obtain ⟨B, p, j, hp, sq, oj⟩ := ih
    have cp := hp.proper_and_isoOver.1
    have cB : IsQuasiCompactScheme B := cp.2.1.2.source cY
    have qsB : IsQuasiSeparatedScheme B := cp.1.isQuasiSeparated.source qs
    have cA : IsQuasiCompactScheme A := prev.proper_and_isoOver.1.2.1.2.source cX
    let V := (Opens.map p.val.hom.base).obj W
    have cV : IsCompact V.carrier := cp.2.1.2 _ W.isOpen cw
    have finJ : J.HasFiniteAffinePresentations := by
      intro z
      obtain ⟨k, hit⟩ := D.covers z
      exact ⟨_, D.incl k, D.generators k, D.isOpen k, hit, fin k, D.presents k⟩
    have hu : (Opens.map j.val.hom.base).obj V ≤ J.unitLocus := by
      intro z hz
      apply unit
      change (r ≫ i).val.hom.base z ∈ W
      change (j ≫ p).val.hom.base z ∈ W at hz
      rwa [← sq.w]
    obtain ⟨I, finI, onA, onV⟩ := exists_extended_open_center cB qsB V cV j cA J finJ hu
    obtain ⟨E, finE, _, _⟩ := exists_blowup_of_finite_affine_presentations I finI
    obtain ⟨k, above, ok⟩ := exists_open_blowup_comparison E j D onA
    exact ⟨_, E.blowupMap ≫ p, k, hp.blowup E finE onV, above.paste_vert sq, ok⟩

end NagataVerification.PointedMonoidScheme
