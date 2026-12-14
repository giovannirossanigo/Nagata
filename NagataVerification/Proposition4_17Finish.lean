import NagataVerification.Proposition4_17Valuations
import NagataVerification.Proposition4_17
import NagataVerification.Lemma4_13
import NagataVerification.Proposition4_16Gluing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {S U X Y Z H : PointedMonoidScheme.{u}}

/-- The separated gluing of the properly modified neighborhoods is a
compactification of the original scheme. -/
theorem PreparedBinaryCompactification.compactification_of_separated_gluing
    {f : X ⟶ S} (D : PreparedBinaryCompactification f)
    (G : SeparatedGluing D.left.gluedMap D.right.gluedMap D.left.sourceInclusion D.right.sourceInclusion)
    (ft : OfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    : HasCompactification f := by
  have hl : SheafedSpace.IsOpenImmersion G.leftLift.val := (openPullback_properties G.leftSquare).1
  have hO := G.leftOpenImmersion
  let j := G.leftLift ≫ G.leftOpen
  have ho : SheafedSpace.IsOpenImmersion j.val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (G.leftLift.val ≫ G.leftOpen.val))
  have lm : G.leftLift ≫ G.left = D.left.sourceInclusion := by
    simpa only [Category.id_comp] using G.leftSquare.w
  have rm : G.rightLift ≫ G.right = D.right.sourceInclusion := by
    simpa only [Category.id_comp] using G.rightSquare.w
  have fac : j ≫ G.map = f := by
    rw [show j = G.leftLift ≫ G.leftOpen from rfl, Category.assoc, G.left_over,
      ← Category.assoc, lm, D.left.sourceInclusion_over]
  have restricted : HasValuativeExistenceOn G.map G.commonOpen := by
    intro R K _ _ e he s eta hit w
    have hit' : eta.val.hom.base maximalPoint ∈ Set.range j.val.hom.base := G.commonOpen_eq ▸ hit
    obtain ⟨x, hx⟩ := affine_factors_open eta j hit'
    have square : x ≫ f = affineMap e ≫ s := by rw [← fac, ← Category.assoc, hx, w]
    rcases D.exists_valuative_lift_in_gluing e he s x square with ⟨l, ls, lg⟩ | ⟨l, ls, lg⟩
    · obtain ⟨k, ks, kg⟩ := valuative_lift_through_proper_model D.left.gluedMap
        D.left.sourceInclusion G.left G.leftModification.proper_and_isoOver.1
        G.leftLift lm G.leftOpen G.map G.left_over e he s x l ls lg
      exact ⟨k, ks, kg.trans hx⟩
    · obtain ⟨k, ks, kg⟩ := valuative_lift_through_proper_model D.right.gluedMap
        D.right.sourceInclusion G.right G.rightModification.proper_and_isoOver.1
        G.rightLift rm G.rightOpen G.map G.right_over e he s x l ls lg
      exact ⟨k, ks, kg.trans ((congrArg (x ≫ ·) G.agree.symm).trans hx)⟩
  have proper := (isProper_iff_valuativeExistenceOn G.map G.separated G.finiteType
    c qs G.commonOpen G.boundary).mpr restricted
  have cX := ft.2.source c
  have cj := (G.separated.isQuasiSeparated.source qs).isQuasiCompact_open j
    (by simpa only [Set.image_univ] using cX.image j.val.hom.base.hom.continuous)
  exact ⟨G.glued, j, G.map, ho, cj, proper, fac⟩

/-- Once the disjoint neighborhoods and the closed comparison model
are available, the binary compactification follows. Both pushouts, the
separated gluing of the modified pushouts, and its properness are constructed. -/
theorem PreparedBinaryCompactification.hasCompactification {f : X ⟶ S}
    (D : PreparedBinaryCompactification f) (sep : IsSeparated f) (ft : OfFiniteType f)
    (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) : HasCompactification f := by
  obtain ⟨G⟩ := exists_separated_gluing D.left.gluedMap D.right.gluedMap
    (D.left.gluedMap_isSeparated sep D.left_closed) (D.left.gluedMap_ofFiniteType qs ft D.left_compact)
    (D.right.gluedMap_isSeparated sep D.right_closed) (D.right.gluedMap_ofFiniteType qs ft D.right_compact)
    c qs D.left.sourceInclusion D.right.sourceInclusion (ft.2.source c)
    (D.left.sourceInclusion_over.trans D.right.sourceInclusion_over.symm)
  exact D.compactification_of_separated_gluing G ft c qs

end NagataVerification.PointedMonoidScheme
