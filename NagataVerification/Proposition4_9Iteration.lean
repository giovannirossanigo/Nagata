import NagataVerification.Lemma2_34
import NagataVerification.Proposition3_10

set_option linter.style.header false

/-! # Iteration of strict transforms in the canonical relative products -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits
universe u
variable {U X Y Z B T H : PointedMonoidScheme.{u}}

/-- Two successive strict transforms, written using the canonical fiber
products, give the strict transform for the composite modification. Its map
to the final base is the map of the second strict transform. -/
theorem IsStrictTransform.compose_canonical {g : X ⟶ Y} {p : Z ⟶ Y}
    {o : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ pullback g p}
    (h : IsStrictTransform (IsPullback.of_hasPullback g p) o j k)
    {q : B ⟶ Z} {u : U ⟶ Z} (hu : (j ≫ k) ≫ pullback.snd g p = u)
    {j' : U ⟶ H} {k' : H ⟶ pullback (k ≫ pullback.snd g p) q}
    (h' : IsStrictTransform (IsPullback.of_hasPullback _ _) u j' k') :
    ∃ k'' : H ⟶ pullback g (q ≫ p),
      IsStrictTransform (IsPullback.of_hasPullback g (q ≫ p)) o j' k'' ∧
      k'' ≫ pullback.snd _ _ = k' ≫ pullback.snd _ _ := by
  subst u
  let r := pullback.snd g p
  let e := pullbackRightPullbackFstIso r q k
  let e' := pullbackLeftPullbackSndIso g p q
  let d := e.inv ≫ pullback.snd k (pullback.fst r q) ≫ e'.hom
  have closed := h.image.closed.baseChange (IsPullback.of_hasPullback k (pullback.fst r q))
  have hd : IsClosedImmersion d := (isClosedImmersion_of_isIso e.inv).comp
    (closed.comp (isClosedImmersion_of_isIso e'.hom))
  have ds : d ≫ pullback.snd _ _ = pullback.snd (k ≫ r) q := by simp [d, e, e', r]
  have ks : (k' ≫ d) ≫ pullback.snd _ _ = k' ≫ pullback.snd _ _ := by
    rw [Category.assoc, ds]
  have base := h'.baseOver.paste_vert h.baseOver
  have hb : IsPullback ((j' ≫ (k' ≫ d)) ≫ pullback.snd _ _) (𝟙 _) (q ≫ p) o := by
    simpa only [Category.assoc, ds, Category.id_comp] using base
  have over : ((j' ≫ k' ≫ d) ≫ pullback.fst g (q ≫ p)) ≫ g = (𝟙 _) ≫ o := by
    rw [Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm.trans hb.w
  obtain ⟨l, hl, lid⟩ := h.sourceOver.exists_lift _ (𝟙 U) over
  rw [Category.comp_id] at lid
  rw [lid, Category.id_comp] at hl
  refine ⟨k' ≫ d, ⟨h.open_base, hl ▸ h.sourceOver, hb, ?_⟩, ks⟩
  simpa only [Category.assoc] using h'.image.comp_closed d hd

end NagataVerification.PointedMonoidScheme
