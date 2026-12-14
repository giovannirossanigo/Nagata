import NagataVerification.Proposition4_16
import NagataVerification.Proposition4_3

set_option linter.style.header false

/-! # Corollary 4.10 — proper extension of the common open -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {S U X Y Z : PointedMonoidScheme.{u}}

/-- Factorization through a separated morphism preserves quasi-compactness
of the first map, by its closed graph over the base. -/
theorem IsQuasiCompact.of_comp_separated {h : U ⟶ Y} (hc : IsQuasiCompact h)
    (j : U ⟶ X) (p : X ⟶ Y) (hp : IsSeparated p) (fac : j ≫ p = h) :
    IsQuasiCompact j := by
  subst h
  have q := hc.baseChange (IsPullback.of_hasPullback (j ≫ p) p)
  simpa only [pullback.lift_snd] using (hp.isClosedImmersion_graph j).isQuasiCompact.comp q

/-- A schematically dominant section of a separated map over an open identifies
that open with its entire inverse image. -/
theorem IsSeparated.isPullback_of_dense_section {p : Z ⟶ Y} (hp : IsSeparated p)
    (o : U ⟶ Y) [SheafedSpace.IsOpenImmersion o.val] (l : U ⟶ Z)
    (dense : InjectiveOnSections l) (fac : l ≫ p = o) :
    IsPullback l (𝟙 U) p o := by
  let a := openBaseChangeFst p o
  let b := openBaseChangeSnd p o
  have sq : IsPullback a b p o := openBaseChange_isPullback p o
  obtain ⟨m, ma, mb⟩ := sq.exists_lift l (𝟙 U) (by simpa using fac)
  have hm : IsClosedImmersion m := (isClosedImmersion_of_isIso (𝟙 U)).of_comp_separated
    m b (hp.baseChange sq) mb
  have one : IsPullback (𝟙 U) m l a := IsPullback.of_horiz_isIso_mono
    ⟨by simpa using ma.symm⟩
  have : IsIso m := hm.isIso_of_injectiveOnSections (dense.restrict_open one)
  have left : IsPullback m (𝟙 U) b (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨by simpa using mb⟩
  simpa only [ma, Category.id_comp] using left.paste_horiz sq

/-- The closure of the common graph of two open immersions into separated
finite-type schemes is an isomorphism over the open on both sides. -/
theorem exists_common_graph_closure (f : X ⟶ S) (g : Y ⟶ S)
    (sep : IsSeparated f) (ft : OfFiniteType f) (sepY : IsSeparated g) (ftY : OfFiniteType g)
    (a : U ⟶ X) (b : U ⟶ Y) [SheafedSpace.IsOpenImmersion a.val]
    [SheafedSpace.IsOpenImmersion b.val] (qc : IsQuasiCompact b) (over : a ≫ f = b ≫ g) :
    ∃ (Z : PointedMonoidScheme.{u}) (l : U ⟶ Z) (i : Z ⟶ pullback f g),
      IsSchematicImage (pullback.lift a b over) l i ∧ IsSchematicallyDense l ∧
      IsSeparated (i ≫ pullback.fst _ _) ∧ OfFiniteType (i ≫ pullback.fst _ _) ∧
      IsSeparated (i ≫ pullback.snd _ _) ∧
      OfFiniteType (i ≫ pullback.snd _ _) ∧
      IsPullback l (𝟙 U) (i ≫ pullback.fst _ _) a ∧
      IsPullback l (𝟙 U) (i ≫ pullback.snd _ _) b := by
  let square := IsPullback.of_hasPullback f g
  let graph := pullback.lift a b over
  have graphQC : IsQuasiCompact graph :=
    qc.of_comp_separated graph _ (sep.baseChange square) (pullback.lift_snd _ _ _)
  obtain ⟨Z, l, i, image, dense⟩ := exists_schematicImage graph graphQC
  have ip := image.closed.isProper
  have sepX := ip.1.comp (sepY.baseChange square.flip)
  have sepP :=  ip.1.comp (sep.baseChange square)
  have lx : l ≫ i ≫ pullback.fst f g = a := by
    rw [← Category.assoc, image.fac, pullback.lift_fst]
  have ly : l ≫ i ≫ pullback.snd f g = b := by
    rw [← Category.assoc, image.fac, pullback.lift_snd]
  have sx := sepX.isPullback_of_dense_section a l dense lx
  have sy := sepP.isPullback_of_dense_section b l dense ly
  exact ⟨Z, l, i, image, ⟨(openPullback_properties sx).1, dense⟩,
    sepX, ip.2.1.comp (ftY.baseChange square.flip), sepP,
    ip.2.1.comp (ft.baseChange square), sx, sy⟩

/-- The closure of the common graph in the relative product is proper over
the original scheme. Its two projections are isomorphisms over the given
open on their respective bases. -/
theorem exists_proper_graph_closure (f : X ⟶ S) (g : Y ⟶ S)
    (sep : IsSeparated f) (ft : OfFiniteType f) (proper : IsProper g)
    (a : U ⟶ X) (b : U ⟶ Y) [SheafedSpace.IsOpenImmersion a.val]
    [SheafedSpace.IsOpenImmersion b.val] (qc : IsQuasiCompact b) (over : a ≫ f = b ≫ g) :
    ∃ (Z : PointedMonoidScheme.{u}) (l : U ⟶ Z) (i : Z ⟶ pullback f g),
      IsSchematicImage (pullback.lift a b over) l i ∧ IsSchematicallyDense l ∧
      IsProper (i ≫ pullback.fst _ _) ∧ IsSeparated (i ≫ pullback.snd _ _) ∧
      OfFiniteType (i ≫ pullback.snd _ _) ∧
      IsPullback l (𝟙 U) (i ≫ pullback.fst _ _) a ∧
      IsPullback l (𝟙 U) (i ≫ pullback.snd _ _) b := by
  obtain ⟨Z, l, i, image, dense, _, _, sepY, ftY, sx, sy⟩ :=
    exists_common_graph_closure f g sep ft proper.1 proper.2.1 a b qc over
  exact ⟨Z, l, i, image, dense,
    image.closed.isProper.comp (proper.baseChange (IsPullback.of_hasPullback f g).flip),
    sepY, ftY, sx, sy⟩

/-- For a strict transform, the inverse image of the distinguished open of
the original source is its original copy in the transform. -/
theorem IsStrictTransform.over_original_source
    {B P T : PointedMonoidScheme.{u}} {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {o : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ P}
    (h : IsStrictTransform sq o j k) :
    IsPullback j (𝟙 U) (k ≫ r) ((j ≫ k) ≫ r) := by
  have : Mono k := h.image.closed.mono
  apply IsPullback.of_isLimit' ⟨by simp⟩
  apply PullbackCone.isLimitAux'
  intro c
  have right : (c.fst ≫ k ≫ s) ≫ p = c.snd ≫ o := by
    calc
      _ = (c.fst ≫ k ≫ r) ≫ f := by simp only [Category.assoc, sq.w]
      _ = (c.snd ≫ (j ≫ k) ≫ r) ≫ f := congrArg (· ≫ f) c.condition
      _ = c.snd ≫ o := by
        exact (Category.assoc _ _ _).trans
          (congrArg (c.snd ≫ ·) (h.sourceOver.w.trans (Category.id_comp o)))
  let v := h.baseOver.lift (c.fst ≫ k ≫ s) c.snd right
  have vb := h.baseOver.lift_fst (c.fst ≫ k ≫ s) c.snd right
  have vu := h.baseOver.lift_snd (c.fst ≫ k ≫ s) c.snd right
  rw [Category.comp_id] at vu
  change v = c.snd at vu
  change v ≫ (j ≫ k) ≫ s = c.fst ≫ k ≫ s at vb
  rw [vu] at vb
  refine ⟨c.snd, ?_, Category.comp_id _, fun {n} _ hn => ?_⟩
  swap
  · change n ≫ 𝟙 U = c.snd at hn
    exact (Category.comp_id n).symm.trans hn
  change c.snd ≫ j = c.fst
  apply (cancel_mono k).mp
  apply sq.hom_ext
  · simpa only [Category.assoc] using c.condition.symm
  · simpa only [Category.assoc] using vb

end NagataVerification.PointedMonoidScheme
