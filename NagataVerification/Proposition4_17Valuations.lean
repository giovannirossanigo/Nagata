import NagataVerification.Proposition4_17Overlap
import NagataVerification.Remark3_11
import NagataVerification.Definition2_27Geometry

/-! # Valuative extensions in binary compactification

A generic point in just one original chart extends into the chosen open of
its proper model by the boundary-closure condition. For a point in both
charts the paired extensions factor through the closed comparison model,
whose two neighborhoods cover it.
-/

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace PointedMonoidSpectrum
universe u
variable {X S : PointedMonoidScheme.{u}}

/-- One of the proper models and its chosen neighborhood in binary
compactification. The common chart is open in the original scheme and
in the neighborhood. -/
structure BinaryCompactificationPiece (f : X ⟶ S) where
  chart : PointedMonoidScheme.{u}
  model : PointedMonoidScheme.{u}
  neighborhood : PointedMonoidScheme.{u}
  inSource : chart ⟶ X
  inOpen : chart ⟶ neighborhood
  inModel : neighborhood ⟶ model
  toBase : model ⟶ S
  source_open : SheafedSpace.IsOpenImmersion inSource.val
  chart_open : SheafedSpace.IsOpenImmersion inOpen.val
  neighborhood_open : SheafedSpace.IsOpenImmersion inModel.val
  proper : IsProper toBase
  over : inSource ≫ f = inOpen ≫ inModel ≫ toBase

namespace BinaryCompactificationPiece

variable {f : X ⟶ S}
attribute [instance] source_open chart_open neighborhood_open

/-- A lift through this neighborhood, with its original generic
factorization in the common chart. -/
def HasNeighborhoodLift (P : BinaryCompactificationPiece f)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K)
    (s : affine R ⟶ S) (x : affine K ⟶ X) : Prop :=
  ∃ (a : affine K ⟶ P.chart) (l : affine R ⟶ P.neighborhood), a ≫ P.inSource = x ∧
    l ≫ P.inModel ≫ P.toBase = s ∧ affineMap e ≫ l = a ≫ P.inOpen

private theorem from_model (P : BinaryCompactificationPiece f)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] [Nontrivial R] (e : R →*₀ K)
    (s : affine R ⟶ S) (x : affine K ⟶ X) (r : affine K ⟶ P.chart) (rx : r ≫ P.inSource = x)
    (t : affine R ⟶ P.model) (ts : t ≫ P.toBase = s)
    (generic : affineMap e ≫ t = r ≫ P.inOpen ≫ P.inModel)
    (center : t.val.hom.base maximalPoint ∈ Set.range P.inModel.val.hom.base) :
    P.HasNeighborhoodLift e s x := by
  obtain ⟨l, fac⟩ := affine_factors_open t P.inModel center
  exact ⟨r, l, rx, by rw [← Category.assoc, fac, ts],
    (cancel_mono P.inModel).mp (by simp only [Category.assoc, fac, generic])⟩

private theorem specializes_maximal {R : Type u} [CommMonoidWithZero R] [Nontrivial R]
    (r : PointedMonoidSpectrum R) : r ⤳ maximalPoint :=
  specializes_iff_forall_open.mpr fun T ho hit => (open_eq_univ_of_mem_maximalPoint T ho hit).symm ▸
    Set.mem_univ r

/-- The ordinary closure of the part of the chart lying outside the second
chart stays inside the chosen neighborhood of its proper model. -/
def ContainsExclusiveClosure (P Q : BinaryCompactificationPiece f) : Prop :=
  closure ((P.inOpen ≫ P.inModel).val.hom.base ''
    (P.inSource.val.hom.base ⁻¹' (Set.range Q.inSource.val.hom.base)ᶜ)) ⊆
      Set.range P.inModel.val.hom.base

private theorem square_over_model (P : BinaryCompactificationPiece f)
    {T : PointedMonoidScheme.{u}} (r : T ⟶ P.chart) :
    (r ≫ P.inOpen ≫ P.inModel) ≫ P.toBase = (r ≫ P.inSource) ≫ f := by
  calc
    _ = r ≫ P.inOpen ≫ P.inModel ≫ P.toBase := by simp only [Category.assoc]
    _ = r ≫ P.inSource ≫ f := congrArg (r ≫ ·) P.over.symm
    _ = _ := (Category.assoc _ _ _).symm

private theorem exclusive (P Q : BinaryCompactificationPiece f) (closed : P.ContainsExclusiveClosure Q)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K)
    (he : IsValuationIn e) (s : affine R ⟶ S) (x : affine K ⟶ X)
    (w : x ≫ f = affineMap e ≫ s) (r : affine K ⟶ P.chart) (rx : r ≫ P.inSource = x)
    (miss : x.val.hom.base maximalPoint ∉ Set.range Q.inSource.val.hom.base) :
    P.HasNeighborhoodLift e s x := by
  let : Nontrivial R := he.nontrivial
  let u := r ≫ P.inOpen ≫ P.inModel
  have eq : u ≫ P.toBase = affineMap e ≫ s := by
    exact (P.square_over_model r).trans ((congrArg (· ≫ f) rx).trans w)
  obtain ⟨t, ts, ht⟩ := P.proper.2.2.hasValuativeExistence _ _ e he s u eq
  apply P.from_model e s x r rx t ts ht
  apply closed
  let C := (P.inOpen ≫ P.inModel).val.hom.base ''
    (P.inSource.val.hom.base ⁻¹' (Set.range Q.inSource.val.hom.base)ᶜ)
  let eta := (affineMap e).val.hom.base maximalPoint
  have generic : t.val.hom.base eta ∈ C := by
    refine ⟨r.val.hom.base maximalPoint, ?_, ?_⟩
    · exact (congrArg (fun v : affine K ⟶ X => v.val.hom.base maximalPoint ∉
        Set.range Q.inSource.val.hom.base) rx).mpr miss
    · exact (congrArg (fun v : affine K ⟶ P.model => v.val.hom.base maximalPoint) ht).symm
  exact ((specializes_maximal eta).map t.val.hom.base.hom.continuous).mem_closed
    isClosed_closure (subset_closure generic)

/-- A generic point in the two common charts lifts to at least one
neighborhood. The paired extensions factor through the comparison model
by the valuative existence property of its closed immersion. -/
private theorem common (P Q : BinaryCompactificationPiece f)
    {Z : PointedMonoidScheme.{u}} (z : Z ⟶ pullback P.toBase Q.toBase) (hz : IsClosedImmersion z)
    (t : pullback P.inSource Q.inSource ⟶ Z)
    (left : t ≫ z ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.inOpen ≫ P.inModel)
    (right : t ≫ z ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Q.inOpen ≫ Q.inModel)
    (cover : ∀ t : Z.toSheafedSpace,
      (z ≫ pullback.fst _ _).val.hom.base t ∈ Set.range P.inModel.val.hom.base ∨
      (z ≫ pullback.snd _ _).val.hom.base t ∈ Set.range Q.inModel.val.hom.base)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K) (he : IsValuationIn e)
    (s : affine R ⟶ S) (x : affine K ⟶ X) (w : x ≫ f = affineMap e ≫ s)
    (r : affine K ⟶ P.chart) (u : affine K ⟶ Q.chart)
    (rx : r ≫ P.inSource = x) (ux : u ≫ Q.inSource = x) :
    P.HasNeighborhoodLift e s x ∨ Q.HasNeighborhoodLift e s x := by
  let : Nontrivial R := he.nontrivial
  let l := pullback.lift r u (rx.trans ux.symm)
  let generic := l ≫ t
  let F := pullback.fst P.toBase Q.toBase
  let G := pullback.snd P.toBase Q.toBase
  have hP : generic ≫ z ≫ F = r ≫ P.inOpen ≫ P.inModel := by
    simp only [generic, F, Category.assoc, left, l, pullback.lift_fst_assoc]
  have hQ : generic ≫ z ≫ G = u ≫ Q.inOpen ≫ Q.inModel := by
    simp only [generic, G, Category.assoc, right, l, pullback.lift_snd_assoc]
  have baseP : (r ≫ P.inOpen ≫ P.inModel) ≫ P.toBase = affineMap e ≫ s := by
    exact (P.square_over_model r).trans ((congrArg (· ≫ f) rx).trans w)
  have baseQ : (u ≫ Q.inOpen ≫ Q.inModel) ≫ Q.toBase = affineMap e ≫ s := by
    exact (Q.square_over_model u).trans ((congrArg (· ≫ f) ux).trans w)
  obtain ⟨v, vs, vgen⟩ := P.proper.2.2.hasValuativeExistence _ _ e he s _ baseP
  obtain ⟨y, ys, ygen⟩ := Q.proper.2.2.hasValuativeExistence _ _ e he s _ baseQ
  let pair := pullback.lift v y (vs.trans ys.symm)
  have comp : generic ≫ z = affineMap e ≫ pair := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pair, pullback.lift_fst] using hP.trans vgen.symm
    · simpa only [Category.assoc, pair, pullback.lift_snd] using hQ.trans ygen.symm
  obtain ⟨lift, eq, _⟩ := hz.isProper.2.2.hasValuativeExistence _ _ e he pair generic comp
  have vf : lift ≫ z ≫ F = v := by rw [← Category.assoc, eq]; exact pullback.lift_fst _ _ _
  have yg : lift ≫ z ≫ G = y := by rw [← Category.assoc, eq]; exact pullback.lift_snd _ _ _
  rcases cover (lift.val.hom.base maximalPoint) with p | q
  · apply Or.inl (P.from_model e s x r rx v vs vgen ?_)
    exact (congrArg (fun m : affine R ⟶ P.model => m.val.hom.base maximalPoint ∈
      Set.range P.inModel.val.hom.base) vf).mp p
  · apply Or.inr (Q.from_model e s x u ux y ys ygen ?_)
    exact (congrArg (fun m : affine R ⟶ Q.model => m.val.hom.base maximalPoint ∈
      Set.range Q.inModel.val.hom.base) yg).mp q

/-- Every valuation square with generic point in the original scheme
extends through one of the two chosen neighborhoods. -/
theorem exists_neighborhood_valuative_lift (P Q : BinaryCompactificationPiece f)
    (chartsCover : ∀ x : X.toSheafedSpace,
      x ∈ Set.range P.inSource.val.hom.base ∨ x ∈ Set.range Q.inSource.val.hom.base)
    (closedP : P.ContainsExclusiveClosure Q) (closedQ : Q.ContainsExclusiveClosure P)
    {Z : PointedMonoidScheme.{u}} (z : Z ⟶ pullback P.toBase Q.toBase) (hz : IsClosedImmersion z)
    (t : pullback P.inSource Q.inSource ⟶ Z)
    (left : t ≫ z ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.inOpen ≫ P.inModel)
    (right : t ≫ z ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Q.inOpen ≫ Q.inModel)
    (cover : ∀ t : Z.toSheafedSpace,
      (z ≫ pullback.fst _ _).val.hom.base t ∈ Set.range P.inModel.val.hom.base ∨
      (z ≫ pullback.snd _ _).val.hom.base t ∈ Set.range Q.inModel.val.hom.base)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K) (he : IsValuationIn e)
    (s : affine R ⟶ S) (x : affine K ⟶ X) (w : x ≫ f = affineMap e ≫ s) :
    P.HasNeighborhoodLift e s x ∨ Q.HasNeighborhoodLift e s x := by
  classical
  let v := x.val.hom.base maximalPoint
  by_cases hp : v ∈ Set.range P.inSource.val.hom.base
  · obtain ⟨r, rx⟩ := affine_factors_open x P.inSource hp
    by_cases hq : v ∈ Set.range Q.inSource.val.hom.base
    · obtain ⟨u, ux⟩ := affine_factors_open x Q.inSource hq
      exact common P Q z hz t left right cover e he s x w r u rx ux
    · exact Or.inl (exclusive P Q closedP e he s x w r rx hq)
  · obtain ⟨u, ux⟩ := affine_factors_open x Q.inSource ((chartsCover v).resolve_left hp)
    exact Or.inr (exclusive Q P closedQ e he s x w u ux hp)

end BinaryCompactificationPiece
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S : PointedMonoidScheme.{u}} {f : X ⟶ S}

namespace BinaryCompactificationPiece

/-- The space obtained by gluing the original source to the chosen open
neighborhood along their common chart. -/
noncomputable abbrev glued (P : BinaryCompactificationPiece f) :=
  BinaryOpenGluing.scheme P.inSource P.inOpen

/-- The copy of the original source in one of the binary gluings. -/
noncomputable abbrev sourceInclusion (P : BinaryCompactificationPiece f) : X ⟶ P.glued :=
  BinaryOpenGluing.inl P.inSource P.inOpen

/-- The structural morphism of one of the binary gluings. -/
noncomputable abbrev gluedMap (P : BinaryCompactificationPiece f) : P.glued ⟶ S :=
  BinaryOpenGluing.desc P.inSource P.inOpen f (P.inModel ≫ P.toBase) P.over

theorem sourceInclusion_over (P : BinaryCompactificationPiece f) :
    P.sourceInclusion ≫ P.gluedMap = f := BinaryOpenGluing.inl_desc _ _ _ _ _

/-- The scheme-theoretic mixed diagonal for this piece. -/
def HasClosedOverlap (P : BinaryCompactificationPiece f) : Prop :=
  ∃ k : P.chart ⟶ pullback f (P.inModel ≫ P.toBase), IsClosedImmersion k ∧
    k ≫ pullback.fst _ _ = P.inSource ∧ k ≫ pullback.snd _ _ = P.inOpen

/-- Restrict the closed extension graph to the neighborhood to obtain
its mixed diagonal. -/
theorem hasClosedOverlap_of_extension_graph (P : BinaryCompactificationPiece f)
    {V : PointedMonoidScheme.{u}} (i : V ⟶ P.model) (a : P.chart ⟶ V)
    [SheafedSpace.IsOpenImmersion a.val] (fac : a ≫ i = P.inOpen ≫ P.inModel)
    (C : Set P.model.toSheafedSpace)
    (boundary : ∀ t, t ∉ Set.range a.val.hom.base → i.val.hom.base t ∈ C)
    (avoid : Disjoint (Set.range P.inModel.val.hom.base) C)
    (v : V ⟶ pullback f P.toBase) (hv : IsClosedImmersion v)
    (vx : a ≫ v ≫ pullback.fst _ _ = P.inSource) (vi : v ≫ pullback.snd _ _ = i) :
    P.HasClosedOverlap := by
  obtain ⟨k, closed, left, right⟩ := closed_mixed_graph_of_binary_neighborhood f P.toBase i
    P.inModel a P.inOpen fac C boundary avoid v hv vi
  exact ⟨k, closed, left.trans vx, right⟩

theorem gluedMap_isSeparated (P : BinaryCompactificationPiece f) (sep : IsSeparated f)
    (h : P.HasClosedOverlap) : IsSeparated P.gluedMap := by
  obtain ⟨k, closed, left, right⟩ := h
  exact BinaryOpenGluing.isSeparated_desc _ _ _ _ _ sep
    ((isSeparated_of_mono P.inModel).comp P.proper.1) k closed left right

theorem gluedMap_ofFiniteType (P : BinaryCompactificationPiece f) (qs : IsQuasiSeparatedScheme S)
    (ft : OfFiniteType f) (compact : IsCompact (Set.range P.inModel.val.hom.base)) :
    OfFiniteType P.gluedMap := by
  apply BinaryOpenGluing.ofFiniteType_desc _ _ _ _ _ ft
  exact P.proper.2.1.comp_quasiCompact_open P.inModel P.neighborhood_open
    ((P.proper.1.isQuasiSeparated.source qs).isQuasiCompact_open P.inModel compact)

/-- Extending through a chosen neighborhood gives an extension through
the binary gluing with the original generic map. -/
theorem HasNeighborhoodLift.in_gluing {P : BinaryCompactificationPiece f}
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K]
    {e : R →*₀ K} {s : affine R ⟶ S} {x : affine K ⟶ X} (h : P.HasNeighborhoodLift e s x) :
    ∃ l : affine R ⟶ P.glued, l ≫ P.gluedMap = s ∧ affineMap e ≫ l = x ≫ P.sourceInclusion := by
  obtain ⟨r, l, rx, ls, generic⟩ := h
  let o := BinaryOpenGluing.inr P.inSource P.inOpen
  have base : o ≫ P.gluedMap = P.inModel ≫ P.toBase := BinaryOpenGluing.inr_desc _ _ _ _ _
  have common : P.inSource ≫ P.sourceInclusion = P.inOpen ≫ o :=
    (BinaryOpenGluing.overlap P.inSource P.inOpen).w
  exact ⟨l ≫ o, by rw [Category.assoc, base, ls],
    by rw [← Category.assoc, generic, Category.assoc, ← common, ← Category.assoc, rx]⟩

end BinaryCompactificationPiece

/-- The proper models and the comparison closure needed at the final
stage of binary compactification. All assumptions concern the geometry
of the two models before their gluings are constructed. -/
structure PreparedBinaryCompactification (f : X ⟶ S) where
  left : BinaryCompactificationPiece f
  right : BinaryCompactificationPiece f
  source_cover : ∀ x : X.toSheafedSpace,
    x ∈ Set.range left.inSource.val.hom.base ∨ x ∈ Set.range right.inSource.val.hom.base
  left_compact : IsCompact (Set.range left.inModel.val.hom.base)
  right_compact : IsCompact (Set.range right.inModel.val.hom.base)
  left_closed : left.HasClosedOverlap
  right_closed : right.HasClosedOverlap
  left_exclusive : left.ContainsExclusiveClosure right
  right_exclusive : right.ContainsExclusiveClosure left
  comparison : PointedMonoidScheme.{u}
  graph : comparison ⟶ pullback left.toBase right.toBase
  graph_closed : IsClosedImmersion graph
  common : pullback left.inSource right.inSource ⟶ comparison
  common_left : common ≫ graph ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ left.inOpen ≫ left.inModel
  common_right : common ≫ graph ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ right.inOpen ≫ right.inModel
  comparison_cover : ∀ t : comparison.toSheafedSpace,
    (graph ≫ pullback.fst _ _).val.hom.base t ∈ Set.range left.inModel.val.hom.base ∨
    (graph ≫ pullback.snd _ _).val.hom.base t ∈ Set.range right.inModel.val.hom.base

/-- Every valuation square through the original source lifts to one of
the two actual pushouts of the chosen neighborhoods. -/
theorem PreparedBinaryCompactification.exists_valuative_lift_in_gluing
    (D : PreparedBinaryCompactification f) {R K : Type u}
    [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K) (he : IsValuationIn e)
    (s : affine R ⟶ S) (x : affine K ⟶ X) (w : x ≫ f = affineMap e ≫ s) :
    (∃ l : affine R ⟶ D.left.glued, l ≫ D.left.gluedMap = s ∧
      affineMap e ≫ l = x ≫ D.left.sourceInclusion) ∨
    (∃ l : affine R ⟶ D.right.glued, l ≫ D.right.gluedMap = s ∧
      affineMap e ≫ l = x ≫ D.right.sourceInclusion) := by
  exact (BinaryCompactificationPiece.exists_neighborhood_valuative_lift _ _ D.source_cover
    D.left_exclusive D.right_exclusive D.graph D.graph_closed D.common D.common_left
    D.common_right D.comparison_cover e he s x w).imp
    BinaryCompactificationPiece.HasNeighborhoodLift.in_gluing
    BinaryCompactificationPiece.HasNeighborhoodLift.in_gluing

/-- A lift through a chosen piece lifts further through a proper
modification and then maps into the final glued scheme. -/
theorem valuative_lift_through_proper_model {W M Z : PointedMonoidScheme.{u}}
    (w : W ⟶ S) (j : X ⟶ W) (m : M ⟶ W) (hm : IsProper m) (u : X ⟶ M)
    (um : u ≫ m = j) (i : M ⟶ Z) (z : Z ⟶ S) (iz : i ≫ z = m ≫ w)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K)
    (he : IsValuationIn e) (s : affine R ⟶ S) (x : affine K ⟶ X)
    (l : affine R ⟶ W) (ls : l ≫ w = s) (lg : affineMap e ≫ l = x ≫ j) :
    ∃ t : affine R ⟶ Z, t ≫ z = s ∧ affineMap e ≫ t = x ≫ u ≫ i := by
  have square : (x ≫ u) ≫ m = affineMap e ≫ l := by rw [Category.assoc, um, lg]
  obtain ⟨v, over, generic⟩ := hm.2.2.hasValuativeExistence _ _ e he l _ square
  exact ⟨v ≫ i, by rw [Category.assoc, iz, ← Category.assoc, over, ls],
    by rw [← Category.assoc, generic, Category.assoc]⟩

end NagataVerification.PointedMonoidScheme
