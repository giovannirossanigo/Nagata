import NagataVerification.Corollary4_10Extension
import NagataVerification.Proposition4_17
import NagataVerification.Lemma4_6Geometry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Proper graph extensions with disjoint boundary closures -/

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S U T : PointedMonoidScheme.{u}}

/-- The proper graph extension of one chart of a two-chart cover. -/
structure BinaryGraphExtension (f : X ⟶ S) (a : U ⟶ X) where
  V : PointedMonoidScheme.{u}
  Y : PointedMonoidScheme.{u}
  j : U ⟶ V
  i : V ⟶ Y
  ψ : V ⟶ X
  y : Y ⟶ S
  open_j : SheafedSpace.IsOpenImmersion j.val
  open_i : SheafedSpace.IsOpenImmersion i.val
  proper_ψ : IsProper ψ
  proper_y : IsProper y
  square : IsPullback j (𝟙 U) ψ a
  over : ψ ≫ f = i ≫ y
  closed : IsClosedImmersion (pullback.lift ψ i over)

namespace BinaryGraphExtension
attribute [instance] open_i open_j
variable {f : X ⟶ S} {a : U ⟶ X}

/-- Closure in the proper model of the inverse image of the complement
of an open chart of the original scheme. -/
def boundaryClosure (E : BinaryGraphExtension f a) {T : PointedMonoidScheme.{u}} (b : T ⟶ X) :
    Set E.Y.toSheafedSpace :=
  closure (E.i.val.hom.base '' (E.ψ.val.hom.base ⁻¹' (Set.range b.val.hom.base)ᶜ))

/-- Construct a graph extension from the given compactification of the
single chart. -/
theorem exists_of_compactification (f : X ⟶ S) (a : U ⟶ X)
    [SheafedSpace.IsOpenImmersion a.val] (sep : IsSeparated f) (ft : OfFiniteType f)
    (cs : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (cu : IsQuasiCompactScheme U) (h : HasCompactification (a ≫ f)) :
    Nonempty (BinaryGraphExtension f a) := by
  obtain ⟨Y, b, g, hop, _, proper, fac⟩ := h
  have : SheafedSpace.IsOpenImmersion b.val := hop
  obtain ⟨Y', p, V, j, i, ψ, tower, oi, hp, square, _, over, closed⟩ :=
    exists_proper_extension f g sep ft proper cs qs a b cu fac.symm
  exact ⟨⟨V, Y', j, i, ψ, p ≫ g, (openPullback_properties square).1,
    oi, hp, tower.proper_and_isoOver.1.comp proper, square, over, closed⟩⟩

end BinaryGraphExtension
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.BinaryGraphExtension
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S U T : PointedMonoidScheme.{u}} {f : X ⟶ S} {a : U ⟶ X}

/-- Preserve the graph extension under any proper change of its model
which is an isomorphism on the entire extension open. -/
noncomputable def changeModel (E : BinaryGraphExtension f a) {Y' : PointedMonoidScheme.{u}}
    (p : Y' ⟶ E.Y) (hp : IsProper p) (j' : E.V ⟶ Y')
    (sq : IsPullback (𝟙 E.V) j' E.i p) : BinaryGraphExtension f a where
  V := E.V
  Y := Y'
  j := E.j
  i := j'
  ψ := E.ψ
  y := p ≫ E.y
  open_j := E.open_j
  open_i := (openPullback_properties sq.flip).1
  proper_ψ := E.proper_ψ
  proper_y := hp.comp E.proper_y
  square := E.square
  over := by
    have h : j' ≫ p = E.i := by simpa only [Category.id_comp] using sq.w.symm
    rw [← Category.assoc, h, E.over]
  closed := by
    let graph := pullback.lift E.ψ E.i E.over
    obtain ⟨k, closed, left, right⟩ := closed_graph_change_of_model f E.y
      p graph E.closed E.i (pullback.lift_snd _ _ _) (𝟙 E.V) j' sq
    have first : k ≫ pullback.fst _ _ = E.ψ := by
      simpa only [graph, Category.id_comp, pullback.lift_fst] using left
    convert closed using 1
    exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans first.symm)
      ((pullback.lift_snd _ _ _).trans right.symm)


/-- A boundary closure on a changed model lies in the inverse image of
the original boundary closure. -/
theorem changeModel_boundaryClosure_subset (E : BinaryGraphExtension f a) {Y' : PointedMonoidScheme.{u}}
    (p : Y' ⟶ E.Y) (hp : IsProper p) (j' : E.V ⟶ Y')
    (sq : IsPullback (𝟙 E.V) j' E.i p) (b : T ⟶ X) :
    (E.changeModel p hp j' sq).boundaryClosure b ⊆ p.val.hom.base ⁻¹' E.boundaryClosure b := by
  have fac : j' ≫ p = E.i := by simpa only [Category.id_comp] using sq.w.symm
  let C := E.ψ.val.hom.base ⁻¹' (Set.range b.val.hom.base)ᶜ
  have maps : Set.MapsTo p.val.hom.base (j'.val.hom.base '' C) (E.i.val.hom.base '' C) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (congrArg (fun w : E.V ⟶ E.Y => w.val.hom.base z) fac).symm⟩
  exact maps.closure p.val.hom.base.hom.continuous

private theorem exists_boundary_ideal (E : BinaryGraphExtension f a) (b : T ⟶ X)
    [ob : SheafedSpace.IsOpenImmersion b.val] (cS : IsQuasiCompactScheme S)
    (qs : IsQuasiSeparatedScheme S) (cT : IsQuasiCompactScheme T) :
    ∃ I : IdealSheaf E.Y, I.HasFiniteAffinePresentations ∧
      ∀ v : E.V.toSheafedSpace,
        E.i.val.hom.base v ∈ I.unitLocus ↔ E.ψ.val.hom.base v ∈ Set.range b.val.hom.base := by
  let G := E.ψ.val.hom.base ⁻¹' Set.range b.val.hom.base
  have openG : IsOpen G := ob.base_open.isOpen_range.preimage E.ψ.val.hom.base.hom.continuous
  have compactG : IsCompact G := E.proper_ψ.2.1.2 _ ob.base_open.isOpen_range
    (by simpa only [Set.image_univ] using cT.image b.val.hom.base.hom.continuous)
  let W : Opens E.Y.toSheafedSpace := ⟨E.i.val.hom.base '' G, E.open_i.base_open.isOpenMap _ openG⟩
  obtain ⟨I, _, hi, eq⟩ := IdealSheaf.exists_finite_ideal_with_unitLocus
    (E.proper_y.2.1.2.source cS) (E.proper_y.1.isQuasiSeparated.source qs) W
    (compactG.image E.i.val.hom.base.hom.continuous)
  refine ⟨I, hi, ?_⟩
  intro v
  rw [eq]
  exact E.open_i.base_open.injective.mem_set_image

/-- Starting from a compactification of one chart in a binary open cover,
obtain a proper graph extension whose two boundary closures are disjoint. -/
theorem exists_separated_boundary (f : X ⟶ S) (a : U ⟶ X) (b : T ⟶ X)
    [oa : SheafedSpace.IsOpenImmersion a.val] [ob : SheafedSpace.IsOpenImmersion b.val]
    (sep : IsSeparated f) (ft : OfFiniteType f) (cS : IsQuasiCompactScheme S)
    (qs : IsQuasiSeparatedScheme S) (cU : IsQuasiCompactScheme U) (cT : IsQuasiCompactScheme T)
    (cover : ∀ x : X.toSheafedSpace, x ∈ Set.range a.val.hom.base ∨ x ∈ Set.range b.val.hom.base)
    (compactification : HasCompactification (a ≫ f)) :
    ∃ E : BinaryGraphExtension f a, Disjoint (E.boundaryClosure b) (E.boundaryClosure a) := by
  obtain ⟨E⟩ := exists_of_compactification f a sep ft cS qs cU compactification
  obtain ⟨I, hi, ei⟩ := E.exists_boundary_ideal b cS qs cT
  obtain ⟨J, hj, ej⟩ := E.exists_boundary_ideal a cS qs cU
  let W : Opens E.Y.toSheafedSpace := ⟨Set.range E.i.val.hom.base, E.open_i.base_open.isOpen_range⟩
  have union : ∀ y ∈ W, y ∈ I.unitLocus ∨ y ∈ J.unitLocus := by
    rintro _ ⟨v, rfl⟩
    rcases cover (E.ψ.val.hom.base v) with h | h
    · exact Or.inr ((ej v).mpr h)
    · exact Or.inl ((ei v).mpr h)
  obtain ⟨D⟩ := IdealSheaf.exists_boundarySeparation I J hi hj W union
  obtain ⟨g, _, gg⟩ := IsOpenImmersion.factor_through (j := E.Y.ofRestrict W) (f := E.i)
    (fun y h => ⟨⟨y, h⟩, rfl⟩)
  let j' := g ≫ D.lift
  let p := D.cover.blowupMap
  have side : IsPullback g (𝟙 _) (𝟙 _) g := IsPullback.of_vert_isIso ⟨by simp⟩
  have rect : IsPullback j' (𝟙 _) p E.i := gg ▸ side.paste_horiz D.pullback
  refine ⟨E.changeModel p D.proper j' rect.flip, ?_⟩
  have sub {N : IdealSheaf E.Y} {L : IdealSheaf D.cover.blowup} {C : Set X.toSheafedSpace}
      (on : D.lift.val.hom.base ⁻¹' L.vanishingLocus =
        (E.Y.ofRestrict W).val.hom.base ⁻¹' N.vanishingLocus)
      (ext : ∀ v : E.V.toSheafedSpace, E.i.val.hom.base v ∈ N.unitLocus ↔ E.ψ.val.hom.base v ∈ C) :
      closure (j'.val.hom.base '' (E.ψ.val.hom.base ⁻¹' Cᶜ)) ⊆ L.vanishingLocus := by
    apply closure_minimal _ L.isClosed_vanishingLocus
    rintro _ ⟨v, hv, rfl⟩
    have h : E.i.val.hom.base v ∈ N.vanishingLocus := (not_congr (ext v)).mpr hv
    have h' : (E.Y.ofRestrict W).val.hom.base (g.val.hom.base v) ∈ N.vanishingLocus :=
      (congrArg (fun m : E.V ⟶ E.Y => m.val.hom.base v ∈ N.vanishingLocus) gg).mpr h
    exact Set.ext_iff.mp on (g.val.hom.base v) |>.mpr h'
  exact D.disjoint.mono (sub D.left_on_open ei) (sub D.right_on_open ej)

end NagataVerification.PointedMonoidScheme.BinaryGraphExtension
