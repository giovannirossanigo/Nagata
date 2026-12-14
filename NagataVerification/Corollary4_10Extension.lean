import NagataVerification.Corollary4_10
import NagataVerification.Corollary4_10Graph
import NagataVerification.Proposition4_9

set_option linter.style.header false

/-! # Corollary 4.10 — a proper extension with closed graph -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {U X Y S : PointedMonoidScheme.{u}}

/-- Modify a compactification of an open of X so that an open of the
modified proper model extends the inclusion to a proper map to X. Its
graph in the product with X is a closed immersion. -/
theorem exists_proper_extension (f : X ⟶ S) (g : Y ⟶ S)
    (sep : IsSeparated f) (ft : OfFiniteType f) (proper : IsProper g)
    (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (a : U ⟶ X) (b : U ⟶ Y) [SheafedSpace.IsOpenImmersion a.val]
    [hb : SheafedSpace.IsOpenImmersion b.val] (cu : IsQuasiCompactScheme U)
    (over : a ≫ f = b ≫ g) :
    let W : Opens Y.toSheafedSpace := ⟨Set.range b.val.hom.base, hb.base_open.isOpen_range⟩
    ∃ (Y' : PointedMonoidScheme.{u}) (p : Y' ⟶ Y) (V : PointedMonoidScheme.{u})
      (j : U ⟶ V) (o : V ⟶ Y') (ψ : V ⟶ X),
      IsModificationPreserving W p ∧ IsOpenImmersion o ∧ IsProper ψ ∧
      IsPullback j (𝟙 U) ψ a ∧ IsPullback (j ≫ o) (𝟙 U) p b ∧
      ∃ h : ψ ≫ f = o ≫ p ≫ g, IsClosedImmersion (pullback.lift ψ o h) := by
  let W : Opens Y.toSheafedSpace := ⟨Set.range b.val.hom.base, hb.base_open.isOpen_range⟩
  have qsY := proper.1.isQuasiSeparated.source qs
  have qb : IsQuasiCompact b := qsY.isQuasiCompact_open b (by
    rw [← Set.image_univ]
    exact cu.image b.val.hom.base.hom.continuous)
  obtain ⟨Z, l, i, image, _, properX, sepY, ftY, sx, sy⟩ :=
    exists_proper_graph_closure f g sep ft proper a b qb over
  let x := i ≫ pullback.fst f g
  let y := i ≫ pullback.snd f g
  obtain ⟨Y', p, V, j, k, tower, _, h, hopen⟩ :=
    exists_open_strictTransform_modification_of_open y sepY ftY
      (proper.2.1.2.source c) qsY b cu l sy
  let r := pullback.fst y p
  let s := pullback.snd y p
  let o := k ≫ s
  let ψ := (k ≫ r) ≫ x
  have v : (j ≫ k) ≫ r = l := by
    obtain ⟨m, ml, mm⟩ := sy.exists_lift ((j ≫ k) ≫ r) (𝟙 U) h.sourceOver.w
    simp only [Category.comp_id] at mm
    simpa only [mm, Category.id_comp] using ml.symm
  have source : IsPullback j (𝟙 U) (k ≫ r) l := v ▸ h.over_original_source
  have hp := tower.proper_and_isoOver.1
  have hk := h.image.closed.isProper.comp (hp.baseChange (IsPullback.of_hasPullback y p).flip)
  obtain ⟨graph, closed, gx, gy⟩ := closed_graph_of_strict_transform
    f g p i image.closed k b j h
  have gx' : graph ≫ pullback.fst _ _ = ψ := by
    simpa only [ψ, x, r, Category.assoc] using gx
  have gy' : graph ≫ pullback.snd _ _ = o := gy
  have comm : ψ ≫ f = o ≫ p ≫ g := by
    rw [← gx', ← gy', Category.assoc, pullback.condition, Category.assoc]
  have eq : pullback.lift ψ o comm = graph := pullback.hom_ext
    (by simpa only [pullback.lift_fst] using gx'.symm)
    (by simpa only [pullback.lift_snd] using gy'.symm)
  exact ⟨Y', p, V, j, o, ψ, tower, hopen, hk.comp properX,
    by simpa only [Category.id_comp] using source.paste_vert sx,
    by simpa only [Category.assoc] using h.baseOver, comm, eq ▸ closed⟩

end NagataVerification.PointedMonoidScheme
