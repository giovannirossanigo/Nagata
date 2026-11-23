import NagataVerification.Definition2_19

set_option linter.style.header false

/-!
# Definition 2.23 — strict transforms relative to an open subscheme

The ambient product may be any scheme representing the prescribed pullback.
The strict transform is the schematic image of the common open in that product.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits
universe u
variable {X Y B U P T : PointedMonoidScheme.{u}}

/-- A strict transform in a chosen relative product. The two squares certify
that the original map and the base modification both preserve the given open. -/
structure IsStrictTransform {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    (_ : IsPullback r s f p) (i : U ⟶ Y) (j : U ⟶ T) (k : T ⟶ P) : Prop where
  open_base : IsOpenImmersion i
  sourceOver : IsPullback ((j ≫ k) ≫ r) (𝟙 U) f i
  baseOver : IsPullback ((j ≫ k) ≫ s) (𝟙 U) p i
  image : IsSchematicImage (j ≫ k) j k

/-- The universal property of the schematic image uniquely identifies any
two strict transforms of the same open in the same product. -/
theorem IsStrictTransform.existsUnique_iso {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {i : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ P}
    (h : IsStrictTransform sq i j k) {T' : PointedMonoidScheme.{u}} {j' : U ⟶ T'} {k' : T' ⟶ P}
    (h' : IsStrictTransform sq i j' k') : ∃! e : T ≅ T', e.hom ≫ k' = k ∧ j ≫ e.hom = j' := by
  have one : (j ≫ k) ≫ r = (j' ≫ k') ≫ r := by
    obtain ⟨l,hl,hl'⟩ := h.sourceOver.exists_lift ((j' ≫ k') ≫ r) (𝟙 _) h'.sourceOver.w
    rw [Category.comp_id] at hl'
    simpa only [hl',Category.id_comp] using hl
  have two : (j ≫ k) ≫ s = (j' ≫ k') ≫ s := by
    obtain ⟨l,hl,hl'⟩ := h.baseOver.exists_lift ((j' ≫ k') ≫ s) (𝟙 _) h'.baseOver.w
    rw [Category.comp_id] at hl'
    simpa only [hl',Category.id_comp] using hl
  have eq := sq.hom_ext one two
  exact h.image.existsUnique_iso (eq.symm ▸ h'.image)

end NagataVerification.PointedMonoidScheme
