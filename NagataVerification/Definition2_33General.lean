import NagataVerification.Definition2_33
import NagataVerification.Construction2_30Gluing

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y B U P O T : PointedMonoidScheme.{u}}

/-- The strict transform for an arbitrary morphism `X ⟶ Y`. The scheme `O`
is its inverse image of the open `U`; only the modification `B ⟶ Y`
is required to be an isomorphism over `U`. -/
structure IsStrictTransformOver {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    (_ : IsPullback r s f p) (i : U ⟶ Y) (a : O ⟶ X) (b : O ⟶ U)
    (v : U ⟶ B) (h : O ⟶ P) (j : O ⟶ T) (k : T ⟶ P) : Prop where
  open_base : IsOpenImmersion i
  sourceOver : IsPullback a b f i
  baseOver : IsPullback v (𝟙 U) p i
  first : h ≫ r = a
  second : h ≫ s = b ≫ v
  image : IsSchematicImage h j k

/-- Once the induced map from the inverse image of the open is quasi-compact,
its schematic image constructs the strict transform. -/
theorem exists_strictTransformOver {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    (sq : IsPullback r s f p) (i : U ⟶ Y) (a : O ⟶ X) (b : O ⟶ U)
    (v : U ⟶ B) (h : O ⟶ P) (hi : IsOpenImmersion i)
    (source : IsPullback a b f i) (base : IsPullback v (𝟙 U) p i)
    (first : h ≫ r = a) (second : h ≫ s = b ≫ v) (hc : IsQuasiCompact h) :
    ∃ (T : PointedMonoidScheme.{u}) (j : O ⟶ T) (k : T ⟶ P),
      IsStrictTransformOver sq i a b v h j k := by
  obtain ⟨T,j,k,img,_⟩ := exists_schematicImage h hc
  exact ⟨T,j,k,hi,source,base,first,second,img⟩

/-- The universal property determines this general strict transform uniquely. -/
theorem IsStrictTransformOver.existsUnique_iso
    {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {i : U ⟶ Y} {a : O ⟶ X} {b : O ⟶ U}
    {v : U ⟶ B} {h : O ⟶ P} {j : O ⟶ T} {k : T ⟶ P}
    (H : IsStrictTransformOver sq i a b v h j k)
    {T' : PointedMonoidScheme.{u}} {j' : O ⟶ T'} {k' : T' ⟶ P}
    (H' : IsStrictTransformOver sq i a b v h j' k') :
    ∃! e : T ≅ T', e.hom ≫ k' = k ∧ j ≫ e.hom = j' :=
  H.image.existsUnique_iso H'.image

/-- The earlier common-open formulation is the special case `O = U`. -/
theorem IsStrictTransform.to_general
    {f : X ⟶ Y} {p : B ⟶ Y} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {i : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ P}
    (h : IsStrictTransform sq i j k) :
    IsStrictTransformOver sq i ((j ≫ k) ≫ r) (𝟙 U) ((j ≫ k) ≫ s) (j ≫ k) j k :=
  ⟨h.open_base,h.sourceOver,h.baseOver,rfl,by simp,h.image⟩

end NagataVerification.PointedMonoidScheme
