import NagataVerification.Construction2_30Geometry
import NagataVerification.Definition2_31
import NagataVerification.Definition2_33

set_option linter.style.header false

/-!
# Lemma 2.34 — schematic images and strict transforms

Schematic density detects factorization through a closed subscheme. Closed
base change and the universal property of the image compare iterated transforms.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits Opposite AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {U X Y T I P : PointedMonoidScheme.{u}}

/-- A dense restriction detects factorization of the original map through
an arbitrary closed subscheme of the target. -/
theorem InjectiveOnSections.factor_closed {v : U ⟶ X} (h : InjectiveOnSections v)
    (f : X ⟶ Y) (i : T ⟶ Y) (hi : IsClosedImmersion i) (g : U ⟶ T) (fac : g ≫ i = v ≫ f) :
    ∃! l : X ⟶ T, l ≫ i = f := by
  have : Mono i := hi.mono
  apply existsUnique_lift_of_affine_opens
  intro A j hj
  obtain ⟨B,k,b,hk,sq⟩ := hi.affine_test A (j ≫ f)
  let o := openBaseChangeFst v j
  let m := openBaseChangeSnd v j
  have above := openBaseChange_isPullback v j
  have hm : InjectiveOnSections m := h.restrict_open above
  have eq : (o ≫ g) ≫ i = m ≫ (j ≫ f) := by
    rw [Category.assoc,fac,← Category.assoc,above.w,Category.assoc]
  obtain ⟨t,_,tk⟩ := sq.exists_lift (o ≫ g) m eq
  have ker := (factors_affine_quotient_iff m k hk).mp ⟨t,tk⟩
  have inj : Function.Injective k := by
    intro a b e
    exact coefficientSection_top_bijective.injective (hm ⊤ (ker e))
  let e := MulEquiv.ofBijective k.toMonoidHom ⟨inj,hk⟩
  let l := affineMap e.symm.toMonoidWithZeroHom
  have kl : e.symm.toMonoidWithZeroHom.comp k = MonoidWithZeroHom.id A := by
    ext a; exact e.symm_apply_apply a
  have lk : l ≫ affineMap k = 𝟙 _ :=
    (Subtype.ext (affineSheafedSpaceMap_comp k e.symm.toMonoidWithZeroHom).symm).trans
      ((congrArg affineMap kl).trans (Subtype.ext affineSheafedSpaceMap_id))
  have over : (l ≫ b) ≫ i = j ≫ f := by rw [Category.assoc,sq.w,← Category.assoc,lk,Category.id_comp]
  exact ⟨l ≫ b,over,fun n hn => (cancel_mono i).mp (hn.trans over.symm)⟩

/-- Precomposing with a schematically dense open has exactly the same
schematic image. The claim holds for any map injective on sections. -/
theorem IsSchematicImage.precomp_dense {v : U ⟶ X} (hv : InjectiveOnSections v) {f : X ⟶ Y}
    {l : X ⟶ I} {i : I ⟶ Y} (h : IsSchematicImage f l i) :
    IsSchematicImage (v ≫ f) (v ≫ l) i := by
  refine ⟨h.closed,by rw [Category.assoc,h.fac],?_⟩
  intro T g j hj eq
  obtain ⟨a,ha,_⟩ := hv.factor_closed f j hj g eq
  obtain ⟨b,⟨bj,lb⟩,_⟩ := h.lift a j hj ha
  have : Mono j := hj.mono
  exact ⟨b,⟨bj,(cancel_mono j).mp (by simp only [Category.assoc,bj,h.fac,eq])⟩,
    fun m hm => (cancel_mono j).mp (hm.1.trans bj.symm)⟩

/-- In the iterated product the intermediate image is a closed subobject
of the product for the composite base map. Taking the schematic image of the
common open there therefore gives a strict transform for the composite. -/
theorem IsStrictTransform.of_schematicImage_iterated
    {B C Z Q R A : PointedMonoidScheme.{u}}
    {f : X ⟶ Y} {p : B ⟶ Y} {q : C ⟶ B} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {i : U ⟶ Y} {j : U ⟶ Z} {k : Z ⟶ P}
    (h : IsStrictTransform sq i j k)
    {d : Q ⟶ P} {b : Q ⟶ C} (mid : IsPullback d b s q)
    {a : R ⟶ Z} {c : R ⟶ Q} (top : IsPullback a c k d)
    {j' : U ⟶ A} {k' : A ⟶ R} (im : IsSchematicImage (j' ≫ k') j' k')
    (base : IsPullback ((j' ≫ k') ≫ (c ≫ b)) (𝟙 _) (q ≫ p) i) :
    IsStrictTransform (mid.paste_horiz sq) i j' (k' ≫ c) := by
  have base' : IsPullback ((j' ≫ k' ≫ c) ≫ b) (𝟙 _) (q ≫ p) i := by
    simpa only [Category.assoc] using base
  have over : ((j' ≫ k' ≫ c) ≫ (d ≫ r)) ≫ f = (𝟙 _) ≫ i := by
    rw [Category.assoc,(mid.paste_horiz sq).w]
    exact (Category.assoc _ _ _).symm.trans base'.w
  obtain ⟨l,hl,hl'⟩ := h.sourceOver.exists_lift _ (𝟙 U) over
  rw [Category.comp_id] at hl'
  rw [hl',Category.id_comp] at hl
  refine ⟨h.open_base,hl ▸ h.sourceOver,base',?_⟩
  simpa only [Category.assoc] using im.comp_closed c (h.image.closed.baseChange top)

/-- A strict transform taken in two stages is a strict transform for the
composite base map. Uniqueness of the schematic image gives the canonical
isomorphism with every other representation of the composite transform. -/
theorem IsStrictTransform.iterate
    {B C Z Q R A : PointedMonoidScheme.{u}}
    {f : X ⟶ Y} {p : B ⟶ Y} {q : C ⟶ B} {r : P ⟶ X} {s : P ⟶ B}
    {sq : IsPullback r s f p} {i : U ⟶ Y} {j : U ⟶ Z} {k : Z ⟶ P}
    (h : IsStrictTransform sq i j k) {d : Q ⟶ P} {b : Q ⟶ C} (mid : IsPullback d b s q)
    {a : R ⟶ Z} {c : R ⟶ Q} (top : IsPullback a c k d)
    {j' : U ⟶ A} {k' : A ⟶ R}
    (h' : IsStrictTransform (top.paste_vert mid) ((j ≫ k) ≫ s) j' k') :
    IsStrictTransform (mid.paste_horiz sq) i j' (k' ≫ c) :=
  h.of_schematicImage_iterated mid top h'.image (by
    simpa only [Category.id_comp] using h'.baseOver.paste_vert h.baseOver)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- A morphism injective on sections followed by a closed immersion is a schematic image factorization. -/
theorem InjectiveOnSections.isSchematicImage {l : X ⟶ Z} (hl : InjectiveOnSections l)
    (i : Z ⟶ Y) (hi : IsClosedImmersion i) : IsSchematicImage (l ≫ i) l i := by
  refine ⟨hi,rfl,?_⟩
  intro T g v hv eq
  have : Mono v := hv.mono
  obtain ⟨m,hm,_⟩ := hl.factor_closed i v hv g eq
  exact ⟨m,⟨hm,(cancel_mono v).mp (by rw [Category.assoc,hm,eq])⟩,
    fun n hn => (cancel_mono v).mp (hn.1.trans hm.symm)⟩

end NagataVerification.PointedMonoidScheme
