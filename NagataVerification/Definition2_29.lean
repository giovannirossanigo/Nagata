import NagataVerification.Proposition3_10

set_option linter.style.header false

/-!
# Definition 2.29 — schematic image

The universal property is defined for any map. Existence for maps satisfying
the manuscript's hypotheses is a separate assertion.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits
universe u
variable {X Y Z T : PointedMonoidScheme.{u}}

/-- A closed factorization initial among all closed factorizations over the target. -/
structure IsSchematicImage (f : X ⟶ Y) (a : X ⟶ Z) (i : Z ⟶ Y) : Prop where
  closed : IsClosedImmersion i
  fac : a ≫ i = f
  lift : ∀ {T : PointedMonoidScheme.{u}} (g : X ⟶ T) (j : T ⟶ Y),
    IsClosedImmersion j → g ≫ j = f → ∃! l : Z ⟶ T, l ≫ j = i ∧ a ≫ l = g

/-- The two representations of a schematic image are uniquely isomorphic
over the target, compatibly with the given source maps. -/
theorem IsSchematicImage.existsUnique_iso {f : X ⟶ Y} {a : X ⟶ Z} {i : Z ⟶ Y}
    (h : IsSchematicImage f a i) {b : X ⟶ T} {j : T ⟶ Y} (h' : IsSchematicImage f b j) :
    ∃! e : Z ≅ T, e.hom ≫ j = i ∧ a ≫ e.hom = b := by
  obtain ⟨l,⟨lj,al⟩,_⟩ := h.lift b j h'.closed h'.fac
  obtain ⟨r,⟨ri,_⟩,_⟩ := h'.lift a i h.closed h.fac
  have : Mono i := h.closed.mono
  have : Mono j := h'.closed.mono
  let e : Z ≅ T := ⟨l,r,(cancel_mono i).mp (by rw [Category.assoc,ri,lj,Category.id_comp]),
    (cancel_mono j).mp (by rw [Category.assoc,lj,ri,Category.id_comp])⟩
  exact ⟨e,⟨lj,al⟩,fun d hd => Iso.ext ((cancel_mono j).mp (hd.1.trans lj.symm))⟩

/-- A schematic image taken inside a closed subscheme is also the image in
the ambient scheme, via the composite closed immersion. -/
theorem IsSchematicImage.comp_closed {f : X ⟶ Y} {a : X ⟶ Z} {i : Z ⟶ Y}
    (h : IsSchematicImage f a i) (j : Y ⟶ T) (hj : IsClosedImmersion j) :
    IsSchematicImage (f ≫ j) a (i ≫ j) := by
  refine ⟨h.closed.comp hj,by rw [← Category.assoc,h.fac],?_⟩
  intro V g v hv eq
  let sq := IsPullback.of_hasPullback j v
  let m := pullback.lift f g eq.symm
  obtain ⟨l,⟨lf,_⟩,_⟩ := h.lift m (pullback.fst j v) (hv.baseChange sq.flip) (pullback.lift_fst f g _)
  have : Mono v := hv.mono
  have comp : (l ≫ pullback.snd j v) ≫ v = i ≫ j := by
    rw [Category.assoc,← sq.w,← Category.assoc,lf]
  exact ⟨l ≫ pullback.snd j v,⟨comp,(cancel_mono v).mp (by
    rw [Category.assoc,comp,← Category.assoc,h.fac,eq])⟩,
    fun n hn => (cancel_mono v).mp (hn.1.trans comp.symm)⟩

end NagataVerification.PointedMonoidScheme
