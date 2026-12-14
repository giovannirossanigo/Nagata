import NagataVerification.Construction2_26
import NagataVerification.IdempotentDoubleGluing
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.Morphisms.Finite

set_option linter.style.header false

/-! # Realizing the orthogonal-idempotent counterexample to reflection

The contracted algebra of the four-element monoid is a product of three
copies of the coefficient ring. Restricting to the two distinguished opens
forgets the third coordinate.
-/

namespace NagataVerification.PointedMonoidScheme.IdempotentDouble

open PointedMonoidAlgebra
universe u

private abbrev F₁ := PointedCommMonCat.fieldOne.{u}
private abbrev Four := F₁.{u} × F₁.{u}
private abbrev leftIdem : Four.{u} := (1, 0)
private abbrev rightIdem : Four.{u} := (0, 1)

private theorem zero_or_one (x : F₁.{u}) : x = 0 ∨ x = 1 := by
  cases x with
  | none => exact Or.inl rfl
  | some p => cases p; exact Or.inr rfl

variable (k : Type u) [CommRing k]

private def value : F₁.{u} →*₀ k := WithZero.lift' (1 : PUnit →* k)

private def character : Four.{u} →*₀ ((k × k) × k) where
  toFun x := ((value k x.1, value k x.2), value k x.1 * value k x.2)
  map_zero' := by change ((value k 0, value k 0), value k 0 * value k 0) = 0; simp
  map_one' := by change ((value k 1, value k 1), value k 1 * value k 1) = 1; simp
  map_mul' x y := by
    apply Prod.ext
    · exact Prod.ext ((value k).map_mul _ _) ((value k).map_mul _ _)
    · change value k (x.1 * y.1) * value k (x.2 * y.2) = _
      simp only [map_mul]
      change _ = (value k x.1 * value k x.2) * (value k y.1 * value k y.2)
      ac_rfl

private noncomputable abbrev R := PointedMonoidAlgebra k Four.{u}
private noncomputable abbrev E := monomial k Four.{u} leftIdem
private noncomputable abbrev D := monomial k Four.{u} rightIdem

/-- The first two characters are the monoid projections. The third takes
the value one only on the unit. -/
noncomputable def characters : R k →ₐ[k] (k × k) × k := lift k (character k)

@[simp] private theorem char_e : characters k (E k) = ((1, 0), 0) := by
  change lift k _ (monomial k Four leftIdem) = _
  rw [lift_monomial]
  change ((value k 1, value k 0), value k 1 * value k 0) = _
  simp

@[simp] private theorem char_d : characters k (D k) = ((0, 1), 0) := by
  change lift k _ (monomial k Four rightIdem) = _
  rw [lift_monomial]
  change ((value k 0, value k 1), value k 0 * value k 1) = _
  simp

private noncomputable def reconstruct : (k × k) × k →ₗ[k] R k where
  toFun x := x.1.1 • E k + x.1.2 • D k + x.2 • (1 - E k - D k)
  map_add' x y := by
    dsimp
    simp only [add_smul]
    abel
  map_smul' r x := by
    dsimp
    simp only [smul_add, smul_smul]

private theorem reconstruct_character (x : R k) : reconstruct k (characters k x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mkₐ k (zeroMonomialIdeal k Four.{u})
  change reconstruct k (characters k (q x)) = q x
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change reconstruct k (characters k (monomial k Four m)) = monomial k Four m
    obtain ⟨a,b⟩ := m
    rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl
    · change reconstruct k (characters k (monomial k Four 0)) = monomial k Four 0
      simp
    · change reconstruct k (characters k (D k)) = D k
      simp [reconstruct]
    · change reconstruct k (characters k (E k)) = E k
      simp [reconstruct]
    · change reconstruct k (characters k (monomial k Four 1)) = monomial k Four 1
      simp [reconstruct]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

private theorem character_reconstruct (x : (k × k) × k) : characters k (reconstruct k x) = x := by
  obtain ⟨⟨s, t⟩, r⟩ := x
  change characters k (s • E k + t • D k + r • (1 - E k - D k)) = _
  simp only [map_add, map_smul, map_sub, map_one, char_e, char_d]
  ext <;> simp

/-- The contracted algebra of the four-element pointed monoid is a product
of three copies of the coefficient ring. -/
noncomputable def algebraEquivTriple :
    PointedMonoidAlgebra k (PointedCommMonCat.fieldOne.{u} × PointedCommMonCat.fieldOne.{u}) ≃ₐ[k]
      (k × k) × k :=
  AlgEquiv.ofBijective (characters k)
    ⟨Function.LeftInverse.injective (reconstruct_character k),
     Function.RightInverse.surjective (character_reconstruct k)⟩

/-- Restriction to the components picked out by the two original projections. -/
noncomputable def restrictPair : R k →ₐ[k] k × k :=
  (AlgHom.fst k (k × k) k).comp (characters k)

/-- Evaluation of the two original coordinates sends a monomial to the
corresponding pair of zero-one scalars. -/
theorem restrictPair_monomial (x y : PointedCommMonCat.fieldOne.{u}) :
    restrictPair k (monomial k Four (x,y)) = (value k x, value k y) := by
  change (lift k (character k) (monomial k Four (x,y))).1 = _
  rw [lift_monomial]
  rfl

/-- The map on the two original components is onto. -/
theorem restrictPair_surjective : Function.Surjective (restrictPair k) := by
  intro t
  obtain ⟨s, hs⟩ := (algebraEquivTriple k).surjective (t, 0)
  exact ⟨s, congrArg Prod.fst hs⟩

/-- The overlap becomes a closed immersion on ordinary affine spectra. -/
theorem restrictPair_isClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom)) :=
  AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ (restrictPair_surjective k)

/-- The third idempotent is nonzero and restricts to zero. -/
theorem restrictPair_kernel_witness [Nontrivial k] :
    let z := 1 - monomial k Four leftIdem - monomial k Four rightIdem
    z ≠ 0 ∧ restrictPair k z = 0 := by
  change 1 - E k - D k ≠ 0 ∧ (characters k (1 - E k - D k)).1 = 0
  have eq : characters k (1 - E k - D k) = ((0, 0), 1) := by
    simp only [map_sub, map_one, char_e, char_d]
    ext <;> simp
  refine ⟨?_, congrArg Prod.fst eq⟩
  intro h
  have : (0 : k) = 1 := by simpa [h] using congrArg Prod.snd eq
  exact zero_ne_one this

/-- The third component is the entire kernel of restriction. -/
theorem ker_restrictPair :
    RingHom.ker (restrictPair k).toRingHom = Ideal.span {1 - E k - D k} := by
  let z := 1 - E k - D k
  have hz : characters k z = ((0, 0), 1) := by
    dsimp only [z]
    simp only [map_sub, map_one, char_e, char_d]
    ext <;> simp
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro x hx
    have pair : (characters k x).1 = (0,0) := hx
    have xeq : x = (characters k x).2 • z := by
      apply (reconstruct_character k x).symm.trans
      change (characters k x).1.1 • E k + (characters k x).1.2 • D k +
        (characters k x).2 • z = _
      simp [pair]
    rw [xeq]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Set.mem_singleton z))
  · rintro _ (rfl : _ = _)
    exact congrArg Prod.fst hz

/-- The realized overlap is exactly the union of the principal opens of the
two distinguished monomials. -/
theorem range_restrictPair :
    Set.range (PrimeSpectrum.comap (restrictPair k).toRingHom) =
      (PrimeSpectrum.basicOpen (E k) : Set _) ∪ (PrimeSpectrum.basicOpen (D k) : Set _) := by
  let z := 1 - E k - D k
  have hz : characters k z = ((0,0), 1) := by
    dsimp only [z]
    simp only [map_sub, map_one, char_e, char_d]
    ext <;> simp
  have ze : z * E k = 0 := (algebraEquivTriple k).injective (by
    change characters k (z * E k) = characters k 0
    rw [map_mul, hz, char_e, map_zero]
    ext <;> simp)
  have zd : z * D k = 0 := (algebraEquivTriple k).injective (by
    change characters k (z * D k) = characters k 0
    rw [map_mul, hz, char_d, map_zero]
    ext <;> simp)
  rw [range_comap_of_surjective _ _ (restrictPair_surjective k), ker_restrictPair]
  ext p
  change Ideal.span {z} ≤ p.asIdeal ↔ E k ∉ p.asIdeal ∨ D k ∉ p.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  constructor
  · intro hz'
    by_contra! h
    have one : z + E k + D k = 1 := by dsimp [z]; abel
    exact p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr
      (one ▸ p.asIdeal.add_mem (p.asIdeal.add_mem hz' h.1) h.2))
  · rintro (he | hd)
    · exact (p.isPrime.mem_or_mem (ze ▸ p.asIdeal.zero_mem)).resolve_right he
    · exact (p.isPrime.mem_or_mem (zd ▸ p.asIdeal.zero_mem)).resolve_right hd

/-- The ring map of the doubled ordinary scheme acts as the identity on
the two common components and diagonally on the third. -/
def foldCoordinates : (k × k) × k →ₐ[k] (k × k) × (k × k) :=
  (AlgHom.fst k (k × k) k).prod
    ((AlgHom.snd k (k × k) k).prod (AlgHom.snd k (k × k) k))

/-- The map of affine schemes obtained by doubling the third component
is finite. No hypothesis of a domain on the coefficients is needed. -/
theorem foldCoordinates_finite :
    AlgebraicGeometry.IsFinite (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (foldCoordinates k).toRingHom)) := by
  apply (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr
  change (foldCoordinates k).toRingHom.Finite
  apply RingHom.Finite.of_comp_finite (f := algebraMap k ((k × k) × k))
  change (algebraMap k ((k × k) × (k × k))).Finite
  exact inferInstanceAs (Module.Finite k ((k × k) × (k × k)))


open CategoryTheory Limits AlgebraicGeometry

/-- The split presentation identifies the realized affine with its three
ordinary components, grouped into the overlap and its complement. -/
noncomputable def components :
    Spec (CommRingCat.of (k × k)) ⨿ Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of (R k)) :=
  asIso (coprodSpec (k × k) k) ≪≫
    Scheme.Spec.mapIso ((algebraEquivTriple k).toRingEquiv.toCommRingCatIso.op)

/-- Under the split presentation the realized overlap is the inclusion
of the first summand. -/
theorem overlap_components :
    coprod.inl ≫ (components k).hom =
      Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom) := by
  change coprod.inl ≫ coprodSpec (k × k) k ≫
    Spec.map (CommRingCat.ofHom (algebraEquivTriple k).toRingEquiv.toRingHom) = _
  rw [coprodSpec_inl_assoc, ← Spec.map_comp]
  rfl

theorem restrictPair_isOpenImmersion :
    AlgebraicGeometry.IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom)) := by
  rw [← overlap_components]
  infer_instance

/-- On realizing the two affine charts, their gluing is the pushout along
the actual restriction map to the union of the idempotent opens. The fold
of this ordinary gluing is a finite morphism. -/
theorem finite_realized_double :
    let O := Spec (CommRingCat.of (k × k))
    let P := Spec (CommRingCat.of (R k))
    let r : O ⟶ P := Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom)
    ∃ (T : Scheme.{u}) (j₁ j₂ : P ⟶ T) (f : T ⟶ P),
      IsPushout r r j₁ j₂ ∧ AlgebraicGeometry.IsOpenImmersion j₁ ∧
      AlgebraicGeometry.IsOpenImmersion j₂ ∧ j₁ ≫ f = 𝟙 P ∧ j₂ ≫ f = 𝟙 P ∧
      AlgebraicGeometry.IsFinite f := by
  dsimp only
  let O := Spec (CommRingCat.of (k × k))
  let B := Spec (CommRingCat.of k)
  let e := components k
  let l := OrdinaryClopenDouble.chart₁ O B
  let r := OrdinaryClopenDouble.chart₂ O B
  let f := OrdinaryClopenDouble.fold O B
  have : AlgebraicGeometry.IsFinite f := OrdinaryClopenDouble.fold_finite _ _
  refine ⟨O ⨿ (B ⨿ B), e.inv ≫ l, e.inv ≫ r, f ≫ e.hom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (OrdinaryClopenDouble.isPushout O B).of_iso (Iso.refl O) e e (Iso.refl _)
    · simpa using overlap_components k
    · simpa using overlap_components k
    · simp [l]
    · simp [r]
  · infer_instance
  · infer_instance
  · have hl : l ≫ f = 𝟙 _ := OrdinaryClopenDouble.chart₁_fold _ _
    rw [Category.assoc, ← Category.assoc l f, hl, Category.id_comp, e.inv_hom_id]
  · have hr : r ≫ f = 𝟙 _ := OrdinaryClopenDouble.chart₂_fold _ _
    rw [Category.assoc, ← Category.assoc r f, hr, Category.id_comp, e.inv_hom_id]
  · infer_instance

end NagataVerification.PointedMonoidScheme.IdempotentDouble
