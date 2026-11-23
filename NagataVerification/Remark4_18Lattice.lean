import NagataVerification.Remark4_18Geometry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # The lattice torus in the rank-one fan compactification

The intersection of the two projective-line charts has monoid of
characters ℤ with an absorbing zero adjoined. The two primitive ray
coordinates restrict to the characters +1 and −1.
-/

namespace NagataVerification.RankOneFan

open CategoryTheory PointedMonoidScheme PointedMonoidSpectrum ProjectiveSpace

/-- The pointed character monoid of the rank-one torus. -/
abbrev Laurent := WithZero (Multiplicative ℤ)

/-- The character of exponent n. -/
def character (n : ℤ) : Laurent := (Multiplicative.ofAdd n : Multiplicative ℤ)

private noncomputable abbrev t := ratio Bool false true
private abbrev T := Localization.Away t
private noncomputable abbrev loc := Localization.Away.monoidOf t
private noncomputable abbrev rayMap : freeChart Bool false →*₀ T := MonoidWithZeroHom.ofClass loc

/-- Inclusion of the coordinate monoid of the nonnegative ray into the lattice monoid. -/
def positiveCoordinates : freeChart Bool false →*₀ Laurent :=
  FreePointedMonoid.eval (fun _ => character 1)

/-- Inclusion of the coordinate monoid of the nonpositive ray into the lattice monoid. -/
def negativeCoordinates : freeChart Bool true →*₀ Laurent :=
  FreePointedMonoid.eval (fun _ => character (-1))

@[simp] theorem positiveCoordinates_generator : positiveCoordinates t = character 1 := by
  simp [positiveCoordinates, t, ratio]

@[simp] theorem negativeCoordinates_generator :
    negativeCoordinates (ratio Bool true false) = character (-1) := by
  simp [negativeCoordinates, ratio]

private theorem units (s : Submonoid.powers t) : IsUnit (positiveCoordinates s) := by
  obtain ⟨n,hn⟩ := s.property
  rw [← hn, map_pow, positiveCoordinates_generator]
  exact (isUnit_iff_ne_zero.mpr WithZero.coe_ne_zero).pow n

/-- The localization morphism sends the positive generator to the primitive lattice character. -/
noncomputable def toLattice : T →*₀ Laurent := loc.lift₀ positiveCoordinates units

theorem toLattice_on_ray (a : freeChart Bool false) :
    toLattice (rayMap a) = positiveCoordinates a :=
  Submonoid.LocalizationMap.lift_eq loc (g := positiveCoordinates.toMonoidHom) units a

private noncomputable def generatorUnit : Tˣ := (loc.map_units ⟨t, Submonoid.mem_powers _⟩).unit

private theorem generatorUnit_val : (generatorUnit : T) = rayMap t :=
  IsUnit.unit_spec _

private noncomputable def fromLattice : Laurent →*₀ T :=
  WithZero.lift' ((Units.coeHom T).comp (zpowersHom _ generatorUnit))

private theorem fromLattice_one : fromLattice (character 1) = rayMap t := by
  change ((generatorUnit ^ (1 : ℤ) : Tˣ) : T) = rayMap t
  rw [zpow_one, generatorUnit_val]

private theorem fromLattice_toLattice : Function.LeftInverse fromLattice toLattice := by
  have hbase : fromLattice.comp positiveCoordinates = rayMap := by
    apply FreePointedMonoid.hom_ext
    rintro ⟨j,hj⟩
    cases j with
    | false => exact (hj rfl).elim
    | true =>
      change fromLattice (positiveCoordinates (FreePointedMonoid.var ⟨true,hj⟩)) = _
      have eq : t = FreePointedMonoid.var ⟨true,hj⟩ := by simp [t,ratio]
      rw [← eq, positiveCoordinates_generator, fromLattice_one]
  have h : (fromLattice.comp toLattice).toMonoidHom = MonoidHom.id T :=
    loc.epic_of_localizationMap (MonoidHom.ext fun a => by
      change fromLattice (toLattice (rayMap a)) = rayMap a
      rw [toLattice_on_ray]
      exact DFunLike.congr_fun hbase a)
  exact DFunLike.congr_fun h

private theorem toLattice_fromLattice : Function.RightInverse fromLattice toLattice := by
  let u : Laurentˣ := WithZero.unitsWithZeroEquiv.symm (Multiplicative.ofAdd (1 : ℤ))
  have hu : Units.map toLattice.toMonoidHom generatorUnit = u := by
    apply Units.ext
    change toLattice (generatorUnit : T) = character 1
    rw [generatorUnit_val, toLattice_on_ray, positiveCoordinates_generator]
  intro x
  cases x with
  | none => exact (map_zero fromLattice ▸ map_zero toLattice)
  | some z =>
    change toLattice ((generatorUnit ^ z.toAdd : Tˣ) : T) = (z : Laurent)
    have hm := congrArg (fun w : Laurentˣ => (w : Laurent))
      (map_zpow (Units.map toLattice.toMonoidHom) generatorUnit z.toAdd)
    refine hm.trans ?_
    rw [hu]
    have eh : u ^ z.toAdd = WithZero.unitsWithZeroEquiv.symm z := by
      apply WithZero.unitsWithZeroEquiv.injective
      rw [map_zpow, MulEquiv.apply_symm_apply]
      change Multiplicative.ofAdd (1 : ℤ) ^ z.toAdd = z
      exact congrArg Multiplicative.ofAdd (by simp : z.toAdd • (1 : ℤ) = z.toAdd)
    exact congrArg (fun w : Laurentˣ => (w : Laurent)) eh

/-- The degree-one chart localized at its primitive parameter is the full lattice torus. -/
noncomputable def latticeEquiv : Localization.Away (ratio Bool false true) ≃* Laurent where
  toFun := toLattice
  invFun := fromLattice
  left_inv := fromLattice_toLattice
  right_inv := toLattice_fromLattice
  map_mul' := map_mul toLattice

/-- The two lattice characters recover the entire scheme-theoretic
intersection of the projective-line charts. -/
theorem latticeTorus_isPullback :
    IsPullback (affineMap positiveCoordinates) (affineMap negativeCoordinates)
      (absoluteChart Bool false) (absoluteChart Bool true) := by
  obtain ⟨h,sq,hr⟩ := absoluteChart_transition Bool false true
  have he : toLattice.comp rayMap = positiveCoordinates := MonoidWithZeroHom.ext toLattice_on_ray
  have hneg : toLattice.comp h = negativeCoordinates := by
    apply FreePointedMonoid.hom_ext
    rintro ⟨j,hj⟩
    cases j with
    | true => exact (hj rfl).elim
    | false =>
      have eq' := congrArg toLattice (hr false)
      change toLattice (rayMap t * h (ratio Bool true false)) = toLattice (rayMap (ratio Bool false false)) at eq'
      rw [map_mul, toLattice_on_ray, positiveCoordinates_generator, toLattice_on_ray,
        show ratio Bool false false = 1 by simp [ratio], map_one] at eq'
      have prod : character 1 * character (-1) = 1 := rfl
      have hz : toLattice (h (ratio Bool true false)) = character (-1) :=
        mul_left_cancel₀ (show character 1 ≠ 0 from WithZero.coe_ne_zero) (eq'.trans prod.symm)
      change toLattice (h _) = negativeCoordinates _
      have eq : ratio Bool true false = FreePointedMonoid.var ⟨false,hj⟩ := by simp [ratio]
      rw [← eq]
      exact hz.trans negativeCoordinates_generator.symm
  let θ : PointedCommMonCat.of T ⟶ PointedCommMonCat.of Laurent := toLattice
  have : IsIso θ := PointedCommMonCat.isIso_of_bijective θ latticeEquiv.bijective
  have : IsIso (affineMap toLattice) := spectrumFunctor.map_isIso θ.op
  let e := asIso (affineMap toLattice)
  refine sq.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Subtype.ext (affineSheafedSpaceMap_comp rayMap toLattice)).symm.trans (congrArg affineMap he)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Subtype.ext (affineSheafedSpaceMap_comp h toLattice)).symm.trans (congrArg affineMap hneg)

end NagataVerification.RankOneFan
