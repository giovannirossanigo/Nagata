import NagataVerification.Lemma4_12
import NagataVerification.Definition2_2

set_option linter.style.header false

/-! # Example 4.10 — testing only a topologically dense open -/

namespace NagataVerification.PointedMonoidScheme.DenseValuativeExample

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum

private abbrev X := FreePointedMonoid.var false
private abbrev Z := FreePointedMonoid.var true

/-- The pointed monoid on two generators subject to the relation ab = a. -/
def relation : Con (FreePointedMonoid Bool) := conGen (fun s t => s = X * Z ∧ t = X)

abbrev A := relation.Quotient
def a : A := congruenceQuotientMap relation X
def b : A := congruenceQuotientMap relation Z

theorem mul_eq : a * b = a := by
  change congruenceQuotientMap relation X * congruenceQuotientMap relation Z = _
  rw [← map_mul]
  exact (congruenceQuotientMap_eq_iff _ _ _).mpr (ConGen.Rel.of _ _ ⟨rfl, rfl⟩)

private def pair {M : Type} (x y : M) : Bool → M
  | false => x
  | true => y

private def evaluate {M : Type} [CommMonoidWithZero M] (x y : M) (h : x * y = x) : A →*₀ M :=
  let v := FreePointedMonoid.eval (pair x y)
  congruenceQuotientLift relation v ((Con.conGen_le (c := Con.ker v)).mpr (by
    rintro _ _ ⟨rfl, rfl⟩
    change v (X * Z) = v X
    simpa only [v, map_mul, FreePointedMonoid.eval_var, pair] using h))

@[simp] private theorem evaluate_a {M : Type} [CommMonoidWithZero M] (x y : M) (h : x * y = x) :
    evaluate x y h a = x := FreePointedMonoid.eval_var (pair x y) false

@[simp] private theorem evaluate_b {M : Type} [CommMonoidWithZero M] (x y : M) (h : x * y = x) :
    evaluate x y h b = y := FreePointedMonoid.eval_var (pair x y) true

/-- A homomorphism out of the quotient is determined by its two generators. -/
theorem hom_ext {M : Type} [CommMonoidWithZero M] {f g : A →*₀ M}
    (ha : f a = g a) (hb : f b = g b) : f = g := by
  let q := congruenceQuotientMap relation
  have eq : f.comp q = g.comp q := FreePointedMonoid.hom_ext (by
    intro i
    cases i
    · exact ha
    · exact hb)
  ext t
  obtain ⟨t, rfl⟩ := congruenceQuotientMap_surjective relation t
  exact DFunLike.congr_fun eq t

/-- Maps out of the quotient classify pairs satisfying ab = a. -/
theorem presentation {M : Type} [CommMonoidWithZero M] (x y : M) (h : x * y = x) :
    ∃! k : A →*₀ M, k a = x ∧ k b = y :=
  ⟨evaluate x y h, ⟨evaluate_a _ _ _, evaluate_b _ _ _⟩, fun _ hk =>
    hom_ext (hk.1.trans (evaluate_a _ _ _).symm) (hk.2.trans (evaluate_b _ _ _).symm)⟩

private def principal (z : A) : Opens (affine A).toSheafedSpace :=
  ⟨basicOpen z, isOpen_basicOpen z⟩

noncomputable abbrev Y := (affine A).restrict (principal b)
noncomputable abbrev inclusion := (affine A).ofRestrict (principal b)
noncomputable def U : Opens Y.toSheafedSpace := (Opens.map inclusion.val.hom.base).obj (principal a)

private abbrev F := PointedCommMonCat.fieldOne.{0}
private def augmentation := evaluate (1 : F) 1 (one_mul 1)
def genericPoint : PointedMonoidSpectrum A := comap augmentation maximalPoint

def middlePoint : PointedMonoidSpectrum A := comap (evaluate (0 : F) 1 (zero_mul 1)) maximalPoint
def closedPoint : PointedMonoidSpectrum A := comap (evaluate (0 : F) 0 (zero_mul 0)) maximalPoint

private noncomputable def indicator (p : PointedMonoidSpectrum A) : A →*₀ F := by
  classical
  refine { toFun := fun t => if t ∈ p.asIdeal then 0 else 1,
           map_one' := by simp [p.one_notMem], map_zero' := by simp [p.zero_mem], map_mul' := ?_ }
  intro x y
  have h : x * y ∈ p.asIdeal ↔ x ∈ p.asIdeal ∨ y ∈ p.asIdeal :=
    ⟨p.prime _ _, fun h => h.elim (fun hx => mul_comm x y ▸ p.asIdeal.mul_mem y hx)
      (p.asIdeal.mul_mem x)⟩
  by_cases hx : x ∈ p.asIdeal <;> by_cases hy : y ∈ p.asIdeal <;> simp [h, hx, hy]

private theorem point_ext {p q : PointedMonoidSpectrum A}
    (ha : a ∈ p.asIdeal ↔ a ∈ q.asIdeal) (hb : b ∈ p.asIdeal ↔ b ∈ q.asIdeal) : p = q := by
  classical
  have eq : indicator p = indicator q := hom_ext (by simp [indicator, ha]) (by simp [indicator, hb])
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro t
  have h := DFunLike.congr_fun eq t
  change (if t ∈ p.asIdeal then (0 : F) else 1) = (if t ∈ q.asIdeal then 0 else 1) at h
  by_cases hp : t ∈ p.asIdeal <;> by_cases hq : t ∈ q.asIdeal <;> simp [hp, hq] at h ⊢

/-- These are exactly the three prime ideals. The images of (a,b) in the
two-element pointed monoid are (1,1), (0,1), and (0,0). -/
theorem prime_classification (p : PointedMonoidSpectrum A) :
    p = genericPoint ∨ p = middlePoint ∨ p = closedPoint := by
  have ga : a ∉ genericPoint.asIdeal := by
    change ¬¬ IsUnit (augmentation a)
    simp [augmentation]
  have gb : b ∉ genericPoint.asIdeal := by
    change ¬¬ IsUnit (augmentation b)
    simp [augmentation]
  have ma : a ∈ middlePoint.asIdeal := by
    change ¬ IsUnit (evaluate (0 : F) 1 _ a)
    simp
  have mb : b ∉ middlePoint.asIdeal := by
    change ¬¬ IsUnit (evaluate (0 : F) 1 _ b)
    simp
  have ca : a ∈ closedPoint.asIdeal := by
    change ¬ IsUnit (evaluate (0 : F) 0 _ a)
    simp
  have cb : b ∈ closedPoint.asIdeal := by
    change ¬ IsUnit (evaluate (0 : F) 0 _ b)
    simp
  by_cases ha : a ∈ p.asIdeal
  · by_cases hb : b ∈ p.asIdeal
    · exact Or.inr (Or.inr (point_ext (iff_of_true ha ca) (iff_of_true hb cb)))
    · exact Or.inr (Or.inl (point_ext (iff_of_true ha ma) (iff_of_false hb mb)))
  · have hb : b ∉ p.asIdeal := fun hit => ha (mul_eq ▸ p.asIdeal.mul_mem a hit)
    exact Or.inl (point_ext (iff_of_false ha ga) (iff_of_false hb gb))

private theorem augmentation_zero (x : A) (h : augmentation x = 0) : x = 0 := by
  obtain ⟨w, rfl⟩ := congruenceQuotientMap_surjective relation x
  induction w using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe w =>
    change (w.toAdd.map (pair (1 : F) 1)).prod = 0 at h
    have eq : pair (1 : F) 1 = Function.const Bool 1 := by funext i; cases i <;> rfl
    simp [eq] at h

private theorem generic_specializes (p : PointedMonoidSpectrum A) : genericPoint ⤳ p := by
  apply specializes_iff_forall_open.mpr
  intro O hO hp
  obtain ⟨_, ⟨t, rfl⟩, ht, sub⟩ := principalOpen_basis.exists_subset_of_mem_open hp hO
  apply sub
  intro bad
  change ¬ IsUnit (augmentation t) at bad
  have hz : augmentation t = 0 := by simpa [isUnit_iff_ne_zero] using bad
  exact ht (augmentation_zero t hz ▸ p.zero_mem)

/-- The zero prime belongs to D(a) and specializes to every point of D(b). -/
theorem dense : Dense (U : Set Y.toSheafedSpace) := by
  have ha : genericPoint ∈ principal a := by
    change ¬¬ IsUnit (augmentation a)
    rw [show augmentation a = 1 from evaluate_a _ _ _]
    exact not_not_intro isUnit_one
  have hb : genericPoint ∈ principal b := by
    change ¬¬ IsUnit (augmentation b)
    rw [show augmentation b = 1 from evaluate_b _ _ _]
    exact not_not_intro isUnit_one
  let eta : Y.toSheafedSpace := ⟨genericPoint, hb⟩
  intro p
  have embedding := (ofRestrict_isOpenImmersion (affine A) (principal b)).base_open.isInducing
  have sp : eta ⤳ p := embedding.specializes_iff.mp (generic_specializes p.1)
  exact sp.mem_closed isClosed_closure (subset_closure (ha : eta ∈ U))

/-- The restricted valuation test follows from cancellativity in a valuation monoid. -/
theorem restricted_valuative_existence : HasValuativeExistenceOn inclusion U := by
  intro R K _ _ e he base generic hit square
  have : Nontrivial R := he.nontrivial
  let k := coordinateMap base.val
  have kb : affineMap k = base := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ base.property)
  rw [← kb] at square ⊢
  have unitA : ¬¬ IsUnit (e (k a)) := by
    have mem : (affineMap e ≫ affineMap k).val.hom.base maximalPoint ∈ principal a := by
      rw [← square]
      exact hit
    exact mem
  have nz := (not_not.mp unitA).ne_zero
  have eq := congrArg (fun t : A => e (k t)) mul_eq
  simp only [map_mul] at eq
  have unitB : k b = 1 := he.injective
    ((mul_left_cancel₀ nz (eq.trans (mul_one _).symm)).trans (map_one e).symm)
  have center : (affineMap k).val.hom.base maximalPoint ∈ principal b :=
    not_not_intro (unitB ▸ isUnit_one)
  obtain ⟨l, hl⟩ := affine_factors_open (affineMap k) inclusion ⟨⟨_, center⟩, rfl⟩
  exact ⟨l, hl, (cancel_mono inclusion).mp (by rw [Category.assoc, hl, square])⟩

private abbrev R := WithZero (Multiplicative ℕ)
private abbrev K := WithZero (Multiplicative ℤ)
private def valuationMap : R →*₀ K := WithZero.map' (Nat.castAddMonoidHom ℤ).toMultiplicative
private def z : R := (Multiplicative.ofAdd 1 : Multiplicative ℕ)

private theorem valuation : IsValuationIn valuationMap := by
  refine ⟨WithZero.map'_injective (fun _ _ h => Nat.cast_injective (R := ℤ) h), ?_⟩
  intro x hx
  induction x using WithZero.recZeroCoe with
  | zero => exact (hx rfl).elim
  | coe x =>
    by_cases pos : 0 ≤ x.toAdd
    · left
      refine ⟨((Multiplicative.ofAdd x.toAdd.toNat : Multiplicative ℕ) : R), ?_⟩
      apply WithZero.coe_injective.eq_iff.mpr
      exact Int.toNat_of_nonneg pos
    · right
      refine ⟨((Multiplicative.ofAdd (-x.toAdd).toNat : Multiplicative ℕ) : R), ?_⟩
      rw [← WithZero.coe_inv]
      apply WithZero.coe_injective.eq_iff.mpr
      exact Int.toNat_of_nonneg (by omega)

private theorem not_isUnit_z : ¬ IsUnit z := by
  intro hz
  obtain ⟨v, eq⟩ := (isUnit_iff_dvd_one.mp hz)
  induction v using WithZero.recZeroCoe with
  | zero => simp at eq
  | coe x =>
    have h : (1 : Multiplicative ℕ) = Multiplicative.ofAdd 1 * x :=
      WithZero.coe_injective eq
    have n : 0 = 1 + x.toAdd := congrArg Multiplicative.toAdd h
    omega

/-- The valuative test for properness fails on the ordinary discrete valuation
monoid generated by z. Its generic point factors through D(b). -/
theorem not_proper : ¬ IsProper inclusion := by
  intro hp
  let k := evaluate (0 : R) z (zero_mul z)
  let generic := affineMap valuationMap ≫ affineMap k
  have hb : generic.val.hom.base maximalPoint ∈ principal b := by
    change ¬¬ IsUnit (valuationMap (k b))
    rw [show k b = z from evaluate_b _ _ _]
    exact not_not_intro (isUnit_iff_ne_zero.mpr (WithZero.coe_ne_zero))
  obtain ⟨g, hg⟩ := affine_factors_open generic inclusion ⟨⟨_, hb⟩, rfl⟩
  obtain ⟨l, hl, _⟩ := hp.2.2.hasValuativeExistence _ _ valuationMap valuation (affineMap k) g hg
  have hit : (affineMap k).val.hom.base maximalPoint ∈ principal b :=
    (congrArg (fun m : affine R ⟶ affine A => m.val.hom.base maximalPoint) hl) ▸
      (l.val.hom.base maximalPoint).property
  have unit : ¬¬ IsUnit (k b) := hit
  exact not_isUnit_z ((evaluate_b _ _ _ : k b = z) ▸ not_not.mp unit)

end NagataVerification.PointedMonoidScheme.DenseValuativeExample
