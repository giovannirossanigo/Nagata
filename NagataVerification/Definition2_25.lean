import NagataVerification.Definition2_2
import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero

set_option linter.style.header false

/-! # Definition 2.25 — homogeneous coordinate charts of polynomial projective space

The coordinates on the chart where the variable `i` is inverted are the
degree-zero fractions. The map from the polynomial monoid in the remaining
ratios is injective, and its image consists of fractions with a homogeneous
numerator of exactly the degree of the denominator.
-/

namespace NagataVerification.HomogeneousPolynomial

open CategoryTheory
universe u

set_option backward.isDefEq.respectTransparency false

private abbrev awayHom {M : Type*} [CommMonoidWithZero M] (t : M) :
    M →*₀ Localization.Away t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)

private noncomputable def awayLift {M B : Type*} [CommMonoidWithZero M] [CommMonoidWithZero B]
    (t : M) (h : M →*₀ B) (hu : ∀ d : Submonoid.powers t, IsUnit (h d)) :
    Localization.Away t →*₀ B := (Localization.Away.monoidOf t).lift₀ h hu

variable (A ι : Type u) [CommMonoidWithZero A] (i : ι)

/-- Coordinates named by all the ratios except the distinguished ratio, which equals one. -/
abbrev Chart := PolynomialPointedMonoid A {j : ι // j ≠ i}

abbrev localization := Localization.Away.monoidOf (PolynomialPointedMonoid.var A i)

abbrev toLocalization : PolynomialPointedMonoid A ι →*₀ Localization.Away
    (PolynomialPointedMonoid.var A i) := awayHom (PolynomialPointedMonoid.var A i)

/-- The fraction `T_j / T_i` in the actual principal localization. -/
noncomputable def fraction (j : ι) : Localization.Away (PolynomialPointedMonoid.var A i) :=
  (localization A ι i).mk' (PolynomialPointedMonoid.var A j) ⟨_, Submonoid.mem_powers _⟩

theorem fraction_spec (j : ι) :
    toLocalization A ι i (PolynomialPointedMonoid.var A i) * fraction A ι i j =
      toLocalization A ι i (PolynomialPointedMonoid.var A j) :=
  (localization A ι i).mk'_spec' _ _

theorem fraction_self : fraction A ι i i = 1 := by
  apply ((localization A ι i).map_units ⟨_, Submonoid.mem_powers _⟩).isRegular.left
  exact (fraction_spec A ι i i).trans (mul_one _).symm

/-- The coefficient and ratio homomorphism into the polynomial localization. -/
noncomputable def inclusion : Chart A ι i →*₀ Localization.Away (PolynomialPointedMonoid.var A i) :=
  PolynomialPointedMonoid.eval ((toLocalization A ι i).comp (PolynomialPointedMonoid.coefficient A ι))
    (fun j => fraction A ι i j.val)

noncomputable def ratio (j : ι) : Chart A ι i := by
  classical
  exact if h : j = i then 1 else PolynomialPointedMonoid.var A ⟨j,h⟩

@[simp] theorem ratio_self : ratio A ι i i = 1 := by classical simp [ratio]
theorem ratio_other {j : ι} (hj : j ≠ i) :
    ratio A ι i j = PolynomialPointedMonoid.var A ⟨j,hj⟩ := by classical simp [ratio,hj]

theorem inclusion_ratio (j : ι) : inclusion A ι i (ratio A ι i j) = fraction A ι i j := by
  by_cases h : j = i
  · subst j; rw [ratio_self, map_one, fraction_self]
  · rw [ratio_other A ι i h]
    exact PolynomialPointedMonoid.eval_var _ _ _

private noncomputable def dehom : PolynomialPointedMonoid A ι →*₀ Chart A ι i :=
  PolynomialPointedMonoid.eval (PolynomialPointedMonoid.coefficient _ _) (ratio A ι i)

private theorem units (d : Submonoid.powers (PolynomialPointedMonoid.var A i)) :
    IsUnit (dehom A ι i d) := by
  obtain ⟨n, hn⟩ := d.property
  rw [← hn, map_pow]
  apply IsUnit.pow
  change IsUnit (PolynomialPointedMonoid.eval _ _ _)
  rw [PolynomialPointedMonoid.eval_var, ratio_self]
  exact isUnit_one

private noncomputable def evaluateAtOne :
    Localization.Away (PolynomialPointedMonoid.var A i) →*₀ Chart A ι i :=
  awayLift _ (dehom A ι i) (units A ι i)

private theorem evaluateAtOne_coefficient (x : PolynomialPointedMonoid A ι) :
    evaluateAtOne A ι i (toLocalization A ι i x) = dehom A ι i x :=
  Submonoid.LocalizationMap.lift_eq (localization A ι i) (g := (dehom A ι i).toMonoidHom) (units A ι i) x

private theorem evaluateAtOne_fraction (j : ι) :
    evaluateAtOne A ι i (fraction A ι i j) = ratio A ι i j := by
  have h := congrArg (evaluateAtOne A ι i) (fraction_spec A ι i j)
  simpa only [map_mul, evaluateAtOne_coefficient, dehom, PolynomialPointedMonoid.eval_var,
    ratio_self, one_mul] using h

/-- The polynomial coordinates are faithfully represented by the homogeneous fractions. -/
theorem inclusion_injective : Function.Injective (inclusion A ι i) := by
  have eq : (evaluateAtOne A ι i).comp (inclusion A ι i) = MonoidWithZeroHom.id _ := by
    apply PolynomialPointedMonoid.hom_ext
    · apply MonoidWithZeroHom.ext
      intro a
      change evaluateAtOne A ι i (PolynomialPointedMonoid.eval _ _
        (PolynomialPointedMonoid.coefficient _ _ a)) = _
      rw [PolynomialPointedMonoid.eval_coefficient]
      exact (evaluateAtOne_coefficient A ι i _).trans (PolynomialPointedMonoid.eval_coefficient _ _ _)
    · intro j
      change evaluateAtOne A ι i (PolynomialPointedMonoid.eval _ _ (PolynomialPointedMonoid.var _ j)) = _
      rw [PolynomialPointedMonoid.eval_var]
      exact (evaluateAtOne_fraction A ι i j).trans (ratio_other A ι i j.property)
  exact Function.LeftInverse.injective (show Function.LeftInverse (evaluateAtOne A ι i)
    (inclusion A ι i) from DFunLike.congr_fun eq)

private theorem normalized_product (w : List ι) :
    (w.map (fraction A ι i)).prod * (toLocalization A ι i (PolynomialPointedMonoid.var A i)) ^ w.length =
      toLocalization A ι i ((w.map (PolynomialPointedMonoid.var A)).prod) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, map_mul]
    calc
      _ = (toLocalization A ι i (PolynomialPointedMonoid.var A i) * fraction A ι i j) *
        ((w.map (fraction A ι i)).prod *
          (toLocalization A ι i (PolynomialPointedMonoid.var A i)) ^ w.length) := by ac_rfl
      _ = _ := by rw [fraction_spec, ih]

/-- A localized element has degree zero when it has a representative with
denominator `T_i^n` and numerator a coefficient times exactly `n` variables. -/
def IsDegreeZero (x : Localization.Away (PolynomialPointedMonoid.var A i)) : Prop :=
  ∃ (a : A) (w : List ι),
    x * (toLocalization A ι i (PolynomialPointedMonoid.var A i)) ^ w.length =
      toLocalization A ι i (PolynomialPointedMonoid.coefficient A ι a *
        (w.map (PolynomialPointedMonoid.var A)).prod)

private theorem degreeZero_iff_normalized (x : Localization.Away (PolynomialPointedMonoid.var A i)) :
    IsDegreeZero A ι i x ↔ ∃ (a : A) (w : List ι),
      x = toLocalization A ι i (PolynomialPointedMonoid.coefficient A ι a) *
        (w.map (fraction A ι i)).prod := by
  have calcEq (a : A) (w : List ι) :
      (toLocalization A ι i (PolynomialPointedMonoid.coefficient A ι a) *
        (w.map (fraction A ι i)).prod) *
        (toLocalization A ι i (PolynomialPointedMonoid.var A i)) ^ w.length =
      toLocalization A ι i (PolynomialPointedMonoid.coefficient A ι a *
        (w.map (PolynomialPointedMonoid.var A)).prod) := by
    rw [mul_assoc, normalized_product, map_mul]
  constructor
  · rintro ⟨a,w,h⟩
    refine ⟨a,w,?_⟩
    have hu := ((localization A ι i).map_units ⟨_, Submonoid.mem_powers _⟩).pow w.length
    exact hu.isRegular.right (h.trans (calcEq a w).symm)
  · rintro ⟨a,w,rfl⟩
    exact ⟨a,w,calcEq a w⟩

/-- The homogeneous degree-zero fractions are exactly the image of the chart
coordinate monoid. This includes arbitrary coefficients with zero divisors. -/
theorem mem_range_iff_degreeZero (x : Localization.Away (PolynomialPointedMonoid.var A i)) :
    x ∈ Set.range (inclusion A ι i) ↔ IsDegreeZero A ι i x := by
  change x ∈ MonoidHom.mrange (inclusion A ι i).toMonoidHom ↔ _
  rw [degreeZero_iff_normalized]
  constructor
  · intro hx
    change x ∈ MonoidHom.mrange (PolynomialPointedMonoid.eval _ _).toMonoidHom at hx
    rw [PolynomialPointedMonoid.range_eval] at hx
    induction hx using Submonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨a,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨a,[],(mul_one _).symm⟩
      · exact ⟨1,[j.val],by simp⟩
    | one => exact ⟨1,[],by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,v,rfl⟩ := hx
      obtain ⟨b,w,rfl⟩ := hy
      exact ⟨a*b,v++w,by simp only [map_mul,List.map_append,List.prod_append]; ac_rfl⟩
  · rintro ⟨a,w,rfl⟩
    refine ⟨PolynomialPointedMonoid.coefficient A _ a * (w.map (ratio A ι i)).prod, ?_⟩
    rw [map_mul, map_list_prod]
    change PolynomialPointedMonoid.eval _ _ (PolynomialPointedMonoid.coefficient _ _ a) *
      ((w.map (ratio A ι i)).map (inclusion A ι i)).prod = _
    rw [PolynomialPointedMonoid.eval_coefficient, List.map_map]
    have eq : w.map ((inclusion A ι i) ∘ ratio A ι i) = w.map (fraction A ι i) :=
      List.map_congr_left (fun j _ => inclusion_ratio A ι i j)
    rw [eq]
    rfl

end NagataVerification.HomogeneousPolynomial
