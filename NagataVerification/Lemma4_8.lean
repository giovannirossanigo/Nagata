import NagataVerification.Remark2_15
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Group.Ideal
import Mathlib.GroupTheory.Congruence.Basic

set_option linter.style.header false

/-!
# Lemma4_8

STATUS: verified. This file proves the coordinate assertions, and Lemma4_8Geometry realizes both charts as open subschemes of the glued blowups.
-/


/-!
# Algebraic steps toward `lemma:monoid-fraction-charts`

These results concern localization of pointed commutative monoids only.
The full affine-coordinate witness is constructed below. The identification with
the standard opens of the glued scheme blowups is in Lemma4_8Geometry.lean.
-/

namespace NagataVerification

/-- Every element of a localization at `t` has a power of `t` as denominator. -/
theorem exists_power_denominator
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t L) (z : L) :
    ∃ a : A, ∃ n : ℕ, z * f (t ^ n) = f a := by
  obtain ⟨⟨a, d⟩, hd⟩ := f.surj z
  obtain ⟨n, hn⟩ := d.property
  exact ⟨a, n, by simpa only [← hn] using hd⟩

/-- Inverting `t` makes `s` a unit only if `s` divides a positive power of `t`,
provided that `t` is cancellable. This is the first equation in the charts proof. -/
theorem exists_mul_eq_positive_power_of_isUnit
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (t s : A) (f : Submonoid.LocalizationMap.AwayMap t L)
    (ht : ∀ a b : A, t * a = t * b → a = b) (hs : IsUnit (f s)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ b : A, s * b = t ^ m := by
  have hf := (localizationMap_injective_iff_cancellable t f).2 ht
  obtain ⟨u, hu⟩ := hs
  obtain ⟨b, n, hb⟩ := exists_power_denominator t f (↑(u⁻¹) : L)
  have heq : s * b = t ^ n := by
    apply hf
    rw [map_mul, ← hb, ← hu, ← mul_assoc]
    simp
  refine ⟨n + 1, Nat.le_add_left 1 n, b * t, ?_⟩
  rw [← mul_assoc, heq, pow_succ]

/-- Cancellability descends along an injective localization map from a unit. -/
theorem cancellable_of_isUnit_localizationAway
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (t s : A) (f : Submonoid.LocalizationMap.AwayMap t L)
    (ht : ∀ a b : A, t * a = t * b → a = b) (hs : IsUnit (f s)) :
    ∀ a b : A, s * a = s * b → a = b := by
  have hf := (localizationMap_injective_iff_cancellable t f).2 ht
  intro a b hab
  apply hf
  apply hs.isRegular.left
  simpa only [map_mul] using congrArg f hab

/-- Cancellability of `t` survives localization, in particular in `A[s⁻¹]`. -/
theorem cancellable_in_localization
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (S : Submonoid A) (f : S.LocalizationMap L) (t : A)
    (ht : ∀ a b : A, t * a = t * b → a = b) :
    ∀ a b : L, f t * a = f t * b → a = b := by
  exact (f.map_isRegular ((Commute.isRegular_iff (Commute.all t)).2 ht)).left

/-- A finite family in `A[t⁻¹]` has a common strictly positive power denominator.
The equality expresses `z i = c i / t^N` without division notation. -/
theorem exists_common_positive_power_denominator
    {A L ι : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L] [Finite ι]
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t L) (z : ι → L) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ c : ι → A, ∀ i, z i * f (t ^ N) = f (c i) := by
  classical
  let := Fintype.ofFinite ι
  choose a n hn using fun i => exists_power_denominator t f (z i)
  let N := Finset.univ.sup n + 1
  have hle (i : ι) : n i ≤ N :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (Nat.le_succ _)
  refine ⟨N, Nat.le_add_left 1 _, fun i => a i * t ^ (N - n i), ?_⟩
  intro i
  calc
    z i * f (t ^ N) = z i * f (t ^ (n i + (N - n i))) := by
      rw [Nat.add_sub_of_le (hle i)]
    _ = (z i * f (t ^ n i)) * f (t ^ (N - n i)) := by
      rw [pow_add, map_mul, mul_assoc]
    _ = f (a i * t ^ (N - n i)) := by rw [hn i, map_mul]

/-- The opening of `lemma:monoid-fraction-charts`, now deriving invertibility
from the compatible isomorphism `B[t⁻¹] ≃ A[(ts)⁻¹]`.
Only cancellation of the image of `t` in `B` is needed for these conclusions.
Finite type and cancellation in `A` are needed elsewhere in the paper's argument. -/
theorem fractionCharts_initial_step
    {A B LA LB : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t s : A)
    (fA : Submonoid.LocalizationMap.AwayMap (t * s) LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB)
    (e : LB ≃* LA) (he : ∀ a : A, e (fB (g a)) = fA a)
    (ht : ∀ a b : B, g t * a = g t * b → a = b) :
    (∃ m : ℕ, 1 ≤ m ∧ ∃ b : B, g s * b = (g t) ^ m) ∧
      (∀ a b : B, g s * a = g s * b → a = b) := by
  have hts : IsUnit (fA t * fA s) := by
    simpa only [map_mul] using fA.map_units ⟨t * s, Submonoid.mem_powers (t * s)⟩
  have hsA : IsUnit (fA s) := isUnit_of_mul_isUnit_right hts
  have hsB : IsUnit (fB (g s)) := by
    simpa [← he s] using hsA.map e.symm.toMonoidHom
  exact ⟨exists_mul_eq_positive_power_of_isUnit (g t) (g s) fB ht hsB,
    cancellable_of_isUnit_localizationAway (g t) (g s) fB ht hsB⟩

end NagataVerification


/-!
# The intermediate algebra in `lemma:monoid-fraction-charts`

We use explicit submonoids and injective maps to express the inclusions in the paper.
-/

namespace NagataVerification

/-- The submonoid generated by the image of `f` and one element `q`.
Its elements are precisely `f a * q^n`. -/
def adjoinElement {A L : Type*} [CommMonoid A] [CommMonoid L]
    (f : A →* L) (q : L) : Submonoid L where
  carrier := {x | ∃ a : A, ∃ n : ℕ, f a * q ^ n = x}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, n, rfl⟩ ⟨b, k, rfl⟩
    exact ⟨a * b, n + k, by simp [pow_add, mul_mul_mul_comm]⟩

theorem image_mem_adjoinElement {A L : Type*} [CommMonoid A] [CommMonoid L]
    (f : A →* L) (q : L) (a : A) : f a ∈ adjoinElement f q :=
  ⟨a, 0, by simp⟩

theorem generator_mem_adjoinElement {A L : Type*} [CommMonoid A] [CommMonoid L]
    (f : A →* L) (q : L) : q ∈ adjoinElement f q :=
  ⟨1, 1, by simp⟩

/-- This construction really is the smallest submonoid containing the image and `q`. -/
theorem adjoinElement_le_iff {A L : Type*} [CommMonoid A] [CommMonoid L]
    (f : A →* L) (q : L) (P : Submonoid L) :
    adjoinElement f q ≤ P ↔ (∀ a, f a ∈ P) ∧ q ∈ P := by
  constructor
  · intro h
    exact ⟨fun a => h (image_mem_adjoinElement f q a),
      h (generator_mem_adjoinElement f q)⟩
  · rintro ⟨hf, hq⟩ x ⟨a, n, rfl⟩
    exact P.mul_mem (hf a) (P.pow_mem hq n)

/-- For zero-preserving `f`, adjoining an element still gives a pointed monoid. -/
instance adjoinElementCommMonoidWithZero {A L : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero L] (f : A →*₀ L) (q : L) :
    CommMonoidWithZero (adjoinElement f.toMonoidHom q) where
  __ := (inferInstance : CommMonoid (adjoinElement f.toMonoidHom q))
  zero := ⟨0, ⟨0, 0, by simp⟩⟩
  zero_mul := fun x => Subtype.ext (zero_mul (x : L))
  mul_zero := fun x => Subtype.ext (mul_zero (x : L))

/-- If `t` is cancellable, the canonical map `A[s⁻¹] → A[(ts)⁻¹]` is injective.
The map is expressed by its defining commutative triangle. -/
theorem localizationAway_to_product_injective
    {A AS L : Type*} [CommMonoidWithZero A]
    [CommMonoidWithZero AS] [CommMonoidWithZero L]
    (t s : A) (fS : Submonoid.LocalizationMap.AwayMap s AS)
    (f : Submonoid.LocalizationMap.AwayMap (t * s) L)
    (j : AS →* L) (hj : ∀ a, j (fS a) = f a)
    (ht : ∀ a b : A, t * a = t * b → a = b) : Function.Injective j := by
  have hs : ∀ y : Submonoid.powers s, IsUnit (f y) := by
    intro y
    obtain ⟨n, hn⟩ := y.property
    have hts := f.map_units ⟨t * s, Submonoid.mem_powers (t * s)⟩
    have hs : IsUnit (f s) := isUnit_of_mul_isUnit_right (by simpa using hts)
    simpa only [← hn, map_pow] using hs.pow n
  rw [← fS.lift_unique hs hj, fS.lift_injective_iff]
  intro a b
  constructor
  · intro h
    change f a = f b
    simpa only [hj] using congrArg j h
  · intro h
    obtain ⟨c, hc⟩ := f.exists_of_eq h
    obtain ⟨n, hn⟩ := c.property
    have hpow : IsLeftRegular (t ^ n) := IsLeftRegular.pow n ht
    have hab : s ^ n * a = s ^ n * b := by
      apply hpow
      simpa only [← hn, mul_pow, mul_assoc] using hc
    exact fS.eq_iff_exists.mpr ⟨⟨s ^ n, ⟨n, rfl⟩⟩, hab⟩

/-- In a localization at `ts`, adjoining `q = t^m/s` and then inverting `t`
recovers the entire localization. This supplies the localization property,
not just an embedding into the ambient monoid. -/
def adjoinElementLocalizationMap
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (t s : A) (f : Submonoid.LocalizationMap.AwayMap (t * s) L)
    (m : ℕ) (q : L) (hq : f s * q = f (t ^ m)) :
    Submonoid.LocalizationMap.AwayMap
      (⟨f t, image_mem_adjoinElement f.toMonoidHom q t⟩ : adjoinElement f.toMonoidHom q) L := by
  let P := adjoinElement f.toMonoidHom q
  let tP : P := ⟨f t, image_mem_adjoinElement f.toMonoidHom q t⟩
  apply P.subtype.toLocalizationMap
  · intro y
    obtain ⟨n, hn⟩ := y.property
    have ht : IsUnit (f t) := isUnit_of_mul_isUnit_left
      (by simpa only [map_mul] using f.map_units ⟨t * s, Submonoid.mem_powers (t * s)⟩)
    change IsUnit (y.val.val)
    rw [← hn]
    exact ht.pow n
  · intro z
    obtain ⟨a, n, hn⟩ := exists_power_denominator (t * s) f z
    let N := (m + 1) * n
    have hbase : f (t * s) * q = f (t ^ (m + 1)) := by
      rw [map_mul, mul_assoc, hq, ← map_mul, pow_succ']
    have hpow : f ((t * s) ^ n) * q ^ n = f (t ^ N) := by
      rw [map_pow, ← mul_pow, hbase, ← map_pow, ← pow_mul]
    refine ⟨(⟨f a * q ^ n, ⟨a, n, rfl⟩⟩, ⟨tP ^ N, ⟨N, rfl⟩⟩), ?_⟩
    change z * (f t) ^ N = f a * q ^ n
    rw [← map_pow, ← hpow, ← mul_assoc, hn]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simpa only [OneMemClass.coe_one, one_mul] using (Subtype.ext hxy : x = y)

/-- Adjoining one element commutes with taking the image of a homomorphism. -/
theorem adjoinElement_map
    {A K L : Type*} [CommMonoid A] [CommMonoid K] [CommMonoid L]
    (f : A →* K) (g : A →* L) (j : K →* L) (hj : ∀ a, j (f a) = g a)
    (q : K) : (adjoinElement f q).map j = adjoinElement g (j q) := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, n, rfl⟩, rfl⟩
    exact ⟨a, n, by simp only [map_mul, map_pow, hj]⟩
  · rintro ⟨a, n, rfl⟩
    exact ⟨f a * q ^ n, ⟨a, n, rfl⟩, by simp only [map_mul, map_pow, hj]⟩

/-- The intermediate algebra and the inclusions from the fraction charts lemma.

`Q = A[t^m/s]` is a submonoid of `AS = A[s⁻¹]`. Its injective image `P` in
`LA = A[(ts)⁻¹]` lies in the injective image of `B`, and `LA` is the localization
of `P` at the image of `t`. Thus these maps express `A' ⊆ B ⊆ A'[t⁻¹]`.
This theorem does not identify a blowup chart and does not need finite type.
-/
theorem fractionCharts_intermediate_algebra
    {A B AS LA LB : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero AS]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t s : A)
    (fS : Submonoid.LocalizationMap.AwayMap s AS)
    (fA : Submonoid.LocalizationMap.AwayMap (t * s) LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB)
    (e : LB ≃* LA) (he : ∀ a : A, e (fB (g a)) = fA a)
    (htA : ∀ a b : A, t * a = t * b → a = b)
    (htB : ∀ a b : B, g t * a = g t * b → a = b) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ b : B, g s * b = (g t) ^ m ∧
      ∃ j : AS →*₀ LA, Function.Injective j ∧ (∀ a, j (fS a) = fA a) ∧
        let qS := fS.mk' (t ^ m) ⟨s, Submonoid.mem_powers s⟩
        let Q := adjoinElement fS.toMonoidHom qS
        let P := adjoinElement fA.toMonoidHom (e (fB b))
        let tP : P := ⟨fA t, image_mem_adjoinElement fA.toMonoidHom (e (fB b)) t⟩
        j qS = e (fB b) ∧ Q.map j.toMonoidHom = P ∧
          Function.Injective (e.toMonoidHom.comp fB.toMonoidHom) ∧
          P ≤ MonoidHom.mrange (e.toMonoidHom.comp fB.toMonoidHom) ∧
          (Submonoid.powers tP).IsLocalizationMap P.subtype := by
  obtain ⟨⟨m, hm, b, hb⟩, _⟩ := fractionCharts_initial_step g t s fA fB e he htB
  have hs : ∀ y : Submonoid.powers s, IsUnit (fA y) := by
    intro y
    obtain ⟨n, hn⟩ := y.property
    have hts := fA.map_units ⟨t * s, Submonoid.mem_powers (t * s)⟩
    have hs : IsUnit (fA s) := isUnit_of_mul_isUnit_right (by simpa using hts)
    simpa only [← hn, map_pow] using hs.pow n
  let j : AS →*₀ LA := fS.lift₀ (MonoidWithZeroHom.ofClass fA) hs
  have hj (a : A) : j (fS a) = fA a :=
    Submonoid.LocalizationMap.lift_eq fS hs a
  have hjinj : Function.Injective j :=
    localizationAway_to_product_injective t s fS fA j.toMonoidHom hj htA
  let qS := fS.mk' (t ^ m) ⟨s, Submonoid.mem_powers s⟩
  have hq : fA s * e (fB b) = fA (t ^ m) := by
    rw [← he s, ← map_mul, ← map_mul, hb, map_pow, map_pow, he t, map_pow]
  have hqS : j qS = e (fB b) := by
    have hspec : fS s * qS = fS (t ^ m) :=
      fS.mk'_spec' (t ^ m) ⟨s, Submonoid.mem_powers s⟩
    apply (hs ⟨s, Submonoid.mem_powers s⟩).isRegular.left
    change fA s * j qS = fA s * e (fB b)
    rw [hq, ← hj s, ← map_mul, hspec, hj]
  refine ⟨m, hm, b, hb, j, hjinj, hj, hqS, ?_, ?_, ?_, ?_⟩
  · exact (adjoinElement_map fS.toMonoidHom fA.toMonoidHom j.toMonoidHom hj qS).trans
      (congrArg (adjoinElement fA.toMonoidHom) hqS)
  · exact e.injective.comp ((localizationMap_injective_iff_cancellable (g t) fB).2 htB)
  · apply (adjoinElement_le_iff _ _ _).2
    exact ⟨fun a => ⟨g a, he a⟩, ⟨b, rfl⟩⟩
  · exact (adjoinElementLocalizationMap t s fA m (e (fB b)) hq).isLocalizationMap

end NagataVerification


namespace NagataVerification

/-- Finite generation over the image of the structural morphism, as in
`def:finite-type-monoids`. The zero element is already in that image. -/
def MonoidFiniteType {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (g : A →*₀ B) : Prop :=
  ∃ r : ℕ, ∃ v : Fin r → B,
    Submonoid.closure (Set.range g ∪ Set.range v) = ⊤

/-- Coefficients of degree `n` in the Rees monoid of the ideal generated by `S`.
Degree zero is all of `A`; each further degree multiplies by a generator.
Thus coefficients in degree `n` are arbitrary multiples of `n` generators. -/
def reesCoefficients {A : Type*} [CommMonoid A] (S : Set A) : ℕ → Set A
  | 0 => Set.univ
  | n + 1 => {x | ∃ a ∈ S, ∃ b ∈ reesCoefficients S n, a * b = x}

theorem reesCoefficients_one {A : Type*} [CommMonoid A] (S : Set A) :
    reesCoefficients S 1 = (SemigroupIdeal.closure S : Set A) := by
  ext x
  simp only [reesCoefficients, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    SetLike.mem_coe, SemigroupIdeal.mem_closure'']
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨b, a, ha, mul_comm b a⟩
  · rintro ⟨b, a, ha, rfl⟩
    exact ⟨a, ha, b, mul_comm a b⟩

theorem reesCoefficients_mul {A : Type*} [CommMonoid A] (S : Set A)
    {n k : ℕ} {a b : A} (ha : a ∈ reesCoefficients S n)
    (hb : b ∈ reesCoefficients S k) : a * b ∈ reesCoefficients S (n + k) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.zero_add]
    induction k generalizing b with
    | zero => trivial
    | succ k ih =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hb
      exact ⟨c, hc, a * d, ih hd, by ac_rfl⟩
  | succ n ih =>
    obtain ⟨c, hc, d, hd, rfl⟩ := ha
    rw [Nat.succ_add]
    exact ⟨c, hc, d * b, ih hd, by ac_rfl⟩

/-- The fraction-coordinate chart of the Rees monoid, in a localization model.
The accompanying characterization proves the degree-zero fraction formula. -/
def blowupChart {A L : Type*} [CommMonoid A] [CommMonoid L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) : Submonoid L :=
  Submonoid.closure (Set.range f ∪ (fun a => f.mk' a u) '' S)

theorem mem_blowupChart_iff {A L : Type*} [CommMonoid A] [CommMonoid L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) (z : L) :
    z ∈ blowupChart f u S ↔
      ∃ n : ℕ, ∃ a ∈ reesCoefficients S n, z * f (u.val ^ n) = f a := by
  constructor
  · intro hz
    induction hz using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨0, a, Set.mem_univ _, by simp⟩
      · exact ⟨1, a, ⟨a, ha, 1, Set.mem_univ _, mul_one a⟩,
          by simpa using f.mk'_spec a u⟩
    | one => exact ⟨0, 1, Set.mem_univ _, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, ha, hxa⟩ := hx
      obtain ⟨k, b, hb, hyb⟩ := hy
      refine ⟨n + k, a * b, reesCoefficients_mul S ha hb, ?_⟩
      rw [pow_add, map_mul, mul_mul_mul_comm, hxa, hyb, map_mul]
  · rintro ⟨n, a, ha, hza⟩
    have heq : z = f.mk' a (u ^ n) := by
      apply f.eq_mk'_iff_mul_eq.mpr
      exact hza
    rw [heq]
    clear heq hza z
    induction n generalizing a with
    | zero =>
      rw [pow_zero, f.mk'_one]
      exact (Submonoid.subset_closure (Set.mem_union_left _ ⟨a, rfl⟩) :
        f a ∈ blowupChart f u S)
    | succ n ih =>
      obtain ⟨b, hb, c, hc, rfl⟩ := ha
      have hb' : f.mk' b u ∈ blowupChart f u S :=
        Submonoid.subset_closure (Set.mem_union_right _ ⟨b, hb, rfl⟩)
      simpa only [pow_succ', f.mk'_mul] using (blowupChart f u S).mul_mem hb' (ih c hc)

/-- The `s`-chart of `(t^m,s)` has precisely the coordinates `A[t^m/s]`. -/
theorem two_generator_blowupChart
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    (s x : A) (f : Submonoid.LocalizationMap.AwayMap s L) :
    blowupChart f ⟨s, Submonoid.mem_powers s⟩ {x, s} =
      adjoinElement f.toMonoidHom (f.mk' x ⟨s, Submonoid.mem_powers s⟩) := by
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    rintro z (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact image_mem_adjoinElement _ _ a
    · rcases ha with rfl | ha
      · exact generator_mem_adjoinElement _ _
      · have : a = s := ha
        subst a
        change f.mk' s ⟨s, Submonoid.mem_powers s⟩ ∈ adjoinElement f.toMonoidHom _
        rw [f.mk'_self]
        exact Submonoid.one_mem _
  · apply (adjoinElement_le_iff _ _ _).mpr
    exact ⟨fun a => Submonoid.subset_closure (Or.inl ⟨a, rfl⟩),
      Submonoid.subset_closure (Or.inr ⟨x, by simp, rfl⟩)⟩

/-- If all generators are divisible by `u` and `u` is among them,
the generated ideal is exactly the principal ideal `(u)`. -/
theorem generatedIdeal_eq_principal {A : Type*} [CommMonoid A]
    (u : A) (S : Set A) (hu : u ∈ S) (hS : ∀ x ∈ S, ∃ a, a * u = x) :
    SemigroupIdeal.closure S = SemigroupIdeal.closure {u} := by
  apply le_antisymm
  · apply SemigroupIdeal.closure_le.mpr
    intro x hx
    obtain ⟨a, ha⟩ := hS x hx
    exact SemigroupIdeal.mem_closure''.mpr ⟨a, u, Set.mem_singleton u, ha⟩
  · exact SemigroupIdeal.closure_mono (Set.singleton_subset_iff.mpr hu)

/-- An ideal containing a unit is the unit ideal. -/
theorem generatedIdeal_eq_top_of_isUnit {A : Type*} [CommMonoid A]
    (S : Set A) {u : A} (hu : u ∈ S) (hunit : IsUnit u) :
    SemigroupIdeal.closure S = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v, rfl⟩ := hunit
  exact SemigroupIdeal.mem_closure''.mpr
    ⟨x * ↑(v⁻¹), v, hu, by simp [mul_assoc]⟩

/-- Passing to a larger coefficient monoid preserves a given finite generating family. -/
theorem monoidFiniteType_of_factor
    {A P B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero P]
    [CommMonoidWithZero B] (g : A →*₀ B) (a : A →*₀ P) (h : P →*₀ B)
    (ha : ∀ x, h (a x) = g x) (hg : MonoidFiniteType g) : MonoidFiniteType h := by
  obtain ⟨r, v, hv⟩ := hg
  refine ⟨r, v, top_unique ?_⟩
  rw [← hv]
  apply Submonoid.closure_mono
  rintro x (⟨y, rfl⟩ | hx)
  · exact Or.inl ⟨a y, ha y⟩
  · exact Or.inr hx

/-- The second chart, its finite generators, common denominator, and ideal assertions.
The ambient localization is identified with `P[t⁻¹]`; `B` is embedded in it. -/
theorem second_chart_of_finiteType
    {P B L : Type*} [CommMonoidWithZero P] [CommMonoidWithZero B]
    [CommMonoidWithZero L] (t : P) (f : Submonoid.LocalizationMap.AwayMap t L)
    (h : P →*₀ B) (k : B →*₀ L) (hk : Function.Injective k)
    (hcompat : ∀ a, k (h a) = f a) (hfg : MonoidFiniteType h) :
    ∃ r : ℕ, ∃ v : Fin r → B, ∃ N : ℕ, 1 ≤ N ∧ ∃ c : Fin r → P,
      Submonoid.closure (Set.range h ∪ Set.range v) = ⊤ ∧
      (∀ i, k (v i) * f (t ^ N) = f (c i)) ∧
      blowupChart f ⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩
        (insert (t ^ N) (Set.range c)) =
        MonoidHom.mrange k ∧
      SemigroupIdeal.closure (h '' insert (t ^ N) (Set.range c)) =
        SemigroupIdeal.closure {h (t ^ N)} ∧
      IsLeftRegular (h (t ^ N)) ∧
      SemigroupIdeal.closure (f '' insert (t ^ N) (Set.range c)) = ⊤ := by
  obtain ⟨r, v, hv⟩ := hfg
  obtain ⟨N, hN, c, hc⟩ := exists_common_positive_power_denominator t f (fun i => k (v i))
  have hratio (i : Fin r) :
      f.mk' (c i) ⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩ =
        k (v i) :=
    (f.eq_mk'_iff_mul_eq.mpr (hc i)).symm
  have hcB (i : Fin r) : v i * h (t ^ N) = h (c i) := by
    apply hk
    simpa only [map_mul, hcompat] using hc i
  refine ⟨r, v, N, hN, c, hv, hc, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply Submonoid.closure_le.mpr
      rintro x (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨h a, hcompat a⟩
      · rcases ha with rfl | ⟨i, rfl⟩
        · exact ⟨1, (map_one k).trans (f.mk'_self _ _).symm⟩
        · exact ⟨v i, (hratio i).symm⟩
    · rintro x ⟨b, rfl⟩
      have hb : b ∈ Submonoid.closure (Set.range h ∪ Set.range v) := by rw [hv]; trivial
      induction hb using Submonoid.closure_induction with
      | mem b hb =>
        rcases hb with ⟨a, rfl⟩ | ⟨i, rfl⟩
        · rw [hcompat]
          exact Submonoid.subset_closure (Or.inl ⟨a, rfl⟩)
        · rw [← hratio]
          exact Submonoid.subset_closure (Or.inr ⟨c i, Or.inr ⟨i, rfl⟩, rfl⟩)
      | one => simpa only [map_one] using (blowupChart f _ _).one_mem
      | mul a b _ _ ha hb => simpa only [map_mul] using (blowupChart f _ _).mul_mem ha hb
  · apply generatedIdeal_eq_principal
    · exact ⟨t ^ N, Or.inl rfl, rfl⟩
    · rintro x ⟨a, ha, rfl⟩
      rcases ha with rfl | ⟨i, rfl⟩
      · exact ⟨1, one_mul _⟩
      · exact ⟨v i, hcB i⟩
  · intro a b hab
    apply hk
    apply (f.map_units
      ⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩).isRegular.left
    simpa only [map_mul, hcompat] using congrArg k hab
  · exact generatedIdeal_eq_top_of_isUnit _ ⟨t ^ N, Or.inl rfl, rfl⟩
      (f.map_units ⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩)

/-- Localizing at `t` is also localizing at any strictly positive power of `t`.
This justifies computing the `t^N`-chart inside the existing ambient `P[t⁻¹]`. -/
theorem isLocalizationMap_positive_power
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t L) (N : ℕ) (hN : 1 ≤ N) :
    (Submonoid.powers (t ^ N)).IsLocalizationMap f := by
  constructor
  · intro y
    obtain ⟨n, hn⟩ := y.property
    have ht := f.map_units ⟨t, Submonoid.mem_powers t⟩
    simpa only [← hn, map_pow] using (ht.pow N).pow n
  · intro z
    obtain ⟨a, n, hn⟩ := exists_power_denominator t f z
    have hle : n ≤ N * n := by simpa using Nat.mul_le_mul_right n hN
    refine ⟨(a * t ^ (N * n - n),
      ⟨(t ^ N) ^ n, (Submonoid.powers (t ^ N)).pow_mem
        (Submonoid.mem_powers (t ^ N)) n⟩), ?_⟩
    change z * f ((t ^ N) ^ n) = f (a * t ^ (N * n - n))
    rw [← pow_mul, ← Nat.add_sub_of_le hle, pow_add, map_mul, ← mul_assoc, hn, map_mul]
    simp
  · intro x y hxy
    obtain ⟨c, hc⟩ := f.exists_of_eq hxy
    obtain ⟨n, hn⟩ := c.property
    have hle : n ≤ N * n := by simpa using Nat.mul_le_mul_right n hN
    refine ⟨⟨(t ^ N) ^ n, (Submonoid.powers (t ^ N)).pow_mem
      (Submonoid.mem_powers (t ^ N)) n⟩, ?_⟩
    change (t ^ N) ^ n * x = (t ^ N) ^ n * y
    have hc' : t ^ n * x = t ^ n * y := by simpa only [hn] using hc
    rw [← pow_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_assoc, hc']

/-- Ideal powers, with the unit ideal in degree zero. -/
def monoidIdealPower {A : Type*} [CommMonoid A] (I : SemigroupIdeal A) : ℕ → Set A
  | 0 => Set.univ
  | n + 1 => {x | ∃ a ∈ I, ∃ b ∈ monoidIdealPower I n, a * b = x}

/-- The Rees coefficients are the actual powers of the generated ideal. -/
theorem reesCoefficients_eq_idealPower {A : Type*} [CommMonoid A]
    (S : Set A) (n : ℕ) :
    reesCoefficients S n = monoidIdealPower (SemigroupIdeal.closure S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, SemigroupIdeal.subset_closure ha, b, ih ▸ hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨c, d, hd, rfl⟩ := SemigroupIdeal.mem_closure''.mp ha
      have hb' : b ∈ reesCoefficients S n := ih ▸ hb
      have hcb : c * b ∈ reesCoefficients S n :=
        by simpa only [Nat.zero_add] using
          reesCoefficients_mul S (n := 0) (Set.mem_univ c) hb'
      exact ⟨d, hd, c * b, hcb, by ac_rfl⟩

/-- Equality of homogeneous degree-zero Rees fractions has exactly the
power-clearing relation of the ordinary localization. No cancellation is assumed. -/
theorem homogeneous_fraction_eq_iff
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    (u : A) (f : Submonoid.LocalizationMap.AwayMap u L)
    (a b : A) (n m : ℕ) :
    f.mk' a ⟨u ^ n, (Submonoid.powers u).pow_mem (Submonoid.mem_powers u) n⟩ =
      f.mk' b ⟨u ^ m, (Submonoid.powers u).pow_mem (Submonoid.mem_powers u) m⟩ ↔
    ∃ k : ℕ, u ^ k * (u ^ m * a) = u ^ k * (u ^ n * b) := by
  rw [f.eq]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := c.property
    exact ⟨k, by simpa only [hk] using hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨u ^ k, (Submonoid.powers u).pow_mem (Submonoid.mem_powers u) k⟩, hk⟩

end NagataVerification


namespace NagataVerification

/-- The chart contains zero, since it contains the coefficient monoid. -/
instance blowupChartCommMonoidWithZero
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) :
    CommMonoidWithZero (blowupChart f u S) where
  __ := (inferInstance : CommMonoid (blowupChart f u S))
  zero := ⟨0, Submonoid.subset_closure (Or.inl ⟨0, map_zero f⟩)⟩
  zero_mul := fun x => Subtype.ext (zero_mul (x : L))
  mul_zero := fun x => Subtype.ext (mul_zero (x : L))

/-- Representatives `az^n/(uz)^n` of degree-zero homogeneous Rees fractions.
The numerator coefficient belongs to `I^n`, by `reesCoefficients_eq_idealPower`.
Multiplication multiplies coefficients and adds degrees. -/
def homogeneousReesFractions {A : Type*} [CommMonoid A] (S : Set A) :
    Submonoid (A × Multiplicative ℕ) where
  carrier := {p | p.1 ∈ reesCoefficients S p.2.toAdd}
  one_mem' := Set.mem_univ (1 : A)
  mul_mem' := fun ha hb => reesCoefficients_mul S ha hb

/-- Evaluation of a homogeneous fraction in a localization model. -/
noncomputable def reesFractionEvaluation
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) :
    homogeneousReesFractions S →* L where
  toFun p := f.mk' p.val.1 (u ^ p.val.2.toAdd)
  map_one' := by
    change f.mk' 1 (u ^ 0) = 1
    rw [pow_zero, f.mk'_one, map_one]
  map_mul' p q := by
    change f.mk' (p.val.1 * q.val.1) (u ^ (p.val.2.toAdd + q.val.2.toAdd)) = _
    rw [pow_add, f.mk'_mul]

/-- The kernel is exactly the homogeneous localization relation:
multiplying cross-products by a further power of the denominator.
In particular, representatives of zero in different degrees are identified. -/
theorem reesFractionEvaluation_ker
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    (u : A) (f : Submonoid.LocalizationMap.AwayMap u L) (S : Set A)
    (p q : homogeneousReesFractions S) :
    Con.ker (reesFractionEvaluation f ⟨u, Submonoid.mem_powers u⟩ S) p q ↔
      ∃ k : ℕ, u ^ k * (u ^ q.val.2.toAdd * p.val.1) =
        u ^ k * (u ^ p.val.2.toAdd * q.val.1) := by
  change f.mk' p.val.1 _ = f.mk' q.val.1 _ ↔ _
  exact homogeneous_fraction_eq_iff u f p.val.1 q.val.1 p.val.2.toAdd q.val.2.toAdd

theorem reesFractionEvaluation_range
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) :
    MonoidHom.mrange (reesFractionEvaluation f u S) = blowupChart f u S := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    apply (mem_blowupChart_iff f u S _).mpr
    exact ⟨p.val.2.toAdd, p.val.1, p.property, f.mk'_spec _ _⟩
  · intro hz
    obtain ⟨n, a, ha, hza⟩ := (mem_blowupChart_iff f u S z).mp hz
    refine ⟨⟨(a, Multiplicative.ofAdd n), ha⟩, ?_⟩
    exact (f.eq_mk'_iff_mul_eq.mpr hza).symm

/-- The degree-zero homogeneous Rees localization, presented as fractions modulo
their localization congruence, is isomorphic to the fraction-coordinate chart.
This is an isomorphism of monoids, not just a bijection of underlying sets. -/
noncomputable def reesDegreeZeroEquivChart
    {A L : Type*} [CommMonoid A] [CommMonoid L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) :
    (Con.ker (reesFractionEvaluation f u S)).Quotient ≃* blowupChart f u S :=
  (Con.quotientKerEquivRange (reesFractionEvaluation f u S)).trans
    (MulEquiv.submonoidCongr (reesFractionEvaluation_range f u S))

/-- The homogeneous localization quotient is pointed; its zero is the common
class of homogeneous zero fractions. -/
noncomputable instance reesDegreeZeroCommMonoidWithZero
    {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A) :
    CommMonoidWithZero (Con.ker (reesFractionEvaluation f u S)).Quotient where
  __ := (inferInstance : CommMonoid (Con.ker (reesFractionEvaluation f u S)).Quotient)
  zero := (reesDegreeZeroEquivChart f u S).symm 0
  zero_mul x := by
    apply (reesDegreeZeroEquivChart f u S).injective
    change (reesDegreeZeroEquivChart f u S)
      ((reesDegreeZeroEquivChart f u S).symm 0 * x) =
        (reesDegreeZeroEquivChart f u S) ((reesDegreeZeroEquivChart f u S).symm 0)
    rw [map_mul, MulEquiv.apply_symm_apply, zero_mul]
  mul_zero x := by
    apply (reesDegreeZeroEquivChart f u S).injective
    change (reesDegreeZeroEquivChart f u S)
      (x * (reesDegreeZeroEquivChart f u S).symm 0) =
        (reesDegreeZeroEquivChart f u S) ((reesDegreeZeroEquivChart f u S).symm 0)
    rw [map_mul, MulEquiv.apply_symm_apply, mul_zero]

end NagataVerification


namespace NagataVerification

/-- Factor a zero-preserving map through an injective map containing its image. -/
theorem factorThroughInjective
    {P B L : Type*} [CommMonoidWithZero P] [CommMonoidWithZero B]
    [CommMonoidWithZero L] (f : P →*₀ L) (k : B →*₀ L)
    (hk : Function.Injective k) (hf : ∀ x, ∃ y, k y = f x) :
    ∃ h : P →*₀ B, ∀ x, k (h x) = f x := by
  classical
  choose h hh using hf
  refine ⟨{ toFun := h
            map_one' := hk (by rw [hh, map_one, map_one])
            map_zero' := hk (by rw [hh, map_zero, map_zero])
            map_mul' := fun x y => hk (by rw [hh, map_mul, map_mul, hh, hh]) }, hh⟩

universe u

/-- All affine-coordinate conclusions of Lemma 4.8.

Charts are the Rees fraction charts characterized in `mem_blowupChart_iff`.
The intermediate algebra is specified through injective images, so inclusions
do not silently assume that the original structural morphism is injective.
-/
structure FractionChartsWitness
    {A B AS L : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero AS] [CommMonoidWithZero L]
    (g : A →*₀ B) (t s : A)
    (fS : Submonoid.LocalizationMap.AwayMap s AS)
    (fA : Submonoid.LocalizationMap.AwayMap (t * s) L) (k : B →*₀ L) where
  m : ℕ
  m_positive : 1 ≤ m
  b : B
  equation : g s * b = (g t) ^ m
  P : Type u
  [pointed : CommMonoidWithZero P]
  coefficient : A →*₀ P
  inclusion : P →*₀ B
  inclusion_injective : Function.Injective inclusion
  coefficient_compatibility : ∀ a, inclusion (coefficient a) = g a
  localization : Submonoid.LocalizationMap.AwayMap (coefficient t) L
  localization_injective : Function.Injective localization
  localization_compatibility : ∀ a, k (inclusion a) = localization a
  base_compatibility : ∀ a, localization (coefficient a) = fA a
  ambient_injective : Function.Injective k
  fromAS : AS →*₀ L
  fromAS_injective : Function.Injective fromAS
  fromAS_compatibility : ∀ a, fromAS (fS a) = fA a
  intermediate_description :
    (adjoinElement fS.toMonoidHom (fS.mk' (t ^ m) ⟨s, Submonoid.mem_powers s⟩)).map
      fromAS.toMonoidHom = MonoidHom.mrange localization
  first_chart :
    (blowupChart fS ⟨s, Submonoid.mem_powers s⟩ {t ^ m, s}).map fromAS.toMonoidHom =
      MonoidHom.mrange localization
  first_rees_chart :
    (Con.ker (reesFractionEvaluation fS ⟨s, Submonoid.mem_powers s⟩ {t ^ m, s})).Quotient ≃*
      blowupChart fS ⟨s, Submonoid.mem_powers s⟩ {t ^ m, s}
  first_ideal_principal : SemigroupIdeal.closure (g '' {t ^ m, s}) =
    SemigroupIdeal.closure {g s}
  first_ideal_regular : IsLeftRegular (g s)
  first_ideal_unit :
    SemigroupIdeal.closure ((Localization.Away.monoidOf t) '' {t ^ m, s}) = ⊤
  r : ℕ
  generators : Fin r → B
  N : ℕ
  N_positive : 1 ≤ N
  numerators : Fin r → P
  finite_generation : Submonoid.closure (Set.range inclusion ∪ Set.range generators) = ⊤
  denominators : ∀ i, k (generators i) * localization ((coefficient t) ^ N) =
    localization (numerators i)
  second_chart : blowupChart localization
    ⟨(coefficient t) ^ N, (Submonoid.powers (coefficient t)).pow_mem
      (Submonoid.mem_powers (coefficient t)) N⟩
    (insert ((coefficient t) ^ N) (Set.range numerators)) = MonoidHom.mrange k
  second_ideal_principal :
    SemigroupIdeal.closure (inclusion '' insert ((coefficient t) ^ N) (Set.range numerators)) =
      SemigroupIdeal.closure {inclusion ((coefficient t) ^ N)}
  second_ideal_regular : IsLeftRegular (inclusion ((coefficient t) ^ N))
  second_localization :
    (Submonoid.powers ((coefficient t) ^ N)).IsLocalizationMap localization
  second_rees_chart :
    (Con.ker (reesFractionEvaluation localization
      ⟨(coefficient t) ^ N, (Submonoid.powers (coefficient t)).pow_mem
        (Submonoid.mem_powers (coefficient t)) N⟩
      (insert ((coefficient t) ^ N) (Set.range numerators)))).Quotient ≃*
    blowupChart localization
      ⟨(coefficient t) ^ N, (Submonoid.powers (coefficient t)).pow_mem
        (Submonoid.mem_powers (coefficient t)) N⟩
      (insert ((coefficient t) ^ N) (Set.range numerators))
  second_ideal_unit :
    SemigroupIdeal.closure (localization '' insert ((coefficient t) ^ N) (Set.range numerators)) = ⊤

attribute [instance] FractionChartsWitness.pointed

/-- Lemma 4.8, formulated in affine coordinates. -/
theorem monoid_fraction_charts
    {A B AS L LB : Type u}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero AS]
    [CommMonoidWithZero L] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t s : A)
    (fS : Submonoid.LocalizationMap.AwayMap s AS)
    (fA : Submonoid.LocalizationMap.AwayMap (t * s) L)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB)
    (e : LB ≃* L) (he : ∀ a, e (fB (g a)) = fA a)
    (htA : ∀ a b : A, t * a = t * b → a = b)
    (htB : ∀ a b : B, g t * a = g t * b → a = b)
    (hfg : MonoidFiniteType g) :
    Nonempty (FractionChartsWitness g t s fS fA
      ((MonoidWithZeroHom.ofClass e).comp (MonoidWithZeroHom.ofClass fB))) := by
  obtain ⟨m, hm, b, hb, j, hjinj, hj, hq, hQ, hkinj, hP, hloc⟩ :=
    fractionCharts_intermediate_algebra g t s fS fA fB e he htA htB
  let P := adjoinElement fA.toMonoidHom (e (fB b))
  let : CommMonoidWithZero P :=
    adjoinElementCommMonoidWithZero (MonoidWithZeroHom.ofClass fA) (e (fB b))
  let a : A →*₀ P :=
    { toFun := fun x => ⟨fA x, image_mem_adjoinElement fA.toMonoidHom _ x⟩
      map_one' := Subtype.ext (map_one fA)
      map_zero' := Subtype.ext (map_zero fA)
      map_mul' := fun x y => Subtype.ext (map_mul fA x y) }
  let p : P →*₀ L := { P.subtype with map_zero' := rfl }
  let k : B →*₀ L := (MonoidWithZeroHom.ofClass e).comp (MonoidWithZeroHom.ofClass fB)
  have hk : Function.Injective k := hkinj
  obtain ⟨h, hh⟩ := factorThroughInjective p k hk (fun x => hP x.property)
  have hinj : Function.Injective h := by
    intro x y hxy
    apply Subtype.ext
    exact (hh x).symm.trans ((congrArg k hxy).trans (hh y))
  have ha (x : A) : h (a x) = g x := by
    apply hk
    exact (hh (a x)).trans (he x).symm
  let loc : Submonoid.LocalizationMap.AwayMap (a t) L :=
    { toMulHom := P.subtype.toMulHom, isLocalizationMap := hloc }
  have hlocinj : Function.Injective loc := Subtype.val_injective
  have hcomp (x : P) : k (h x) = loc x := hh x
  obtain ⟨r, v, N, hN, c, hv, hc, hchart, hideal, hreg, hunit⟩ :=
    second_chart_of_finiteType (a t) loc h k hk hcomp
      (monoidFiniteType_of_factor g a h ha hfg)
  have hrange : MonoidHom.mrange loc = P := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hfirst : SemigroupIdeal.closure (g '' {t ^ m, s}) = SemigroupIdeal.closure {g s} := by
    apply generatedIdeal_eq_principal
    · exact ⟨s, by simp, rfl⟩
    · rintro x ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact ⟨b, by rw [mul_comm, hb, map_pow]⟩
      · have hx' : x = s := hx
        subst x
        exact ⟨1, one_mul _⟩
  have hsreg : IsLeftRegular (g s) := (fractionCharts_initial_step g t s fA fB e he htB).2
  have hfirstunit :
      SemigroupIdeal.closure ((Localization.Away.monoidOf t) '' {t ^ m, s}) = ⊤ := by
    apply generatedIdeal_eq_top_of_isUnit ((Localization.Away.monoidOf t) '' {t ^ m, s})
      (u := (Localization.Away.monoidOf t) (t ^ m)) ⟨t ^ m, by simp, rfl⟩
    exact (Localization.Away.monoidOf t).map_units
      ⟨t ^ m, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) m⟩
  exact ⟨{
    m := m, m_positive := hm, b := b, equation := hb
    P := P, coefficient := a, inclusion := h, inclusion_injective := hinj
    coefficient_compatibility := ha, localization := loc, localization_injective := hlocinj
    localization_compatibility := hcomp, base_compatibility := fun _ => rfl
    ambient_injective := hk, fromAS := j, fromAS_injective := hjinj
    fromAS_compatibility := hj, intermediate_description := hQ.trans hrange.symm
    first_chart := by rw [two_generator_blowupChart]; exact hQ.trans hrange.symm
    first_rees_chart := reesDegreeZeroEquivChart _ _ _
    first_ideal_principal := hfirst, first_ideal_regular := hsreg, first_ideal_unit := hfirstunit
    r := r, generators := v, N := N, N_positive := hN, numerators := c
    finite_generation := hv, denominators := hc, second_chart := hchart
    second_ideal_principal := hideal, second_ideal_regular := hreg
    second_localization := isLocalizationMap_positive_power (a t) loc N hN
    second_rees_chart := reesDegreeZeroEquivChart _ _ _
    second_ideal_unit := hunit }⟩

end NagataVerification
