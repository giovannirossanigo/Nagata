import NagataVerification.Remark2_15
import NagataVerification.Definition2_8
import NagataVerification.Lemma4_8
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Group.Pi.Units

set_option linter.style.header false

/-!
# Construction2_30

STATUS: PARTIAL. Affine image algebra and localization of finite diagrams verified; sheaves and
gluing remain.
-/


/-!
# Localization and affine images

Principal localization preserves surjections, injections, and their image
factorizations. In particular, it commutes with the quotient by the kernel
congruence, as needed for the affine part of `constr:schematic-image`.
-/

namespace NagataVerification

theorem map_mem_powers {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (g : A →*₀ B) (t : A) (y : Submonoid.powers t) : g y ∈ Submonoid.powers (g t) := by
  obtain ⟨n, hn⟩ := y.property
  exact ⟨n, by rw [← hn, map_pow]⟩

theorem map_powers_surjOn {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (g : A →*₀ B) (t : A) :
    (Submonoid.powers t : Set A).SurjOn g (Submonoid.powers (g t)) := by
  rintro y ⟨n, rfl⟩
  exact ⟨t ^ n, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) n, map_pow g t n⟩

/-- The induced zero-preserving map between principal localizations. -/
noncomputable def localizeHom
    {A B LA LB : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB) : LA →*₀ LB :=
  { fA.map (g := g.toMonoidHom) (map_mem_powers g t) fB with
    map_zero' := by
      change (fA.map (g := g.toMonoidHom) (map_mem_powers g t) fB) 0 = 0
      rw [← fA.map_zero, fA.map_eq]
      change fB (g 0) = 0
      rw [map_zero, map_zero] }

theorem localizeHom_apply
    {A B LA LB : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB) (a : A) :
    localizeHom g t fA fB (fA a) = fB (g a) := fA.map_eq (map_mem_powers g t) a

theorem localizeHom_injective
    {A B LA LB : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB) (hg : Function.Injective g) :
    Function.Injective (localizeHom g t fA fB) :=
  fA.map_injective_of_surjOn_or_injective (map_mem_powers g t)
    (Or.inl (map_powers_surjOn g t)) hg

theorem localizeHom_surjective
    {A B LA LB : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LB]
    (g : A →*₀ B) (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB) (hg : Function.Surjective g) :
    Function.Surjective (localizeHom g t fA fB) :=
  fA.map_surjective_of_surjOn (map_mem_powers g t) (map_powers_surjOn g t) hg

/-- Localization respects composition, including zero-preserving structure. -/
theorem localizeHom_comp
    {A Q B LA LQ LB : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero Q] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LQ] [CommMonoidWithZero LB]
    (q : A →*₀ Q) (i : Q →*₀ B) (t : A)
    (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fQ : Submonoid.LocalizationMap.AwayMap (q t) LQ)
    (fB : Submonoid.LocalizationMap.AwayMap (i (q t)) LB) :
    (localizeHom i (q t) fQ fB).comp (localizeHom q t fA fQ) =
      localizeHom (i.comp q) t fA fB := by
  ext x
  exact fA.map_map (map_mem_powers q t) fB (map_mem_powers i (q t)) x

/-- Any surjection followed by an injection identifies its intermediate monoid
with the kernel quotient of the composite, compatibly with the quotient map. -/
theorem kernelQuotientEquiv_of_factorization
    {A Q B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero Q]
    [CommMonoidWithZero B] (q : A →*₀ Q) (i : Q →*₀ B)
    (hq : Function.Surjective q) (hi : Function.Injective i) :
    ∃ e : (Con.ker (i.comp q)).Quotient ≃* Q,
      ∀ a, e (congruenceQuotientMap (Con.ker (i.comp q)) a) = q a := by
  let h := congruenceQuotientLift (Con.ker (i.comp q)) q (fun _ _ hab => hi hab)
  have hinj : Function.Injective h := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := congruenceQuotientMap_surjective (Con.ker (i.comp q)) x
    obtain ⟨b, rfl⟩ := congruenceQuotientMap_surjective (Con.ker (i.comp q)) y
    apply (congruenceQuotientMap_eq_iff _ a b).mpr
    exact congrArg i hxy
  have hsurj : Function.Surjective h := by
    intro z
    obtain ⟨a, rfl⟩ := hq z
    exact ⟨congruenceQuotientMap (Con.ker (i.comp q)) a, rfl⟩
  exact ⟨MulEquiv.ofBijective h.toMonoidHom ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- Principal localization preserves an image factorization. -/
theorem localization_preserves_image_factorization
    {A Q B LA LQ LB : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero Q] [CommMonoidWithZero B]
    [CommMonoidWithZero LA] [CommMonoidWithZero LQ] [CommMonoidWithZero LB]
    (q : A →*₀ Q) (i : Q →*₀ B) (t : A)
    (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fQ : Submonoid.LocalizationMap.AwayMap (q t) LQ)
    (fB : Submonoid.LocalizationMap.AwayMap (i (q t)) LB)
    (hq : Function.Surjective q) (hi : Function.Injective i) :
    Function.Surjective (localizeHom q t fA fQ) ∧
      Function.Injective (localizeHom i (q t) fQ fB) ∧
      (localizeHom i (q t) fQ fB).comp (localizeHom q t fA fQ) =
        localizeHom (i.comp q) t fA fB ∧
      ∃ e : (Con.ker (localizeHom (i.comp q) t fA fB)).Quotient ≃* LQ,
        ∀ x : LA, e (congruenceQuotientMap
          (Con.ker (localizeHom (i.comp q) t fA fB)) x) = localizeHom q t fA fQ x := by
  have hqL := localizeHom_surjective q t fA fQ hq
  have hiL := localizeHom_injective i (q t) fQ fB hi
  refine ⟨hqL, hiL, localizeHom_comp q i t fA fQ fB, ?_⟩
  have he := kernelQuotientEquiv_of_factorization
    (localizeHom q t fA fQ) (localizeHom i (q t) fQ fB) hqL hiL
  rw [localizeHom_comp q i t fA fQ fB] at he
  exact he

/-- Maps from a localization are determined by their values on the source. -/
theorem localization_hom_ext
    {A LA B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero LA]
    [CommMonoidWithZero B] (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (F G : LA →*₀ B) (h : ∀ a, F (fA a) = G (fA a)) : F = G := by
  have he : F.toMonoidHom = G.toMonoidHom := by
    rw [← fA.lift_of_comp F.toMonoidHom]
    exact Submonoid.LocalizationMap.lift_unique fA _ (fun a => (h a).symm)
  ext x
  exact DFunLike.congr_fun he x

/-- The kernel quotient commutes with principal localization, with an explicit
comparison isomorphism and commutative structural triangle. -/
theorem kernelQuotient_localization
    {A B LA LB LQ : Type*}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero LA]
    [CommMonoidWithZero LB] [CommMonoidWithZero LQ]
    (g : A →*₀ B) (t : A)
    (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB)
    (fQ : Submonoid.LocalizationMap.AwayMap
      (congruenceQuotientMap (Con.ker g) t) LQ) :
    ∃ e : (Con.ker (localizeHom g t fA fB)).Quotient ≃* LQ,
      ∀ x : LA, e (congruenceQuotientMap (Con.ker (localizeHom g t fA fB)) x) =
        localizeHom (congruenceQuotientMap (Con.ker g)) t fA fQ x := by
  have h := localization_preserves_image_factorization
    (congruenceQuotientMap (Con.ker g)) (kernelQuotientEmbedding g) t fA fQ fB
    (congruenceQuotientMap_surjective (Con.ker g)) (kernelQuotientEmbedding_injective g)
  have he := h.2.2.2
  have hmap : localizeHom
      ((kernelQuotientEmbedding g).comp (congruenceQuotientMap (Con.ker g))) t fA fB =
        localizeHom g t fA fB := by
    apply localization_hom_ext t fA
    intro a
    exact (localizeHom_apply
      ((kernelQuotientEmbedding g).comp (congruenceQuotientMap (Con.ker g))) t fA fB a).trans
        (localizeHom_apply g t fA fB a).symm
  rw [hmap] at he
  exact he

end NagataVerification


namespace NagataVerification

/-- A finite product of principal localization maps is itself a localization
at the tuple of denominators. The empty product is included. -/
noncomputable def finiteProductLocalizationMap
    {ι : Type*} [Finite ι] {A L : ι → Type*}
    [∀ i, CommMonoidWithZero (A i)] [∀ i, CommMonoidWithZero (L i)]
    (t : ∀ i, A i) (f : ∀ i, Submonoid.LocalizationMap.AwayMap (t i) (L i)) :
    Submonoid.LocalizationMap.AwayMap t (∀ i, L i) := by
  classical
  let := Fintype.ofFinite ι
  let p : (∀ i, A i) →* (∀ i, L i) :=
    { toFun := fun x i => f i (x i)
      map_one' := funext fun i => map_one (f i)
      map_mul' := fun x y => funext fun i => map_mul (f i) (x i) (y i) }
  apply p.toLocalizationMap
  · intro y
    obtain ⟨n, hn⟩ := y.property
    apply Pi.isUnit_iff.mpr
    intro i
    change IsUnit (f i (y.val i))
    rw [← hn]
    exact (f i).map_units
      ⟨(t i) ^ n, (Submonoid.powers (t i)).pow_mem (Submonoid.mem_powers (t i)) n⟩
  · intro z
    choose a n hn using fun i => exists_power_denominator (t i) (f i) (z i)
    let N := Finset.univ.sup n
    have hle (i : ι) : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    refine ⟨(fun i => a i * (t i) ^ (N - n i),
      ⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩), ?_⟩
    funext i
    change z i * f i ((t i) ^ N) = f i (a i * (t i) ^ (N - n i))
    have hpow : (t i) ^ N = (t i) ^ (n i) * (t i) ^ (N - n i) := by
      rw [← pow_add, Nat.add_sub_of_le (hle i)]
    rw [hpow, map_mul, ← mul_assoc, hn i, map_mul]
  · intro x y hxy
    have hex (i : ι) : ∃ n : ℕ, (t i) ^ n * x i = (t i) ^ n * y i := by
      obtain ⟨c, hc⟩ := (f i).exists_of_eq (congrFun hxy i)
      obtain ⟨n, hn⟩ := c.property
      exact ⟨n, by simpa only [hn] using hc⟩
    choose n hn using hex
    let N := Finset.univ.sup n
    have hle (i : ι) : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    refine ⟨⟨t ^ N, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) N⟩, ?_⟩
    funext i
    change (t i) ^ N * x i = (t i) ^ N * y i
    rw [← Nat.sub_add_cancel (hle i), pow_add, mul_assoc, mul_assoc, hn i]

/-- Principal localization commutes with finite products, as a multiplicative
equivalence; both sides carry their canonical absorbing zero. -/
noncomputable def localizationFiniteProductEquiv
    {ι : Type*} [Finite ι] {A L : ι → Type*}
    [∀ i, CommMonoidWithZero (A i)] [∀ i, CommMonoidWithZero (L i)]
    (t : ∀ i, A i) (f : ∀ i, Submonoid.LocalizationMap.AwayMap (t i) (L i)) :
    Localization.Away t ≃* (∀ i, L i) :=
  (Localization.Away.monoidOf t).mulEquivOfLocalizations (finiteProductLocalizationMap t f)

theorem localizationFiniteProductEquiv_apply
    {ι : Type*} [Finite ι] {A L : ι → Type*}
    [∀ i, CommMonoidWithZero (A i)] [∀ i, CommMonoidWithZero (L i)]
    (t : ∀ i, A i) (f : ∀ i, Submonoid.LocalizationMap.AwayMap (t i) (L i))
    (a : ∀ i, A i) (i : ι) :
    localizationFiniteProductEquiv t f (Localization.Away.monoidOf t a) i = f i (a i) := by
  exact congrFun (Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf t)
    (finiteProductLocalizationMap t f).map_units a) i

end NagataVerification


namespace NagataVerification

/-- A finite family of equalizer equations after principal localization can be
represented by a numerator satisfying all the original equations. This is the
denominator-clearing statement used in the affine schematic-image construction.
Targets may vary with the equation. No cancellation hypothesis is imposed. -/
theorem localization_finite_equalizer_numerators
    {ι A LA : Type*} [Finite ι] [CommMonoidWithZero A] [CommMonoidWithZero LA]
    {B LB : ι → Type*} [∀ i, CommMonoidWithZero (B i)] [∀ i, CommMonoidWithZero (LB i)]
    (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (f g : ∀ i, A →*₀ B i) (ht : ∀ i, g i t = f i t)
    (fB : ∀ i, Submonoid.LocalizationMap.AwayMap (f i t) (LB i))
    (F G : ∀ i, LA →*₀ LB i)
    (hF : ∀ i a, F i (fA a) = fB i (f i a))
    (hG : ∀ i a, G i (fA a) = fB i (g i a)) (z : LA) :
    (∀ i, F i z = G i z) ↔
      ∃ a : A, ∃ n : ℕ, (∀ i, f i a = g i a) ∧ z * fA (t ^ n) = fA a := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · intro hz
    obtain ⟨a, n, hza⟩ := exists_power_denominator t fA z
    have hclear (i : ι) : ∃ k : ℕ,
        (f i t) ^ k * f i a = (f i t) ^ k * g i a := by
      have heq : fB i (f i a) = fB i (g i a) := by
        rw [← hF i a, ← hG i a, ← hza, map_mul, map_mul, hz i,
          hF i (t ^ n), hG i (t ^ n)]
        simp only [map_pow, ht]
      obtain ⟨c, hc⟩ := (fB i).exists_of_eq heq
      obtain ⟨k, hk⟩ := c.property
      exact ⟨k, by simpa only [hk] using hc⟩
    choose k hk using hclear
    let K := Finset.univ.sup k
    have hle (i : ι) : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    refine ⟨t ^ K * a, n + K, ?_, ?_⟩
    · intro i
      simp only [map_mul, map_pow, ht i]
      rw [← Nat.sub_add_cancel (hle i), pow_add, mul_assoc, mul_assoc, hk i]
    · rw [pow_add, map_mul, ← mul_assoc, hza, ← map_mul, mul_comm a]
  · rintro ⟨a, n, ha, hza⟩ i
    have h1 : F i z * fB i ((f i t) ^ n) = fB i (f i a) := by
      simpa only [map_mul, map_pow, hF] using congrArg (F i) hza
    have h2 : G i z * fB i ((f i t) ^ n) = fB i (g i a) := by
      simpa only [map_mul, map_pow, hG, ht] using congrArg (G i) hza
    apply ((fB i).map_units ⟨(f i t) ^ n,
      (Submonoid.powers (f i t)).pow_mem (Submonoid.mem_powers (f i t)) n⟩).isRegular.right
    exact h1.trans ((congrArg (fB i) (ha i)).trans h2.symm)

/-- The submonoid satisfying a family of equalizer equations. -/
def simultaneousEqualizer
    {ι A : Type*} [CommMonoidWithZero A] {B : ι → Type*}
    [∀ i, CommMonoidWithZero (B i)] (f g : ∀ i, A →*₀ B i) : Submonoid A where
  carrier := {a | ∀ i, f i a = g i a}
  one_mem' := fun i => by simp
  mul_mem' := fun ha hb i => by simp only [map_mul, ha i, hb i]

instance simultaneousEqualizerCommMonoidWithZero
    {ι A : Type*} [CommMonoidWithZero A] {B : ι → Type*}
    [∀ i, CommMonoidWithZero (B i)] (f g : ∀ i, A →*₀ B i) :
    CommMonoidWithZero (simultaneousEqualizer f g) where
  __ := (inferInstance : CommMonoid (simultaneousEqualizer f g))
  zero := ⟨0, fun i => by simp⟩
  zero_mul := fun x => Subtype.ext (zero_mul (x : A))
  mul_zero := fun x => Subtype.ext (mul_zero (x : A))

/-- An ambient unit satisfying equalizer equations has its inverse in the equalizer. -/
theorem isUnit_simultaneousEqualizer
    {ι A : Type*} [CommMonoidWithZero A] {B : ι → Type*}
    [∀ i, CommMonoidWithZero (B i)] (f g : ∀ i, A →*₀ B i)
    (x : simultaneousEqualizer f g) (hx : IsUnit (x : A)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  have hinv : (↑(u⁻¹) : A) ∈ simultaneousEqualizer f g := by
    intro i
    have he : f i (u : A) = g i (u : A) := by rw [hu]; exact x.property i
    apply (u.isUnit.map (f i)).isRegular.left
    calc
      f i (u : A) * f i (↑(u⁻¹) : A) = 1 := by rw [← map_mul]; simp
      _ = f i (u : A) * g i (↑(u⁻¹) : A) := by rw [he, ← map_mul]; simp
  refine ⟨{
    val := x
    inv := ⟨↑(u⁻¹), hinv⟩
    val_inv := ?_
    inv_val := ?_ }, rfl⟩
  · apply Subtype.ext
    change (x : A) * (↑(u⁻¹) : A) = 1
    rw [← hu]
    simp
  · apply Subtype.ext
    change (↑(u⁻¹) : A) * (x : A) = 1
    rw [← hu]
    simp

/-- The equalizer of the localized maps is a localization of the original
equalizer. This packages the numerator criterion as a localization construction. -/
noncomputable def finiteEqualizerLocalizationMap
    {ι A LA : Type*} [Finite ι] [CommMonoidWithZero A] [CommMonoidWithZero LA]
    {B LB : ι → Type*} [∀ i, CommMonoidWithZero (B i)] [∀ i, CommMonoidWithZero (LB i)]
    (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (f g : ∀ i, A →*₀ B i) (ht : ∀ i, g i t = f i t)
    (fB : ∀ i, Submonoid.LocalizationMap.AwayMap (f i t) (LB i))
    (F G : ∀ i, LA →*₀ LB i)
    (hF : ∀ i a, F i (fA a) = fB i (f i a))
    (hG : ∀ i a, G i (fA a) = fB i (g i a)) :
    Submonoid.LocalizationMap.AwayMap
      (⟨t, fun i => (ht i).symm⟩ : simultaneousEqualizer f g) (simultaneousEqualizer F G) := by
  let tE : simultaneousEqualizer f g := ⟨t, fun i => (ht i).symm⟩
  let p : simultaneousEqualizer f g →* simultaneousEqualizer F G :=
    { toFun := fun x => ⟨fA x, fun i => by rw [hF, hG, x.property i]⟩
      map_one' := Subtype.ext (map_one fA)
      map_mul' := fun x y => Subtype.ext (map_mul fA (x : A) (y : A)) }
  apply p.toLocalizationMap
  · intro y
    obtain ⟨n, hn⟩ := y.property
    apply isUnit_simultaneousEqualizer
    change IsUnit (fA (y.val.val))
    rw [← hn]
    exact fA.map_units ⟨t ^ n, (Submonoid.powers t).pow_mem (Submonoid.mem_powers t) n⟩
  · intro z
    obtain ⟨a, n, ha, hza⟩ :=
      (localization_finite_equalizer_numerators t fA f g ht fB F G hF hG z.val).mp z.property
    refine ⟨(⟨a, ha⟩, ⟨tE ^ n, (Submonoid.powers tE).pow_mem
      (Submonoid.mem_powers tE) n⟩), ?_⟩
    exact Subtype.ext hza
  · intro x y hxy
    obtain ⟨c, hc⟩ := fA.exists_of_eq (congrArg Subtype.val hxy)
    obtain ⟨n, hn⟩ := c.property
    refine ⟨⟨tE ^ n, (Submonoid.powers tE).pow_mem (Submonoid.mem_powers tE) n⟩, ?_⟩
    apply Subtype.ext
    change t ^ n * x.val = t ^ n * y.val
    simpa only [hn] using hc

/-- The comparison isomorphism for a finite simultaneous equalizer. -/
noncomputable def localizationFiniteEqualizerEquiv
    {ι A LA : Type*} [Finite ι] [CommMonoidWithZero A] [CommMonoidWithZero LA]
    {B LB : ι → Type*} [∀ i, CommMonoidWithZero (B i)] [∀ i, CommMonoidWithZero (LB i)]
    (t : A) (fA : Submonoid.LocalizationMap.AwayMap t LA)
    (f g : ∀ i, A →*₀ B i) (ht : ∀ i, g i t = f i t)
    (fB : ∀ i, Submonoid.LocalizationMap.AwayMap (f i t) (LB i))
    (F G : ∀ i, LA →*₀ LB i)
    (hF : ∀ i a, F i (fA a) = fB i (f i a))
    (hG : ∀ i a, G i (fA a) = fB i (g i a)) :
    Localization.Away (⟨t, fun i => (ht i).symm⟩ : simultaneousEqualizer f g) ≃*
      simultaneousEqualizer F G :=
  (Localization.Away.monoidOf _).mulEquivOfLocalizations
    (finiteEqualizerLocalizationMap t fA f g ht fB F G hF hG)

end NagataVerification
