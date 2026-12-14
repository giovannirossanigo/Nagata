import Mathlib.Algebra.Category.MonCat.Colimits
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import NagataVerification.Definition2_1
import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
import Mathlib.Algebra.Group.Ideal
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Topology.Bases
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.GroupWithZero.TransferInstance
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero
import Mathlib.GroupTheory.MonoidLocalization.Away

set_option linter.style.header false

/-!
# the construction of pointed monoid schemes — prime spectra of pointed monoids

STATUS: formalized for the construction of pointed monoid schemes and the affine full-faithfulness assertions.
Concrete prime ideals, principal opens, Zariski topology,
closed vanishing sets and contravariant continuous maps are constructed here.
Localization spectra are identified homeomorphically with the subspaces of primes
avoiding the denominators; principal localizations give the open subspaces D(t).
The sheaf of locally represented fractions, pointed monoids of sections and
restriction maps are constructed; compatible sections glue uniquely. The stalks
are identified with prime localizations as pointed multiplicative monoids,
and genuine germ maps preserve this structure. The canonical map from A[t^-1]
to sections on D(t) is proved bijective, preserving zero and multiplication,
and the resulting isomorphisms commute with principal-open restrictions.
Affine section and presheaf maps are constructed and induce local homomorphisms
on genuine sheaf stalks. Unique gluing of pointed homomorphisms proves the
categorical sheaf condition, giving bundled affine sheafed spaces and morphisms;
the assignment on coordinate homomorphisms is injective and respects identities
and composition, giving a faithful contravariant functor into sheafed spaces.
Localization maps induce proved pointed isomorphisms on actual sheaf stalks.
Principal localization is an open immersion and is identified, over the ambient
spectrum, with D(t) carrying its restricted pointed-monoid sheaf. Locally affine
pointed-monoid sheafed spaces now form a category with morphisms
reflecting invertibility on neighborhoods. Affine morphisms satisfy this condition,
and the faithful spectrum functor lands in this category. The equivalence with
stalk-locality is proved for all pointed-monoid sheafed spaces using canonical
monoid colimit stalks endowed with their pointed commutative structure. Arbitrary
open restrictions and generic open gluing are constructed, with jointly surjective
open chart inclusions and unique descent of compatible local morphisms. The stalk
colimit universal property is proved in pointed monoids. The spectrum functor is
fully faithful, with inverse on morphisms recovered from global sections, and its
essential image is exactly the affine schemes. Morphisms use the standard
pushforward formulation of sheaf maps, with proved stalk locality. Gluing data
for the paper's specific constructions remain separate outstanding work.
No geometric axioms or abstract replacement for monoid schemes are introduced.
-/

namespace NagataVerification

/-- A prime ideal containing zero in a pointed commutative monoid. -/
structure PointedMonoidSpectrum (A : Type*) [CommMonoidWithZero A] where
  asIdeal : SemigroupIdeal A
  zero_mem : 0 ∈ asIdeal
  one_notMem : 1 ∉ asIdeal
  prime : ∀ a b, a * b ∈ asIdeal → a ∈ asIdeal ∨ b ∈ asIdeal

namespace PointedMonoidSpectrum

open TopologicalSpace

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- A prime ideal is proper. -/
theorem ideal_ne_top (p : PointedMonoidSpectrum A) : p.asIdeal ≠ ⊤ := by
  intro h
  exact p.one_notMem (h.symm ▸ trivial)

/-- The principal open `D(a)`. -/
def basicOpen (a : A) : Set (PointedMonoidSpectrum A) := {p | a ∉ p.asIdeal}

/-- The vanishing set `V(I)`. -/
def vanishing (I : SemigroupIdeal A) : Set (PointedMonoidSpectrum A) :=
  {p | I ≤ p.asIdeal}

@[simp] theorem basicOpen_zero : basicOpen (0 : A) = ∅ := by
  ext p
  simp [basicOpen, p.zero_mem]

@[simp] theorem basicOpen_one : basicOpen (1 : A) = Set.univ := by
  ext p
  simp [basicOpen, p.one_notMem]

/-- The principal opens are closed under binary intersection. -/
theorem basicOpen_mul (a b : A) : basicOpen (a * b) = basicOpen a ∩ basicOpen b := by
  ext p
  change (a * b ∉ p.asIdeal) ↔ (a ∉ p.asIdeal ∧ b ∉ p.asIdeal)
  constructor
  · intro h
    exact ⟨fun ha => h (by simpa only [mul_comm] using p.asIdeal.mul_mem b ha),
      fun hb => h (p.asIdeal.mul_mem a hb)⟩
  · rintro ⟨ha, hb⟩ hab
    exact (p.prime a b hab).elim ha hb

instance : TopologicalSpace (PointedMonoidSpectrum A) :=
  TopologicalSpace.generateFrom (Set.range basicOpen)

theorem isOpen_basicOpen (a : A) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- The specified principal opens are a basis, not merely a subbasis. -/
theorem principalOpen_basis : IsTopologicalBasis (Set.range (basicOpen (A := A))) := by
  have h := isTopologicalBasis_of_subbasis_of_inter
    (r := Set.range (basicOpen (A := A))) rfl (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, basicOpen_mul a b⟩)
  have huniv : Set.univ ∈ Set.range (basicOpen (A := A)) := ⟨1, basicOpen_one⟩
  simpa only [Set.insert_eq_of_mem huniv] using h

/-- All ideal vanishing sets are closed for the constructed Zariski topology. -/
theorem isClosed_vanishing (I : SemigroupIdeal A) : IsClosed (vanishing I) := by
  have heq : (vanishing I)ᶜ = ⋃ a ∈ I, basicOpen a := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_iUnion, basicOpen, Set.mem_ofPred_eq, vanishing]
    change (¬ ∀ a, a ∈ I → a ∈ p.asIdeal) ↔ ∃ a, ∃ _ : a ∈ I, a ∉ p.asIdeal
    simp only [not_forall]
  rw [← isOpen_compl_iff, heq]
  exact isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_basicOpen a

@[simp] theorem vanishing_top : vanishing (⊤ : SemigroupIdeal A) = ∅ := by
  ext p
  simp only [vanishing, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact p.ideal_ne_top (top_unique h)

/-- Vanishing of the ideal generated by a union is intersection of vanishing sets. -/
theorem vanishing_union (S R : Set A) :
    vanishing (SemigroupIdeal.closure (S ∪ R)) =
      vanishing (SemigroupIdeal.closure S) ∩ vanishing (SemigroupIdeal.closure R) := by
  ext p
  simp only [vanishing, Set.mem_ofPred_eq, Set.mem_inter_iff, SemigroupIdeal.closure_le,
    Set.union_subset_iff]

/-- Inverse image of a prime ideal under a pointed monoid homomorphism. -/
def comap (f : A →*₀ B) (p : PointedMonoidSpectrum B) : PointedMonoidSpectrum A where
  asIdeal := {
    carrier := {a | f a ∈ p.asIdeal}
    smul_mem' := fun a b hb => by
      change f (a * b) ∈ p.asIdeal
      rw [map_mul]
      exact p.asIdeal.mul_mem (f a) hb }
  zero_mem := by change f 0 ∈ p.asIdeal; simpa using p.zero_mem
  one_notMem := by change f 1 ∉ p.asIdeal; simpa using p.one_notMem
  prime := by
    intro a b hab
    change f (a * b) ∈ p.asIdeal at hab
    exact p.prime (f a) (f b) (by simpa only [map_mul] using hab)

@[simp] theorem comap_preimage_basicOpen (f : A →*₀ B) (a : A) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := rfl

theorem continuous_comap (f : A →*₀ B) : Continuous (comap f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact isOpen_basicOpen (f a)

end PointedMonoidSpectrum

end NagataVerification

namespace NagataVerification.PointedMonoidSpectrum

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

@[ext] theorem ext {p q : PointedMonoidSpectrum A} (h : p.asIdeal = q.asIdeal) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Multiplication by an element outside a prime ideal preserves membership. -/
theorem mul_mem_iff (p : PointedMonoidSpectrum A) (s : A) (hs : s ∉ p.asIdeal) (a : A) :
    s * a ∈ p.asIdeal ↔ a ∈ p.asIdeal :=
  ⟨fun h => (p.prime s a h).resolve_left hs, p.asIdeal.mul_mem s⟩

/-- A proper prime ideal contains no unit. -/
theorem isUnit_notMem (p : PointedMonoidSpectrum A) {a : A} (ha : IsUnit a) :
    a ∉ p.asIdeal := by
  obtain ⟨u, rfl⟩ := ha
  intro h
  exact p.one_notMem (by simpa using p.asIdeal.mul_mem (↑u⁻¹) h)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    {S : Submonoid A} (f : S.LocalizationMap B)

/-- Clearing denominators respects prime-ideal membership when the denominators
are outside the prime. No cancellation of the coordinate monoid is assumed. -/
theorem localization_numerator_mem_iff
    (p : PointedMonoidSpectrum A) (hp : ∀ s : S, s.val ∉ p.asIdeal)
    {a b : A} {s t : S} (h : f.mk' a s = f.mk' b t) :
    a ∈ p.asIdeal ↔ b ∈ p.asIdeal := by
  obtain ⟨c, hc⟩ := f.eq.mp h
  have heq := congrArg (fun x => x ∈ p.asIdeal) hc
  simpa only [p.mul_mem_iff c (hp c), p.mul_mem_iff t (hp t),
    p.mul_mem_iff s (hp s)] using (iff_of_eq heq)

private def localizedPrimeCarrier (p : PointedMonoidSpectrum A) (z : B) : Prop :=
  (f.sec z).1 ∈ p.asIdeal

private theorem localizedPrimeCarrier_mk
    (p : PointedMonoidSpectrum A) (hp : ∀ s : S, s.val ∉ p.asIdeal)
    (a : A) (s : S) : localizedPrimeCarrier f p (f.mk' a s) ↔ a ∈ p.asIdeal :=
  localization_numerator_mem_iff f p hp (f.mk'_sec (f.mk' a s))

/-- Extension of a prime disjoint from the denominators to the localization. -/
noncomputable def localizePrime
    (p : PointedMonoidSpectrum A) (hp : ∀ s : S, s.val ∉ p.asIdeal) :
    PointedMonoidSpectrum B where
  asIdeal := {
    carrier := {z | localizedPrimeCarrier f p z}
    smul_mem' := by
      intro x y hy
      obtain ⟨a, s, rfl⟩ := f.mk'_surjective x
      obtain ⟨b, t, rfl⟩ := f.mk'_surjective y
      change localizedPrimeCarrier f p (f.mk' a s * f.mk' b t)
      rw [← f.mk'_mul, localizedPrimeCarrier_mk f p hp]
      exact p.asIdeal.mul_mem a ((localizedPrimeCarrier_mk f p hp b t).mp hy) }
  zero_mem := by
    change localizedPrimeCarrier f p 0
    rw [← f.mk'_zero (1 : S), localizedPrimeCarrier_mk f p hp]
    exact p.zero_mem
  one_notMem := by
    change ¬ localizedPrimeCarrier f p 1
    have h : f.mk' 1 (1 : S) = 1 := (f.mk'_one 1).trans (map_one f)
    rw [← h, localizedPrimeCarrier_mk f p hp]
    exact p.one_notMem
  prime := by
    intro x y h
    obtain ⟨a, s, rfl⟩ := f.mk'_surjective x
    obtain ⟨b, t, rfl⟩ := f.mk'_surjective y
    change localizedPrimeCarrier f p (f.mk' a s * f.mk' b t) at h
    rw [← f.mk'_mul, localizedPrimeCarrier_mk f p hp] at h
    exact (p.prime a b h).imp ((localizedPrimeCarrier_mk f p hp a s).mpr)
      ((localizedPrimeCarrier_mk f p hp b t).mpr)

/-- The prime-membership rule for a fraction in a localization. -/
theorem localizePrime_mem_mk
    (p : PointedMonoidSpectrum A) (hp : ∀ s : S, s.val ∉ p.asIdeal) (a : A) (s : S) :
    f.mk' a s ∈ (localizePrime f p hp).asIdeal ↔ a ∈ p.asIdeal :=
  localizedPrimeCarrier_mk f p hp a s

/-- In a prime of the localized monoid, denominator units do not affect membership. -/
theorem prime_mem_mk (p : PointedMonoidSpectrum B) (a : A) (s : S) :
    f.mk' a s ∈ p.asIdeal ↔ f a ∈ p.asIdeal := by
  have h := p.mul_mem_iff (f s) (p.isUnit_notMem (f.map_units s)) (f.mk' a s)
  rw [f.mk'_spec'] at h
  exact h.symm

/-- Restricting an extended prime recovers the original prime. -/
theorem comap_localizePrime
    (p : PointedMonoidSpectrum A) (hp : ∀ s : S, s.val ∉ p.asIdeal) :
    comap (MonoidWithZeroHom.ofClass f) (localizePrime f p hp) = p := by
  apply ext
  apply SetLike.ext
  intro a
  change f a ∈ (localizePrime f p hp).asIdeal ↔ a ∈ p.asIdeal
  rw [← f.mk'_one a, localizePrime_mem_mk]

/-- Every prime in the localized monoid restricts away from the denominators. -/
theorem comap_avoids_denominators (p : PointedMonoidSpectrum B) (s : S) :
    s.val ∉ (comap (MonoidWithZeroHom.ofClass f) p).asIdeal :=
  p.isUnit_notMem (f.map_units s)

/-- Extending the restricted prime recovers the original localized prime. -/
theorem localizePrime_comap (p : PointedMonoidSpectrum B) :
    localizePrime f (comap (MonoidWithZeroHom.ofClass f) p)
      (comap_avoids_denominators f p) = p := by
  apply ext
  apply SetLike.ext
  intro z
  obtain ⟨a, s, rfl⟩ := f.mk'_surjective z
  rw [localizePrime_mem_mk, prime_mem_mk]
  rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The spectrum of a localization is homeomorphic to the subspace of primes
avoiding its denominators. -/
noncomputable def localizationSpectrumHomeomorph
    {S : Submonoid A} (f : S.LocalizationMap B) :
    PointedMonoidSpectrum B ≃ₜ
      {p : PointedMonoidSpectrum A | ∀ s : S, s.val ∉ p.asIdeal} where
  toFun p := ⟨comap (MonoidWithZeroHom.ofClass f) p, comap_avoids_denominators f p⟩
  invFun p := localizePrime f p.val p.property
  left_inv := localizePrime_comap f
  right_inv p := Subtype.ext (comap_localizePrime f p.val p.property)
  continuous_toFun := (continuous_comap (MonoidWithZeroHom.ofClass f)).subtype_mk _
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨z, rfl⟩
    change IsOpen (Subtype.val ⁻¹' basicOpen (f.sec z).1)
    exact (isOpen_basicOpen _).preimage continuous_subtype_val

/-- A prime avoids all powers of an element exactly when it avoids the element. -/
theorem avoids_powers_iff (p : PointedMonoidSpectrum A) (t : A) :
    (∀ s : Submonoid.powers t, s.val ∉ p.asIdeal) ↔ t ∉ p.asIdeal := by
  constructor
  · intro h
    exact h ⟨t, Submonoid.mem_powers t⟩
  · intro ht s
    have hpow : ∀ n : ℕ, t ^ n ∉ p.asIdeal := by
      intro n
      induction n with
      | zero => simpa only [pow_zero] using p.one_notMem
      | succ n ih =>
        rw [pow_succ]
        intro h
        exact (p.prime (t ^ n) t h).elim ih ht
    obtain ⟨n, hn⟩ := s.property
    exact hn ▸ hpow n

/-- The principal-localization identification required for the structure sheaf:
`Spec₀(A[t⁻¹])` is homeomorphic to the actual open subspace `D(t)`. -/
noncomputable def principalLocalizationHomeomorph
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t B) :
    PointedMonoidSpectrum B ≃ₜ basicOpen t :=
  (localizationSpectrumHomeomorph f).trans (Homeomorph.setCongr (by
    ext p
    exact avoids_powers_iff p t))

/-- The homeomorphism has the canonical restriction-of-primes map as underlying map. -/
theorem principalLocalizationHomeomorph_apply
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t B)
    (p : PointedMonoidSpectrum B) :
    (principalLocalizationHomeomorph t f p).val = comap (MonoidWithZeroHom.ofClass f) p := rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A B C : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C]

/-- Pullback of a vanishing set is the vanishing set of the extended ideal. -/
theorem comap_preimage_vanishing (f : A →*₀ B) (I : SemigroupIdeal A) :
    comap f ⁻¹' vanishing I = vanishing (SemigroupIdeal.closure (f '' (I : Set A))) := by
  ext p
  change I ≤ (comap f p).asIdeal ↔ SemigroupIdeal.closure (f '' (I : Set A)) ≤ p.asIdeal
  rw [SemigroupIdeal.closure_le]
  constructor
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact h ha
  · intro h a ha
    exact h ⟨a, ha, rfl⟩

/-- Identity homomorphisms induce identity maps of spectra. -/
@[simp] theorem comap_id (p : PointedMonoidSpectrum A) :
    comap (MonoidWithZeroHom.id A) p = p := by
  apply ext
  rfl

/-- Maps of spectra reverse composition of pointed monoid homomorphisms. -/
theorem comap_comp (f : A →*₀ B) (g : B →*₀ C) (p : PointedMonoidSpectrum C) :
    comap (g.comp f) p = comap f (comap g p) := by
  apply ext
  rfl

/-- Under the localization homeomorphism, the open defined by a fraction is
exactly the original numerator open restricted to `D(t)`. -/
theorem principalLocalizationHomeomorph_symm_preimage_basicOpen
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t B)
    (a : A) (s : Submonoid.powers t) :
    (principalLocalizationHomeomorph t f).symm ⁻¹' basicOpen (f.mk' a s) =
      (Subtype.val : basicOpen t → PointedMonoidSpectrum A) ⁻¹' basicOpen a := by
  ext p
  change (f.mk' a s ∉ (localizePrime f p.val
    ((avoids_powers_iff p.val t).mpr p.property)).asIdeal) ↔ a ∉ p.val.asIdeal
  rw [localizePrime_mem_mk]

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A : Type*} [CommMonoidWithZero A]

/-- The multiplicative set complementary to a prime ideal. -/
def primeComplement (p : PointedMonoidSpectrum A) : Submonoid A where
  carrier := {a | a ∉ p.asIdeal}
  one_mem' := p.one_notMem
  mul_mem' := fun ha hb hab => (p.prime _ _ hab).elim ha hb

/-- The concrete localization used as the fiber of the structure sheaf at `p`. -/
abbrev PrimeLocalization (p : PointedMonoidSpectrum A) := Localization p.primeComplement

/-- Evaluation of a fraction in the localization at a prime where its denominator is allowed. -/
noncomputable def fractionAtPrime (p : PointedMonoidSpectrum A) (a b : A)
    (hb : b ∉ p.asIdeal) : PrimeLocalization p :=
  (Localization.monoidOf p.primeComplement).mk' a ⟨b, hb⟩

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace CategoryTheory

variable (A : Type*) [CommMonoidWithZero A]

/-- A family of elements of prime localizations represented by one fraction
on an open set. Its denominator must avoid every prime in that open set. -/
noncomputable def fractionPrelocal :
    TopCat.PrelocalPredicate (X := TopCat.of (PointedMonoidSpectrum A))
      (fun p => PrimeLocalization p) where
  pred {U} f := ∃ a b : A, ∃ hb : ∀ p : U, b ∉ p.val.asIdeal,
    ∀ p : U, f p = fractionAtPrime p.val a b (hb p)
  res i f hf := by
    obtain ⟨a, b, hb, heq⟩ := hf
    exact ⟨a, b, fun p => hb ⟨p.val, i.le p.property⟩,
      fun p => heq ⟨p.val, i.le p.property⟩⟩

/-- The underlying set-valued structure sheaf consists of functions into prime
localizations that are locally represented by fractions. Its sheaf condition
is proved by mathlib's local-predicate gluing theorem. -/
noncomputable def structureSheaf : TopCat.Sheaf (Type _) (TopCat.of (PointedMonoidSpectrum A)) :=
  TopCat.subsheafToTypes (fractionPrelocal A).sheafify

variable {A}

/-- The constant unit family is represented by `1/1`. -/
theorem fractionPrelocal_one (U : Opens (PointedMonoidSpectrum A)) :
    (fractionPrelocal A).pred (fun _ : U => 1) := by
  refine ⟨1, 1, fun p => p.val.one_notMem, ?_⟩
  intro p
  change 1 = (Localization.monoidOf p.val.primeComplement).mk' 1 1
  rw [Submonoid.LocalizationMap.mk'_one, map_one]

/-- The zero family is represented by `0/1`. -/
theorem fractionPrelocal_zero (U : Opens (PointedMonoidSpectrum A)) :
    (fractionPrelocal A).pred (fun _ : U => 0) := by
  refine ⟨0, 1, fun p => p.val.one_notMem, ?_⟩
  intro p
  exact ((Localization.monoidOf p.val.primeComplement).mk'_zero _).symm

/-- Multiplication of fraction families on overlapping opens uses the product denominator. -/
theorem fractionPrelocal_mul
    {U V : Opens (PointedMonoidSpectrum A)}
    {f : (p : U) → PrimeLocalization p.val} {g : (p : V) → PrimeLocalization p.val}
    (hf : (fractionPrelocal A).pred f) (hg : (fractionPrelocal A).pred g) :
    (fractionPrelocal A).pred
      (fun p : (U ⊓ V : Opens (PointedMonoidSpectrum A)) =>
        f ⟨p.val, p.property.1⟩ * g ⟨p.val, p.property.2⟩) := by
  obtain ⟨a, b, hb, hf⟩ := hf
  obtain ⟨c, d, hd, hg⟩ := hg
  refine ⟨a * c, b * d, ?_, ?_⟩
  · intro p h
    exact (p.val.prime b d h).elim (hb ⟨p.val, p.property.1⟩)
      (hd ⟨p.val, p.property.2⟩)
  · intro p
    exact (congrArg₂ (· * ·) (hf ⟨p.val, p.property.1⟩)
      (hg ⟨p.val, p.property.2⟩)).trans
      ((Localization.monoidOf p.val.primeComplement).mk'_mul a c
        ⟨b, hb ⟨p.val, p.property.1⟩⟩ ⟨d, hd ⟨p.val, p.property.2⟩⟩).symm

/-- Sections on an open set, with multiplication inherited pointwise from prime localizations. -/
noncomputable def structureSections (U : Opens (PointedMonoidSpectrum A)) :
    Submonoid ((p : U) → PrimeLocalization p.val) where
  carrier := {f | (fractionPrelocal A).sheafify.pred f}
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (fractionPrelocal_one U)
  mul_mem' := fun hf hg =>
    TopCat.PrelocalPredicate.sheafify_inductionOn₂'
      (fractionPrelocal A) (fractionPrelocal A) (fractionPrelocal A)
      (fun x y => x * y) (fun hx hy => fractionPrelocal_mul hx hy) hf hg

/-- Sections form a pointed commutative monoid, including on the empty open. -/
noncomputable instance structureSectionsCommMonoidWithZero
    (U : Opens (PointedMonoidSpectrum A)) : CommMonoidWithZero (structureSections U) where
  __ := (inferInstance : CommMonoid (structureSections U))
  zero := ⟨0, TopCat.PrelocalPredicate.sheafifyOf (fractionPrelocal_zero U)⟩
  zero_mul := fun f => Subtype.ext (zero_mul f.val)
  mul_zero := fun f => Subtype.ext (mul_zero f.val)

/-- Restriction of regular sections preserves zero, one and multiplication. -/
noncomputable def structureRestriction
    {U V : Opens (PointedMonoidSpectrum A)} (h : U ≤ V) :
    structureSections V →*₀ structureSections U where
  toFun f := ⟨fun p => f.val ⟨p.val, h p.property⟩,
    (fractionPrelocal A).sheafify.res (homOfLE h) f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace CategoryTheory

variable {A : Type*} [CommMonoidWithZero A]

/-- Restriction to the same open is the identity pointed homomorphism. -/
theorem structureRestriction_id (U : Opens (PointedMonoidSpectrum A)) :
    structureRestriction (le_refl U) = MonoidWithZeroHom.id (structureSections U) := rfl

/-- Restriction maps compose in the required presheaf order. -/
theorem structureRestriction_comp
    {U V W : Opens (PointedMonoidSpectrum A)} (hUV : U ≤ V) (hVW : V ≤ W) :
    (structureRestriction hUV).comp (structureRestriction hVW) =
      structureRestriction (hUV.trans hVW) := rfl

/-- Compatible regular sections glue uniquely, with the pointwise pointed-monoid
structure and the explicit restriction maps used in this file. -/
theorem structureSections_unique_gluing {ι : Type*}
    (U : ι → Opens (PointedMonoidSpectrum A)) (s : ∀ i, structureSections (U i))
    (h : ∀ i j,
      structureRestriction (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      structureRestriction (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! gl : structureSections (iSup U),
      ∀ i, structureRestriction (le_iSup U i) gl = s i := by
  have hc : (structureSheaf A).presheaf.IsCompatible U (fun i => s i) := by
    intro i j
    apply Subtype.ext
    exact congrArg Subtype.val (h i j)
  obtain ⟨gl, hgl, huniq⟩ := (structureSheaf A).existsUnique_gluing U (fun i => s i) hc
  refine ⟨gl, ?_, ?_⟩
  · intro i
    exact hgl i
  · intro gl' hgl'
    exact huniq gl' hgl'

/-- A coefficient defines a regular section on every open, represented by `a/1`. -/
noncomputable def coefficientSection (U : Opens (PointedMonoidSpectrum A)) :
    A →*₀ structureSections U where
  toFun a := ⟨fun p => Localization.monoidOf p.val.primeComplement a,
    TopCat.PrelocalPredicate.sheafifyOf (P := fractionPrelocal A)
      ⟨a, 1, fun p => p.val.one_notMem,
        fun p => ((Localization.monoidOf p.val.primeComplement).mk'_one a).symm⟩⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (Localization.monoidOf p.val.primeComplement))
  map_one' := Subtype.ext (funext fun p => map_one (Localization.monoidOf p.val.primeComplement))
  map_mul' a b := Subtype.ext
    (funext fun p => map_mul (Localization.monoidOf p.val.primeComplement) a b)

/-- Coefficient sections commute with restriction. -/
theorem coefficientSection_restrict
    {U V : Opens (PointedMonoidSpectrum A)} (h : U ≤ V) :
    (structureRestriction h).comp (coefficientSection V) = coefficientSection U := rfl

/-- Every element of a prime localization is the value of a regular section on
some neighborhood, hence the natural map from the sheaf stalk is surjective. -/
theorem structureSheaf_stalkToFiber_surjective (p : PointedMonoidSpectrum A) :
    Function.Surjective (TopCat.stalkToFiber (fractionPrelocal A).sheafify p) := by
  apply TopCat.stalkToFiber_surjective
  intro z
  obtain ⟨a, b, hab⟩ := (Localization.monoidOf p.primeComplement).mk'_surjective z
  let U : Opens (PointedMonoidSpectrum A) := ⟨basicOpen b.val, isOpen_basicOpen b.val⟩
  let s : (q : U) → PrimeLocalization q.val :=
    fun q => fractionAtPrime q.val a b.val q.property
  refine ⟨⟨U, b.property⟩, s, ?_, ?_⟩
  · exact TopCat.PrelocalPredicate.sheafifyOf ⟨a, b.val, fun q => q.property, fun _ => rfl⟩
  · exact hab

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace CategoryTheory

variable {A : Type*} [CommMonoidWithZero A]

/-- Equality of two fractions at a prime holds on a principal neighborhood after
one additional denominator is inverted. -/
theorem fractionAtPrime_eq_near (p : PointedMonoidSpectrum A) (a b c d : A)
    (hb : b ∉ p.asIdeal) (hd : d ∉ p.asIdeal)
    (h : fractionAtPrime p a b hb = fractionAtPrime p c d hd) :
    ∃ r : A, r ∉ p.asIdeal ∧
      ∀ (q : PointedMonoidSpectrum A) (_ : r ∉ q.asIdeal)
        (hbq : b ∉ q.asIdeal) (hdq : d ∉ q.asIdeal),
        fractionAtPrime q a b hbq = fractionAtPrime q c d hdq := by
  obtain ⟨r, hr⟩ := (Localization.monoidOf p.primeComplement).eq.mp h
  refine ⟨r.val, r.property, ?_⟩
  intro q hrq hbq hdq
  exact (Localization.monoidOf q.primeComplement).eq.mpr ⟨⟨r.val, hrq⟩, hr⟩

/-- Equality of regular sections in a prime localization implies equality of
germs. Thus the sheaf stalk really injects into the prescribed prime localization. -/
theorem structureSheaf_stalkToFiber_injective (p : PointedMonoidSpectrum A) :
    Function.Injective (TopCat.stalkToFiber (fractionPrelocal A).sheafify p) := by
  apply TopCat.stalkToFiber_injective
  intro U V fU hU fV hV heq
  obtain ⟨WU, hpU, iU, a, b, hb, hf⟩ := hU ⟨p, U.property⟩
  obtain ⟨WV, hpV, iV, c, d, hd, hg⟩ := hV ⟨p, V.property⟩
  have hfrac : fractionAtPrime p a b (hb ⟨p, hpU⟩) =
      fractionAtPrime p c d (hd ⟨p, hpV⟩) :=
    (hf ⟨p, hpU⟩).symm.trans (heq.trans (hg ⟨p, hpV⟩))
  obtain ⟨r, hr, hnear⟩ := fractionAtPrime_eq_near p a b c d _ _ hfrac
  let W : Opens (PointedMonoidSpectrum A) :=
    (WU ⊓ WV) ⊓ ⟨basicOpen r, isOpen_basicOpen r⟩
  have hWU : W ≤ U.val := fun _ hx => iU.le hx.1.1
  have hWV : W ≤ V.val := fun _ hx => iV.le hx.1.2
  refine ⟨⟨W, ⟨⟨hpU, hpV⟩, hr⟩⟩, homOfLE hWU, homOfLE hWV, ?_⟩
  intro q
  exact (hf ⟨q.val, q.property.1.1⟩).trans
    ((hnear q.val q.property.2 (hb ⟨q.val, q.property.1.1⟩)
      (hd ⟨q.val, q.property.1.2⟩)).trans (hg ⟨q.val, q.property.1.2⟩).symm)

/-- The underlying set of the structure-sheaf stalk is canonically the localization
at the complement of the prime. -/
noncomputable def structureSheafStalkEquiv (p : PointedMonoidSpectrum A) :
    (structureSheaf A).presheaf.stalk p ≃ PrimeLocalization p :=
  Equiv.ofBijective (TopCat.stalkToFiber (fractionPrelocal A).sheafify p)
    ⟨structureSheaf_stalkToFiber_injective p, structureSheaf_stalkToFiber_surjective p⟩

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A : Type*} [CommMonoidWithZero A]

/-- The denominator is a unit section on its own principal open. -/
theorem coefficientSection_isUnit (t : A) :
    IsUnit (coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩ t) := by
  let U : TopologicalSpace.Opens (PointedMonoidSpectrum A) := ⟨basicOpen t, isOpen_basicOpen t⟩
  let invSection : structureSections U :=
    ⟨fun p => fractionAtPrime p.val 1 t p.property,
      TopCat.PrelocalPredicate.sheafifyOf (P := fractionPrelocal A)
        ⟨1, t, fun p => p.property, fun _ => rfl⟩⟩
  have heq : coefficientSection U t * invSection = 1 := by
    apply Subtype.ext
    funext p
    exact ((Localization.monoidOf p.val.primeComplement).mk'_spec' 1
      ⟨t, p.property⟩).trans (map_one (Localization.monoidOf p.val.primeComplement))
  exact ⟨⟨coefficientSection U t, invSection, heq, (mul_comm _ _).trans heq⟩, rfl⟩

/-- The canonical pointed homomorphism from the principal localization to sections
on `D(t)`. Its bijectivity is proved below in `principalSectionMap_bijective`. -/
noncomputable def principalSectionMap (t : A) :
    Localization.Away t →*₀ structureSections ⟨basicOpen t, isOpen_basicOpen t⟩ :=
  (Localization.Away.monoidOf t).lift₀
    (coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩) (by
      intro s
      obtain ⟨n, hn⟩ := s.property
      change IsUnit (coefficientSection _ s.val)
      rw [← hn, map_pow]
      exact (coefficientSection_isUnit t).pow n)

/-- The canonical map to principal-open sections extends the coefficient sections. -/
theorem principalSectionMap_coefficient (t a : A) :
    principalSectionMap t (Localization.Away.monoidOf t a) =
      coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩ a := by
  exact Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf t)
    (g := (coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩).toMonoidHom) _ a

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace

variable {A : Type*} [CommMonoidWithZero A]

/-- In a nontrivial pointed monoid the nonunits form its unique maximal prime. -/
def maximalPoint [Nontrivial A] : PointedMonoidSpectrum A where
  asIdeal := {
    carrier := {a | ¬ IsUnit a}
    smul_mem' := fun a b hb hab => hb (((Commute.all a b).isUnit_mul_iff.mp hab).2) }
  zero_mem := not_isUnit_zero
  one_notMem := fun h => h isUnit_one
  prime := by
    intro a b hab
    change ¬ IsUnit (a * b) at hab
    by_cases ha : IsUnit a
    · exact Or.inr (fun hb => hab (ha.mul hb))
    · exact Or.inl ha

/-- Every prime is contained in the nonunit prime. -/
theorem ideal_le_maximalPoint [Nontrivial A] (p : PointedMonoidSpectrum A) :
    p.asIdeal ≤ (maximalPoint (A := A)).asIdeal :=
  fun _ ha hu => p.isUnit_notMem hu ha

/-- Every open containing the maximal point is the entire affine spectrum. -/
theorem open_eq_univ_of_mem_maximalPoint [Nontrivial A]
    (U : Set (PointedMonoidSpectrum A)) (hU : IsOpen U)
    (hp : maximalPoint ∈ U) : U = Set.univ := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := principalOpen_basis.exists_subset_of_mem_open hp hU
  have haUnit : IsUnit a := by
    by_contra h
    exact ha h
  apply Set.eq_univ_of_forall
  intro p
  exact hsub (p.isUnit_notMem haUnit)

/-- Coefficient sections on the entire spectrum distinguish elements of a nontrivial monoid. -/
theorem coefficientSection_top_injective_of_nontrivial [Nontrivial A] :
    Function.Injective (coefficientSection (⊤ : Opens (PointedMonoidSpectrum A))) := by
  intro a b hab
  let p : PointedMonoidSpectrum A := maximalPoint
  have hinj : Function.Injective (Localization.monoidOf p.primeComplement) := by
    apply (Submonoid.LocalizationMap.injective_iff _).mpr
    intro s hs
    have hu : IsUnit s := by
      by_contra h
      exact hs h
    exact hu.isRegular
  apply hinj
  exact congrArg (fun s : structureSections (⊤ : Opens (PointedMonoidSpectrum A)) =>
    s.val ⟨p, trivial⟩) hab

/-- A section on an affine spectrum is one fraction with a unit denominator. -/
theorem coefficientSection_top_surjective_of_nontrivial [Nontrivial A] :
    Function.Surjective (coefficientSection (⊤ : Opens (PointedMonoidSpectrum A))) := by
  intro s
  let p : PointedMonoidSpectrum A := maximalPoint
  obtain ⟨V, hpV, i, a, b, hb, hs⟩ := s.property ⟨p, trivial⟩
  have hV : V = ⊤ := by
    apply Opens.ext
    exact open_eq_univ_of_mem_maximalPoint _ V.isOpen hpV
  subst V
  have hbUnit : IsUnit b := by
    by_contra h
    exact hb ⟨p, trivial⟩ h
  obtain ⟨u, rfl⟩ := hbUnit
  refine ⟨a * ↑u⁻¹, ?_⟩
  apply Subtype.ext
  funext q
  apply Eq.trans _ (hs q).symm
  change (Localization.monoidOf q.val.primeComplement) (a * ↑u⁻¹) =
    (Localization.monoidOf q.val.primeComplement).mk' a ⟨↑u, hb q⟩
  apply (Localization.monoidOf q.val.primeComplement).eq_mk'_iff_mul_eq.mpr
  rw [← map_mul]
  congr 1
  simp only [mul_assoc, Units.inv_mul, mul_one]

/-- The zero monoid has no prime ideals. -/
theorem spectrum_isEmpty_of_subsingleton [Subsingleton A] : IsEmpty (PointedMonoidSpectrum A) :=
  ⟨fun p => p.one_notMem (Subsingleton.elim (0 : A) 1 ▸ p.zero_mem)⟩

/-- Global sections recover the coefficient monoid, including the zero monoid. -/
theorem coefficientSection_top_bijective :
    Function.Bijective (coefficientSection (⊤ : Opens (PointedMonoidSpectrum A))) := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    let := h
    let := spectrum_isEmpty_of_subsingleton (A := A)
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro s
    refine ⟨0, ?_⟩
    apply Subtype.ext
    funext p
    exact (IsEmpty.false p.val).elim
  | inr h =>
    let := h
    exact ⟨coefficientSection_top_injective_of_nontrivial,
      coefficientSection_top_surjective_of_nontrivial⟩

/-- The multiplicative global-section identification. Zero is preserved because
its forward map is the pointed coefficient homomorphism. -/
noncomputable def globalSectionsEquiv :
    A ≃* structureSections (⊤ : Opens (PointedMonoidSpectrum A)) :=
  MulEquiv.ofBijective (coefficientSection ⊤) coefficientSection_top_bijective

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace

variable {A : Type*} [CommMonoidWithZero A] (t : A)

/-- The unique maximal point of the principal open, transported from its localization. -/
noncomputable def principalMaximalPoint [Nontrivial (Localization.Away t)] : basicOpen t :=
  principalLocalizationHomeomorph t (Localization.Away.monoidOf t) maximalPoint

/-- Avoiding the maximal point of `D(t)` means becoming a unit in `A[t^-1]`. -/
theorem unit_iff_avoids_principalMaximalPoint [Nontrivial (Localization.Away t)] (b : A) :
    b ∉ (principalMaximalPoint t).val.asIdeal ↔ IsUnit (Localization.Away.monoidOf t b) := by
  change (¬ ¬ IsUnit (Localization.Away.monoidOf t b)) ↔ _
  exact not_not

/-- An open inside `D(t)` containing its maximal point is all of `D(t)`. -/
theorem open_eq_principal_of_mem_maximal [Nontrivial (Localization.Away t)]
    (V : Opens (PointedMonoidSpectrum A)) (hV : (V : Set _) ⊆ basicOpen t)
    (hp : (principalMaximalPoint t).val ∈ V) :
    V = ⟨basicOpen t, isOpen_basicOpen t⟩ := by
  let f := Localization.Away.monoidOf t
  have hopen : IsOpen (comap (MonoidWithZeroHom.ofClass f) ⁻¹' (V : Set _)) :=
    V.isOpen.preimage (continuous_comap _)
  have hfull := open_eq_univ_of_mem_maximalPoint _ hopen hp
  apply Opens.ext
  apply le_antisymm hV
  intro x hx
  obtain ⟨q, hq⟩ := (principalLocalizationHomeomorph t f).surjective ⟨x, hx⟩
  have hmem : comap (MonoidWithZeroHom.ofClass f) q ∈ V := by
    change q ∈ comap (MonoidWithZeroHom.ofClass f) ⁻¹' (V : Set _)
    rw [hfull]
    trivial
  have heq : comap (MonoidWithZeroHom.ofClass f) q = x := congrArg Subtype.val hq
  rw [← heq]
  exact hmem

/-- On a nonempty principal spectrum every regular section has a preimage in
its principal localization. -/
theorem principalSectionMap_surjective_of_nontrivial [Nontrivial (Localization.Away t)] :
    Function.Surjective (principalSectionMap t) := by
  intro s
  let p := principalMaximalPoint t
  obtain ⟨V, hpV, i, a, b, hb, hs⟩ := s.property p
  have hV := open_eq_principal_of_mem_maximal t V i.le hpV
  subst V
  have hbunit := (unit_iff_avoids_principalMaximalPoint t b).mp (hb p)
  obtain ⟨u, hu⟩ := hbunit
  let f := Localization.Away.monoidOf t
  let z : Localization.Away t := f a * ↑u⁻¹
  have hz : z * f b = f a := by
    rw [← hu]
    simp only [z, mul_assoc, Units.inv_mul, mul_one]
  have hsec : principalSectionMap t z * coefficientSection _ b = coefficientSection _ a := by
    rw [← principalSectionMap_coefficient t b, ← map_mul, hz,
      principalSectionMap_coefficient]
  refine ⟨z, ?_⟩
  apply Subtype.ext
  funext q
  apply Eq.trans _ (hs q).symm
  apply (Localization.monoidOf q.val.primeComplement).eq_mk'_iff_mul_eq.mpr
  exact congrArg (fun ss : structureSections ⟨basicOpen t, isOpen_basicOpen t⟩ => ss.val q) hsec

/-- Evaluation at a point is a pointed homomorphism on regular sections. -/
noncomputable def sectionEvaluation (U : Opens (PointedMonoidSpectrum A)) (p : U) :
    structureSections U →*₀ PrimeLocalization p.val where
  toFun s := s.val p
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On a nonempty principal spectrum evaluation at its maximal point provides
a retraction proving injectivity of the principal-section map. -/
theorem principalSectionMap_injective_of_nontrivial [Nontrivial (Localization.Away t)] :
    Function.Injective (principalSectionMap t) := by
  let p := principalMaximalPoint t
  let f := Localization.Away.monoidOf t
  let g := Localization.monoidOf p.val.primeComplement
  have hunits : ∀ s : p.val.primeComplement, IsUnit (f s.val) :=
    fun s => (unit_iff_avoids_principalMaximalPoint t s.val).mp s.property
  let back : PrimeLocalization p.val →*₀ Localization.Away t :=
    g.lift₀ (MonoidWithZeroHom.ofClass f) hunits
  let ev := sectionEvaluation ⟨basicOpen t, isOpen_basicOpen t⟩ p
  let c := back.comp (ev.comp (principalSectionMap t))
  have hc : ∀ a : A, c (f a) = f a := by
    intro a
    change back (ev (principalSectionMap t (f a))) = f a
    rw [principalSectionMap_coefficient]
    exact Submonoid.LocalizationMap.lift_eq g (g := f.toMonoidHom) hunits a
  have hleft : ∀ z : Localization.Away t, c z = z := by
    intro z
    obtain ⟨⟨a, s⟩, hz⟩ := f.surj z
    apply (f.map_units s).isRegular.right
    calc
      c z * f s = c z * c (f s) := by rw [hc]
      _ = c (z * f s) := (map_mul c _ _).symm
      _ = c (f a) := congrArg c hz
      _ = f a := hc a
      _ = z * f s := hz.symm
  intro z w h
  exact (hleft z).symm.trans ((congrArg (fun s => back (ev s)) h).trans (hleft w))

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace

variable {A : Type*} [CommMonoidWithZero A]

/-- Sections on a principal open are exactly the principal localization. The
empty-open case is included, without assuming the original monoid is nontrivial. -/
theorem principalSectionMap_bijective (t : A) : Function.Bijective (principalSectionMap t) := by
  cases subsingleton_or_nontrivial (Localization.Away t) with
  | inl h =>
    let := h
    let := spectrum_isEmpty_of_subsingleton (A := Localization.Away t)
    have hempty : IsEmpty (basicOpen t) :=
      ⟨fun p => IsEmpty.false ((principalLocalizationHomeomorph t
        (Localization.Away.monoidOf t)).symm p)⟩
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro s
    refine ⟨0, ?_⟩
    apply Subtype.ext
    funext p
    exact (hempty.false p).elim
  | inr h =>
    let := h
    exact ⟨principalSectionMap_injective_of_nontrivial t,
      principalSectionMap_surjective_of_nontrivial t⟩

/-- The principal-open section formula of the construction of pointed monoid schemes as a multiplicative
isomorphism; its forward map is the zero-preserving principal-section map. -/
noncomputable def principalSectionsEquiv (t : A) :
    Localization.Away t ≃* structureSections ⟨basicOpen t, isOpen_basicOpen t⟩ :=
  MulEquiv.ofBijective (principalSectionMap t) (principalSectionMap_bijective t)

/-- The principal-section isomorphism preserves the absorbing zero. -/
theorem principalSectionsEquiv_zero (t : A) : principalSectionsEquiv t 0 = 0 :=
  map_zero (principalSectionMap t)

/-- The principal-section isomorphism is compatible with the coefficient map. -/
theorem principalSectionsEquiv_coefficient (t a : A) :
    principalSectionsEquiv t (Localization.Away.monoidOf t a) =
      coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩ a :=
  principalSectionMap_coefficient t a

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A : Type*} [CommMonoidWithZero A]

/-- Restriction between principal-localization coordinates, transported through
the proved section isomorphisms. -/
noncomputable def principalLocalizationRestriction (s t : A) (h : basicOpen s ⊆ basicOpen t) :
    Localization.Away t →*₀ Localization.Away s :=
  (principalSectionsEquiv s).symm.toMonoidWithZeroHom.comp
    ((structureRestriction h).comp (principalSectionMap t))

/-- The principal section isomorphisms commute with restriction. -/
theorem principalSectionsEquiv_restriction (s t : A) (h : basicOpen s ⊆ basicOpen t)
    (z : Localization.Away t) :
    principalSectionsEquiv s (principalLocalizationRestriction s t h z) =
      structureRestriction h (principalSectionsEquiv t z) :=
  (principalSectionsEquiv s).apply_symm_apply _

/-- The coordinate restriction is the homomorphism extending the coefficient map. -/
theorem principalLocalizationRestriction_coefficient (s t : A)
    (h : basicOpen s ⊆ basicOpen t) (a : A) :
    principalLocalizationRestriction s t h (Localization.Away.monoidOf t a) =
      Localization.Away.monoidOf s a := by
  apply (principalSectionsEquiv s).injective
  rw [principalSectionsEquiv_restriction, principalSectionsEquiv_coefficient,
    principalSectionsEquiv_coefficient]
  rfl

/-- Coordinate restrictions compose, exactly as restriction of sections does. -/
theorem principalLocalizationRestriction_comp (r s t : A)
    (hrs : basicOpen r ⊆ basicOpen s) (hst : basicOpen s ⊆ basicOpen t)
    (z : Localization.Away t) :
    principalLocalizationRestriction r s hrs (principalLocalizationRestriction s t hst z) =
      principalLocalizationRestriction r t (hrs.trans hst) z := by
  apply (principalSectionsEquiv r).injective
  rw [principalSectionsEquiv_restriction, principalSectionsEquiv_restriction,
    principalSectionsEquiv_restriction]
  rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- A fraction in the localization at a prime is a unit precisely when its
numerator avoids the prime. -/
theorem primeLocalization_isUnit_fraction_iff
    (p : PointedMonoidSpectrum A) (a : A) (s : p.primeComplement) :
    IsUnit ((Localization.monoidOf p.primeComplement).mk' a s) ↔ a ∉ p.asIdeal := by
  let f := Localization.monoidOf p.primeComplement
  constructor
  · intro h ha
    let q := localizePrime f p (fun s => s.property)
    exact q.isUnit_notMem h ((localizePrime_mem_mk f p (fun s => s.property) a s).mpr ha)
  · intro ha
    have hunit : IsUnit (f.mk' a s * f s) := by
      rw [f.mk'_spec]
      exact f.map_units ⟨a, ha⟩
    exact ((Commute.all (f.mk' a s) (f s)).isUnit_mul_iff.mp hunit).1

/-- A pointed homomorphism induces the canonical homomorphism on prime localizations. -/
noncomputable def primeLocalizationMap (f : A →*₀ B) (q : PointedMonoidSpectrum B) :
    PrimeLocalization (comap f q) →*₀ PrimeLocalization q :=
  (Localization.monoidOf (comap f q).primeComplement).lift₀
    ((MonoidWithZeroHom.ofClass (Localization.monoidOf q.primeComplement)).comp f)
    (fun s => (Localization.monoidOf q.primeComplement).map_units ⟨f s.val, s.property⟩)

/-- The map on prime localizations extends the original coefficient homomorphism. -/
theorem primeLocalizationMap_coefficient (f : A →*₀ B) (q : PointedMonoidSpectrum B) (a : A) :
    primeLocalizationMap f q (Localization.monoidOf (comap f q).primeComplement a) =
      Localization.monoidOf q.primeComplement (f a) := by
  exact Submonoid.LocalizationMap.lift_eq
    (Localization.monoidOf (comap f q).primeComplement)
    (g := (Localization.monoidOf q.primeComplement).toMonoidHom.comp f.toMonoidHom) _ a

/-- The induced map sends `a/s` to `f(a)/f(s)`. -/
theorem primeLocalizationMap_fraction (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (a : A) (s : (comap f q).primeComplement) :
    primeLocalizationMap f q ((Localization.monoidOf (comap f q).primeComplement).mk' a s) =
      (Localization.monoidOf q.primeComplement).mk' (f a) ⟨f s.val, s.property⟩ := by
  apply (Localization.monoidOf q.primeComplement).eq_mk'_iff_mul_eq.mpr
  rw [← primeLocalizationMap_coefficient f q s.val, ← map_mul,
    Submonoid.LocalizationMap.mk'_spec, primeLocalizationMap_coefficient]

/-- The map on prime localizations is local in the paper's sense: it reflects units. -/
theorem primeLocalizationMap_isUnit_iff (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (z : PrimeLocalization (comap f q)) :
    IsUnit (primeLocalizationMap f q z) ↔ IsUnit z := by
  obtain ⟨a, s, rfl⟩ := (Localization.monoidOf (comap f q).primeComplement).mk'_surjective z
  rw [primeLocalizationMap_fraction, primeLocalization_isUnit_fraction_iff,
    primeLocalization_isUnit_fraction_iff]
  rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace CategoryTheory

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The inverse-image open under the canonical map of spectra. -/
def spectrumPreimageOpen (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A)) :
    Opens (PointedMonoidSpectrum B) :=
  ⟨comap f ⁻¹' U, U.isOpen.preimage (continuous_comap f)⟩

/-- Pulling a regular section back along a pointed homomorphism gives a regular
section: each local fraction `a/b` becomes `f(a)/f(b)`. -/
theorem affineSectionMap_regular (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A))
    (s : structureSections U) :
    (fractionPrelocal B).sheafify.pred
      (fun q : spectrumPreimageOpen f U =>
        primeLocalizationMap f q.val (s.val ⟨comap f q.val, q.property⟩)) := by
  intro q
  obtain ⟨V, hq, i, a, b, hb, hs⟩ := s.property ⟨comap f q.val, q.property⟩
  refine ⟨spectrumPreimageOpen f V, hq, homOfLE (fun _ hx => i.le hx), ?_⟩
  refine ⟨f a, f b, fun r => hb ⟨comap f r.val, r.property⟩, ?_⟩
  intro r
  exact (congrArg (primeLocalizationMap f r.val)
    (hs ⟨comap f r.val, r.property⟩)).trans
    (primeLocalizationMap_fraction f r.val a ⟨b, hb ⟨comap f r.val, r.property⟩⟩)

/-- The pullback map on sections is a pointed monoid homomorphism. -/
noncomputable def affineSectionMap (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A)) :
    structureSections U →*₀ structureSections (spectrumPreimageOpen f U) where
  toFun s := ⟨fun q => primeLocalizationMap f q.val
    (s.val ⟨comap f q.val, q.property⟩), affineSectionMap_regular f U s⟩
  map_zero' := Subtype.ext (funext fun q => map_zero (primeLocalizationMap f q.val))
  map_one' := Subtype.ext (funext fun q => map_one (primeLocalizationMap f q.val))
  map_mul' _ _ := Subtype.ext (funext fun q => map_mul (primeLocalizationMap f q.val) _ _)

/-- Pullback of sections commutes with restriction to smaller opens. -/
theorem affineSectionMap_restrict (f : A →*₀ B)
    {U V : Opens (PointedMonoidSpectrum A)} (h : U ≤ V) :
    (structureRestriction (show spectrumPreimageOpen f U ≤ spectrumPreimageOpen f V from
      fun _ hx => h hx)).comp (affineSectionMap f V) =
      (affineSectionMap f U).comp (structureRestriction h) := rfl

/-- The sheaf-level map has the original homomorphism as its map on coefficients. -/
theorem affineSectionMap_coefficient (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A))
    (a : A) : affineSectionMap f U (coefficientSection U a) =
      coefficientSection (spectrumPreimageOpen f U) (f a) := by
  apply Subtype.ext
  funext q
  exact primeLocalizationMap_coefficient f q.val a

/-- Evaluation of a pulled-back section agrees with the proved local homomorphism. -/
theorem affineSectionMap_evaluation (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A))
    (q : spectrumPreimageOpen f U) (s : structureSections U) :
    sectionEvaluation (spectrumPreimageOpen f U) q (affineSectionMap f U s) =
      primeLocalizationMap f q.val
        (sectionEvaluation U ⟨comap f q.val, q.property⟩ s) := rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite

universe u

variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The bundled continuous contravariant map between affine spectra. -/
def spectrumContinuousMap (f : A →*₀ B) :
    TopCat.of (PointedMonoidSpectrum B) ⟶ TopCat.of (PointedMonoidSpectrum A) :=
  TopCat.ofHom ⟨comap f, continuous_comap f⟩

/-- The natural transformation of underlying structure presheaves induced by a
pointed homomorphism. Each component is the proved pointed section homomorphism. -/
noncomputable def affinePresheafMap (f : A →*₀ B) :
    (structureSheaf A).presheaf ⟶
      (TopCat.Presheaf.pushforward (Type _) (spectrumContinuousMap f)).obj
        (structureSheaf B).presheaf where
  app U := ↾fun s => affineSectionMap f U.unop s
  naturality := by
    intro U V i
    ext s
    rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite

universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The actual map on sheaf stalks induced by the affine presheaf morphism. -/
noncomputable def affineStalkMap (f : A →*₀ B) (q : PointedMonoidSpectrum B) :
    (structureSheaf A).presheaf.stalk (comap f q) ⟶ (structureSheaf B).presheaf.stalk q :=
  (TopCat.Presheaf.stalkFunctor (Type u) (comap f q)).map (affinePresheafMap f) ≫
    TopCat.Presheaf.stalkPushforward (Type u) (spectrumContinuousMap f)
      (structureSheaf B).presheaf q

/-- Germs of sections are sent to germs of their pullbacks. -/
theorem affineStalkMap_germ (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (U : TopologicalSpace.Opens (PointedMonoidSpectrum A)) (hq : comap f q ∈ U)
    (s : structureSections U) :
    affineStalkMap f q ((structureSheaf A).presheaf.germ U (comap f q) hq s) =
      (structureSheaf B).presheaf.germ (spectrumPreimageOpen f U) q hq
        (affineSectionMap f U s) := by
  exact (congrArg
    (TopCat.Presheaf.stalkPushforward (Type u) (spectrumContinuousMap f)
      (structureSheaf B).presheaf q)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U (comap f q) hq
      (affinePresheafMap f) s)).trans
    (TopCat.Presheaf.stalkPushforward_germ_apply (Type u) (spectrumContinuousMap f)
      (structureSheaf B).presheaf U q hq ((affinePresheafMap f).app (op U) s))

/-- The stalk identification intertwines the actual sheaf-stalk map with the
concrete local homomorphism of prime localizations. -/
theorem affineStalkMap_toFiber (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (z : (structureSheaf A).presheaf.stalk (comap f q)) :
    TopCat.stalkToFiber (fractionPrelocal B).sheafify q (affineStalkMap f q z) =
      primeLocalizationMap f q
        (TopCat.stalkToFiber (fractionPrelocal A).sheafify (comap f q) z) := by
  obtain ⟨U, hq, s, rfl⟩ := (structureSheaf A).presheaf.exists_germ_eq z
  exact (congrArg (TopCat.stalkToFiber (fractionPrelocal B).sheafify q)
    (affineStalkMap_germ f q U hq s)).trans
    ((TopCat.stalkToFiber_germ (fractionPrelocal B).sheafify
      (spectrumPreimageOpen f U) q hq (affineSectionMap f U s)).trans
      (congrArg (primeLocalizationMap f q)
        (TopCat.stalkToFiber_germ (fractionPrelocal A).sheafify U (comap f q) hq s)).symm)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory

universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The canonical pointed-monoid structure on the Type-valued sheaf stalk,
transported through its proved identification with the prime localization. -/
noncomputable instance structureSheafStalkCommMonoidWithZero (p : PointedMonoidSpectrum A) :
    CommMonoidWithZero ((structureSheaf A).presheaf.stalk p) :=
  (structureSheafStalkEquiv p).commMonoidWithZero

/-- The stalk comparison as a multiplicative equivalence. -/
noncomputable def structureSheafStalkMulEquiv (p : PointedMonoidSpectrum A) :
    (structureSheaf A).presheaf.stalk p ≃* PrimeLocalization p :=
  (structureSheafStalkEquiv p).mulEquiv

/-- The pointed homomorphism on stalks, expressed through the canonical identifications. -/
noncomputable def affineStalkHom (f : A →*₀ B) (q : PointedMonoidSpectrum B) :
    (structureSheaf A).presheaf.stalk (comap f q) →*₀ (structureSheaf B).presheaf.stalk q :=
  (structureSheafStalkMulEquiv q).symm.toMonoidWithZeroHom.comp
    ((primeLocalizationMap f q).comp
      (structureSheafStalkMulEquiv (comap f q)).toMonoidWithZeroHom)

/-- The pointed homomorphism just constructed is exactly the map induced on sheaf stalks. -/
theorem affineStalkHom_eq (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (z : (structureSheaf A).presheaf.stalk (comap f q)) :
    affineStalkHom f q z = affineStalkMap f q z := by
  apply (structureSheafStalkMulEquiv q).injective
  exact ((structureSheafStalkMulEquiv q).apply_symm_apply _).trans
    (affineStalkMap_toFiber f q z).symm

/-- The actual morphism on structure-sheaf stalks is local. -/
theorem affineStalkHom_isUnit_iff (f : A →*₀ B) (q : PointedMonoidSpectrum B)
    (z : (structureSheaf A).presheaf.stalk (comap f q)) :
    IsUnit (affineStalkHom f q z) ↔ IsUnit z := by
  change IsUnit ((structureSheafStalkMulEquiv q).symm
    (primeLocalizationMap f q (structureSheafStalkMulEquiv (comap f q) z))) ↔ IsUnit z
  rw [MulEquiv.isUnit_map, primeLocalizationMap_isUnit_iff, MulEquiv.isUnit_map]

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A : Type*} [CommMonoidWithZero A]

/-- Germs are pointed homomorphisms for the canonical stalk structure. -/
noncomputable def structureGermHom (U : TopologicalSpace.Opens (PointedMonoidSpectrum A))
    (p : PointedMonoidSpectrum A) (hp : p ∈ U) :
    structureSections U →*₀ (structureSheaf A).presheaf.stalk p :=
  (structureSheafStalkMulEquiv p).symm.toMonoidWithZeroHom.comp
    (sectionEvaluation U ⟨p, hp⟩)

/-- The pointed germ homomorphism equals the genuine sheaf germ map. -/
theorem structureGermHom_eq (U : TopologicalSpace.Opens (PointedMonoidSpectrum A))
    (p : PointedMonoidSpectrum A) (hp : p ∈ U) (s : structureSections U) :
    structureGermHom U p hp s = (structureSheaf A).presheaf.germ U p hp s := by
  apply (structureSheafStalkMulEquiv p).injective
  exact ((structureSheafStalkMulEquiv p).apply_symm_apply _).trans
    (TopCat.stalkToFiber_germ (fractionPrelocal A).sheafify U p hp s).symm

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The structure presheaf with its pointed commutative monoids bundled. -/
noncomputable def pointedStructurePresheaf (A : Type u) [CommMonoidWithZero A] :
    TopCat.Presheaf PointedCommMonCat (TopCat.of (PointedMonoidSpectrum A)) where
  obj U := PointedCommMonCat.of (structureSections U.unop)
  map i := structureRestriction i.unop.le
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the algebra recovers exactly the underlying structure presheaf. -/
theorem pointedStructurePresheaf_forget :
    pointedStructurePresheaf A ⋙ forget PointedCommMonCat =
      (structureSheaf A).presheaf := rfl

/-- Affine pullback is a natural transformation in pointed commutative monoids. -/
noncomputable def pointedAffinePresheafMap (f : A →*₀ B) :
    pointedStructurePresheaf A ⟶
      (TopCat.Presheaf.pushforward PointedCommMonCat (spectrumContinuousMap f)).obj
        (pointedStructurePresheaf B) where
  app U := affineSectionMap f U.unop
  naturality := by intros; rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Sections are determined by their restrictions to an open cover. -/
theorem structureSections_ext_cover {ι : Type*}
    (U : ι → Opens (PointedMonoidSpectrum A))
    {s t : structureSections (iSup U)}
    (h : ∀ i, structureRestriction (le_iSup U i) s =
      structureRestriction (le_iSup U i) t) : s = t := by
  apply Subtype.ext
  funext p
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp p.property
  exact congrArg (fun z : structureSections (U i) => z.val ⟨p.val, hi⟩) (h i)

/-- Compatible pointed homomorphisms glue to a unique pointed homomorphism. -/
theorem structureHom_unique_gluing {ι : Type*}
    (E : PointedCommMonCat.{u}) (U : ι → Opens (PointedMonoidSpectrum A))
    (s : ∀ i, E →*₀ structureSections (U i))
    (h : ∀ i j,
      (structureRestriction (inf_le_left : U i ⊓ U j ≤ U i)).comp (s i) =
      (structureRestriction (inf_le_right : U i ⊓ U j ≤ U j)).comp (s j)) :
    ∃! gl : E →*₀ structureSections (iSup U),
      ∀ i, (structureRestriction (le_iSup U i)).comp gl = s i := by
  classical
  have hex (a : E) := structureSections_unique_gluing U (fun i => s i a)
    (fun i j => DFunLike.congr_fun (h i j) a)
  choose gl hgl huniq using hex
  let g : E →*₀ structureSections (iSup U) :=
    { toFun := gl
      map_zero' := by
        apply structureSections_ext_cover U
        intro i
        rw [hgl, map_zero, map_zero]
      map_one' := by
        apply structureSections_ext_cover U
        intro i
        rw [hgl, map_one, map_one]
      map_mul' := by
        intro a b
        apply structureSections_ext_cover U
        intro i
        rw [hgl, map_mul, map_mul, hgl, hgl] }
  refine ⟨g, ?_, ?_⟩
  · intro i
    exact MonoidWithZeroHom.ext (fun a => hgl a i)
  · intro g' hg'
    apply MonoidWithZeroHom.ext
    intro a
    exact huniq a (g' a) (fun i => DFunLike.congr_fun (hg' i) a)

/-- The categorical sheaf condition holds in pointed commutative monoids. -/
theorem pointedStructurePresheaf_isSheaf : (pointedStructurePresheaf A).IsSheaf := by
  intro E
  apply (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro ι U s h
  exact structureHom_unique_gluing E U s h

/-- The algebra-valued structure sheaf, with its sheaf condition proved. -/
noncomputable def pointedStructureSheaf (A : Type u) [CommMonoidWithZero A] :
    TopCat.Sheaf PointedCommMonCat (TopCat.of (PointedMonoidSpectrum A)) :=
  ⟨pointedStructurePresheaf A, pointedStructurePresheaf_isSheaf⟩

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The affine spectrum as a space with a sheaf of pointed commutative monoids. -/
noncomputable def affineSheafedSpace (A : Type u) [CommMonoidWithZero A] :
    AlgebraicGeometry.SheafedSpace PointedCommMonCat where
  carrier := TopCat.of (PointedMonoidSpectrum A)
  presheaf := pointedStructurePresheaf A
  IsSheaf := pointedStructurePresheaf_isSheaf

/-- A pointed homomorphism induces a morphism of affine sheafed spaces. -/
noncomputable def affineSheafedSpaceMap (f : A →*₀ B) :
    affineSheafedSpace B ⟶ affineSheafedSpace A :=
  InducedCategory.homMk
    { base := spectrumContinuousMap f
      c := pointedAffinePresheafMap f }

/-- The base map of the affine morphism is contraction of prime ideals. -/
theorem affineSheafedSpaceMap_base (f : A →*₀ B) (q : PointedMonoidSpectrum B) :
    (affineSheafedSpaceMap f).hom.base q = comap f q := rfl

/-- The algebra-valued sheaf morphism has the section pullbacks already constructed. -/
theorem affineSheafedSpaceMap_sections (f : A →*₀ B)
    (U : TopologicalSpace.Opens (PointedMonoidSpectrum A)) (s : structureSections U) :
    (affineSheafedSpaceMap f).hom.c.app (Opposite.op U) s = affineSectionMap f U s := rfl

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- Distinct coordinate homomorphisms induce distinct affine sheafed-space morphisms. -/
theorem affineSheafedSpaceMap_injective :
    Function.Injective (affineSheafedSpaceMap : (A →*₀ B) →
      (affineSheafedSpace B ⟶ affineSheafedSpace A)) := by
  intro f g h
  apply MonoidWithZeroHom.ext
  intro a
  apply coefficientSection_top_bijective.injective
  have he := congrArg (fun k : affineSheafedSpace B ⟶ affineSheafedSpace A =>
    (show structureSections (⊤ : TopologicalSpace.Opens (PointedMonoidSpectrum B)) from
      k.hom.c.app (op ⊤) (coefficientSection ⊤ a))) h
  exact (affineSectionMap_coefficient f ⊤ a).symm.trans
    (he.trans (affineSectionMap_coefficient g ⊤ a))

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite
universe u
variable {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
  [CommMonoidWithZero C]

/-- The localization map induced by the identity is the identity. -/
theorem primeLocalizationMap_id (p : PointedMonoidSpectrum A) (z : PrimeLocalization p) :
    primeLocalizationMap (MonoidWithZeroHom.id A) p z = z := by
  obtain ⟨a, s, rfl⟩ := (Localization.monoidOf p.primeComplement).mk'_surjective z
  exact primeLocalizationMap_fraction (MonoidWithZeroHom.id A) p a s

/-- Induced maps on prime localizations respect composition. -/
theorem primeLocalizationMap_comp (f : A →*₀ B) (g : B →*₀ C)
    (p : PointedMonoidSpectrum C) (z : PrimeLocalization (comap (g.comp f) p)) :
    primeLocalizationMap (g.comp f) p z =
      primeLocalizationMap g p (primeLocalizationMap f (comap g p) z) := by
  obtain ⟨a, s, rfl⟩ :=
    (Localization.monoidOf (comap (g.comp f) p).primeComplement).mk'_surjective z
  exact (primeLocalizationMap_fraction (g.comp f) p a s).trans
    ((congrArg (primeLocalizationMap g p)
      (primeLocalizationMap_fraction f (comap g p) a s)).trans
        (primeLocalizationMap_fraction g p (f a) ⟨f s.val, s.property⟩)).symm

/-- The affine sheafed-space map preserves identity morphisms. -/
theorem affineSheafedSpaceMap_id :
    affineSheafedSpaceMap (MonoidWithZeroHom.id A) = 𝟙 (affineSheafedSpace A) := by
  apply InducedCategory.hom_ext
  refine AlgebraicGeometry.PresheafedSpace.hext _ _ ?_ ?_
  · rfl
  apply heq_of_eq
  apply NatTrans.ext
  funext U
  apply MonoidWithZeroHom.ext
  intro s
  apply Subtype.ext
  funext p
  exact primeLocalizationMap_id p.val (s.val p)

/-- The affine sheafed-space map reverses composition. -/
theorem affineSheafedSpaceMap_comp (f : A →*₀ B) (g : B →*₀ C) :
    affineSheafedSpaceMap (g.comp f) = affineSheafedSpaceMap g ≫ affineSheafedSpaceMap f := by
  apply InducedCategory.hom_ext
  refine AlgebraicGeometry.PresheafedSpace.hext _ _ ?_ ?_
  · rfl
  apply heq_of_eq
  apply NatTrans.ext
  funext U
  apply MonoidWithZeroHom.ext
  intro s
  apply Subtype.ext
  funext p
  exact primeLocalizationMap_comp f g p.val (s.val ⟨comap (g.comp f) p.val, p.property⟩)

/-- The contravariant affine spectrum functor into pointed-monoid sheafed spaces. -/
noncomputable def affineSpectrumFunctor :
    PointedCommMonCat.{u}ᵒᵖ ⥤ AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u} where
  obj A := affineSheafedSpace A.unop
  map f := affineSheafedSpaceMap f.unop
  map_id _ := affineSheafedSpaceMap_id
  map_comp f g := affineSheafedSpaceMap_comp g.unop f.unop

instance : affineSpectrumFunctor.{u}.Faithful where
  map_injective h := Quiver.Hom.unop_inj (affineSheafedSpaceMap_injective h)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
variable {S : Submonoid A} (f : S.LocalizationMap B) (q : PointedMonoidSpectrum B)

/-- A localization maps to the prime localization at a contracted prime. -/
noncomputable def localizationToContractedPrime :
    B →*₀ PrimeLocalization (comap (MonoidWithZeroHom.ofClass f) q) :=
  f.lift₀ (MonoidWithZeroHom.ofClass
    (Localization.monoidOf (comap (MonoidWithZeroHom.ofClass f) q).primeComplement))
    (fun s => (Localization.monoidOf
      (comap (MonoidWithZeroHom.ofClass f) q).primeComplement).map_units
        ⟨s.val, comap_avoids_denominators f q s⟩)

/-- The map to the contracted-prime localization preserves original coefficients. -/
theorem localizationToContractedPrime_coefficient (a : A) :
    localizationToContractedPrime f q (f a) =
      Localization.monoidOf (comap (MonoidWithZeroHom.ofClass f) q).primeComplement a := by
  exact Submonoid.LocalizationMap.lift_eq f _ a

/-- Elements outside the localized prime map to units at the contracted prime. -/
theorem localizationToContractedPrime_isUnit (b : B) (hb : b ∉ q.asIdeal) :
    IsUnit (localizationToContractedPrime f q b) := by
  obtain ⟨a, s, rfl⟩ := f.mk'_surjective b
  have ha : a ∉ (comap (MonoidWithZeroHom.ofClass f) q).asIdeal :=
    fun ha => hb ((prime_mem_mk f q a s).mpr ha)
  have he : localizationToContractedPrime f q (f.mk' a s) *
      localizationToContractedPrime f q (f s) =
      Localization.monoidOf (comap (MonoidWithZeroHom.ofClass f) q).primeComplement a := by
    rw [← map_mul, f.mk'_spec, localizationToContractedPrime_coefficient]
  have hu := (Localization.monoidOf
    (comap (MonoidWithZeroHom.ofClass f) q).primeComplement).map_units ⟨a, ha⟩
  rw [← he] at hu
  exact ((Commute.all _ _).isUnit_mul_iff.mp hu).1

/-- The inverse candidate to the stalk map of a localization. -/
noncomputable def localizationPrimeInverse :
    PrimeLocalization q →*₀ PrimeLocalization (comap (MonoidWithZeroHom.ofClass f) q) :=
  (Localization.monoidOf q.primeComplement).lift₀ (localizationToContractedPrime f q)
    (fun s => localizationToContractedPrime_isUnit f q s.val s.property)

/-- On localized coefficients, the inverse is the map to the contracted-prime localization. -/
theorem localizationPrimeInverse_coefficient (b : B) :
    localizationPrimeInverse f q (Localization.monoidOf q.primeComplement b) =
      localizationToContractedPrime f q b := by
  exact Submonoid.LocalizationMap.lift_eq (Localization.monoidOf q.primeComplement) _ b

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

variable {A B C : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
  [CommMonoidWithZero C]

/-- Maps out of a localization agree when they agree on the original coefficients. -/
theorem localization_hom_ext {S : Submonoid A} (f : S.LocalizationMap B)
    (g h : B →*₀ C) (he : ∀ a, g (f a) = h (f a)) : g = h := by
  have hl := f.lift_unique (f.isUnit_comp g.toMonoidHom)
    (j := h.toMonoidHom) (fun a => (he a).symm)
  have hg := f.lift_of_comp g.toMonoidHom
  exact MonoidWithZeroHom.ext (fun b => DFunLike.congr_fun (hg.symm.trans hl) b)

variable {S : Submonoid A} (f : S.LocalizationMap B) (q : PointedMonoidSpectrum B)

/-- Composing with the induced prime map recovers localization of every coefficient of B. -/
theorem primeMap_localizationToContractedPrime (b : B) :
    primeLocalizationMap (MonoidWithZeroHom.ofClass f) q
      (localizationToContractedPrime f q b) = Localization.monoidOf q.primeComplement b := by
  have h := localization_hom_ext f
    ((primeLocalizationMap (MonoidWithZeroHom.ofClass f) q).comp
      (localizationToContractedPrime f q))
    (MonoidWithZeroHom.ofClass (Localization.monoidOf q.primeComplement)) (fun a => by
      change primeLocalizationMap (MonoidWithZeroHom.ofClass f) q
        (localizationToContractedPrime f q (f a)) = _
      rw [localizationToContractedPrime_coefficient]
      exact primeLocalizationMap_coefficient (MonoidWithZeroHom.ofClass f) q a)
  exact DFunLike.congr_fun h b

/-- The inverse candidate is a left inverse of the induced prime-localization map. -/
theorem localizationPrimeInverse_leftInverse :
    Function.LeftInverse (localizationPrimeInverse f q)
      (primeLocalizationMap (MonoidWithZeroHom.ofClass f) q) := by
  have h := localization_hom_ext
    (Localization.monoidOf (comap (MonoidWithZeroHom.ofClass f) q).primeComplement)
    ((localizationPrimeInverse f q).comp (primeLocalizationMap (MonoidWithZeroHom.ofClass f) q))
    (MonoidWithZeroHom.id _) (fun a => by
      change localizationPrimeInverse f q
        (primeLocalizationMap (MonoidWithZeroHom.ofClass f) q
          (Localization.monoidOf (comap (MonoidWithZeroHom.ofClass f) q).primeComplement a)) = _
      rw [primeLocalizationMap_coefficient, localizationPrimeInverse_coefficient]
      exact localizationToContractedPrime_coefficient f q a)
  exact fun z => DFunLike.congr_fun h z

/-- The inverse candidate is a right inverse of the induced prime-localization map. -/
theorem localizationPrimeInverse_rightInverse :
    Function.RightInverse (localizationPrimeInverse f q)
      (primeLocalizationMap (MonoidWithZeroHom.ofClass f) q) := by
  have h := localization_hom_ext (Localization.monoidOf q.primeComplement)
    ((primeLocalizationMap (MonoidWithZeroHom.ofClass f) q).comp (localizationPrimeInverse f q))
    (MonoidWithZeroHom.id _) (fun b => by
      change primeLocalizationMap (MonoidWithZeroHom.ofClass f) q
        (localizationPrimeInverse f q (Localization.monoidOf q.primeComplement b)) = _
      rw [localizationPrimeInverse_coefficient]
      exact primeMap_localizationToContractedPrime f q b)
  exact fun z => DFunLike.congr_fun h z

/-- Localization induces an isomorphism between prime localizations. -/
noncomputable def localizationPrimeEquiv :
    PrimeLocalization (comap (MonoidWithZeroHom.ofClass f) q) ≃* PrimeLocalization q :=
  MulEquiv.ofBijective (primeLocalizationMap (MonoidWithZeroHom.ofClass f) q)
    ⟨(localizationPrimeInverse_leftInverse f q).injective,
      (localizationPrimeInverse_rightInverse f q).surjective⟩

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
variable {S : Submonoid A} (f : S.LocalizationMap B) (q : PointedMonoidSpectrum B)

/-- The actual sheaf stalks are isomorphic under any monoid localization. -/
noncomputable def localizationStalkEquiv :
    (structureSheaf A).presheaf.stalk (comap (MonoidWithZeroHom.ofClass f) q) ≃*
      (structureSheaf B).presheaf.stalk q :=
  ((structureSheafStalkMulEquiv (comap (MonoidWithZeroHom.ofClass f) q)).trans
    (localizationPrimeEquiv f q)).trans (structureSheafStalkMulEquiv q).symm

/-- This isomorphism is the actual induced sheaf-stalk map, not merely an abstract equivalence. -/
theorem localizationStalkEquiv_apply
    (z : (structureSheaf A).presheaf.stalk (comap (MonoidWithZeroHom.ofClass f) q)) :
    localizationStalkEquiv f q z = affineStalkMap (MonoidWithZeroHom.ofClass f) q z :=
  affineStalkHom_eq (MonoidWithZeroHom.ofClass f) q z

/-- In particular, localization induces a bijective sheaf-stalk map. -/
theorem localization_affineStalkMap_bijective :
    Function.Bijective (affineStalkMap (MonoidWithZeroHom.ofClass f) q) := by
  have h : (fun z => affineStalkMap (MonoidWithZeroHom.ofClass f) q z) =
      (fun z => localizationStalkEquiv f q z) :=
    funext (fun z => (localizationStalkEquiv_apply f q z).symm)
  change Function.Bijective (fun z => affineStalkMap (MonoidWithZeroHom.ofClass f) q z)
  rw [h]
  exact (localizationStalkEquiv f q).bijective

/-- The localization stalk isomorphism preserves the distinguished zero. -/
theorem localizationStalkEquiv_zero : localizationStalkEquiv f q 0 = 0 := by
  rw [localizationStalkEquiv_apply, ← affineStalkHom_eq]
  exact map_zero (affineStalkHom (MonoidWithZeroHom.ofClass f) q)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The underlying Type-valued affine presheaf map is a morphism of sheaves. -/
noncomputable def affineSheafMap (f : A →*₀ B) :
    structureSheaf A ⟶
      (TopCat.Sheaf.pushforward (Type u) (spectrumContinuousMap f)).obj (structureSheaf B) :=
  ⟨affinePresheafMap f⟩

/-- A localization induces the subspace topology on its spectrum. -/
theorem localization_spectrum_isInducing {S : Submonoid A} (f : S.LocalizationMap B) :
    Topology.IsInducing (spectrumContinuousMap (MonoidWithZeroHom.ofClass f)) :=
  Topology.IsInducing.subtypeVal.comp (localizationSpectrumHomeomorph f).isInducing

/-- On a prime in the image of localization, the map to the pushforward sheaf
is bijective on stalks. -/
theorem localization_pushforward_stalk_bijective {S : Submonoid A} (f : S.LocalizationMap B)
    (q : PointedMonoidSpectrum B) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type u)
      (comap (MonoidWithZeroHom.ofClass f) q)).map
        (affinePresheafMap (MonoidWithZeroHom.ofClass f))) := by
  let k := TopCat.Presheaf.stalkPushforward (Type u)
    (spectrumContinuousMap (MonoidWithZeroHom.ofClass f)) (structureSheaf B).presheaf q
  have hk : IsIso k := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (Type u)
    (localization_spectrum_isInducing f) (structureSheaf B).presheaf q
  have hkb : Function.Bijective k := (CategoryTheory.isIso_iff_bijective k).mp hk
  have hcomp := localization_affineStalkMap_bijective f q
  constructor
  · intro x y h
    apply hcomp.injective
    exact congrArg k h
  · intro y
    obtain ⟨x, hx⟩ := hcomp.surjective (k y)
    exact ⟨x, hkb.injective hx⟩

/-- Localization identifies sections on any open consisting of primes which
avoid all localization denominators. -/
theorem localization_affineSectionMap_bijective {S : Submonoid A} (f : S.LocalizationMap B)
    (U : Opens (PointedMonoidSpectrum A))
    (hU : ∀ p ∈ U, ∀ s : S, s.val ∉ p.asIdeal) :
    Function.Bijective (affineSectionMap (MonoidWithZeroHom.ofClass f) U) := by
  apply TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    (affineSheafMap (MonoidWithZeroHom.ofClass f)) U
  intro p hp
  let q := localizePrime f p (hU p hp)
  have he : comap (MonoidWithZeroHom.ofClass f) q = p := comap_localizePrime f p (hU p hp)
  exact he ▸ localization_pushforward_stalk_bijective f q

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The map of spectra associated with a principal localization is an open embedding. -/
theorem principalLocalization_isOpenEmbedding (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    Topology.IsOpenEmbedding (spectrumContinuousMap (MonoidWithZeroHom.ofClass f)) :=
  (isOpen_basicOpen t).isOpenEmbedding_subtypeVal.comp
    (principalLocalizationHomeomorph t f).isOpenEmbedding

/-- A principal localization is an open immersion of pointed-monoid sheafed spaces. -/
instance principalLocalization_isOpenImmersion (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion
      (affineSheafedSpaceMap (MonoidWithZeroHom.ofClass f)) where
  base_open := principalLocalization_isOpenEmbedding t f
  c_iso U := by
    apply PointedCommMonCat.isIso_of_bijective
    apply localization_affineSectionMap_bijective f
    rintro p ⟨q, hq, rfl⟩ s
    exact comap_avoids_denominators f q s

/-- Its topological image is exactly the principal open D(t). -/
theorem principalLocalization_range (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    Set.range (spectrumContinuousMap (MonoidWithZeroHom.ofClass f)) = basicOpen t := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (principalLocalizationHomeomorph t f q).property
  · intro hp
    obtain ⟨q, hq⟩ := (principalLocalizationHomeomorph t f).surjective ⟨p, hp⟩
    exact ⟨q, congrArg Subtype.val hq⟩

/-- The localized affine spectrum is isomorphic to the structure-sheaf restriction
along its open embedding, whose image is D(t). -/
noncomputable def principalLocalizationSheafedSpaceIso (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    affineSheafedSpace B ≅
      (affineSheafedSpace A).restrict (principalLocalization_isOpenEmbedding t f) :=
  AlgebraicGeometry.SheafedSpace.IsOpenImmersion.isoRestrict
    (affineSheafedSpaceMap (MonoidWithZeroHom.ofClass f))

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The actual open subspace D(t), with the restricted pointed-monoid structure sheaf. -/
noncomputable def principalOpenSheafedSpace (t : A) :
    AlgebraicGeometry.SheafedSpace PointedCommMonCat :=
  (affineSheafedSpace A).restrict
    (Opens.isOpenEmbedding (⟨basicOpen t, isOpen_basicOpen t⟩ : Opens (PointedMonoidSpectrum A)))

/-- The principal-localization spectrum is isomorphic to the actual open subspace D(t),
including its pointed-monoid structure sheaf. -/
noncomputable def principalOpenSheafedSpaceIso (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    affineSheafedSpace B ≅ principalOpenSheafedSpace t := by
  let U : Opens (PointedMonoidSpectrum A) := ⟨basicOpen t, isOpen_basicOpen t⟩
  let i := ((affineSheafedSpace A).ofRestrict
    (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U)).hom
  have hi : AlgebraicGeometry.PresheafedSpace.IsOpenImmersion i := by
    change AlgebraicGeometry.PresheafedSpace.IsOpenImmersion
      ((affineSheafedSpace A).toPresheafedSpace.ofRestrict
        (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U))
    exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.ofRestrict
      (affineSheafedSpace A).toPresheafedSpace (f := U.inclusion')
        (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U)
  change affineSheafedSpace B ≅ (affineSheafedSpace A).restrict
    (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U)
  exact AlgebraicGeometry.SheafedSpace.isoMk
    (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoOfRangeEq
      (affineSheafedSpaceMap (MonoidWithZeroHom.ofClass f)).hom
      i
      (by
        change Set.range (spectrumContinuousMap (MonoidWithZeroHom.ofClass f)) =
          Set.range U.inclusion'
        refine (principalLocalization_range t f).trans ?_
        ext p
        exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.property⟩))

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The principal chart isomorphism lies over the ambient affine spectrum. -/
theorem principalOpenSheafedSpaceIso_over (t : A)
    (f : Submonoid.LocalizationMap.AwayMap t B) :
    (principalOpenSheafedSpaceIso t f).hom ≫
      (affineSheafedSpace A).ofRestrict
        (Opens.isOpenEmbedding (⟨basicOpen t, isOpen_basicOpen t⟩ :
          Opens (PointedMonoidSpectrum A))) =
      affineSheafedSpaceMap (MonoidWithZeroHom.ofClass f) := by
  apply InducedCategory.hom_ext
  let U : Opens (PointedMonoidSpectrum A) := ⟨basicOpen t, isOpen_basicOpen t⟩
  let i := ((affineSheafedSpace A).ofRestrict
    (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U)).hom
  have hi : AlgebraicGeometry.PresheafedSpace.IsOpenImmersion i := by
    change AlgebraicGeometry.PresheafedSpace.IsOpenImmersion
      ((affineSheafedSpace A).toPresheafedSpace.ofRestrict
        (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U))
    exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.ofRestrict
      (affineSheafedSpace A).toPresheafedSpace (f := U.inclusion')
        (Opens.isOpenEmbedding (X := TopCat.of (PointedMonoidSpectrum A)) U)
  exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift_fac i
    (affineSheafedSpaceMap (MonoidWithZeroHom.ofClass f)).hom (by
      intro p hp
      change p ∈ Set.range U.inclusion'
      have hp' : p ∈ basicOpen t := (principalLocalization_range t f) ▸ hp
      exact ⟨⟨p, hp'⟩, rfl⟩)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u

/-- A section is a unit near a point if it becomes invertible on an open neighborhood. -/
def IsUnitAt (X : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    (U : Opens X) (s : X.presheaf.obj (op U)) (x : X) : Prop :=
  ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ IsUnit (X.presheaf.map (homOfLE h).op s)

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Taking a germ commutes with restricting regular sections. -/
theorem structureGermHom_restrict {U V : Opens (PointedMonoidSpectrum A)}
    (h : V ≤ U) (p : PointedMonoidSpectrum A) (hp : p ∈ V) (s : structureSections U) :
    structureGermHom V p hp (structureRestriction h s) =
      structureGermHom U p (h hp) s := rfl

/-- An invertible affine germ has an invertible section representative on a smaller neighborhood. -/
theorem structureGermHom_isUnit_near
    (U : Opens (PointedMonoidSpectrum A)) (s : structureSections U)
    (p : PointedMonoidSpectrum A) (hp : p ∈ U)
    (hu : IsUnit (structureGermHom U p hp s)) :
    ∃ (V : Opens (PointedMonoidSpectrum A)) (h : V ≤ U),
      p ∈ V ∧ IsUnit (structureRestriction h s) := by
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨V, hpV, r, hr⟩ := (structureSheaf A).presheaf.exists_germ_eq z
  have hr' : structureGermHom V p hpV r = z := (structureGermHom_eq V p hpV r).trans hr
  let W := U ⊓ V
  have hpW : p ∈ W := ⟨hp, hpV⟩
  let a := structureRestriction (inf_le_left : W ≤ U) s
  let b := structureRestriction (inf_le_right : W ≤ V) r
  have he : structureGermHom W p hpW (a * b) = structureGermHom W p hpW 1 := by
    rw [map_mul, map_one]
    change structureGermHom U p hp s * structureGermHom V p hpV r = 1
    rw [hr']
    exact hz
  rw [structureGermHom_eq, structureGermHom_eq] at he
  obtain ⟨T, hpT, i, j, heT⟩ := (structureSheaf A).presheaf.germ_eq p hpW hpW _ _ he
  have heT' : structureRestriction i.le (a * b) = structureRestriction j.le 1 := heT
  rw [map_mul, map_one] at heT'
  refine ⟨T, i.le.trans inf_le_left, hpT, ?_⟩
  exact IsUnit.of_mul_eq_one _ heT'

/-- For affine spectra, local invertibility of a section is exactly invertibility of its germ. -/
theorem affine_isUnitAt_iff
    (U : Opens (PointedMonoidSpectrum A)) (s : structureSections U)
    (p : PointedMonoidSpectrum A) (hp : p ∈ U) :
    PointedMonoidSheafedSpace.IsUnitAt (affineSheafedSpace A) U s p ↔
      IsUnit (structureGermHom U p hp s) := by
  constructor
  · rintro ⟨V, h, hpV, hu⟩
    exact (hu.map (structureGermHom V p hpV))
  · exact structureGermHom_isUnit_near U s p hp

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y Z : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- Local morphisms reflect invertibility of section germs, expressed by invertibility
on a neighborhood. The affine comparison with stalk units is proved below. -/
def IsLocal (f : X ⟶ Y) : Prop :=
  ∀ (U : Opens Y) (s : Y.presheaf.obj (op U)) (x : X) (_ : f.hom.base x ∈ U),
    IsUnitAt X ((Opens.map f.hom.base).obj U) (f.hom.c.app (op U) s) x →
      IsUnitAt Y U s (f.hom.base x)

/-- Identity morphisms are local. -/
theorem isLocal_id (X : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}) :
    IsLocal (𝟙 X) := fun _ _ _ _ h => h

/-- Local morphisms compose. -/
theorem IsLocal.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsLocal f) (hg : IsLocal g) :
    IsLocal (f ≫ g) := by
  intro U s x hx h
  exact hg U s (f.hom.base x) hx
    (hf ((Opens.map g.hom.base).obj U) (g.hom.c.app (op U) s) x hx h)

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The pointed stalk homomorphism sends a section germ to its pulled-back germ. -/
theorem affineStalkHom_germ (f : A →*₀ B) (U : Opens (PointedMonoidSpectrum A))
    (q : PointedMonoidSpectrum B) (hq : comap f q ∈ U) (s : structureSections U) :
    affineStalkHom f q (structureGermHom U (comap f q) hq s) =
      structureGermHom (spectrumPreimageOpen f U) q hq (affineSectionMap f U s) := by
  exact (affineStalkHom_eq f q _).trans
    ((congrArg (affineStalkMap f q) (structureGermHom_eq U (comap f q) hq s)).trans
      ((affineStalkMap_germ f q U hq s).trans
        (structureGermHom_eq (spectrumPreimageOpen f U) q hq (affineSectionMap f U s)).symm))

/-- Affine spectrum maps satisfy locality expressed through invertible neighborhoods. -/
theorem affineSheafedSpaceMap_isLocal (f : A →*₀ B) :
    PointedMonoidSheafedSpace.IsLocal (affineSheafedSpaceMap f) := by
  intro U s q hq h
  apply (affine_isUnitAt_iff U s (comap f q) hq).mpr
  apply (affineStalkHom_isUnit_iff f q _).mp
  exact (affineStalkHom_germ f U q hq s).symm ▸
    (affine_isUnitAt_iff (spectrumPreimageOpen f U) (affineSectionMap f U s) q hq).mp h

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification

open CategoryTheory TopologicalSpace
universe u

/-- A pointed monoid scheme is a pointed-monoid sheafed space locally isomorphic
to the affine spectra constructed above. Locality of morphisms is expressed
through invertibility on neighborhoods, with the affine stalk comparison proved. -/
structure PointedMonoidScheme where
  toSheafedSpace : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}
  locally_affine : ∀ x : toSheafedSpace,
    ∃ (U : Opens toSheafedSpace) (_ : x ∈ U) (A : PointedCommMonCat.{u}),
      Nonempty (toSheafedSpace.restrict (Opens.isOpenEmbedding U) ≅
        PointedMonoidSpectrum.affineSheafedSpace A)

namespace PointedMonoidScheme

instance : Category PointedMonoidScheme.{u} where
  Hom X Y := { f : X.toSheafedSpace ⟶ Y.toSheafedSpace // PointedMonoidSheafedSpace.IsLocal f }
  id X := ⟨𝟙 X.toSheafedSpace, PointedMonoidSheafedSpace.isLocal_id _⟩
  comp f g := ⟨f.val ≫ g.val, f.property.comp g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Forget the local affine charts and the locality condition on morphisms. -/
def forgetToSheafedSpace :
    PointedMonoidScheme.{u} ⥤ AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u} where
  obj X := X.toSheafedSpace
  map f := f.val

/-- Every constructed affine spectrum is a pointed monoid scheme. -/
noncomputable def affine (A : Type u) [CommMonoidWithZero A] : PointedMonoidScheme where
  toSheafedSpace := PointedMonoidSpectrum.affineSheafedSpace A
  locally_affine _x := ⟨⊤, trivial, PointedCommMonCat.of A,
    ⟨(PointedMonoidSpectrum.affineSheafedSpace A).restrictTopIso⟩⟩

/-- The local morphism of affine monoid schemes induced by a coordinate map. -/
noncomputable def affineMap {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) : affine B ⟶ affine A :=
  ⟨PointedMonoidSpectrum.affineSheafedSpaceMap f,
    PointedMonoidSpectrum.affineSheafedSpaceMap_isLocal f⟩

/-- The contravariant spectrum functor with values in locally affine pointed-monoid spaces. -/
noncomputable def spectrumFunctor : PointedCommMonCat.{u}ᵒᵖ ⥤ PointedMonoidScheme.{u} where
  obj A := affine A.unop
  map f := affineMap f.unop
  map_id _ := Subtype.ext PointedMonoidSpectrum.affineSheafedSpaceMap_id
  map_comp f g := Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_comp g.unop f.unop)

instance : spectrumFunctor.{u}.Faithful where
  map_injective h := Quiver.Hom.unop_inj
    (PointedMonoidSpectrum.affineSheafedSpaceMap_injective (congrArg Subtype.val h))

end PointedMonoidScheme
end NagataVerification

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- Every morphism preserves invertibility on neighborhoods under section pullback. -/
theorem IsUnitAt.map (f : X ⟶ Y) (U : Opens Y) (s : Y.presheaf.obj (op U)) (x : X)
    (h : IsUnitAt Y U s (f.hom.base x)) :
    IsUnitAt X ((Opens.map f.hom.base).obj U) (f.hom.c.app (op U) s) x := by
  obtain ⟨V, hVU, hxV, hu⟩ := h
  let W := (Opens.map f.hom.base).obj V
  have hW : W ≤ (Opens.map f.hom.base).obj U := fun _ hx => hVU hx
  refine ⟨W, hW, hxV, ?_⟩
  have hn := f.hom.c.naturality_apply (homOfLE hVU).op s
  have hm := hu.map (show Y.presheaf.obj (op V) →*₀ X.presheaf.obj (op W) from
    f.hom.c.app (op V))
  exact hn ▸ hm

/-- Isomorphisms of pointed-monoid sheafed spaces are local. -/
theorem isLocal_of_isIso (f : X ⟶ Y) [IsIso f] : IsLocal f := by
  intro U s x hx h
  let g := inv f
  have hgfx : g.hom.base (f.hom.base x) = x :=
    congrArg (fun k : X ⟶ X => k.hom.base x) (IsIso.hom_inv_id f)
  have h' : IsUnitAt X ((Opens.map f.hom.base).obj U) (f.hom.c.app (op U) s)
      (g.hom.base (f.hom.base x)) := hgfx.symm ▸ h
  have hm := h'.map g ((Opens.map f.hom.base).obj U) (f.hom.c.app (op U) s) (f.hom.base x)
  let P : (Y ⟶ Y) → Prop := fun k =>
    IsUnitAt Y ((Opens.map k.hom.base).obj U) (k.hom.c.app (op U) s) (f.hom.base x)
  have hc : P (g ≫ f) := hm
  have he : P (𝟙 Y) := (congrArg P (IsIso.inv_hom_id f)).mp hc
  exact he

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory
universe u

/-- An isomorphism of underlying sheafed spaces is an isomorphism of monoid schemes. -/
noncomputable def isoOfSheafedSpaceIso {X Y : PointedMonoidScheme.{u}}
    (e : X.toSheafedSpace ≅ Y.toSheafedSpace) : X ≅ Y where
  hom := ⟨e.hom, PointedMonoidSheafedSpace.isLocal_of_isIso e.hom⟩
  inv := ⟨e.inv, PointedMonoidSheafedSpace.isLocal_of_isIso e.inv⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- A sheafed space isomorphic to an affine spectrum has a proved affine scheme structure. -/
noncomputable def ofAffineIso (X : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    (A : PointedCommMonCat.{u}) (e : X ≅ PointedMonoidSpectrum.affineSheafedSpace A) :
    PointedMonoidScheme where
  toSheafedSpace := X
  locally_affine _ := ⟨⊤, trivial, A, ⟨X.restrictTopIso ≪≫ e⟩⟩

/-- The actual principal open, with its restricted sheaf, is an affine monoid scheme. -/
noncomputable def principalOpen {A : Type u} [CommMonoidWithZero A] (t : A) :
    PointedMonoidScheme :=
  ofAffineIso (PointedMonoidSpectrum.principalOpenSheafedSpace t)
    (PointedCommMonCat.of (Localization.Away t))
    (PointedMonoidSpectrum.principalOpenSheafedSpaceIso t (Localization.Away.monoidOf t)).symm

/-- Principal localization identifies affine monoid schemes with the actual principal opens. -/
noncomputable def principalOpenIso {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t B) : affine B ≅ principalOpen t :=
  isoOfSheafedSpaceIso (PointedMonoidSpectrum.principalOpenSheafedSpaceIso t f)

/-- The inclusion of a principal open as a local morphism of monoid schemes. -/
noncomputable def principalOpenInclusion {A : Type u} [CommMonoidWithZero A] (t : A) :
    principalOpen t ⟶ affine A :=
  (principalOpenIso t (Localization.Away.monoidOf t)).inv ≫
    affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t))

/-- The constructed scheme inclusion is the actual restricted-sheaf inclusion. -/
theorem principalOpenInclusion_underlying {A : Type u} [CommMonoidWithZero A] (t : A) :
    (principalOpenInclusion t).val =
      (PointedMonoidSpectrum.affineSheafedSpace A).ofRestrict
        (Opens.isOpenEmbedding (⟨PointedMonoidSpectrum.basicOpen t,
          PointedMonoidSpectrum.isOpen_basicOpen t⟩ : Opens (PointedMonoidSpectrum A))) := by
  let e := PointedMonoidSpectrum.principalOpenSheafedSpaceIso t (Localization.Away.monoidOf t)
  change e.inv ≫ PointedMonoidSpectrum.affineSheafedSpaceMap
    (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)) = _
  rw [← PointedMonoidSpectrum.principalOpenSheafedSpaceIso_over t (Localization.Away.monoidOf t)]
  exact e.inv_hom_id_assoc _

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory
universe u

/-- A monoid scheme is affine if it is isomorphic to a constructed affine spectrum. -/
def IsAffine (X : PointedMonoidScheme.{u}) : Prop :=
  ∃ A : PointedCommMonCat.{u}, Nonempty (affine A ≅ X)

/-- The constructed affine spectrum is affine in the scheme category. -/
theorem isAffine_affine (A : Type u) [CommMonoidWithZero A] : IsAffine (affine A) :=
  ⟨PointedCommMonCat.of A, ⟨Iso.refl _⟩⟩

/-- Principal open subspaces of affine spectra are affine as monoid schemes. -/
theorem isAffine_principalOpen {A : Type u} [CommMonoidWithZero A] (t : A) :
    IsAffine (principalOpen t) :=
  ⟨PointedCommMonCat.of (Localization.Away t), ⟨principalOpenIso t (Localization.Away.monoidOf t)⟩⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- Open immersions are local morphisms for the neighborhood-unit condition. -/
theorem isLocal_of_isOpenImmersion (f : X ⟶ Y)
    [hf : AlgebraicGeometry.SheafedSpace.IsOpenImmersion f] : IsLocal f := by
  intro U s x hx h
  obtain ⟨V, hVU, hxV, hu⟩ := h
  let W := hf.base_open.functor.obj V
  have hWU : W ≤ U := by
    rintro y ⟨z, hz, rfl⟩
    exact hVU hz
  have hxW : f.hom.base x ∈ W := ⟨x, hxV, rfl⟩
  have hpre : (Opens.map f.hom.base).obj W ≤ V := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hz
    exact hf.base_open.injective hwz ▸ hw
  refine ⟨W, hWU, hxW, ?_⟩
  have hc : IsIso (f.hom.c.app (op W)) := hf.c_iso V
  apply (PointedCommMonCat.isUnit_map_iff_of_isIso (f.hom.c.app (op W)) _).mp
  have hu' := hu.map (show X.presheaf.obj (op V) →*₀
      X.presheaf.obj (op ((Opens.map f.hom.base).obj W)) from
    X.presheaf.map (homOfLE hpre).op)
  have hn := f.hom.c.naturality_apply (homOfLE hWU).op s
  rw [hn]
  have he : X.presheaf.map (homOfLE hpre).op
      (X.presheaf.map (homOfLE hVU).op (f.hom.c.app (op U) s)) =
      X.presheaf.map ((Opens.map f.hom.base).map (homOfLE hWU)).op
        (f.hom.c.app (op U) s) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  exact he ▸ hu'

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory
universe u

/-- The inclusion of a restricted sheafed space is local for every open embedding. -/
theorem isLocal_ofRestrict (X : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    {U : TopCat} {f : U ⟶ X.carrier} (hf : Topology.IsOpenEmbedding f) :
    IsLocal (X.ofRestrict hf) :=
  isLocal_of_isOpenImmersion (X.ofRestrict hf)

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- An open immersion between the underlying spaces is a local scheme morphism. -/
noncomputable def ofOpenImmersion {X Y : PointedMonoidScheme.{u}}
    (f : X.toSheafedSpace ⟶ Y.toSheafedSpace)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f] : X ⟶ Y :=
  ⟨f, PointedMonoidSheafedSpace.isLocal_of_isOpenImmersion f⟩

/-- An affine chart defines a local morphism into the scheme. -/
noncomputable def affineChartMap (X : PointedMonoidScheme.{u})
    (U : Opens X.toSheafedSpace) (A : PointedCommMonCat.{u})
    (e : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) ≅
      PointedMonoidSpectrum.affineSheafedSpace A) : affine A ⟶ X :=
  ⟨e.inv ≫ X.toSheafedSpace.ofRestrict (Opens.isOpenEmbedding U),
    (PointedMonoidSheafedSpace.isLocal_of_isIso e.inv).comp
      (PointedMonoidSheafedSpace.isLocal_ofRestrict X.toSheafedSpace
        (Opens.isOpenEmbedding U))⟩

/-- Affine chart morphisms are open immersions. -/
instance affineChartMap_isOpenImmersion (X : PointedMonoidScheme.{u})
    (U : Opens X.toSheafedSpace) (A : PointedCommMonCat.{u})
    (e : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) ≅
      PointedMonoidSpectrum.affineSheafedSpace A) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineChartMap X U A e).val := by
  change AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    (e.inv ≫ X.toSheafedSpace.ofRestrict (Opens.isOpenEmbedding U))
  infer_instance

/-- Every point lies in the image of an affine open immersion in the scheme category. -/
theorem exists_affineChart (X : PointedMonoidScheme.{u}) (x : X.toSheafedSpace) :
    ∃ (A : PointedCommMonCat.{u}) (f : affine A ⟶ X),
      AlgebraicGeometry.SheafedSpace.IsOpenImmersion f.val ∧
        x ∈ Set.range f.val.hom.base := by
  obtain ⟨U, hxU, A, ⟨e⟩⟩ := X.locally_affine x
  refine ⟨A, affineChartMap X U A e, inferInstance, ?_⟩
  let p : U := ⟨x, hxU⟩
  refine ⟨e.hom.hom.base p, ?_⟩
  have he : e.inv.hom.base (e.hom.hom.base p) = p :=
    congrArg (fun k : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) ⟶
      X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) => k.hom.base p) e.hom_inv_id
  exact congrArg Subtype.val he

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- The affine chart morphism has exactly the chosen open subset as its image. -/
theorem affineChartMap_range (X : PointedMonoidScheme.{u})
    (U : Opens X.toSheafedSpace) (A : PointedCommMonCat.{u})
    (e : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) ≅
      PointedMonoidSpectrum.affineSheafedSpace A) :
    Set.range (affineChartMap X U A e).val.hom.base = (U : Set X.toSheafedSpace) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact (e.inv.hom.base a).property
  · intro hx
    let p : U := ⟨x, hx⟩
    refine ⟨e.hom.hom.base p, ?_⟩
    have he : e.inv.hom.base (e.hom.hom.base p) = p :=
      congrArg (fun k : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) ⟶
        X.toSheafedSpace.restrict (Opens.isOpenEmbedding U) => k.hom.base p) e.hom_inv_id
    exact congrArg Subtype.val he

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
variable {X Y Z : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- Factor a sheafed-space morphism through an open immersion containing its image. -/
noncomputable def openImmersionLift (f : X ⟶ Z) (g : Y ⟶ Z)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f]
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) : Y ⟶ X :=
  InducedCategory.homMk
    (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift f.hom g.hom h)

/-- The lifted morphism has the required composite with the open immersion. -/
theorem openImmersionLift_fac (f : X ⟶ Z) (g : Y ⟶ Z)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f]
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    openImmersionLift f g h ≫ f = g :=
  InducedCategory.hom_ext
    (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift_fac f.hom g.hom h)

/-- A lifted open immersion is again an open immersion. -/
instance openImmersionLift_isOpenImmersion (f : X ⟶ Z) (g : Y ⟶ Z)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion f]
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion g]
    (h : Set.range g.hom.base ⊆ Set.range f.hom.base) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (openImmersionLift f g h) := by
  have hi := AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.pullback_snd_isIso_of_range_subset
    f.hom g.hom h
  change AlgebraicGeometry.PresheafedSpace.IsOpenImmersion
    (inv (pullback.snd f.hom g.hom) ≫ pullback.fst f.hom g.hom)
  infer_instance

/-- Every open immersion identifies its source with the restriction to its actual image. -/
noncomputable def openImmersionImageIso (f : X ⟶ Y)
    [hf : AlgebraicGeometry.SheafedSpace.IsOpenImmersion f] :
    X ≅ Y.restrict (Opens.isOpenEmbedding (hf.base_open.functor.obj ⊤)) := by
  let U := hf.base_open.functor.obj ⊤
  let i := (Y.ofRestrict (Opens.isOpenEmbedding U)).hom
  have hi : AlgebraicGeometry.PresheafedSpace.IsOpenImmersion i :=
    AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.ofRestrict
      Y.toPresheafedSpace (f := U.inclusion') (Opens.isOpenEmbedding U)
  exact AlgebraicGeometry.SheafedSpace.isoMk
    (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoOfRangeEq f.hom i (by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨f.hom.base x, ⟨x, trivial, rfl⟩⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨x, _, hx⟩ := y.property
        exact ⟨x, hx⟩))

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- An affine open-immersion chart through each point supplies the local affine scheme structure. -/
noncomputable def ofAffineOpenCover
    (X : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    (h : ∀ x : X, ∃ (A : PointedCommMonCat.{u})
      (f : PointedMonoidSpectrum.affineSheafedSpace A ⟶ X),
        AlgebraicGeometry.SheafedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.hom.base) :
    PointedMonoidScheme where
  toSheafedSpace := X
  locally_affine x := by
    obtain ⟨A, f, hf, y, hy⟩ := h x
    let U := hf.base_open.functor.obj ⊤
    refine ⟨U, ⟨y, trivial, hy⟩, A, ?_⟩
    exact ⟨(PointedMonoidSheafedSpace.openImmersionImageIso f).symm⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- Principal refinements of affine charts cover any open restriction of a scheme. -/
theorem exists_affineChart_restrict (X : PointedMonoidScheme.{u})
    (U : Opens X.toSheafedSpace) (x : X.toSheafedSpace.restrict (Opens.isOpenEmbedding U)) :
    ∃ (A : PointedCommMonCat.{u})
      (f : PointedMonoidSpectrum.affineSheafedSpace A ⟶
        X.toSheafedSpace.restrict (Opens.isOpenEmbedding U)),
      AlgebraicGeometry.SheafedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.hom.base := by
  obtain ⟨A, f, hf, a, ha⟩ := exists_affineChart X x.val
  let V := (Opens.map f.val.hom.base).obj U
  have haV : a ∈ V := by
    change f.val.hom.base a ∈ U
    exact ha.symm ▸ x.property
  obtain ⟨_, ⟨t, rfl⟩, hat, hsub⟩ :=
    PointedMonoidSpectrum.principalOpen_basis.exists_subset_of_mem_open haV V.isOpen
  let B := PointedCommMonCat.of (Localization.Away t)
  let j := PointedMonoidSpectrum.affineSheafedSpaceMap
    (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t))
  let g := j ≫ f.val
  let i := X.toSheafedSpace.ofRestrict (Opens.isOpenEmbedding U)
  have hj : AlgebraicGeometry.SheafedSpace.IsOpenImmersion j :=
    PointedMonoidSpectrum.principalLocalization_isOpenImmersion t (Localization.Away.monoidOf t)
  have hg : AlgebraicGeometry.SheafedSpace.IsOpenImmersion g :=
    @AlgebraicGeometry.SheafedSpace.IsOpenImmersion.comp PointedCommMonCat _
      _ _ _ j f.val hj hf
  have H : Set.range g.hom.base ⊆ Set.range i.hom.base := by
    rintro p ⟨b, rfl⟩
    have hb : j.hom.base b ∈ PointedMonoidSpectrum.basicOpen t :=
      (PointedMonoidSpectrum.principalLocalizationHomeomorph t
        (Localization.Away.monoidOf t) b).property
    exact ⟨⟨g.hom.base b, hsub hb⟩, rfl⟩
  let l := PointedMonoidSheafedSpace.openImmersionLift i g H
  refine ⟨B, l, inferInstance, ?_⟩
  let e := PointedMonoidSpectrum.principalLocalizationHomeomorph t (Localization.Away.monoidOf t)
  let b := e.symm ⟨a, hat⟩
  refine ⟨b, ?_⟩
  have hb : j.hom.base b = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, hat⟩)
  have hgb : g.hom.base b = x.val := (congrArg f.val.hom.base hb).trans ha
  have hlb : i.hom.base (l.hom.base b) = g.hom.base b :=
    congrArg (fun k : PointedMonoidSpectrum.affineSheafedSpace B ⟶ X.toSheafedSpace =>
      k.hom.base b) (PointedMonoidSheafedSpace.openImmersionLift_fac i g H)
  exact Subtype.ext (hlb.trans hgb)

/-- Restrict a monoid scheme to any open subset, with the actual restricted structure sheaf. -/
noncomputable def restrict (X : PointedMonoidScheme.{u}) (U : Opens X.toSheafedSpace) :
    PointedMonoidScheme :=
  ofAffineOpenCover (X.toSheafedSpace.restrict (Opens.isOpenEmbedding U))
    (exists_affineChart_restrict X U)

/-- The inclusion of an arbitrary open restriction is a local scheme morphism. -/
noncomputable def ofRestrict (X : PointedMonoidScheme.{u}) (U : Opens X.toSheafedSpace) :
    X.restrict U ⟶ X :=
  ⟨X.toSheafedSpace.ofRestrict (Opens.isOpenEmbedding U),
    PointedMonoidSheafedSpace.isLocal_ofRestrict X.toSheafedSpace (Opens.isOpenEmbedding U)⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- The inclusion of every open restriction is an open immersion. -/
instance ofRestrict_isOpenImmersion (X : PointedMonoidScheme.{u}) (U : Opens X.toSheafedSpace) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (X.ofRestrict U).val :=
  AlgebraicGeometry.SheafedSpace.IsOpenImmersion.ofRestrict X.toSheafedSpace
    (Opens.isOpenEmbedding U)

/-- Restricting a scheme to its whole space recovers the original scheme. -/
noncomputable def restrictTopIso (X : PointedMonoidScheme.{u}) : X.restrict ⊤ ≅ X :=
  isoOfSheafedSpaceIso X.toSheafedSpace.restrictTopIso

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace
universe u

/-- Glue a family of monoid schemes along sheafed-space gluing data.
The supplied identifications connect each piece of the gluing diagram with its
proved scheme structure; no local affineness of the glued object is assumed. -/
noncomputable def glue (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i) :
    PointedMonoidScheme :=
  ofAffineOpenCover D.toGlueData.glued (by
    intro x
    obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective x
    obtain ⟨A, f, hf, a, ha⟩ := exists_affineChart (S i) ((e i).inv.hom.base y)
    let g := f.val ≫ (e i).hom ≫ D.toGlueData.ι i
    have hi : AlgebraicGeometry.SheafedSpace.IsOpenImmersion ((e i).hom ≫ D.toGlueData.ι i) := by
      infer_instance
    have hg : AlgebraicGeometry.SheafedSpace.IsOpenImmersion g :=
      @AlgebraicGeometry.SheafedSpace.IsOpenImmersion.comp PointedCommMonCat _ _ _ _
        f.val ((e i).hom ≫ D.toGlueData.ι i) hf hi
    refine ⟨A, g, hg, a, ?_⟩
    have he : (e i).hom.hom.base ((e i).inv.hom.base y) = y :=
      congrArg (fun k : D.U i ⟶ D.U i => k.hom.base y) (e i).inv_hom_id
    exact (congrArg (D.toGlueData.ι i).hom.base
      ((congrArg (e i).hom.hom.base ha).trans he)).trans hy)

/-- Each input piece maps to the glued scheme by a local open immersion. -/
noncomputable def glueι (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i) (i : D.J) :
    S i ⟶ glue D S e := by
  have hi : AlgebraicGeometry.SheafedSpace.IsOpenImmersion ((e i).hom ≫ D.toGlueData.ι i) := by
    infer_instance
  exact ⟨(e i).hom ≫ D.toGlueData.ι i,
    PointedMonoidSheafedSpace.isLocal_of_isOpenImmersion ((e i).hom ≫ D.toGlueData.ι i)⟩

/-- The chart inclusions into the glued scheme are open immersions. -/
instance glueι_isOpenImmersion
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i) (i : D.J) :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (glueι D S e i).val := by
  change AlgebraicGeometry.SheafedSpace.IsOpenImmersion ((e i).hom ≫ D.toGlueData.ι i)
  infer_instance

/-- The input schemes cover the glued scheme. -/
theorem glueι_jointly_surjective
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i)
    (x : (glue D S e).toSheafedSpace) :
    ∃ (i : D.J) (y : (S i).toSheafedSpace), (glueι D S e i).val.hom.base y = x := by
  obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective x
  refine ⟨i, (e i).inv.hom.base y, ?_⟩
  have he : (e i).hom.hom.base ((e i).inv.hom.base y) = y :=
    congrArg (fun k : D.U i ⟶ D.U i => k.hom.base y) (e i).inv_hom_id
  exact (congrArg (D.toGlueData.ι i).hom.base he).trans hy

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- Locality can be checked after a jointly surjective family of morphisms to the source. -/
theorem isLocal_of_jointly_surjective {ι : Type*}
    (U : ι → AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    (j : ∀ i, U i ⟶ X) (hj : ∀ x : X, ∃ i y, (j i).hom.base y = x)
    (f : X ⟶ Y) (h : ∀ i, IsLocal (j i ≫ f)) : IsLocal f := by
  intro V s x hx hu
  obtain ⟨i, y, rfl⟩ := hj x
  apply h i V s y hx
  exact hu.map (j i) ((Opens.map f.hom.base).obj V) (f.hom.c.app (op V) s) y

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits
universe u

/-- Compatible local maps from the input pieces descend to a local map from the glued scheme. -/
noncomputable def glueDesc
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i)
    (T : PointedMonoidScheme.{u}) (k : ∀ i, S i ⟶ T)
    (h : ∀ i j, D.f i j ≫ (e i).inv ≫ (k i).val =
      D.t i j ≫ D.f j i ≫ (e j).inv ≫ (k j).val) : glue D S e ⟶ T := by
  let q := fun i => (e i).inv ≫ (k i).val
  have hq : ∀ a, D.toGlueData.diagram.fst a ≫ q a.1 =
      D.toGlueData.diagram.snd a ≫ q a.2 := by
    rintro ⟨i, j⟩
    change D.f i j ≫ ((e i).inv ≫ (k i).val) =
      (D.t i j ≫ D.f j i) ≫ ((e j).inv ≫ (k j).val)
    simpa only [Category.assoc] using h i j
  let l := Multicoequalizer.desc D.toGlueData.diagram T.toSheafedSpace q hq
  refine ⟨l, ?_⟩
  apply PointedMonoidSheafedSpace.isLocal_of_jointly_surjective D.U D.toGlueData.ι
    D.ι_jointly_surjective l
  intro i
  have he : D.toGlueData.ι i ≫ l = q i :=
    Multicoequalizer.π_desc D.toGlueData.diagram T.toSheafedSpace q hq i
  exact (congrArg PointedMonoidSheafedSpace.IsLocal he).mpr
    ((PointedMonoidSheafedSpace.isLocal_of_isIso (e i).inv).comp (k i).property)

/-- The descended morphism restricts to each prescribed local map. -/
theorem glueι_glueDesc
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i)
    (T : PointedMonoidScheme.{u}) (k : ∀ i, S i ⟶ T)
    (h : ∀ i j, D.f i j ≫ (e i).inv ≫ (k i).val =
      D.t i j ≫ D.f j i ≫ (e j).inv ≫ (k j).val) (i : D.J) :
    glueι D S e i ≫ glueDesc D S e T k h = k i := by
  apply Subtype.ext
  change ((e i).hom ≫ D.toGlueData.ι i) ≫
    Multicoequalizer.desc D.toGlueData.diagram _ _ _ = (k i).val
  let q := fun j => (e j).inv ≫ (k j).val
  have hq : ∀ a, D.toGlueData.diagram.fst a ≫ q a.1 =
      D.toGlueData.diagram.snd a ≫ q a.2 := by
    rintro ⟨j, l⟩
    change D.f j l ≫ ((e j).inv ≫ (k j).val) =
      (D.t j l ≫ D.f l j) ≫ ((e l).inv ≫ (k l).val)
    simpa only [Category.assoc] using h j l
  exact (Category.assoc (e i).hom (D.toGlueData.ι i)
    (Multicoequalizer.desc D.toGlueData.diagram T.toSheafedSpace q hq)).trans
      ((congrArg (fun r : D.U i ⟶ T.toSheafedSpace => (e i).hom ≫ r)
        (Multicoequalizer.π_desc D.toGlueData.diagram T.toSheafedSpace q hq i)).trans
          ((e i).hom_inv_id_assoc (k i).val))

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits
universe u

/-- Maps from a glued scheme are determined by their restrictions to the input pieces. -/
theorem glue_hom_ext
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i)
    {T : PointedMonoidScheme.{u}} (f g : glue D S e ⟶ T)
    (h : ∀ i, glueι D S e i ≫ f = glueι D S e i ≫ g) : f = g := by
  apply Subtype.ext
  apply Multicoequalizer.hom_ext
  intro i
  apply (cancel_epi (e i).hom).mp
  have hi := congrArg Subtype.val (h i)
  change ((e i).hom ≫ D.toGlueData.ι i) ≫ f.val =
    ((e i).hom ≫ D.toGlueData.ι i) ≫ g.val at hi
  exact (Category.assoc _ _ _).symm.trans (hi.trans (Category.assoc _ _ _))

/-- Compatible local maps on the pieces glue uniquely to a morphism of monoid schemes. -/
theorem glue_existsUnique_desc
    (D : AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{u})
    (S : D.J → PointedMonoidScheme.{u}) (e : ∀ i, (S i).toSheafedSpace ≅ D.U i)
    (T : PointedMonoidScheme.{u}) (k : ∀ i, S i ⟶ T)
    (h : ∀ i j, D.f i j ≫ (e i).inv ≫ (k i).val =
      D.t i j ≫ D.f j i ≫ (e j).inv ≫ (k j).val) :
    ∃! f : glue D S e ⟶ T, ∀ i, glueι D S e i ≫ f = k i := by
  refine ⟨glueDesc D S e T k h, glueι_glueDesc D S e T k h, ?_⟩
  intro f hf
  apply glue_hom_ext D S e
  intro i
  exact (hf i).trans (glueι_glueDesc D S e T k h i).symm

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory Opposite TopologicalSpace
universe u
variable {X : TopCat.{u}} (F : TopCat.Presheaf PointedCommMonCat.{u} X)

/-- The underlying monoid presheaf. -/
abbrev monoidPresheaf : TopCat.Presheaf MonCat.{u} X :=
  F ⋙ PointedCommMonCat.forgetZero

/-- Commutativity of sections descends to the ordinary monoid stalk. -/
noncomputable instance stalkCommMonoid (x : X) : CommMonoid ((monoidPresheaf F).stalk x) where
  __ := (inferInstance : Monoid ((monoidPresheaf F).stalk x))
  mul_comm a b := by
    obtain ⟨U, hxU, s, rfl⟩ := (monoidPresheaf F).exists_germ_eq a
    obtain ⟨V, hxV, t, rfl⟩ := (monoidPresheaf F).exists_germ_eq b
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let s' : F.obj (op W) := F.map (Opens.infLELeft U V).op s
    let t' : F.obj (op W) := F.map (Opens.infLERight U V).op t
    have hs : (monoidPresheaf F).germ W x hxW s' = (monoidPresheaf F).germ U x hxU s :=
      (monoidPresheaf F).germ_res_apply (Opens.infLELeft U V) x hxW s
    have ht : (monoidPresheaf F).germ W x hxW t' = (monoidPresheaf F).germ V x hxV t :=
      (monoidPresheaf F).germ_res_apply (Opens.infLERight U V) x hxW t
    have he := congrArg ((monoidPresheaf F).germ W x hxW) (mul_comm s' t')
    exact (congrArg₂ (· * ·) hs.symm ht.symm).trans
      ((((monoidPresheaf F).germ W x hxW).hom.map_mul s' t').symm.trans
        (he.trans ((((monoidPresheaf F).germ W x hxW).hom.map_mul t' s').trans
          (congrArg₂ (· * ·) ht hs))))

/-- The zero germ defines the distinguished zero on the ordinary monoid stalk. -/
noncomputable instance stalkZero (x : X) : Zero ((monoidPresheaf F).stalk x) :=
  ⟨(monoidPresheaf F).germ ⊤ x (by trivial) (0 : F.obj (op ⊤))⟩

/-- All zero sections have the same zero germ, including on arbitrary open neighborhoods. -/
theorem monoidGerm_zero (U : Opens X) (x : X) (hx : x ∈ U) :
    (monoidPresheaf F).germ U x hx (0 : F.obj (op U)) = 0 := by
  have h := (monoidPresheaf F).germ_res_apply
    (homOfLE (show U ≤ ⊤ from le_top)) x hx (0 : F.obj (op ⊤))
  change (monoidPresheaf F).germ U x hx
    (F.map (homOfLE (show U ≤ ⊤ from le_top)).op (0 : F.obj (op ⊤))) = _ at h
  have hz := map_zero (show F.obj (op ⊤) →*₀ F.obj (op U) from
    F.map (homOfLE (show U ≤ ⊤ from le_top)).op)
  exact (congrArg ((monoidPresheaf F).germ U x hx) hz).symm.trans h

/-- The monoid stalk of any pointed-monoid presheaf has a canonical absorbing zero. -/
noncomputable instance stalkCommMonoidWithZero (x : X) :
    CommMonoidWithZero ((monoidPresheaf F).stalk x) where
  __ := (inferInstance : CommMonoid ((monoidPresheaf F).stalk x))
  __ := stalkZero F x
  zero_mul z := by
    obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf F).exists_germ_eq z
    rw [← monoidGerm_zero F U x hx]
    exact (((monoidPresheaf F).germ U x hx).hom.map_mul (0 : F.obj (op U)) s).symm.trans
      (congrArg ((monoidPresheaf F).germ U x hx).hom (zero_mul (show F.obj (op U) from s)))
  mul_zero z := by
    obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf F).exists_germ_eq z
    rw [← monoidGerm_zero F U x hx]
    exact (((monoidPresheaf F).germ U x hx).hom.map_mul s (0 : F.obj (op U))).symm.trans
      (congrArg ((monoidPresheaf F).germ U x hx).hom (mul_zero (show F.obj (op U) from s)))

/-- Germs are pointed homomorphisms for every pointed-monoid presheaf. -/
noncomputable def pointedGerm (U : Opens X) (x : X) (hx : x ∈ U) :
    F.obj (op U) →*₀ (monoidPresheaf F).stalk x :=
  { ((monoidPresheaf F).germ U x hx).hom with
    map_zero' := monoidGerm_zero F U x hx }

/-- Germs of restricted sections agree with their original germs. -/
theorem pointedGerm_restrict {U V : Opens X} (h : V ≤ U) (x : X)
    (hx : x ∈ V) (s : F.obj (op U)) :
    pointedGerm F V x hx (F.map (homOfLE h).op s) =
      pointedGerm F U x (h hx) s :=
  (monoidPresheaf F).germ_res_apply (homOfLE h) x hx s

/-- An invertible germ is represented by an invertible section near its point. -/
theorem pointedGerm_isUnit_near (U : Opens X) (s : F.obj (op U))
    (x : X) (hx : x ∈ U) (hu : IsUnit (pointedGerm F U x hx s)) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      IsUnit (F.map (homOfLE h).op s) := by
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨V, hxV, r, hr⟩ := (monoidPresheaf F).exists_germ_eq z
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hx, hxV⟩
  let a : F.obj (op W) := F.map (homOfLE (inf_le_left : W ≤ U)).op s
  let b : F.obj (op W) := F.map (homOfLE (inf_le_right : W ≤ V)).op r
  have ha := pointedGerm_restrict F (inf_le_left : W ≤ U) x hxW s
  have hb := pointedGerm_restrict F (inf_le_right : W ≤ V) x hxW r
  have he : pointedGerm F W x hxW (a * b) = pointedGerm F W x hxW 1 := by
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) ha (hb.trans hr)).trans hz
  obtain ⟨T, hxT, i, j, heT⟩ := (monoidPresheaf F).germ_eq x hxW hxW _ _ he
  have heT' : F.map i.op (a * b) = F.map j.op 1 := heT
  let hi : F.obj (op W) →*₀ F.obj (op T) := F.map i.op
  let hj : F.obj (op W) →*₀ F.obj (op T) := F.map j.op
  change hi (a * b) = hj 1 at heT'
  have hab : hi a * hi b = 1 :=
    (hi.map_mul a b).symm.trans (heT'.trans hj.map_one)
  refine ⟨T, i.le.trans inf_le_left, hxT, ?_⟩
  have hu' : IsUnit (hi a) := IsUnit.of_mul_eq_one _ hab
  have hc := F.map_comp (homOfLE (inf_le_left : W ≤ U)).op i.op
  have hs := congrArg (fun k => k s) hc
  have hs' : F.map (homOfLE (i.le.trans inf_le_left)).op s = hi a := hs
  exact hs'.symm ▸ hu'

/-- On every pointed-monoid sheafed space, neighborhood units are exactly stalk units. -/
theorem isUnitAt_iff (Y : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u})
    (U : Opens Y) (s : Y.presheaf.obj (op U)) (x : Y) (hx : x ∈ U) :
    IsUnitAt Y U s x ↔ IsUnit (pointedGerm Y.presheaf U x hx s) := by
  constructor
  · rintro ⟨V, h, hxV, hu⟩
    exact (pointedGerm_restrict Y.presheaf h x hxV s) ▸
      hu.map (pointedGerm Y.presheaf V x hxV)
  · exact pointedGerm_isUnit_near Y.presheaf U s x hx

variable {Y Z : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u}}

/-- The actual monoid stalk map induced by a morphism of pointed-monoid sheafed spaces. -/
noncomputable def monoidStalkMap (f : Y ⟶ Z) (x : Y) :
    (monoidPresheaf Z.presheaf).stalk (f.hom.base x) ⟶
      (monoidPresheaf Y.presheaf).stalk x :=
  (TopCat.Presheaf.stalkFunctor MonCat (f.hom.base x)).map
      (Functor.whiskerRight f.hom.c PointedCommMonCat.forgetZero) ≫
    TopCat.Presheaf.stalkPushforward MonCat f.hom.base (monoidPresheaf Y.presheaf) x

/-- The induced stalk map sends germs to germs of pulled-back sections. -/
theorem monoidStalkMap_germ (f : Y ⟶ Z) (x : Y) (U : Opens Z)
    (hx : f.hom.base x ∈ U) (s : Z.presheaf.obj (op U)) :
    monoidStalkMap f x (pointedGerm Z.presheaf U (f.hom.base x) hx s) =
      pointedGerm Y.presheaf ((Opens.map f.hom.base).obj U) x hx
        (f.hom.c.app (op U) s) := by
  exact (congrArg
    (TopCat.Presheaf.stalkPushforward MonCat f.hom.base (monoidPresheaf Y.presheaf) x)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U (f.hom.base x) hx
      (Functor.whiskerRight f.hom.c PointedCommMonCat.forgetZero) s)).trans
    (TopCat.Presheaf.stalkPushforward_germ_apply MonCat f.hom.base
      (monoidPresheaf Y.presheaf) U x hx (f.hom.c.app (op U) s))

/-- Every induced stalk map preserves the distinguished zero. -/
noncomputable def pointedStalkMap (f : Y ⟶ Z) (x : Y) :
    (monoidPresheaf Z.presheaf).stalk (f.hom.base x) →*₀
      (monoidPresheaf Y.presheaf).stalk x :=
  { (monoidStalkMap f x).hom with
    map_zero' := by
      have h := monoidStalkMap_germ f x ⊤ (by trivial) 0
      have hc : Z.presheaf.obj (op ⊤) →*₀
          Y.presheaf.obj (op ((Opens.map f.hom.base).obj ⊤)) := f.hom.c.app (op ⊤)
      change monoidStalkMap f x 0 = 0
      simpa only [map_zero, hc.map_zero] using h }

/-- Neighborhood locality agrees with reflection of units by the actual stalk maps. -/
theorem isLocal_iff_stalkMap_reflects_units (f : Y ⟶ Z) :
    IsLocal f ↔ ∀ (x : Y) (a : (monoidPresheaf Z.presheaf).stalk (f.hom.base x)),
      IsUnit (pointedStalkMap f x a) → IsUnit a := by
  constructor
  · intro hf x a ha
    obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf Z.presheaf).exists_germ_eq a
    apply (isUnitAt_iff Z U s (f.hom.base x) hx).mp
    apply hf U s x hx
    apply (isUnitAt_iff Y ((Opens.map f.hom.base).obj U)
      (f.hom.c.app (op U) s) x hx).mpr
    exact (monoidStalkMap_germ f x U hx s) ▸ ha
  · intro hf U s x hx ha
    apply (isUnitAt_iff Z U s (f.hom.base x) hx).mpr
    apply hf x
    have h := (isUnitAt_iff Y ((Opens.map f.hom.base).obj U)
      (f.hom.c.app (op U) s) x hx).mp ha
    exact (monoidStalkMap_germ f x U hx s).symm ▸ h

/-- The locality condition has exactly the units-preimage formulation used in the paper. -/
theorem isLocal_iff_stalkMap_isUnit_iff (f : Y ⟶ Z) :
    IsLocal f ↔ ∀ (x : Y) (a : (monoidPresheaf Z.presheaf).stalk (f.hom.base x)),
      IsUnit (pointedStalkMap f x a) ↔ IsUnit a := by
  rw [isLocal_iff_stalkMap_reflects_units]
  constructor
  · intro h x a
    exact ⟨h x a, fun ha => ha.map (pointedStalkMap f x)⟩
  · intro h x a
    exact (h x a).mp

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
variable {X : TopCat.{u}} (F : TopCat.Presheaf PointedCommMonCat.{u} X) (x : X)

/-- The pointed germ cocone over all open neighborhoods of a point. -/
noncomputable def pointedStalkCocone : Cocone ((OpenNhds.inclusion x).op ⋙ F) where
  pt := PointedCommMonCat.of ((monoidPresheaf F).stalk x)
  ι :=
    { app := fun U => pointedGerm F U.unop.1 x U.unop.2
      naturality := by
        intro U V i
        apply MonoidWithZeroHom.ext
        intro s
        exact pointedGerm_restrict F i.unop.le x V.unop.2 s }

/-- The canonical pointed stalk satisfies the colimit universal property in pointed monoids. -/
noncomputable def pointedStalkCoconeIsColimit : IsColimit (pointedStalkCocone F x) where
  desc s :=
    { (colimit.desc ((OpenNhds.inclusion x).op ⋙ monoidPresheaf F)
        (PointedCommMonCat.forgetZero.mapCocone s)).hom with
      map_zero' := by
        let U : (OpenNhds x)ᵒᵖ := op ⟨⊤, by trivial⟩
        have h := congrArg (fun k => k (0 : F.obj (op ⊤)))
          (colimit.ι_desc (PointedCommMonCat.forgetZero.mapCocone s) U)
        exact h.trans (map_zero (show F.obj (op ⊤) →*₀ s.pt from s.ι.app U)) }
  fac s U := by
    apply MonoidWithZeroHom.ext
    intro a
    exact congrArg (fun k => k a)
      (colimit.ι_desc (PointedCommMonCat.forgetZero.mapCocone s) U)
  uniq s m hm := by
    apply MonoidWithZeroHom.ext
    intro a
    obtain ⟨U, hxU, t, rfl⟩ := (monoidPresheaf F).exists_germ_eq a
    have h := congrArg (fun k => k t) (hm (op ⟨U, hxU⟩))
    have hd := congrArg (fun k => k t)
      (colimit.ι_desc (PointedCommMonCat.forgetZero.mapCocone s) (op ⟨U, hxU⟩))
    exact h.trans hd.symm

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- A coefficient is invertible near a prime precisely when it avoids that prime. -/
theorem coefficientSection_isUnitAt_iff (U : Opens (PointedMonoidSpectrum A))
    (a : A) (p : PointedMonoidSpectrum A) (hp : p ∈ U) :
    PointedMonoidSheafedSpace.IsUnitAt (affineSheafedSpace A) U
      (coefficientSection U a) p ↔ a ∉ p.asIdeal := by
  rw [affine_isUnitAt_iff U _ p hp]
  change IsUnit ((structureSheafStalkMulEquiv p).symm
    (Localization.monoidOf p.primeComplement a)) ↔ _
  rw [MulEquiv.isUnit_map]
  exact ((Localization.monoidOf p.primeComplement).mk'_one a) ▸
    primeLocalization_isUnit_fraction_iff p a 1

/-- Recover the coordinate homomorphism from an arbitrary affine sheafed-space morphism. -/
noncomputable def coordinateMap (f : affineSheafedSpace B ⟶ affineSheafedSpace A) : A →*₀ B :=
  (globalSectionsEquiv (A := B)).symm.toMonoidWithZeroHom.comp
    ((show structureSections (⊤ : Opens (PointedMonoidSpectrum A)) →*₀
        structureSections (⊤ : Opens (PointedMonoidSpectrum B)) from
      f.hom.c.app (op ⊤)).comp (coefficientSection ⊤))

/-- The recovered map pulls back coefficient sections as prescribed by the original morphism. -/
theorem coordinateMap_coefficient (f : affineSheafedSpace B ⟶ affineSheafedSpace A) (a : A) :
    coefficientSection ⊤ (coordinateMap f a) = f.hom.c.app (op ⊤) (coefficientSection ⊤ a) :=
  (globalSectionsEquiv (A := B)).apply_symm_apply _

/-- Recovery is a left inverse to the affine spectrum construction on coordinate maps. -/
theorem coordinateMap_affineSheafedSpaceMap (f : A →*₀ B) :
    coordinateMap (affineSheafedSpaceMap f) = f := by
  apply MonoidWithZeroHom.ext
  intro a
  apply coefficientSection_top_bijective.injective
  exact (coordinateMap_coefficient (affineSheafedSpaceMap f) a).trans
    (affineSectionMap_coefficient f ⊤ a)

/-- Locality forces the underlying map of affine spectra to be prime contraction. -/
theorem affineSheafedSpace_base_eq_comap
    (f : affineSheafedSpace B ⟶ affineSheafedSpace A)
    (hf : PointedMonoidSheafedSpace.IsLocal f) (q : PointedMonoidSpectrum B) :
    f.hom.base q = comap (coordinateMap f) q := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro a
  apply not_iff_not.mp
  change a ∉ (f.hom.base q).asIdeal ↔ coordinateMap f a ∉ q.asIdeal
  rw [← coefficientSection_isUnitAt_iff ⊤ a (f.hom.base q) (by trivial),
    ← coefficientSection_isUnitAt_iff ⊤ (coordinateMap f a) q (by trivial)]
  rw [coordinateMap_coefficient]
  exact ⟨fun h => h.map f ⊤ (coefficientSection ⊤ a) q,
    fun h => hf ⊤ (coefficientSection ⊤ a) q (by trivial) h⟩

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- Pullback of coefficients on every open is determined by the recovered global map. -/
theorem coordinateMap_coefficient_open
    (f : affineSheafedSpace B ⟶ affineSheafedSpace A)
    (U : Opens (PointedMonoidSpectrum A)) (a : A) :
    f.hom.c.app (op U) (coefficientSection U a) =
      coefficientSection ((Opens.map f.hom.base).obj U) (coordinateMap f a) := by
  have h := f.hom.c.naturality_apply
    (homOfLE (show U ≤ ⊤ from le_top)).op (coefficientSection ⊤ a)
  have hc := congrArg (structureRestriction (show (Opens.map f.hom.base).obj U ≤ ⊤
    from le_top)) (coordinateMap_coefficient f a)
  exact h.trans hc.symm

/-- Maps from principal-open sections are determined by their values on coefficients. -/
theorem principalSections_hom_ext {C : Type u} [CommMonoidWithZero C] (t : A)
    (g h : structureSections ⟨basicOpen t, isOpen_basicOpen t⟩ →*₀ C)
    (he : ∀ a, g (coefficientSection _ a) = h (coefficientSection _ a)) : g = h := by
  have he' := localization_hom_ext (Localization.Away.monoidOf t)
    (g.comp (principalSectionMap t)) (h.comp (principalSectionMap t)) (fun a => by
      simpa only [MonoidWithZeroHom.comp_apply, principalSectionMap_coefficient] using he a)
  apply MonoidWithZeroHom.ext
  intro s
  obtain ⟨z, rfl⟩ := (principalSectionMap_bijective t).surjective s
  exact DFunLike.congr_fun he' z

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- For a fixed map of spectra, the sheaf pullback is determined by global sections. -/
theorem affinePresheafMap_ext
    (c : TopCat.of (PointedMonoidSpectrum B) ⟶ TopCat.of (PointedMonoidSpectrum A))
    (α β : pointedStructurePresheaf A ⟶
      (TopCat.Presheaf.pushforward PointedCommMonCat c).obj (pointedStructurePresheaf B))
    (h : α.app (op ⊤) = β.app (op ⊤)) : α = β := by
  let D : A → Opens (PointedMonoidSpectrum A) := fun a => ⟨basicOpen a, isOpen_basicOpen a⟩
  have hD : Opens.IsBasis (Set.range D) := by
    change IsTopologicalBasis (Set.image _ (Set.range D))
    rw [← Set.range_comp]
    exact principalOpen_basis
  apply TopCat.Sheaf.hom_ext (pointedStructurePresheaf A)
    ((TopCat.Sheaf.pushforward PointedCommMonCat c).obj (pointedStructureSheaf B)) hD
  intro t
  apply principalSections_hom_ext t
  intro a
  have hα := α.naturality_apply (homOfLE (show D t ≤ ⊤ from le_top)).op
    (coefficientSection ⊤ a)
  have hβ := β.naturality_apply (homOfLE (show D t ≤ ⊤ from le_top)).op
    (coefficientSection ⊤ a)
  rw [h] at hα
  exact hα.trans hβ.symm

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- Affine sheafed-space maps agree if their underlying maps and global pullbacks agree. -/
theorem affineSheafedSpace_hom_ext
    (f g : affineSheafedSpace B ⟶ affineSheafedSpace A)
    (hb : f.hom.base = g.hom.base)
    (hg : HEq (f.hom.c.app (op ⊤)) (g.hom.c.app (op ⊤))) : f = g := by
  apply InducedCategory.hom_ext
  have aux : ∀ (α β : (affineSheafedSpace B).toPresheafedSpace ⟶
      (affineSheafedSpace A).toPresheafedSpace), α.base = β.base →
      HEq (α.c.app (op ⊤)) (β.c.app (op ⊤)) → α = β := by
    rintro ⟨c, α⟩ ⟨d, β⟩ hbase hglobal
    dsimp at hbase
    subst d
    have he : α = β := affinePresheafMap_ext c α β (eq_of_heq hglobal)
    subst β
    rfl
  exact aux f.hom g.hom hb hg

/-- Every local affine sheafed-space map is induced by its recovered coordinate map. -/
theorem affineSheafedSpaceMap_coordinateMap
    (f : affineSheafedSpace B ⟶ affineSheafedSpace A)
    (hf : PointedMonoidSheafedSpace.IsLocal f) :
    affineSheafedSpaceMap (coordinateMap f) = f := by
  apply affineSheafedSpace_hom_ext
  · ext q
    exact (affineSheafedSpace_base_eq_comap f hf q).symm
  · apply heq_of_eq
    apply MonoidWithZeroHom.ext
    intro s
    obtain ⟨a, rfl⟩ := coefficientSection_top_bijective.surjective s
    exact (affineSectionMap_coefficient (coordinateMap f) ⊤ a).trans
      (coordinateMap_coefficient f a)

end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite
universe u

/-- Every morphism of affine monoid schemes comes from a coordinate homomorphism. -/
instance spectrumFunctor_full : spectrumFunctor.{u}.Full where
  map_surjective {A B} f := by
    refine ⟨Quiver.Hom.op (show B.unop ⟶ A.unop from
      PointedMonoidSpectrum.coordinateMap f.val), ?_⟩
    apply Subtype.ext
    exact PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap f.val f.property

/-- The spectrum functor is fully faithful, with the inverse supplied by global sections. -/
noncomputable def spectrumFunctorFullyFaithful : spectrumFunctor.{u}.FullyFaithful where
  preimage {A B} f := Quiver.Hom.op (show B.unop ⟶ A.unop from
    PointedMonoidSpectrum.coordinateMap f.val)
  map_preimage f := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap f.val f.property)
  preimage_map f := Quiver.Hom.unop_inj
    (PointedMonoidSpectrum.coordinateMap_affineSheafedSpaceMap f.unop)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite
universe u

/-- The essential image of the spectrum functor consists exactly of affine schemes. -/
theorem spectrumFunctor_essImage_iff (X : PointedMonoidScheme.{u}) :
    spectrumFunctor.essImage X ↔ IsAffine X := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨A.unop, h⟩
  · rintro ⟨A, h⟩
    exact ⟨op A, h⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private abbrev MonoidSheafedSpace := SheafedSpace.{_, u, u} PointedCommMonCat.{u}

/-- Forget the monoid operations on every section. -/
private def underlyingSheaf (X : MonoidSheafedSpace.{u}) : SheafedSpace.{_, u, u} (Type u) :=
  { (forget PointedCommMonCat).mapPresheaf.obj X.toPresheafedSpace with
    IsSheaf := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget PointedCommMonCat)
      X.presheaf).mp X.IsSheaf }

private def underlyingMap {X Y : MonoidSheafedSpace.{u}} (f : X ⟶ Y) :
    underlyingSheaf X ⟶ underlyingSheaf Y :=
  InducedCategory.homMk ((forget PointedCommMonCat).mapPresheaf.map f.hom)

private theorem underlying_open {X Y : MonoidSheafedSpace.{u}} (f : X ⟶ Y)
    [h : SheafedSpace.IsOpenImmersion f] : SheafedSpace.IsOpenImmersion (underlyingMap f) where
  base_open := h.base_open
  c_iso U := by
    let c := f.hom.c.app (Opposite.op (h.base_open.functor.obj U))
    have : IsIso c := h.c_iso U
    exact (forget PointedCommMonCat).map_isIso c

/-- A bijective map of pointed-monoid sheafed spaces is an isomorphism if
on an open cover of its source its restrictions are open immersions. -/
theorem isIso_of_chartwise_open {X Y : MonoidSheafedSpace.{u}} {ι : Type u}
    (U : ι → MonoidSheafedSpace.{u}) (j : ∀ i, U i ⟶ X)
    [∀ i, SheafedSpace.IsOpenImmersion (j i)] (p : X ⟶ Y)
    [hj : ∀ i, SheafedSpace.IsOpenImmersion (j i ≫ p)]
    (cover : ∀ x : X, ∃ i y, (j i).hom.base y = x) (hbij : Function.Bijective p.hom.base) :
    IsIso p := by
  have hopen : IsOpenMap p.hom.base := by
    intro W hW
    have eq : p.hom.base '' W =
        ⋃ i, (j i ≫ p).hom.base '' ((j i).hom.base ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, z, rfl⟩ := cover x
        exact Set.mem_iUnion.mpr ⟨i, z, hx, rfl⟩
      · intro hy
        obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨(j i).hom.base z, hz, rfl⟩
    rw [eq]
    exact isOpen_iUnion (fun i =>
      (hj i).base_open.isOpenMap _
        (hW.preimage (j i).hom.base.hom.continuous))
  have emb := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    p.hom.base.hom.continuous hbij.injective hopen
  have hop (i : ι) := underlying_open (j i)
  have both (i : ι) := underlying_open (j i ≫ p)
  have stalks (x : underlyingSheaf X) : IsIso ((underlyingMap p).hom.stalkMap x) := by
    obtain ⟨i, y, rfl⟩ := cover x
    let a := (underlyingMap (j i)).hom
    let b := (underlyingMap p).hom
    have hcomp : a ≫ b = (underlyingMap (j i ≫ p)).hom :=
      ((forget PointedCommMonCat).mapPresheaf.map_comp (j i).hom p.hom).symm
    have h := PresheafedSpace.stalkMap.congr_hom _ _ hcomp y
    rw [PresheafedSpace.stalkMap.comp a b y, ← IsIso.eq_comp_inv] at h
    change IsIso (b.stalkMap (a.base y))
    rw [h]
    infer_instance
  have htop : SheafedSpace.IsOpenImmersion (underlyingMap p) :=
    SheafedSpace.IsOpenImmersion.of_stalk_iso _ emb
  have hp : SheafedSpace.IsOpenImmersion p := {
    base_open := emb
    c_iso := fun V => by
      let c := p.hom.c.app (Opposite.op (emb.functor.obj V))
      have : IsIso ((forget PointedCommMonCat).map c) := htop.c_iso V
      exact isIso_of_reflects_iso c (forget PointedCommMonCat) }
  have : Epi p.hom.base := (TopCat.epi_iff_surjective p.hom.base).mpr hbij.surjective
  exact SheafedSpace.IsOpenImmersion.to_iso p

section Cover
variable {X : MonoidSheafedSpace.{u}} {ι : Type u} {U : ι → MonoidSheafedSpace.{u}}
    (j : ∀ i, U i ⟶ X)
    [∀ i, SheafedSpace.IsOpenImmersion (j i)]

private noncomputable def coverTripleChange (i k l : ι) :
    pullback (pullback.fst (j i) (j k)) (pullback.fst (j i) (j l)) ⟶
      pullback (pullback.fst (j k) (j l)) (pullback.fst (j k) (j i)) := by
  refine (pullbackRightPullbackFstIso _ _ _).hom ≫ ?_
  refine ?_ ≫ (pullbackSymmetry _ _).hom
  refine ?_ ≫ (pullbackRightPullbackFstIso _ _ _).inv
  exact pullback.map _ _ _ _ (pullbackSymmetry _ _).hom (𝟙 _) (𝟙 _)
    (by simp [pullback.condition]) (by simp)

private theorem coverTripleChange_fac (i k l : ι) :
    coverTripleChange j i k l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (pullbackSymmetry _ _).hom := by
  apply pullback.hom_ext <;> simp [coverTripleChange]

private theorem coverTripleChange_over (i k l : ι) :
    coverTripleChange j i k l ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ j k =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ j i := by
  simp only [coverTripleChange, Category.assoc, pullback.condition,
    pullbackSymmetry_hom_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
    limit.lift_π_assoc, PullbackCone.mk_pt, cospan_right, PullbackCone.mk_π_app, Category.comp_id,
    pullbackRightPullbackFstIso_hom_snd_assoc]
  rw [← pullback.condition (f := j i) (g := j l), ← pullback.condition (f := j i) (g := j k),
    ← Category.assoc, ← Category.assoc, pullback.condition]

private theorem coverTripleChange_cocycle (i k l : ι) :
    coverTripleChange j i k l ≫ coverTripleChange j k l i ≫ coverTripleChange j l i k = 𝟙 _ := by
  let h := pullback.fst (pullback.fst (j i) (j k)) (pullback.fst (j i) (j l)) ≫
    pullback.fst (j i) (j k) ≫ j i
  apply (cancel_mono h).mp
  simp only [h, Category.id_comp, Category.assoc, coverTripleChange_over]

/-- Gluing data of a family of open immersions into a common sheafed space. -/
private noncomputable def coverGlueData : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := ι
  U := U
  V ij := pullback (j ij.1) (j ij.2)
  f i k := pullback.fst (j i) (j k)
  t i k := (pullbackSymmetry (j i) (j k)).hom
  t_id i := by simp
  t' := coverTripleChange j
  t_fac := coverTripleChange_fac j
  cocycle := coverTripleChange_cocycle j
  f_open i k := inferInstance

private noncomputable abbrev fromCoverGluing : (coverGlueData j).toGlueData.glued ⟶ X :=
  Multicoequalizer.desc (coverGlueData j).toGlueData.diagram X j (by
    rintro ⟨i, k⟩
    change ι at i k
    change pullback.fst (j i) (j k) ≫ j i =
      ((pullbackSymmetry (j i) (j k)).hom ≫ pullback.fst (j k) (j i)) ≫ j k
    rw [pullbackSymmetry_hom_comp_fst, pullback.condition])

private theorem chart_fromCoverGluing (i : ι) :
    (coverGlueData j).toGlueData.ι i ≫ fromCoverGluing j = j i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- Equal image points of two opens come from a point in their intersection. -/
private theorem exists_pullback_point (i k : ι) (a : U i) (b : U k)
    (eq : (j i).hom.base a = (j k).hom.base b) :
    ∃ z : (pullback (j i) (j k) : MonoidSheafedSpace.{u}),
      (pullback.fst (j i) (j k)).hom.base z = a ∧ (pullback.snd (j i) (j k)).hom.base z = b := by
  let F := SheafedSpace.forget PointedCommMonCat.{u}
  let e := (TopCat.pullbackConeIsLimit (F.map (j i)) (F.map (j k))).conePointUniqueUpToIso
    (isLimitOfHasPullbackOfPreservesLimit F (j i) (j k))
  let z₀ : (TopCat.pullbackCone (F.map (j i)) (F.map (j k))).pt := ⟨⟨a, b⟩, eq⟩
  let z := e.hom z₀
  refine ⟨z, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp (TopCat.pullbackConeIsLimit _ _)
        (isLimitOfHasPullbackOfPreservesLimit F (j i) (j k)) WalkingCospan.left) z₀
  · exact ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp (TopCat.pullbackConeIsLimit _ _)
        (isLimitOfHasPullbackOfPreservesLimit F (j i) (j k)) WalkingCospan.right) z₀

private theorem fromCoverGluing_isIso (hc : ∀ x : X, ∃ i y, (j i).hom.base y = x) :
    IsIso (fromCoverGluing j) := by
  let D := coverGlueData j
  let p := fromCoverGluing j
  have hi (i : ι) : SheafedSpace.IsOpenImmersion (D.toGlueData.ι i ≫ p) :=
    (chart_fromCoverGluing j i).symm ▸ inferInstanceAs (SheafedSpace.IsOpenImmersion (j i))
  have over (i : ι) (x : U i) : p.hom.base ((D.toGlueData.ι i).hom.base x) = (j i).hom.base x :=
    congrArg (fun m : U i ⟶ X => m.hom.base x) (chart_fromCoverGluing j i)
  refine isIso_of_chartwise_open U D.toGlueData.ι p D.ι_jointly_surjective ?_
  constructor
  · intro x y eq
    obtain ⟨i, a, rfl⟩ := D.ι_jointly_surjective x
    obtain ⟨k, b, rfl⟩ := D.ι_jointly_surjective y
    obtain ⟨z, ha, hb⟩ := exists_pullback_point j i k a b
      ((over i a).symm.trans (eq.trans (over k b)))
    have glue := D.toGlueData.glue_condition i k
    change (pullbackSymmetry (j i) (j k)).hom ≫ pullback.fst (j k) (j i) ≫ D.toGlueData.ι k =
      pullback.fst (j i) (j k) ≫ D.toGlueData.ι i at glue
    rw [← Category.assoc, pullbackSymmetry_hom_comp_fst] at glue
    subst a
    subst b
    exact congrArg (fun m : pullback (j i) (j k) ⟶ D.toGlueData.glued => m.hom.base z) glue.symm
  · intro x
    obtain ⟨i, y, rfl⟩ := hc x
    exact ⟨(D.toGlueData.ι i).hom.base y, over i y⟩

/-- Maps of pointed-monoid sheafed spaces descend uniquely along an arbitrary
small jointly surjective family of open immersions. -/
theorem existsUnique_openCover_desc (hc : ∀ x : X, ∃ i y, (j i).hom.base y = x)
    {Y : MonoidSheafedSpace.{u}} (g : ∀ i, U i ⟶ Y)
    (hg : ∀ i k, pullback.fst (j i) (j k) ≫ g i = pullback.snd _ _ ≫ g k) :
    ∃! f : X ⟶ Y, ∀ i, j i ≫ f = g i := by
  let D := (coverGlueData j).toGlueData
  let p := fromCoverGluing j
  have : IsIso p := fromCoverGluing_isIso j hc
  let m := Multicoequalizer.desc D.diagram Y g (by
    rintro ⟨i, k⟩
    change ι at i k
    change pullback.fst (j i) (j k) ≫ g i =
      ((pullbackSymmetry (j i) (j k)).hom ≫ pullback.fst (j k) (j i)) ≫ g k
    rw [pullbackSymmetry_hom_comp_fst, hg])
  have hm (i : ι) : D.ι i ≫ m = g i := Multicoequalizer.π_desc _ _ _ _ _
  refine ⟨inv p ≫ m, ?_, ?_⟩
  · intro i
    rw [← chart_fromCoverGluing j i]
    change (D.ι i ≫ p) ≫ inv p ≫ m = g i
    rw [Category.assoc, IsIso.hom_inv_id_assoc, hm]
  · intro f hf
    apply (cancel_epi p).mp
    rw [IsIso.hom_inv_id_assoc]
    apply Multicoequalizer.hom_ext
    intro i
    change D.ι i ≫ p ≫ f = D.ι i ≫ m
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (chart_fromCoverGluing j i)).trans ((hf i).trans (hm i).symm))

end Cover

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The source of an open immersion into a pointed monoid scheme has its induced
scheme structure on the given sheafed space. -/
private noncomputable def schemeOfOpenSource (Y : PointedMonoidScheme.{u})
    {Z : SheafedSpace.{_, u, u} PointedCommMonCat.{u}} (j : Z ⟶ Y.toSheafedSpace)
    [hj : SheafedSpace.IsOpenImmersion j] : PointedMonoidScheme.{u} := by
  let V := hj.base_open.functor.obj ⊤
  let e := PointedMonoidSheafedSpace.openImmersionImageIso j
  apply ofAffineOpenCover Z
  intro x
  obtain ⟨A, f, hf, a, ha⟩ := exists_affineChart (Y.restrict V) (e.hom.hom.base x)
  refine ⟨A, f.val ≫ e.inv, inferInstance, a, ?_⟩
  have hh := congrArg (fun m : Z ⟶ Z => m.hom.base x) e.hom_inv_id
  exact (congrArg e.inv.hom.base ha).trans hh

/-- Morphisms of pointed monoid schemes are determined by their restrictions
to affine open charts. -/
theorem hom_ext_affine_opens {T X : PointedMonoidScheme.{u}} (f g : T ⟶ X)
    (h : ∀ (B : PointedCommMonCat.{u}) (j : affine B ⟶ T),
      SheafedSpace.IsOpenImmersion j.val → j ≫ f = j ≫ g) : f = g := by
  choose B j hj a ha using exists_affineChart T
  let b (i : T.toSheafedSpace) := (j i).val
  have _ (i) : SheafedSpace.IsOpenImmersion (b i) := hj i
  have hc (x : T.toSheafedSpace) : ∃ i y, (b i).hom.base y = x := ⟨x, a x, ha x⟩
  have hfam (i k : T.toSheafedSpace) :
      pullback.fst (b i) (b k) ≫ b i ≫ f.val = pullback.snd _ _ ≫ b k ≫ f.val :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.val) pullback.condition).trans
      (Category.assoc _ _ _))
  have unique := PointedMonoidSheafedSpace.existsUnique_openCover_desc b hc
    (fun i => b i ≫ f.val) hfam
  exact Subtype.ext (unique.unique (fun _ => rfl)
    (fun i => congrArg Subtype.val (h (B i) (j i) (hj i)).symm))

/-- Descent of unique lifts to arbitrary pointed monoid schemes. It suffices
to know the lifting property on all affine open charts of the source. -/
theorem existsUnique_lift_of_affine_opens {T X Y : PointedMonoidScheme.{u}}
    (p : X ⟶ Y) (f : T ⟶ Y)
    (h : ∀ (B : PointedCommMonCat.{u}) (j : affine B ⟶ T), SheafedSpace.IsOpenImmersion j.val →
      ∃! l : affine B ⟶ X, l ≫ p = j ≫ f) : ∃! l : T ⟶ X, l ≫ p = f := by
  choose B j hj a ha using exists_affineChart T
  let b (i : T.toSheafedSpace) := (j i).val
  have _ (i) : SheafedSpace.IsOpenImmersion (b i) := hj i
  have hc (x : T.toSheafedSpace) : ∃ i y, (b i).hom.base y = x := ⟨x, a x, ha x⟩
  choose k hk using fun i => (h (B i) (j i) (hj i)).exists
  have hcompat (i i' : T.toSheafedSpace) :
      pullback.fst (b i) (b i') ≫ (k i).val = pullback.snd _ _ ≫ (k i').val := by
    let W := schemeOfOpenSource (affine (B i)) (pullback.fst (b i) (b i'))
    let r : W ⟶ affine (B i) := ofOpenImmersion (pullback.fst (b i) (b i'))
    let s : W ⟶ affine (B i') := ofOpenImmersion (pullback.snd (b i) (b i'))
    have hrs : r ≫ j i = s ≫ j i' := Subtype.ext pullback.condition
    suffices eq : r ≫ k i = s ≫ k i' from congrArg Subtype.val eq
    apply hom_ext_affine_opens
    intro C c hcop
    let z := (c ≫ r) ≫ j i
    have hop : SheafedSpace.IsOpenImmersion z.val := by
      change SheafedSpace.IsOpenImmersion ((c.val ≫ pullback.fst (b i) (b i')) ≫ b i)
      infer_instance
    apply (h C z hop).unique
    · change (c ≫ r ≫ k i) ≫ p = ((c ≫ r) ≫ j i) ≫ f
      simp only [Category.assoc, hk]
    · change (c ≫ s ≫ k i') ≫ p = ((c ≫ r) ≫ j i) ≫ f
      simp only [Category.assoc, hk]
      rw [← Category.assoc s, ← hrs, Category.assoc]
  obtain ⟨l, hl, huniq⟩ := PointedMonoidSheafedSpace.existsUnique_openCover_desc b hc
    (fun i => (k i).val) hcompat
  have hlocal := PointedMonoidSheafedSpace.isLocal_of_jointly_surjective
    (fun i => (affine (B i)).toSheafedSpace) b hc l (fun i => (hl i).symm ▸ (k i).property)
  let q : T ⟶ X := ⟨l, hlocal⟩
  have hq (i : T.toSheafedSpace) : j i ≫ q = k i := Subtype.ext (hl i)
  have fam (i i' : T.toSheafedSpace) :
      pullback.fst (b i) (b i') ≫ b i ≫ f.val = pullback.snd _ _ ≫ b i' ≫ f.val :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.val) pullback.condition).trans
      (Category.assoc _ _ _))
  refine ⟨q, ?_, ?_⟩
  · apply Subtype.ext
    apply (PointedMonoidSheafedSpace.existsUnique_openCover_desc b hc
      (fun i => b i ≫ f.val) fam).unique
    · intro i
      exact congrArg Subtype.val (((Category.assoc (j i) q p).symm.trans
        (congrArg (· ≫ p) (hq i))).trans (hk i))
    · intro i
      rfl
  · intro m hm
    apply Subtype.ext
    apply huniq
    intro i
    exact congrArg Subtype.val ((h (B i) (j i) (hj i)).unique
      ((Category.assoc (j i) m p).trans (congrArg (j i ≫ ·) hm)) (hk i))

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSheafedSpace
open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
universe u
variable {X Y Z : SheafedSpace.{_, u, u} PointedCommMonCat.{u}}

/-- The pointed stalk maps compose contravariantly. -/
theorem pointedStalkMap_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (a : (monoidPresheaf Z.presheaf).stalk (g.hom.base (f.hom.base x))) :
    pointedStalkMap (f ≫ g) x a = pointedStalkMap f x (pointedStalkMap g (f.hom.base x) a) := by
  obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf Z.presheaf).exists_germ_eq a
  exact (monoidStalkMap_germ (f ≫ g) x U hx s).trans
    ((congrArg (pointedStalkMap f x) (monoidStalkMap_germ g (f.hom.base x) U hx s)).trans
      (monoidStalkMap_germ f x ((Opens.map g.hom.base).obj U) hx _)).symm

private theorem openImmersion_stalkMap_surjective (g : Y ⟶ Z)
    [hg : SheafedSpace.IsOpenImmersion g] (y : Y) : Function.Surjective (pointedStalkMap g y) := by
  intro a
  obtain ⟨V, hy, s, rfl⟩ := (monoidPresheaf Y.presheaf).exists_germ_eq a
  let W := hg.base_open.functor.obj V
  have hW : (Opens.map g.hom.base).obj W = V := Opens.map_functor_eq' _ hg.base_open V
  have hyW : g.hom.base y ∈ W := ⟨y, hy, rfl⟩
  have : IsIso (g.hom.c.app (op W)) := hg.c_iso V
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (g.hom.c.app (op W))).surjective
    (Y.presheaf.map (homOfLE hW.le).op s)
  refine ⟨pointedGerm Z.presheaf W (g.hom.base y) hyW t, ?_⟩
  change monoidStalkMap g y _ = _
  rw [monoidStalkMap_germ, ht]
  exact (monoidPresheaf Y.presheaf).germ_res_apply (homOfLE hW.le) y hyW s

/-- Factoring a local morphism through an open immersion gives a local morphism. -/
theorem isLocal_of_comp_openImmersion (f : X ⟶ Y) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion g] (h : IsLocal (f ≫ g)) : IsLocal f := by
  apply (isLocal_iff_stalkMap_reflects_units f).2
  intro x a ha
  obtain ⟨b, rfl⟩ := openImmersion_stalkMap_surjective g (f.hom.base x) a
  apply IsUnit.map (pointedStalkMap g (f.hom.base x))
  apply (isLocal_iff_stalkMap_reflects_units (f ≫ g)).1 h x
  rwa [pointedStalkMap_comp_apply]

end NagataVerification.PointedMonoidSheafedSpace

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y U : PointedMonoidScheme.{u}} (p : X ⟶ Y) (i : U ⟶ Y)
    [SheafedSpace.IsOpenImmersion i.val]

/-- Scheme structure on the inverse image of an open subscheme. -/
noncomputable def openBaseChange : PointedMonoidScheme.{u} :=
  schemeOfOpenSource X (pullback.fst p.val i.val)

/-- The inclusion of the inverse image into the original source. -/
noncomputable def openBaseChangeFst : openBaseChange p i ⟶ X :=
  ofOpenImmersion (X := openBaseChange p i) (Y := X) (pullback.fst p.val i.val)

instance openBaseChangeFst_isOpenImmersion :
    SheafedSpace.IsOpenImmersion (openBaseChangeFst p i).val :=
  inferInstanceAs (SheafedSpace.IsOpenImmersion (pullback.fst p.val i.val))

/-- The restricted map takes the inverse image to the chosen open subscheme. -/
noncomputable def openBaseChangeSnd : openBaseChange p i ⟶ U :=
  ⟨pullback.snd p.val i.val, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ i.val
    (pullback.condition (f := p.val) (g := i.val) ▸ PointedMonoidSheafedSpace.IsLocal.comp
      (openBaseChangeFst p i).property p.property)⟩

/-- Pulling a scheme morphism back along an open immersion gives the scheme
structure on its open inverse image, with the full categorical universal property. -/
theorem openBaseChange_isPullback :
    IsPullback (openBaseChangeFst p i) (openBaseChangeSnd p i) p i := by
  apply IsPullback.of_isLimit' ⟨Subtype.ext pullback.condition⟩
  apply PullbackCone.isLimitAux'
  intro c
  let l := pullback.lift c.fst.val c.snd.val (congrArg Subtype.val c.condition)
  have hl : l ≫ (openBaseChangeFst p i).val = c.fst.val := pullback.lift_fst _ _ _
  let m : c.pt ⟶ openBaseChange p i := ⟨l,
    PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (hl ▸ c.fst.property)⟩
  refine ⟨m, Subtype.ext hl, Subtype.ext (pullback.lift_snd _ _ _), ?_⟩
  intro n hn _
  apply Subtype.ext
  apply (cancel_mono (openBaseChangeFst p i).val).mp
  exact (congrArg Subtype.val hn).trans hl.symm

end NagataVerification.PointedMonoidScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y U P : PointedMonoidScheme.{u}}

/-- Any representative of a pullback along an open immersion is the open inverse image. -/
theorem openPullback_properties {f : X ⟶ Y} {j : U ⟶ Y} {l : P ⟶ X} {k : P ⟶ U}
    [hj : SheafedSpace.IsOpenImmersion j.val] (h : IsPullback l k f j) :
    SheafedSpace.IsOpenImmersion l.val ∧
      Set.range l.val.hom.base = f.val.hom.base ⁻¹' Set.range j.val.hom.base := by
  let a := openBaseChangeFst f j
  let b := openBaseChangeSnd f j
  have hab := openBaseChange_isPullback f j
  let e := h.isoIsPullback X U hab
  have he : e.hom ≫ a = l := h.isoIsPullback_hom_fst X U hab
  have ei : e.inv ≫ l = a := by rw [← he]; simp
  constructor
  · rw [← he]
    change SheafedSpace.IsOpenImmersion (e.hom.val ≫ a.val)
    have : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
    exact inferInstance
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨k.val.hom.base z, (congrArg (fun m : P ⟶ Y => m.val.hom.base z) h.w).symm⟩
    · rintro ⟨y, hy⟩
      let F := SheafedSpace.forget PointedCommMonCat.{u}
      let e' := (TopCat.pullbackConeIsLimit (F.map f.val) (F.map j.val)).conePointUniqueUpToIso
        (isLimitOfHasPullbackOfPreservesLimit F f.val j.val)
      let z : (TopCat.pullbackCone (F.map f.val) (F.map j.val)).pt := ⟨⟨x, y⟩, hy.symm⟩
      have hx : a.val.hom.base (e'.hom z) = x := ConcreteCategory.congr_hom
        (IsLimit.conePointUniqueUpToIso_hom_comp (TopCat.pullbackConeIsLimit _ _)
          (isLimitOfHasPullbackOfPreservesLimit F f.val j.val) WalkingCospan.left) z
      exact ⟨e.inv.val.hom.base (e'.hom z), (congrArg (fun m : openBaseChange f j ⟶ X =>
        m.val.hom.base (e'.hom z)) ei).trans hx⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y : PointedMonoidScheme.{u}}

instance mono_of_openImmersion {T X : PointedMonoidScheme.{u}} (f : T ⟶ X)
    [SheafedSpace.IsOpenImmersion f.val] : Mono f where
  right_cancellation _ _ eq := Subtype.ext ((cancel_mono f.val).mp (congrArg Subtype.val eq))

theorem factor_through_open {U : PointedMonoidScheme.{u}} (j : U ⟶ Y)
    [SheafedSpace.IsOpenImmersion j.val] (f : X ⟶ Y)
    (h : Set.range f.val.hom.base ⊆ Set.range j.val.hom.base) :
    ∃ t : X ⟶ U, t ≫ j = f := by
  let t := PointedMonoidSheafedSpace.openImmersionLift j.val f.val h
  have e : t ≫ j.val = f.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  exact ⟨⟨t, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (e ▸ f.property)⟩,
    Subtype.ext e⟩

/-- Any ordinary open can be covered by affine scheme neighborhoods contained in it. -/
theorem exists_affine_in_open (X : PointedMonoidScheme.{u}) (W : Set X.toSheafedSpace)
    (hW : IsOpen W) (x : X.toSheafedSpace) (hx : x ∈ W) :
    ∃ (A : PointedCommMonCat.{u}) (i : affine A ⟶ X), SheafedSpace.IsOpenImmersion i.val ∧
      x ∈ Set.range i.val.hom.base ∧ Set.range i.val.hom.base ⊆ W := by
  let V : Opens X.toSheafedSpace := ⟨W,hW⟩
  let x' : V := ⟨x,hx⟩
  obtain ⟨A,o,ho,a,ha⟩ := exists_affineChart (X.restrict V) x'
  refine ⟨A, o ≫ X.ofRestrict V, ?_, ⟨a, congrArg Subtype.val ha⟩, ?_⟩
  · exact inferInstanceAs (SheafedSpace.IsOpenImmersion (o.val ≫ (X.ofRestrict V).val))
  · rintro _ ⟨z,rfl⟩
    exact (o.val.hom.base z).property

theorem affine_factors_open {B : Type u} [CommMonoidWithZero B] [Nontrivial B]
    {W Z : PointedMonoidScheme.{u}} (f : affine B ⟶ Z) (o : W ⟶ Z)
    [ho : SheafedSpace.IsOpenImmersion o.val]
    (hp : f.val.hom.base PointedMonoidSpectrum.maximalPoint ∈ Set.range o.val.hom.base) :
    ∃ l : affine B ⟶ W, l ≫ o = f := by
  have eq := PointedMonoidSpectrum.open_eq_univ_of_mem_maximalPoint
    (f.val.hom.base ⁻¹' Set.range o.val.hom.base)
    (ho.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous) hp
  have hr : Set.range f.val.hom.base ⊆ Set.range o.val.hom.base := by
    rintro _ ⟨x, rfl⟩
    exact Set.eq_univ_iff_forall.mp eq x
  let l := PointedMonoidSheafedSpace.openImmersionLift o.val f.val hr
  have hl : l ≫ o.val = f.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  exact ⟨⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion l o.val
    (hl ▸ f.property)⟩, Subtype.ext hl⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification
open CategoryTheory AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe d

/-- Maps from the spectrum of the trivial monoid are unique. -/
theorem emptyAffine_hom_ext {B : Type d} [CommMonoidWithZero B] [Subsingleton B]
    {X : PointedMonoidScheme.{d}} (f g : affine B ⟶ X) : f = g := by
  have h := spectrum_isEmpty_of_subsingleton (A := B)
  apply Subtype.ext
  apply InducedCategory.hom_ext
  have aux (α β : (affineSheafedSpace B).toPresheafedSpace ⟶ X.toSheafedSpace.toPresheafedSpace) :
      α = β := by
    obtain ⟨c, α⟩ := α
    obtain ⟨d, β⟩ := β
    have hb : c = d := by
      ext x
      exact (h.false x).elim
    subst d
    have he : α = β := by
      apply NatTrans.ext
      funext U
      apply MonoidWithZeroHom.ext
      intro s
      apply Subtype.ext
      funext p
      exact (h.false p.val).elim
    subst β
    rfl
  exact aux _ _

/-- The spectrum of the trivial monoid has a morphism into every scheme. -/
theorem emptyAffine_exists_hom {B : Type d} [CommMonoidWithZero B] [Subsingleton B]
    (X : PointedMonoidScheme.{d}) : Nonempty (affine B ⟶ X) := by
  let Z := (affine B).toSheafedSpace
  let e (i : PEmpty.{d+1}) : Z ⟶ Z := 𝟙 _
  have _ (i) : AlgebraicGeometry.SheafedSpace.IsOpenImmersion (e i) := inferInstanceAs
    (AlgebraicGeometry.SheafedSpace.IsOpenImmersion (𝟙 Z))
  have hc (x : Z) : ∃ i y, (e i).hom.base y = x :=
    ((spectrum_isEmpty_of_subsingleton (A := B)).false x).elim
  obtain ⟨g, _⟩ := (PointedMonoidSheafedSpace.existsUnique_openCover_desc e hc
    (Y := X.toSheafedSpace) (fun i => i.elim) (fun i => i.elim)).exists
  exact ⟨⟨g, fun _ _ x => ((spectrum_isEmpty_of_subsingleton (A := B)).false x).elim⟩⟩

end NagataVerification
