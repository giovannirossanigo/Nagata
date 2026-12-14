import NagataVerification.Construction2_30
import NagataVerification.Theorem3_15
import NagataVerification.Lemma2_23
import NagataVerification.Notation2_38

set_option linter.style.header false

/-!
# Lemma 4.4 — affine blowup charts

The Rees fraction charts glue to the terminal blowup of a locally finitely
generated ideal on any pointed monoid scheme with finite affine presentations.
The structure morphism is proper and its pullback over the ordinary complement
of the center is the identity. The chart calculation also proves preservation
of cancellation, including for noncancellative coordinate monoids.
-/

namespace NagataVerification

section Chart

variable {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]
    {T : Submonoid A} (f : T.LocalizationMap L) (u : T) (S : Set A)

/-- The structural pointed homomorphism from the coefficients to the chart. -/
def blowupChartCoefficientMap : A →*₀ blowupChart f u S where
  toFun a := ⟨f a, Submonoid.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a b)

/-- The distinguished chart generator is cancellable, even when the chart is zero. -/
theorem blowupChart_generator_cancellable :
    ∀ x y : blowupChart f u S,
      blowupChartCoefficientMap f u S u * x =
        blowupChartCoefficientMap f u S u * y → x = y := by
  intro x y h
  apply Subtype.ext
  exact (f.map_units u).isRegular.left (congrArg Subtype.val h)

/-- Every generator of the ideal is divisible by the chart generator within the chart. -/
theorem blowupChart_generator_divides (a : A) (ha : a ∈ S) :
    ∃ q : blowupChart f u S,
      q * blowupChartCoefficientMap f u S u = blowupChartCoefficientMap f u S a := by
  refine ⟨⟨f.mk' a u, Submonoid.subset_closure (Or.inr ⟨a, ha, rfl⟩)⟩, ?_⟩
  exact Subtype.ext (f.mk'_spec a u)

/-- The ideal extended from its generators becomes the principal ideal of `u`. -/
theorem blowupChart_extendedIdeal_principal (hu : (u : A) ∈ S) :
    SemigroupIdeal.closure (blowupChartCoefficientMap f u S '' S) =
      SemigroupIdeal.closure {blowupChartCoefficientMap f u S u} := by
  apply generatedIdeal_eq_principal
  · exact ⟨u, hu, rfl⟩
  · rintro x ⟨a, ha, rfl⟩
    exact blowupChart_generator_divides f u S a ha

/-- Every element of the extended ideal has a unique quotient by the chart generator.
This gives the bijection from the chart onto its principal ideal, including zero. -/
theorem blowupChart_extendedIdeal_unique_division (hu : (u : A) ∈ S)
    (z : blowupChart f u S)
    (hz : z ∈ SemigroupIdeal.closure (blowupChartCoefficientMap f u S '' S)) :
    ∃! q : blowupChart f u S, blowupChartCoefficientMap f u S u * q = z := by
  rw [blowupChart_extendedIdeal_principal f u S hu] at hz
  obtain ⟨q, a, ha, hq⟩ := SemigroupIdeal.mem_closure''.mp hz
  obtain rfl := Set.mem_singleton_iff.mp ha
  have heq : blowupChartCoefficientMap f u S u * q = z :=
    (mul_comm _ _).trans hq
  exact ⟨q, heq, fun y hy => blowupChart_generator_cancellable f u S y q
    (hy.trans heq.symm)⟩

/-- Cancellation of any coefficient survives in every blowup chart. -/
theorem blowupChart_preserves_cancellation (t : A)
    (ht : ∀ a b : A, t * a = t * b → a = b) :
    ∀ x y : blowupChart f u S,
      blowupChartCoefficientMap f u S t * x =
        blowupChartCoefficientMap f u S t * y → x = y := by
  intro x y h
  apply Subtype.ext
  exact cancellable_in_localization T f t ht _ _ (congrArg Subtype.val h)

end Chart

section Factorization

variable {A B L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero L]
    (u : A) (f : Submonoid.LocalizationMap.AwayMap u L) (S : Set A)

local notation "C" => blowupChart f (Subtype.mk u (Submonoid.mem_powers u)) S
local notation "ι" => blowupChartCoefficientMap f (Subtype.mk u (Submonoid.mem_powers u)) S

/-- A map out of the chart is determined by its coefficients if the denominator
has cancellable image in the target. -/
theorem blowupChart_hom_ext (φ : A →*₀ B) (hu : IsLeftRegular (φ u))
    {g h : C →*₀ B} (hg : g.comp ι = φ) (hh : h.comp ι = φ) : g = h := by
  ext z
  obtain ⟨n, a, _, he⟩ := (mem_blowupChart_iff f _ S z.val).mp z.property
  have hz : ι u ^ n * z = ι a := Subtype.ext (by
    change f u ^ n * z.val = f a
    rwa [mul_comm, ← map_pow])
  have eqn (k : C →*₀ B) (hk : k.comp ι = φ) : φ u ^ n * k z = φ a := by
    have coeff (x : A) : k (ι x) = φ x := DFunLike.congr_fun hk x
    simpa only [map_mul, map_pow, coeff] using congrArg k hz
  exact hu.pow n ((eqn g hg).trans (eqn h hh).symm)

/-- The affine factorization for a blowup chart. Each generator image must be
divisible by the image of the denominator, which need only be cancellable in B. -/
theorem blowupChart_existsUnique_lift (φ : A →*₀ B) (hu : IsLeftRegular (φ u))
    (hS : ∀ a ∈ S, φ u ∣ φ a) : ∃! g : C →*₀ B, g.comp ι = φ := by
  let k := Localization.Away.monoidOf (φ u)
  let F := localizeHom φ u f k
  have hk : Function.Injective k := (localizationMap_injective_iff_cancellable _ k).2
    (fun _ _ h => hu h)
  have hcoeff (a : A) : F (f a) = k (φ a) := localizeHom_apply φ u f k a
  have him : blowupChart f ⟨u, Submonoid.mem_powers u⟩ S ≤
      (MonoidHom.mrange k.toMonoidHom).comap F.toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨φ a, (hcoeff a).symm⟩
    · obtain ⟨b, hb⟩ := hS a ha
      refine ⟨b, (k.map_units ⟨φ u, Submonoid.mem_powers _⟩).isRegular.left ?_⟩
      change k (φ u) * k b = k (φ u) * F (f.mk' a ⟨u, Submonoid.mem_powers u⟩)
      rw [← map_mul, ← hb, ← hcoeff, ← hcoeff u, ← map_mul]
      exact congrArg F (f.mk'_spec' a ⟨u, Submonoid.mem_powers u⟩).symm
  let incl : C →*₀ L :=
    { (blowupChart f ⟨u, Submonoid.mem_powers u⟩ S).subtype with map_zero' := rfl }
  obtain ⟨g, hg⟩ := factorThroughInjective (F.comp incl) (MonoidWithZeroHom.ofClass k)
    hk (fun z => him z.property)
  have hover : g.comp ι = φ := by
    ext a
    exact hk ((hg (ι a)).trans (hcoeff a))
  exact ⟨g, hover, fun h hh => blowupChart_hom_ext u f S φ hu hh hover⟩

/-- The inclusion of the chart into its ambient localization exhibits that ambient
monoid as the localization of the chart at the distinguished coefficient. -/
def blowupChartLocalizationMap : Submonoid.LocalizationMap.AwayMap (ι u) L := by
  apply (blowupChart f ⟨u, Submonoid.mem_powers u⟩ S).subtype.toLocalizationMap
  · rintro ⟨_, n, rfl⟩
    exact (f.map_units ⟨u, Submonoid.mem_powers u⟩).pow n
  · intro z
    obtain ⟨a, n, hn⟩ := exists_power_denominator u f z
    refine ⟨(ι a, ⟨ι u ^ n, ⟨n, rfl⟩⟩), ?_⟩
    change z * (f u) ^ n = f a
    simpa only [map_pow] using hn
  · intro x y h
    exact ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using (Subtype.ext h : x = y)⟩

end Factorization

section PrincipalOpen

open CategoryTheory PointedMonoidScheme
universe w
variable {A L : Type w} [CommMonoidWithZero A] [CommMonoidWithZero L]
    (u : A) (f : Submonoid.LocalizationMap.AwayMap u L) (S : Set A)

local notation "ι" => blowupChartCoefficientMap f (Subtype.mk u (Submonoid.mem_powers u)) S

/-- Unique factorization as a morphism of affine pointed monoid schemes over Spec(A). -/
theorem blowupChart_existsUnique_affineLift {B : Type w} [CommMonoidWithZero B]
    (φ : A →*₀ B) (hu : IsLeftRegular (φ u)) (hS : ∀ a ∈ S, φ u ∣ φ a) :
    ∃! g : affine B ⟶ affine (blowupChart f ⟨u, Submonoid.mem_powers u⟩ S),
      g ≫ affineMap ι = affineMap φ := by
  obtain ⟨k, hk, huniq⟩ := blowupChart_existsUnique_lift u f S φ hu hS
  have comp_eq (j : blowupChart f ⟨u, Submonoid.mem_powers u⟩ S →*₀ B) :
      affineMap (j.comp ι) = affineMap j ≫ affineMap ι :=
    Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_comp ι j)
  refine ⟨affineMap k, (comp_eq k).symm.trans (congrArg affineMap hk), ?_⟩
  intro g hg
  let j := PointedMonoidSpectrum.coordinateMap g.val
  have hj : affineMap j = g :=
    Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap g.val g.property)
  have eq_coeff : j.comp ι = φ := by
    apply PointedMonoidSpectrum.affineSheafedSpaceMap_injective
    exact congrArg Subtype.val ((comp_eq j).trans (hj ▸ hg))
  exact hj.symm.trans (congrArg affineMap (huniq j eq_coeff))

private theorem principalOpenIso_over :
    (principalOpenIso u f).hom ≫ principalOpenInclusion u =
      affineMap (MonoidWithZeroHom.ofClass f) := by
  apply Subtype.ext
  change (PointedMonoidSpectrum.principalOpenSheafedSpaceIso u f).hom ≫
    (principalOpenInclusion u).val = _
  rw [principalOpenInclusion_underlying]
  exact PointedMonoidSpectrum.principalOpenSheafedSpaceIso_over u f

/-- Above D(u), the distinguished principal open of the u-chart is the
original principal open, including its structure sheaf. -/
noncomputable def blowupChartPrincipalOpenIso : principalOpen (ι u) ≅ principalOpen u :=
  (principalOpenIso (ι u) (blowupChartLocalizationMap u f S)).symm ≪≫ principalOpenIso u f

/-- The principal-open isomorphism commutes with the chart morphism to Spec(A). -/
theorem blowupChartPrincipalOpenIso_over :
    (blowupChartPrincipalOpenIso u f S).hom ≫ principalOpenInclusion u =
      principalOpenInclusion (ι u) ≫ affineMap ι := by
  let l := blowupChartLocalizationMap u f S
  apply (cancel_epi (principalOpenIso (ι u) l).hom).mp
  change (principalOpenIso (ι u) l).hom ≫
    ((principalOpenIso (ι u) l).inv ≫ (principalOpenIso u f).hom) ≫ _ = _
  rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    principalOpenIso_over, ← Category.assoc, principalOpenIso_over]
  apply Subtype.ext
  exact PointedMonoidSpectrum.affineSheafedSpaceMap_comp ι (MonoidWithZeroHom.ofClass l)

end PrincipalOpen

/-- The local generator-selection step of Lemma 4.4. If a cancellable `b`
generates the extended ideal, one of its original generators is also cancellable
and generates the same principal ideal. No additive combinations are involved. -/
theorem blowup_exists_cancellable_generator
    {B ι : Type*} [CommMonoidWithZero B] (v : ι → B) (b : B)
    (hb : ∀ x y : B, b * x = b * y → x = y)
    (hmem : b ∈ SemigroupIdeal.closure (Set.range v))
    (hdiv : ∀ i, ∃ c, b * c = v i) :
    ∃ i, (∀ x y : B, v i * x = v i * y → x = y) ∧
      SemigroupIdeal.closure {v i} = SemigroupIdeal.closure {b} := by
  obtain ⟨d, _, ⟨i, rfl⟩, hd⟩ := SemigroupIdeal.mem_closure''.mp hmem
  obtain ⟨c, hc⟩ := hdiv i
  have hcd : c * d = 1 := by
    apply hb
    calc
      b * (c * d) = d * (b * c) := by ac_rfl
      _ = b := by rw [hc, hd]
      _ = b * 1 := (mul_one b).symm
  have hcunit : IsUnit c := ⟨⟨c, d, hcd, (mul_comm d c).trans hcd⟩, rfl⟩
  refine ⟨i, ?_, ?_⟩
  · intro x y h
    apply hcunit.isRegular.left
    apply hb
    simpa only [← mul_assoc, hc] using h
  · apply le_antisymm
    · apply SemigroupIdeal.closure_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact SemigroupIdeal.mem_closure''.mpr ⟨c, b, rfl, (mul_comm c b).trans hc⟩
    · apply SemigroupIdeal.closure_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact SemigroupIdeal.mem_closure''.mpr ⟨d, v i, rfl, hd⟩

/-- On a test affine with a cancellable generator of the extended ideal, one
of the original generators supplies a chart and a unique factorization through it. -/
theorem blowup_exists_chart_lift {A B ι : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (φ : A →*₀ B) (v : ι → A) (b : B) (hb : IsLeftRegular b)
    (hI : SemigroupIdeal.closure (Set.range (φ ∘ v)) = SemigroupIdeal.closure {b}) :
    ∃ i, IsLeftRegular (φ (v i)) ∧ ∃! g : blowupChart (Localization.Away.monoidOf (v i))
      ⟨v i, Submonoid.mem_powers _⟩ (Set.range v) →*₀ B,
      g.comp (blowupChartCoefficientMap (Localization.Away.monoidOf (v i))
        ⟨v i, Submonoid.mem_powers _⟩ (Set.range v)) = φ := by
  have hgen (i : ι) : (φ ∘ v) i ∈ SemigroupIdeal.closure {b} :=
    hI ▸ SemigroupIdeal.subset_closure (Set.mem_range_self i)
  have hdiv {x y : B} (h : y ∈ SemigroupIdeal.closure {x}) : x ∣ y := by
    obtain ⟨c, _, rfl : _ = x, hc⟩ := SemigroupIdeal.mem_closure''.mp h
    exact ⟨c, hc.symm.trans (mul_comm _ _)⟩
  obtain ⟨i, hi, he⟩ := blowup_exists_cancellable_generator (φ ∘ v) b (fun _ _ h => hb h)
    (hI.symm ▸ SemigroupIdeal.subset_closure (Set.mem_singleton b))
    (fun i => let ⟨c, hc⟩ := hdiv (hgen i); ⟨c, hc.symm⟩)
  refine ⟨i, fun _ _ h => hi _ _ h,
    blowupChart_existsUnique_lift _ _ _ φ (fun _ _ h => hi _ _ h) ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hdiv (he.symm ▸ hgen j)

section Overlap

variable {A : Type*} [CommMonoidWithZero A] (S : Set A) (u v : S)

local notation:max "chartMap " i:arg => blowupChartCoefficientMap
  (Localization.Away.monoidOf (i : A)) (Subtype.mk (i : A) (Submonoid.mem_powers (i : A))) S

/-- The chart coordinate v/u for two members of the generating family. -/
noncomputable def blowupChartRatio :
    blowupChart (Localization.Away.monoidOf (u : A)) ⟨u, Submonoid.mem_powers _⟩ S :=
  ⟨(Localization.Away.monoidOf (u : A)).mk' v ⟨u, Submonoid.mem_powers _⟩,
    Submonoid.subset_closure (Or.inr ⟨v, v.property, rfl⟩)⟩

theorem blowupChartRatio_spec : (chartMap u) u * blowupChartRatio S u v = (chartMap u) v :=
  Subtype.ext ((Localization.Away.monoidOf (u : A)).mk'_spec' v ⟨u, Submonoid.mem_powers _⟩)

private abbrev pointedAway {M : Type*} [CommMonoidWithZero M] (t : M) :=
  Localization.Away t

private abbrev pointedAwayMap {M : Type*} [CommMonoidWithZero M] (t : M) :
    Submonoid.LocalizationMap.AwayMap t (pointedAway t) := Localization.Away.monoidOf t

private abbrev pointedAwayHom {M : Type*} [CommMonoidWithZero M] (t : M) :
    M →*₀ pointedAway t := MonoidWithZeroHom.ofClass (pointedAwayMap t)

/-- Coordinates of D(v/u) inside the u-chart. -/
abbrev blowupChartOverlap := pointedAway (blowupChartRatio S u v)

local notation:max "R " i:arg j:arg => blowupChartOverlap S i j
local notation:max "loc " i:arg j:arg => pointedAwayMap (blowupChartRatio S i j)

/-- Structural homomorphism of the principal open D(v/u) in the u-chart. -/
noncomputable def blowupChartOverlapMap : A →*₀ R u v :=
  (pointedAwayHom (blowupChartRatio S u v)).comp (chartMap u)

local notation "base" => blowupChartOverlapMap S

/-- On the overlap the two generators are associates, and both generate the extended ideal. -/
theorem blowupChartOverlap_generators :
    IsLeftRegular (base u v u) ∧ (∀ a ∈ S, base u v u ∣ base u v a) ∧
      Associated (base u v u) (base u v v) := by
  have hu := blowupChart_generator_cancellable (Localization.Away.monoidOf (u : A))
    ⟨u, Submonoid.mem_powers _⟩ S
  refine ⟨fun _ _ h => cancellable_in_localization _ (loc u v) _ hu _ _ h, ?_, ?_⟩
  · intro a ha
    refine ⟨(loc u v) (blowupChartRatio S u ⟨a, ha⟩), ?_⟩
    exact ((map_mul (loc u v) _ _).symm.trans
      (congrArg (loc u v) (blowupChartRatio_spec S u ⟨a, ha⟩))).symm
  · obtain ⟨e, he⟩ := (loc u v).map_units
      ⟨blowupChartRatio S u v, Submonoid.mem_powers _⟩
    refine ⟨e, ?_⟩
    change (loc u v) ((chartMap u) u) * ↑e = (loc u v) ((chartMap u) v)
    rw [he, ← map_mul, blowupChartRatio_spec]

/-- Maps from the overlap into a test algebra with cancellable distinguished
coefficient are determined by the structural map. -/
theorem blowupChartOverlap_hom_ext {B : Type*} [CommMonoidWithZero B]
    (φ : A →*₀ B) (hu : IsLeftRegular (φ u)) {g h : R u v →*₀ B}
    (hg : g.comp (base u v) = φ) (hh : h.comp (base u v) = φ) : g = h := by
  let k := pointedAwayHom (blowupChartRatio S u v)
  have eq_chart : g.comp k = h.comp k :=
    blowupChart_hom_ext (u : A) _ S φ hu hg hh
  exact PointedMonoidSpectrum.localization_hom_ext (loc u v) g h (DFunLike.congr_fun eq_chart)

/-- A chart lift extends uniquely across the localization at v/u whenever
the two coefficient images differ by a unit in the test algebra. -/
theorem blowupChartOverlap_existsUnique_lift {B : Type*} [CommMonoidWithZero B]
    (φ : A →*₀ B) (hu : IsLeftRegular (φ u)) (hS : ∀ a ∈ S, φ u ∣ φ a)
    (huv : Associated (φ u) (φ v)) : ∃! g : R u v →*₀ B, g.comp (base u v) = φ := by
  obtain ⟨g, hg, _⟩ := blowupChart_existsUnique_lift (u : A)
    (Localization.Away.monoidOf (u : A)) S φ hu hS
  have coeff (a : A) : g ((chartMap u) a) = φ a := DFunLike.congr_fun hg a
  obtain ⟨e, he⟩ := huv
  have hratio : g (blowupChartRatio S u v) = ↑e := by
    apply hu
    change φ u * g (blowupChartRatio S u v) = φ u * ↑e
    rw [he]
    simpa only [map_mul, coeff] using congrArg g (blowupChartRatio_spec S u v)
  have units (d : Submonoid.powers (blowupChartRatio S u v)) : IsUnit (g d) := by
    obtain ⟨n, hn⟩ := d.property
    rw [← hn, map_pow, hratio]
    exact e.isUnit.pow n
  let k := (loc u v).lift₀ g units
  have hk : k.comp (base u v) = φ := by
    ext a
    exact (Submonoid.LocalizationMap.lift_eq (loc u v) (g := g.toMonoidHom) units
      ((chartMap u) a)).trans (coeff a)
  exact ⟨k, hk, fun h hh => blowupChartOverlap_hom_ext S u v φ hu hh hk⟩

/-- Interchanging the generators gives an isomorphism of overlap coordinates over A. -/
theorem blowupChartOverlap_exists_equiv :
    ∃ e : R u v ≃* R v u, ∀ a : A, e (base u v a) = base v u a := by
  have transition (i j : S) : ∃ g : R i j →*₀ R j i, g.comp (base i j) = base j i := by
    obtain ⟨hj, hS, hji⟩ := blowupChartOverlap_generators S j i
    have hi : IsLeftRegular (base j i i) := by
      obtain ⟨e, he⟩ := hji
      rw [← he]
      exact hj.mul e.isUnit.isRegular.left
    exact (blowupChartOverlap_existsUnique_lift S i j (B := R j i) (base j i) hi
      (fun a ha => hji.dvd'.trans (hS a ha)) hji.symm).exists
  obtain ⟨g, hg⟩ := transition u v
  obtain ⟨h, hh⟩ := transition v u
  have inverse (i j : S) (p : R i j →*₀ R j i) (q : R j i →*₀ R i j)
      (hp : p.comp (base i j) = base j i) (hq : q.comp (base j i) = base i j) :
      q.comp p = MonoidWithZeroHom.id _ := by
    apply blowupChartOverlap_hom_ext S i j (B := R i j) (base i j)
      (blowupChartOverlap_generators S i j).1
    · change q.comp (p.comp (base i j)) = _
      rw [hp, hq]
    · rfl
  exact ⟨{ g.toMonoidHom with
           invFun := h
           left_inv := DFunLike.congr_fun (inverse u v g h hg hh)
           right_inv := DFunLike.congr_fun (inverse v u h g hh hg) },
    DFunLike.congr_fun hg⟩

end Overlap

section TripleOverlap

variable {A : Type*} [CommMonoidWithZero A] (S : Set A) (u v w : S)

local notation:max "coeff " i:arg => blowupChartCoefficientMap
  (Localization.Away.monoidOf (i : A)) (Subtype.mk (i : A) (Submonoid.mem_powers (i : A))) S
local notation:max "ratio " i:arg j:arg => blowupChartRatio S i j
local notation:max "den " i:arg j:arg k:arg => (ratio i j * ratio i k)

/-- The intersection of the two principal opens in the first chart has the
coordinates obtained by inverting the product of their defining ratios. -/
abbrev blowupChartTripleOverlap := Localization.Away (den u v w)

local notation:max "O " i:arg j:arg k:arg => blowupChartTripleOverlap S i j k
local notation:max "loc₃ " i:arg j:arg k:arg => pointedAwayMap (den i j k)

/-- The coefficient map to a triple intersection in the first chart. -/
noncomputable def blowupChartTripleOverlapMap : A →*₀ O u v w :=
  (pointedAwayHom (den u v w)).comp (coeff u)

local notation "base₃" => blowupChartTripleOverlapMap S

theorem blowupChartTripleOverlap_generators :
    IsLeftRegular (base₃ u v w u) ∧ (∀ a ∈ S, base₃ u v w u ∣ base₃ u v w a) ∧
    Associated (base₃ u v w u) (base₃ u v w v) ∧
    Associated (base₃ u v w u) (base₃ u v w w) := by
  let l := loc₃ u v w
  have hunit := l.map_units ⟨den u v w, Submonoid.mem_powers _⟩
  change IsUnit (l (den u v w)) at hunit
  rw [map_mul] at hunit
  obtain ⟨hv, hw⟩ := (Commute.all _ _).isUnit_mul_iff.mp hunit
  have assoc (i : S) (hi : IsUnit (l (ratio u i))) :
      Associated (base₃ u v w u) (base₃ u v w i) := by
    obtain ⟨e, he⟩ := hi
    refine ⟨e, ?_⟩
    change l ((coeff u) u) * ↑e = l ((coeff u) i)
    rw [he, ← map_mul, blowupChartRatio_spec]
  refine ⟨fun _ _ h => cancellable_in_localization _ l _
    (blowupChart_generator_cancellable _ _ _) _ _ h, ?_, assoc v hv, assoc w hw⟩
  intro a ha
  refine ⟨l (ratio u ⟨a, ha⟩), ?_⟩
  exact ((map_mul l _ _).symm.trans (congrArg l (blowupChartRatio_spec S u ⟨a, ha⟩))).symm

/-- Two maps from triple coordinates over the base coincide when the first
chart generator acts injectively on the target. -/
theorem blowupChartTripleOverlap_hom_ext {B : Type*} [CommMonoidWithZero B]
    (φ : A →*₀ B) (hu : IsLeftRegular (φ u)) {g h : O u v w →*₀ B}
    (hg : g.comp (base₃ u v w) = φ) (hh : h.comp (base₃ u v w) = φ) : g = h := by
  let l := pointedAwayHom (den u v w)
  have he : g.comp l = h.comp l := blowupChart_hom_ext (u : A) _ S φ hu hg hh
  exact PointedMonoidSpectrum.localization_hom_ext (loc₃ u v w) g h (DFunLike.congr_fun he)

/-- Maps for which the first generator is cancellable and divides every
generator lift uniquely when both other generators are its associates. -/
theorem blowupChartTripleOverlap_existsUnique_lift {B : Type*} [CommMonoidWithZero B]
    (φ : A →*₀ B) (hu : IsLeftRegular (φ u)) (hS : ∀ a ∈ S, φ u ∣ φ a)
    (hv : Associated (φ u) (φ v)) (hw : Associated (φ u) (φ w)) :
    ∃! g : O u v w →*₀ B, g.comp (base₃ u v w) = φ := by
  obtain ⟨g, hg, _⟩ :=
    blowupChart_existsUnique_lift (u : A) (Localization.Away.monoidOf (u : A)) S φ hu hS
  have coeff_eq (a : A) : g ((coeff u) a) = φ a := DFunLike.congr_fun hg a
  have unit (i : S) (hi : Associated (φ u) (φ i)) : IsUnit (g (ratio u i)) := by
    obtain ⟨e, he⟩ := hi
    refine ⟨e, Eq.symm (hu ?_)⟩
    change φ u * g (ratio u i) = φ u * ↑e
    rw [he]
    simpa only [map_mul, coeff_eq] using congrArg g (blowupChartRatio_spec S u i)
  let l := loc₃ u v w
  have units (d : Submonoid.powers (den u v w)) : IsUnit (g d) := by
    obtain ⟨n, hn⟩ := d.property
    rw [← hn, map_pow, map_mul]
    exact ((unit v hv).mul (unit w hw)).pow n
  let k := l.lift₀ g units
  have hk : k.comp (base₃ u v w) = φ := by
    ext a
    exact (Submonoid.LocalizationMap.lift_eq l (g := g.toMonoidHom) units
      ((coeff u) a)).trans (coeff_eq a)
  exact ⟨k, hk, fun h hh => blowupChartTripleOverlap_hom_ext S u v w φ hu hh hk⟩

private theorem regular_of_associated {B : Type*} [CommMonoidWithZero B] {a b : B}
    (ha : IsLeftRegular a) (hab : Associated a b) : IsLeftRegular b := by
  obtain ⟨e, he⟩ := hab
  rw [← he]
  exact ha.mul e.isUnit.isRegular.left

private theorem tripleTransition_exists :
    ∃ g : O u v w →*₀ O v w u, g.comp (base₃ u v w) = base₃ v w u :=
  let φ := base₃ v w u
  let h := blowupChartTripleOverlap_generators S v w u
  (blowupChartTripleOverlap_existsUnique_lift S u v w (B := O v w u) φ
    (regular_of_associated h.1 h.2.2.2) (fun a ha => h.2.2.2.dvd'.trans (h.2.1 a ha))
    h.2.2.2.symm (h.2.2.2.symm.trans h.2.2.1)).exists

/-- The cyclic change of chart on the common triple intersection. -/
noncomputable def blowupChartTripleTransition : O u v w →*₀ O v w u :=
  (tripleTransition_exists S u v w).choose

theorem blowupChartTripleTransition_over :
    (blowupChartTripleTransition S u v w).comp (base₃ u v w) = base₃ v w u :=
  (tripleTransition_exists S u v w).choose_spec

/-- Changing charts cyclically three times is the identity on triple coordinates. -/
theorem blowupChartTripleTransition_cocycle :
    (blowupChartTripleTransition S w u v).comp
      ((blowupChartTripleTransition S v w u).comp (blowupChartTripleTransition S u v w)) =
      MonoidWithZeroHom.id (O u v w) := by
  apply blowupChartTripleOverlap_hom_ext S u v w (B := O u v w) (base₃ u v w)
    (blowupChartTripleOverlap_generators S u v w).1
  · change (blowupChartTripleTransition S w u v).comp
      ((blowupChartTripleTransition S v w u).comp
        ((blowupChartTripleTransition S u v w).comp (base₃ u v w))) = _
    rw [blowupChartTripleTransition_over, blowupChartTripleTransition_over,
      blowupChartTripleTransition_over]
  · rfl

end TripleOverlap
namespace PointedMonoidSheafedSpace

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
universe u
variable {X Y Z W : SheafedSpace PointedCommMonCat.{u}}

/-- An open immersion with image the intersection of two opens represents their
fiber product, with either prescribed projection over the ambient space. -/
noncomputable def openIntersectionPullbackIso (f : Y ⟶ X) (g : Z ⟶ X) (h : W ⟶ X)
    [SheafedSpace.IsOpenImmersion f] [SheafedSpace.IsOpenImmersion g]
    [SheafedSpace.IsOpenImmersion h] (p : W ⟶ Y) (q : W ⟶ Z)
    (hp : p ≫ f = h) (hq : q ≫ g = h)
    (hr : Set.range h.hom.base = Set.range f.hom.base ∩ Set.range g.hom.base) :
    W ≅ pullback f g := by
  let k := pullback.fst f g ≫ f
  have containment : Set.range k.hom.base ⊆ Set.range h.hom.base := by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨(pullback.fst f g).hom.base x, rfl⟩, ⟨(pullback.snd f g).hom.base x, ?_⟩⟩
    exact congrArg (fun m : pullback f g ⟶ X => m.hom.base x) pullback.condition.symm
  let l := openImmersionLift h k containment
  have hl : l ≫ h = k := openImmersionLift_fac _ _ _
  let t := pullback.lift p q (hp.trans hq.symm)
  have ht : t ≫ k = h := by
    dsimp only [t, k]
    rw [pullback.lift_fst_assoc, hp]
  refine ⟨t, l, ?_, ?_⟩
  · apply (cancel_mono h).mp
    rw [Category.assoc, hl, ht, Category.id_comp]
  · apply (cancel_mono (pullback.fst f g)).mp
    apply (cancel_mono f).mp
    change (l ≫ t) ≫ pullback.fst f g ≫ f = (𝟙 _ ≫ pullback.fst f g) ≫ f
    simp only [Category.id_comp, Category.assoc]
    exact (congrArg (l ≫ ·) ht).trans hl

end PointedMonoidSheafedSpace



section Atlas

open CategoryTheory CategoryTheory.Limits PointedMonoidSpectrum
universe d
variable {A : Type d} [CommMonoidWithZero A] (S : Set A) (u v w : S)

local notation:max "chart " i:arg => blowupChart (Localization.Away.monoidOf (i : A))
  (Subtype.mk (i : A) (Submonoid.mem_powers _)) S
local notation:max "coeff " i:arg => blowupChartCoefficientMap (Localization.Away.monoidOf (i : A))
  (Subtype.mk (i : A) (Submonoid.mem_powers _)) S
local notation:max "ratio " i:arg j:arg => blowupChartRatio S i j
local notation:max "R " i:arg j:arg => blowupChartOverlap S i j
local notation:max "O " i:arg j:arg k:arg => blowupChartTripleOverlap S i j k
local notation "base₂" => blowupChartOverlapMap S
local notation "base₃" => blowupChartTripleOverlapMap S

/-- The pair transition determined by its coefficient map. -/
noncomputable def blowupChartPairTransition : R u v →*₀ R v u :=
  (blowupChartOverlap_exists_equiv S u v).choose.toMonoidWithZeroHom

theorem blowupChartPairTransition_over :
    (blowupChartPairTransition S u v).comp (base₂ u v) = base₂ v u :=
  MonoidWithZeroHom.ext (blowupChartOverlap_exists_equiv S u v).choose_spec

private theorem pairTransition_self :
    blowupChartPairTransition S u u = MonoidWithZeroHom.id _ :=
  blowupChartOverlap_hom_ext S u u (B := R u u) (base₂ u u)
    (blowupChartOverlap_generators S u u).1 (blowupChartPairTransition_over S u u) rfl

private noncomputable def pairRestriction (i : S)
    (hi : Associated (base₃ u v w u) (base₃ u v w i)) : R u i →*₀ O u v w :=
  let h := blowupChartTripleOverlap_generators S u v w
  (blowupChartOverlap_existsUnique_lift S u i (B := O u v w) (base₃ u v w)
    h.1 h.2.1 hi).exists.choose

private theorem pairRestriction_over (i : S) (hi) :
    (pairRestriction S u v w i hi).comp (base₂ u i) = base₃ u v w :=
  (blowupChartOverlap_existsUnique_lift S u i (B := O u v w) (base₃ u v w)
    (blowupChartTripleOverlap_generators S u v w).1
    (blowupChartTripleOverlap_generators S u v w).2.1 hi).exists.choose_spec

private theorem pairRestriction_localizes (i : S) (hi) :
    (pairRestriction S u v w i hi).comp (pointedAwayHom (ratio u i)) =
      pointedAwayHom (ratio u v * ratio u w) :=
  blowupChart_hom_ext (u : A) (Localization.Away.monoidOf (u : A)) S
    (base₃ u v w) (blowupChartTripleOverlap_generators S u v w).1
    (pairRestriction_over S u v w i hi) rfl

private noncomputable abbrev firstRestriction :=
  pairRestriction S u v w v (blowupChartTripleOverlap_generators S u v w).2.2.1

private noncomputable abbrev secondRestriction :=
  pairRestriction S u v w w (blowupChartTripleOverlap_generators S u v w).2.2.2

/-- The pair transition restricts to the change of coordinates on the triple intersection. -/
theorem blowupChartTripleTransition_restrict :
    (blowupChartTripleTransition S w u v).comp
        ((blowupChartTripleTransition S v w u).comp (secondRestriction S v w u)) =
      (firstRestriction S u v w).comp (blowupChartPairTransition S v u) := by
  let φ := base₃ u v w
  have H := blowupChartTripleOverlap_generators S u v w
  apply blowupChartOverlap_hom_ext S v u (B := O u v w) φ
    (regular_of_associated H.1 H.2.2.1)
  · change (blowupChartTripleTransition S w u v).comp
      ((blowupChartTripleTransition S v w u).comp
        ((secondRestriction S v w u).comp (base₂ v u))) = _
    rw [pairRestriction_over, blowupChartTripleTransition_over, blowupChartTripleTransition_over]
  · change (firstRestriction S u v w).comp
      ((blowupChartPairTransition S v u).comp (base₂ v u)) = _
    rw [blowupChartPairTransition_over, pairRestriction_over]

private noncomputable abbrev chartOpen (i j : S) :=
  affineSheafedSpaceMap (pointedAwayHom (ratio i j))
private noncomputable abbrev tripleOpen (i j k : S) :=
  affineSheafedSpaceMap (pointedAwayHom (ratio i j * ratio i k))

private theorem chartOpen_self_iso : IsIso (chartOpen S u u) := by
  have hratio : ratio u u = 1 := by
    apply blowupChart_generator_cancellable (Localization.Away.monoidOf (u : A))
      ⟨u, Submonoid.mem_powers _⟩ S
    rw [mul_one, blowupChartRatio_spec]
  let f := chartOpen S u u
  have im : Set.range f.hom.base = Set.univ :=
    (principalLocalization_range _ (pointedAwayMap (ratio u u))).trans (by
      rw [hratio]
      exact basicOpen_one)
  let Z := affineSheafedSpace (chart u)
  have H : Set.range ((𝟙 Z : Z ⟶ Z).hom.base) ⊆ Set.range f.hom.base := by
    rw [im]
    exact Set.subset_univ _
  let g := PointedMonoidSheafedSpace.openImmersionLift f (𝟙 Z) H
  have hg : g ≫ f = 𝟙 _ := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  exact ⟨g, (cancel_mono f).mp (by
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp]), hg⟩

private theorem tripleProjection_fac (i : S) (hi) :
    affineSheafedSpaceMap (pairRestriction S u v w i hi) ≫ chartOpen S u i =
      tripleOpen S u v w := by
  rw [← affineSheafedSpaceMap_comp, pairRestriction_localizes]

private theorem tripleOpen_range :
    Set.range (tripleOpen S u v w).hom.base = Set.range (chartOpen S u v).hom.base ∩
      Set.range (chartOpen S u w).hom.base := by
  change Set.range (spectrumContinuousMap _) = Set.range (spectrumContinuousMap _) ∩
    Set.range (spectrumContinuousMap _)
  rw [principalLocalization_range _ (pointedAwayMap (ratio u v * ratio u w)),
    principalLocalization_range _ (pointedAwayMap (ratio u v)),
    principalLocalization_range _ (pointedAwayMap (ratio u w)), basicOpen_mul]

/-- The triple coordinate spectrum is the fiber product of the two overlap
opens over their common chart, as a pointed-monoid sheafed space. -/
noncomputable def blowupChartTriplePullbackIso :
    affineSheafedSpace (O u v w) ≅ pullback (chartOpen S u v) (chartOpen S u w) :=
  PointedMonoidSheafedSpace.openIntersectionPullbackIso _ _ (tripleOpen S u v w)
    (affineSheafedSpaceMap (firstRestriction S u v w))
    (affineSheafedSpaceMap (secondRestriction S u v w))
    (tripleProjection_fac S u v w v _) (tripleProjection_fac S u v w w _)
    (tripleOpen_range S u v w)

private noncomputable abbrev geoCycle (i j k : S) :=
  (blowupChartTripleTransition S k i j).comp (blowupChartTripleTransition S j k i)

private theorem geoCycle_over (i j k : S) :
    (geoCycle S i j k).comp (base₃ j k i) = base₃ i j k := by
  rw [geoCycle, MonoidWithZeroHom.comp_assoc, blowupChartTripleTransition_over,
    blowupChartTripleTransition_over]

private theorem geoCycle_cocycle :
    (geoCycle S u v w).comp ((geoCycle S v w u).comp (geoCycle S w u v)) =
      MonoidWithZeroHom.id (O u v w) := by
  apply blowupChartTripleOverlap_hom_ext S u v w (B := O u v w) (base₃ u v w)
    (blowupChartTripleOverlap_generators S u v w).1
  · simp only [geoCycle, MonoidWithZeroHom.comp_assoc, blowupChartTripleTransition_over]
  · rfl

private noncomputable abbrev tripleChange (i j k : S) :=
  (blowupChartTriplePullbackIso S i j k).inv ≫ affineSheafedSpaceMap (geoCycle S i j k) ≫
    (blowupChartTriplePullbackIso S j k i).hom

private theorem tripleChange_fac :
    tripleChange S u v w ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ affineSheafedSpaceMap (blowupChartPairTransition S v u) := by
  apply (cancel_epi (blowupChartTriplePullbackIso S u v w).hom).mp
  simp only [tripleChange, Iso.hom_inv_id_assoc, Category.assoc]
  rw [← Category.assoc (blowupChartTriplePullbackIso S u v w).hom]
  change affineSheafedSpaceMap (geoCycle S u v w) ≫
      pullback.lift _ _ _ ≫ pullback.snd _ _ =
    (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
  rw [pullback.lift_snd, pullback.lift_fst, ← affineSheafedSpaceMap_comp,
    ← affineSheafedSpaceMap_comp]
  exact congrArg affineSheafedSpaceMap (blowupChartTripleTransition_restrict S u v w)

private theorem tripleChange_cocycle :
    tripleChange S u v w ≫ tripleChange S v w u ≫ tripleChange S w u v = 𝟙 _ := by
  apply (cancel_epi (blowupChartTriplePullbackIso S u v w).hom).mp
  simp only [tripleChange, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← Category.assoc (affineSheafedSpaceMap (geoCycle S v w u)),
    ← affineSheafedSpaceMap_comp, ← Category.assoc,
    ← affineSheafedSpaceMap_comp, geoCycle_cocycle,
    affineSheafedSpaceMap_id, Category.id_comp]

/-- The standard fraction charts and the specified pairwise principal opens
form sheafed-space gluing data over an affine pointed monoid base. -/
noncomputable def blowupChartGlueData :
    AlgebraicGeometry.SheafedSpace.GlueData PointedCommMonCat.{d} where
  J := S
  U i := affineSheafedSpace (chart i)
  V ij := affineSheafedSpace (R ij.1 ij.2)
  f := chartOpen S
  f_id := chartOpen_self_iso S
  t i j := affineSheafedSpaceMap (blowupChartPairTransition S j i)
  t_id i := by rw [pairTransition_self, affineSheafedSpaceMap_id]
  t' := tripleChange S
  t_fac := tripleChange_fac S
  cocycle := tripleChange_cocycle S
  f_open i j := principalLocalization_isOpenImmersion _ (pointedAwayMap (ratio i j))

/-- The pointed monoid scheme obtained by gluing the standard blowup charts. -/
noncomputable def affineBaseBlowup : PointedMonoidScheme.{d} :=
  PointedMonoidScheme.glue (blowupChartGlueData S)
    (fun (i : S) => PointedMonoidScheme.affine (chart i))
    (fun _ => Iso.refl _)

/-- The inclusion of a standard affine chart in the glued scheme. -/
noncomputable def affineBaseBlowupChart :
    PointedMonoidScheme.affine (chart u) ⟶ affineBaseBlowup S :=
  PointedMonoidScheme.glueι (blowupChartGlueData S)
    (fun (i : S) => PointedMonoidScheme.affine (chart i))
    (fun _ => Iso.refl _) u

instance affineBaseBlowupChart_isOpenImmersion :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineBaseBlowupChart S u).val :=
  PointedMonoidScheme.glueι_isOpenImmersion _ _ _ _

theorem affineBaseBlowupChart_cover (x : (affineBaseBlowup S).toSheafedSpace) :
    ∃ (i : S) (y : PointedMonoidSpectrum (chart i)),
      (affineBaseBlowupChart S i).val.hom.base y = x :=
  PointedMonoidScheme.glueι_jointly_surjective (blowupChartGlueData S)
    (fun (i : S) => PointedMonoidScheme.affine (chart i)) (fun _ => Iso.refl _) x

private theorem chartMap_compatible (i j : S) :
    chartOpen S i j ≫ affineSheafedSpaceMap (coeff i) =
      affineSheafedSpaceMap (blowupChartPairTransition S j i) ≫ chartOpen S j i ≫
        affineSheafedSpaceMap (coeff j) := by
  simp only [chartOpen, ← affineSheafedSpaceMap_comp]
  exact congrArg affineSheafedSpaceMap (blowupChartPairTransition_over S j i).symm

/-- The structure morphism obtained by descending the chart coefficient maps. -/
noncomputable def affineBaseBlowupMap : affineBaseBlowup S ⟶ PointedMonoidScheme.affine A :=
  PointedMonoidScheme.glueDesc (blowupChartGlueData S)
    (fun (i : S) => PointedMonoidScheme.affine (chart i))
    (fun _ => Iso.refl _) _ (fun (i : S) => PointedMonoidScheme.affineMap (coeff i))
    (fun (i j : S) => by
      change chartOpen S i j ≫ 𝟙 _ ≫ affineSheafedSpaceMap (coeff i) =
        affineSheafedSpaceMap (blowupChartPairTransition S j i) ≫ chartOpen S j i ≫
          𝟙 _ ≫ affineSheafedSpaceMap (coeff j)
      simpa only [Category.id_comp] using chartMap_compatible S i j)

theorem affineBaseBlowupChart_over :
    affineBaseBlowupChart S u ≫ affineBaseBlowupMap S = PointedMonoidScheme.affineMap (coeff u) :=
  PointedMonoidScheme.glueι_glueDesc _ _ _ _ _ _ _

open PointedMonoidScheme

private theorem affineMap_comp_eq {B C : Type d} [CommMonoidWithZero B] [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) : affineMap (g.comp f) = affineMap g ≫ affineMap f :=
  Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- Gluing identifies the two maps from each pairwise intersection into the blowup. -/
theorem affineBaseBlowup_overlap :
    affineMap (pointedAwayHom (ratio u v)) ≫ affineBaseBlowupChart S u =
      affineMap (blowupChartPairTransition S v u) ≫ affineMap (pointedAwayHom (ratio v u)) ≫
        affineBaseBlowupChart S v := by
  apply Subtype.ext
  let D := (blowupChartGlueData S).toGlueData
  change D.f u v ≫ 𝟙 (D.U u) ≫ D.ι u = D.t u v ≫ D.f v u ≫ 𝟙 (D.U v) ≫ D.ι v
  simpa only [Category.id_comp] using (D.glue_condition u v).symm

/-- Lifts to two standard charts define the same morphism to the glued scheme
when the two generators generate the same cancellable ideal in the test monoid. -/
theorem affineBaseBlowup_chartLift_eq {B : Type d} [CommMonoidWithZero B] (φ : A →*₀ B)
    (hu : IsLeftRegular (φ u)) (hS : ∀ a ∈ S, φ u ∣ φ a) (huv : Associated (φ u) (φ v))
    (g : chart u →*₀ B) (h : chart v →*₀ B) (hg : g.comp (coeff u) = φ)
    (hh : h.comp (coeff v) = φ) :
    affineMap g ≫ affineBaseBlowupChart S u = affineMap h ≫ affineBaseBlowupChart S v := by
  obtain ⟨l, hl⟩ := (blowupChartOverlap_existsUnique_lift S u v φ hu hS huv).exists
  have e₁ : l.comp (pointedAwayHom (ratio u v)) = g :=
    blowupChart_hom_ext (u : A) _ S φ hu hl hg
  have e₂ : (l.comp (blowupChartPairTransition S v u)).comp (pointedAwayHom (ratio v u)) = h := by
    apply blowupChart_hom_ext (v : A) _ S φ (regular_of_associated hu huv) _ hh
    change l.comp ((blowupChartPairTransition S v u).comp (base₂ v u)) = φ
    rw [blowupChartPairTransition_over, hl]
  rw [← e₁, ← e₂, affineMap_comp_eq, affineMap_comp_eq, affineMap_comp_eq, Category.assoc,
    Category.assoc, affineBaseBlowup_overlap, Category.assoc]

/-- If a chosen generator is a unit, the structure morphism of the glued
blowup is an isomorphism of pointed monoid schemes. -/
theorem affineBaseBlowupMap_isIso_of_unit (hu : IsUnit (u : A)) :
    IsIso (affineBaseBlowupMap S) := by
  obtain ⟨g, hg⟩ := (blowupChart_existsUnique_lift (u : A) (Localization.Away.monoidOf (u : A))
    S (MonoidWithZeroHom.id A) hu.isRegular.left (fun _ _ => hu.dvd)).exists
  let l := affineMap g ≫ affineBaseBlowupChart S u
  have hl : l ≫ affineBaseBlowupMap S = 𝟙 _ := by
    change (affineMap g ≫ affineBaseBlowupChart S u) ≫ _ = _
    rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq, hg]
    exact Subtype.ext affineSheafedSpaceMap_id
  refine ⟨l, ?_, hl⟩
  apply PointedMonoidScheme.glue_hom_ext (blowupChartGlueData S)
    (fun (i : S) => affine (chart i)) (fun _ => Iso.refl _) _ _
  intro i
  change S at i
  change affineBaseBlowupChart S i ≫ affineBaseBlowupMap S ≫ l = affineBaseBlowupChart S i ≫ 𝟙 _
  let φ := coeff i
  have hi : IsLeftRegular (φ i) := fun _ _ h => blowupChart_generator_cancellable _ _ _ _ _ h
  have hS (a : A) (ha : a ∈ S) : φ i ∣ φ a :=
    ⟨ratio i ⟨a, ha⟩, (blowupChartRatio_spec S i ⟨a, ha⟩).symm⟩
  have hunit := hu.map φ
  have hiunit := isUnit_iff_dvd_one.mpr ((hS u u.property).trans (isUnit_iff_dvd_one.mp hunit))
  have hua := (associated_one_iff_isUnit.mpr hunit).trans
    (associated_one_iff_isUnit.mpr hiunit).symm
  have eq := affineBaseBlowup_chartLift_eq S u i φ hunit.isRegular.left
    (fun _ _ => hunit.dvd) hua (φ.comp g) (MonoidWithZeroHom.id _) (by
      change φ.comp (g.comp (coeff u)) = φ
      rw [hg]; rfl) rfl
  rw [← Category.assoc, affineBaseBlowupChart_over, Category.comp_id]
  change affineMap φ ≫ affineMap g ≫ _ = _
  rw [← Category.assoc, ← affineMap_comp_eq, eq]
  have hid : affineMap (MonoidWithZeroHom.id (chart i)) = 𝟙 _ :=
    Subtype.ext affineSheafedSpaceMap_id
  rw [hid, Category.id_comp]

/-- Over a nonzero test affine, every map to the glued scheme lands in a
single chart. An open neighborhood of the maximal prime is the entire affine. -/
private theorem affineBaseBlowup_factors_chart {B : Type d} [CommMonoidWithZero B] [Nontrivial B]
    (f : affine B ⟶ affineBaseBlowup S) :
    ∃ (i : S) (g : chart i →*₀ B), affineMap g ≫ affineBaseBlowupChart S i = f := by
  obtain ⟨i, y, hy⟩ := affineBaseBlowupChart_cover S (f.val.hom.base maximalPoint)
  let j := (affineBaseBlowupChart S i).val
  have hj := (affineBaseBlowupChart_isOpenImmersion S i).base_open
  have hU := open_eq_univ_of_mem_maximalPoint (f.val.hom.base ⁻¹' Set.range j.hom.base)
    (hj.isOpen_range.preimage f.val.hom.base.hom.continuous) (show _ from ⟨y, hy⟩)
  have im : Set.range f.val.hom.base ⊆ Set.range j.hom.base := by
    rintro _ ⟨x, rfl⟩
    exact (Set.eq_univ_iff_forall.mp hU) x
  let l := PointedMonoidSheafedSpace.openImmersionLift j f.val im
  have hl : l ≫ j = f.val := PointedMonoidSheafedSpace.openImmersionLift_fac j f.val im
  have hlocal := PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion l j (hl ▸ f.property)
  refine ⟨i, coordinateMap l, Subtype.ext ?_⟩
  change affineSheafedSpaceMap (coordinateMap l) ≫ j = f.val
  rw [affineSheafedSpaceMap_coordinateMap l hlocal]
  exact hl

private theorem associated_of_regular_dvd_dvd {B : Type*} [CommMonoidWithZero B] {a b : B}
    (ha : IsLeftRegular a) (hab : a ∣ b) (hba : b ∣ a) : Associated a b := by
  obtain ⟨c, hc⟩ := hab
  obtain ⟨d, hd⟩ := hba
  have hcd : c * d = 1 := ha (show a * (c * d) = a * 1 by rw [← mul_assoc, ← hc, ← hd, mul_one])
  exact ⟨⟨c, d, hcd, (mul_comm d c).trans hcd⟩, hc.symm⟩

/-- The universal property of the glued scheme for affine tests with a
cancellable distinguished generator, including the empty test spectrum. -/
theorem affineBaseBlowup_existsUnique_lift {B : Type d} [CommMonoidWithZero B] (φ : A →*₀ B)
    (hu : IsLeftRegular (φ u)) (hS : ∀ a ∈ S, φ u ∣ φ a) :
    ∃! l : affine B ⟶ affineBaseBlowup S, l ≫ affineBaseBlowupMap S = affineMap φ := by
  obtain ⟨g, hg⟩ := (blowupChart_existsUnique_lift (u : A) (Localization.Away.monoidOf (u : A))
    S φ hu hS).exists
  refine ⟨affineMap g ≫ affineBaseBlowupChart S u, ?_, ?_⟩
  · change (affineMap g ≫ affineBaseBlowupChart S u) ≫ _ = _
    rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq, hg]
  intro l hl
  change l ≫ affineBaseBlowupMap S = affineMap φ at hl
  cases subsingleton_or_nontrivial B with
  | inl h => exact emptyAffine_hom_ext l _
  | inr h =>
    obtain ⟨j, k, rfl⟩ := affineBaseBlowup_factors_chart S l
    rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq] at hl
    have hk : k.comp (coeff j) = φ := affineSheafedSpaceMap_injective (congrArg Subtype.val hl)
    have coeff_eq (a : A) : k ((coeff j) a) = φ a := DFunLike.congr_fun hk a
    have hju : φ j ∣ φ u := by
      refine ⟨k (ratio j u), ?_⟩
      simpa only [map_mul, coeff_eq] using (congrArg k (blowupChartRatio_spec S j u)).symm
    exact (affineBaseBlowup_chartLift_eq S u j φ hu hS
      (associated_of_regular_dvd_dvd hu (hS j j.property) hju) g k hg hk).symm

/-- If the extended ideal on the affine test is generated by any cancellable
element, a generator of the original family gives the unique global lift. -/
theorem affineBaseBlowup_existsUnique_lift_of_principal {B : Type d} [CommMonoidWithZero B]
    (φ : A →*₀ B) (b : B) (hb : IsLeftRegular b)
    (hI : SemigroupIdeal.closure (φ '' S) = SemigroupIdeal.closure {b}) :
    ∃! l : affine B ⟶ affineBaseBlowup S, l ≫ affineBaseBlowupMap S = affineMap φ := by
  let v : S → A := Subtype.val
  have he : Set.range (φ ∘ v) = φ '' S := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩
  obtain ⟨i, hi, heq⟩ := blowup_exists_cancellable_generator (φ ∘ v) b (fun _ _ h => hb h)
    (he ▸ hI.symm ▸ SemigroupIdeal.subset_closure (Set.mem_singleton b)) (by
      intro j
      have hj : φ (v j) ∈ SemigroupIdeal.closure {b} :=
        hI ▸ SemigroupIdeal.subset_closure ⟨v j, j.property, rfl⟩
      obtain ⟨c, _, rfl : _ = b, hc⟩ := SemigroupIdeal.mem_closure''.mp hj
      exact ⟨c, (mul_comm _ _).trans hc⟩)
  apply affineBaseBlowup_existsUnique_lift S i φ (fun _ _ h => hi _ _ h)
  intro a ha
  have hmem : φ a ∈ SemigroupIdeal.closure {(φ ∘ v) i} :=
    heq.symm ▸ hI ▸ SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩
  obtain ⟨c, _, rfl : _ = (φ ∘ v) i, hc⟩ := SemigroupIdeal.mem_closure''.mp hmem
  exact ⟨c, hc.symm.trans (mul_comm _ _)⟩

/-- The distinguished principal open of a chart maps into the glued blowup
with coordinates given by localization of the base at that same generator. -/
noncomputable def affineBaseBlowupPrincipalSection :
    affine (Localization.Away (u : A)) ⟶ affineBaseBlowup S :=
  affineMap (MonoidWithZeroHom.ofClass
    (blowupChartLocalizationMap (u : A) (pointedAwayMap (u : A)) S)) ≫ affineBaseBlowupChart S u

theorem affineBaseBlowupPrincipalSection_over :
    affineBaseBlowupPrincipalSection S u ≫ affineBaseBlowupMap S =
      affineMap (pointedAwayHom (u : A)) := by
  unfold affineBaseBlowupPrincipalSection
  rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq]
  rfl

instance affineBaseBlowupPrincipalSection_isOpenImmersion :
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineBaseBlowupPrincipalSection S u).val := by
  let l := blowupChartLocalizationMap (u : A) (pointedAwayMap (u : A)) S
  exact @AlgebraicGeometry.SheafedSpace.IsOpenImmersion.comp PointedCommMonCat _
    _ _ _ _ _ (principalLocalization_isOpenImmersion _ l)
    (affineBaseBlowupChart_isOpenImmersion S u)

/-- The open section has image the full inverse image of D(u) in the glued
scheme, including points initially presented in any other chart. -/
theorem affineBaseBlowupPrincipalSection_range :
    Set.range (affineBaseBlowupPrincipalSection S u).val.hom.base =
      (affineBaseBlowupMap S).val.hom.base ⁻¹' basicOpen (u : A) := by
  let j := affineBaseBlowupPrincipalSection S u
  let p := affineBaseBlowupMap S
  let t := pointedAwayHom (u : A)
  have over (q : PointedMonoidSpectrum (Localization.Away (u : A))) :
      p.val.hom.base (j.val.hom.base q) = (spectrumContinuousMap t) q :=
    congrArg (fun m : affine (Localization.Away (u : A)) ⟶ affine A => m.val.hom.base q)
      (affineBaseBlowupPrincipalSection_over S u)
  apply Set.Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    change p.val.hom.base (j.val.hom.base q) ∈ basicOpen (u : A)
    exact (congrArg (fun z => z ∈ basicOpen (u : A)) (over q)).mpr
      (principalLocalizationHomeomorph (u : A) (pointedAwayMap (u : A)) q).property
  intro x hx
  obtain ⟨i, y, rfl⟩ := affineBaseBlowupChart_cover S x
  let a := (coeff i) u
  let l := pointedAwayHom a
  let φ := l.comp (coeff i)
  have hy : y ∈ basicOpen a := by
    have eq := congrArg (fun m : affine (chart i) ⟶ affine A => m.val.hom.base y)
      (affineBaseBlowupChart_over S i)
    change p.val.hom.base ((affineBaseBlowupChart S i).val.hom.base y) ∈ basicOpen (u : A) at hx
    exact (congrArg (fun z => z ∈ basicOpen (u : A)) eq).mp hx
  let z := (principalLocalizationHomeomorph a (pointedAwayMap a)).symm ⟨y, hy⟩
  have hz : (affineMap l).val.hom.base z = y := congrArg Subtype.val
    ((principalLocalizationHomeomorph a (pointedAwayMap a)).apply_symm_apply ⟨y, hy⟩)
  have units (c : Submonoid.powers (u : A)) : IsUnit (φ c) := by
    obtain ⟨n, hn⟩ := c.property
    rw [← hn, map_pow]
    exact ((pointedAwayMap a).map_units ⟨a, Submonoid.mem_powers _⟩).pow n
  let k := (pointedAwayMap (u : A)).lift₀ φ units
  have hk : k.comp t = φ := MonoidWithZeroHom.ext
    (Submonoid.LocalizationMap.lift_eq (pointedAwayMap (u : A)) (g := φ.toMonoidHom) units)
  have hu : IsUnit (φ u) := units ⟨u, Submonoid.mem_powers _⟩
  have eq : affineMap k ≫ j = affineMap l ≫ affineBaseBlowupChart S i := by
    apply (affineBaseBlowup_existsUnique_lift S u φ hu.isRegular.left (fun _ _ => hu.dvd)).unique
    · change (affineMap k ≫ affineBaseBlowupPrincipalSection S u) ≫ affineBaseBlowupMap S = _
      rw [Category.assoc, affineBaseBlowupPrincipalSection_over, ← affineMap_comp_eq]
      exact congrArg affineMap hk
    · rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq]
  refine ⟨(affineMap k).val.hom.base z, ?_⟩
  exact (congrArg (fun m : affine (Localization.Away a) ⟶ affineBaseBlowup S =>
    m.val.hom.base z) eq).trans (congrArg (affineBaseBlowupChart S i).val.hom.base hz)

/-- Base change to D(u) recovers D(u), as a pullback in the category of
pointed monoid schemes with local morphisms. -/
theorem affineBaseBlowup_isPullback_principal :
    IsPullback (affineBaseBlowupPrincipalSection S u) (𝟙 _)
      (affineBaseBlowupMap S) (affineMap (pointedAwayHom (u : A))) := by
  let j := affineBaseBlowupPrincipalSection S u
  let p := affineBaseBlowupMap S
  let i := affineMap (pointedAwayHom (u : A))
  have hj : j ≫ p = i := affineBaseBlowupPrincipalSection_over S u
  have comm : CommSq j (𝟙 _) p i := ⟨by rw [Category.id_comp]; exact hj⟩
  apply IsPullback.of_isLimit' comm
  apply PullbackCone.isLimitAux'
  intro c
  have hpre : Set.range c.fst.val.hom.base ⊆ Set.range j.val.hom.base := by
    rw [affineBaseBlowupPrincipalSection_range]
    rintro _ ⟨x, rfl⟩
    have h := congrArg (fun m : c.pt ⟶ affine A => m.val.hom.base x) c.condition
    change p.val.hom.base (c.fst.val.hom.base x) ∈ basicOpen (u : A)
    exact h ▸ (principalLocalizationHomeomorph (u : A) (pointedAwayMap (u : A))
      (c.snd.val.hom.base x)).property
  let l := PointedMonoidSheafedSpace.openImmersionLift j.val c.fst.val hpre
  have hl : l ≫ j.val = c.fst.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  let g : c.pt ⟶ affine (Localization.Away (u : A)) := ⟨l,
    PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion l j.val (hl ▸ c.fst.property)⟩
  have hg : g ≫ j = c.fst := Subtype.ext hl
  have hs : g = c.snd := by
    have eq : g ≫ i = c.snd ≫ i := calc
      g ≫ i = g ≫ j ≫ p := congrArg (g ≫ ·) hj.symm
      _ = (g ≫ j) ≫ p := (Category.assoc _ _ _).symm
      _ = c.fst ≫ p := congrArg (· ≫ p) hg
      _ = c.snd ≫ i := c.condition
    have : AlgebraicGeometry.SheafedSpace.IsOpenImmersion i.val :=
      principalLocalization_isOpenImmersion _ (pointedAwayMap (u : A))
    apply Subtype.ext
    exact (cancel_mono i.val).mp (congrArg Subtype.val eq)
  refine ⟨g, hg, ?_, ?_⟩
  · change g ≫ 𝟙 _ = _
    rwa [Category.comp_id]
  · intro m _ hm
    change m ≫ 𝟙 _ = c.snd at hm
    rw [Category.comp_id] at hm
    exact hm.trans hs.symm

/-- Coefficients and the single-denominator ratios generate the coordinate monoid. -/
theorem blowupChart_generators :
    Submonoid.closure (Set.range (coeff u) ∪ Set.range (blowupChartRatio S u)) = ⊤ := by
  let C := blowupChart (pointedAwayMap (u : A)) ⟨u, Submonoid.mem_powers _⟩ S
  let P := Submonoid.closure (Set.range (coeff u) ∪ Set.range (blowupChartRatio S u))
  have H : C ≤ P.map C.subtype := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨(coeff u) a, Submonoid.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    · exact ⟨ratio u ⟨a, ha⟩, Submonoid.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨b, hb, he⟩ := H x.property
  exact (Subtype.ext he : b = x) ▸ hb

theorem blowupChartCoefficientMap_finiteType (hS : S.Finite) : MonoidFiniteType (coeff u) := by
  classical
  let := hS.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, blowupChartRatio S u ∘ e.symm, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, blowupChart_generators]

private theorem isCompact_basicOpen {B : Type d} [CommMonoidWithZero B] (b : B) :
    IsCompact (basicOpen b) := by
  let f := pointedAwayMap b
  rw [← principalLocalization_range b f, ← Set.image_univ]
  exact PointedMonoidScheme.affineSpectrum_isCompact.image
    (spectrumContinuousMap (pointedAwayHom b)).hom.continuous

/-- In each standard chart the preimage of D(a) has coordinates given by
localizing the chart at the coefficient a. A finite set of charts therefore
gives a quasi-compact preimage even when a is not a generator of the ideal. -/
theorem affineBaseBlowup_isCompact_preimage_basicOpen (hS : S.Finite) (a : A) :
    IsCompact ((affineBaseBlowupMap S).val.hom.base ⁻¹' basicOpen a) := by
  let p := affineBaseBlowupMap S
  let U (i : S) := (affineBaseBlowupChart S i).val.hom.base '' basicOpen ((coeff i) a)
  have eq (i : S) (y : PointedMonoidSpectrum (chart i)) :
      (p.val.hom.base ((affineBaseBlowupChart S i).val.hom.base y) ∈ basicOpen a) ↔
        y ∈ basicOpen ((coeff i) a) := by
    have h := congrArg (fun m : affine (chart i) ⟶ affine A => m.val.hom.base y)
      (affineBaseBlowupChart_over S i)
    exact Iff.of_eq (congrArg (fun z => z ∈ basicOpen a) h)
  have hcov : p.val.hom.base ⁻¹' basicOpen a = ⋃ i, U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := affineBaseBlowupChart_cover S x
      exact Set.mem_iUnion.mpr ⟨i, y, (eq i y).mp hx, rfl⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact (eq i y).mpr hy
  have := hS.fintype
  rw [hcov]
  exact isCompact_iUnion (fun i => (isCompact_basicOpen ((coeff i) a)).image
    (affineBaseBlowupChart S i).val.hom.base.hom.continuous)

/-- For a finite set of generators the inverse image of every quasi-compact
open in the base is quasi-compact. Together with finite generation of the
chart coefficient maps, this supplies the finite-type assertions over an affine base. -/
theorem affineBaseBlowup_isCompact_preimage_of_isOpen (hS : S.Finite)
    (U : Set (PointedMonoidSpectrum A)) (hU : IsOpen U) (hc : IsCompact U) :
    IsCompact ((affineBaseBlowupMap S).val.hom.base ⁻¹' U) := by
  classical
  have basis (x : U) : ∃ a : A, x.val ∈ basicOpen a ∧ basicOpen a ⊆ U := by
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
      principalOpen_basis.exists_subset_of_mem_open x.property hU
    exact ⟨a, ha, hsub⟩
  choose a hmem hsub using basis
  have hcov : U ⊆ ⋃ x, basicOpen (a x) := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ (fun x => isOpen_basicOpen (a x)) hcov
  have he : U = ⋃ x ∈ t, basicOpen (a x) :=
    ht.antisymm (Set.iUnion_subset (fun x => Set.iUnion_subset (fun _ => hsub x)))
  let p := (affineBaseBlowupMap S).val.hom.base
  have hpre : p ⁻¹' U = ⋃ x ∈ t, p ⁻¹' basicOpen (a x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hz)
      obtain ⟨hxt, hxz⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxt, hxz⟩⟩
    · intro hz
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_, hxz⟩ := Set.mem_iUnion.mp hx
      exact hsub x hxz
  rw [hpre]
  exact t.isCompact_biUnion (fun x _ => affineBaseBlowup_isCompact_preimage_basicOpen S hS (a x))

/-- Changing the denominator rewrites every ratio by the transition unit. -/
theorem blowupChartOverlap_ratio_change (a : S) :
    (pointedAwayHom (ratio u v)) (ratio u v) *
        (blowupChartPairTransition S v u) ((pointedAwayHom (ratio v u)) (ratio v a)) =
      (pointedAwayHom (ratio u v)) (ratio u a) := by
  let l := pointedAwayHom (ratio u v)
  let g := (blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u))
  have coeff_eq (b : A) : g ((coeff v) b) = base₂ u v b :=
    DFunLike.congr_fun (blowupChartPairTransition_over S v u) b
  have eq (b : S) : base₂ u v u * l (ratio u b) = base₂ u v b :=
    (map_mul l _ _).symm.trans (congrArg l (blowupChartRatio_spec S u b))
  have hv : base₂ u v v * g (ratio v a) = base₂ u v a := by
    simpa only [map_mul, coeff_eq] using congrArg g (blowupChartRatio_spec S v a)
  apply (blowupChartOverlap_generators S u v).1
  change base₂ u v u * (l (ratio u v) * g (ratio v a)) = base₂ u v u * l (ratio u a)
  rw [← mul_assoc, eq, eq, hv]

/-- On a pair of standard charts the coordinate map of the relative diagonal
takes the two chart monoids into their common localization. -/
noncomputable def blowupChartDiagonalMap : pointedPushout (coeff u) (coeff v) →*₀ R u v :=
  pointedPushoutDesc _ _ (pointedAwayHom (ratio u v))
    ((blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u)))
    (blowupChartPairTransition_over S v u).symm

/-- The coordinate map of the relative diagonal on two standard blowup charts
is surjective. The inverse of the localized ratio comes from the other chart. -/
theorem blowupChartDiagonalMap_surjective : Function.Surjective (blowupChartDiagonalMap S u v) := by
  let l := pointedAwayHom (ratio u v)
  let k := (blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u))
  let d := blowupChartDiagonalMap S u v
  let i := pointedPushoutInl (coeff u) (coeff v)
  let j := pointedPushoutInr (coeff u) (coeff v)
  have hi : d.comp i = l := pointedPushoutDesc_inl _ _ _ _ _
  have hj : d.comp j = k := pointedPushoutDesc_inr _ _ _ _ _
  have self : ratio u u = 1 := by
    apply blowupChart_generator_cancellable (pointedAwayMap (u : A)) ⟨u, Submonoid.mem_powers _⟩ S
    rw [mul_one, blowupChartRatio_spec]
  have hk : l (ratio u v) * k (ratio v u) = 1 :=
    (blowupChartOverlap_ratio_change S u v u).trans ((congrArg l self).trans (map_one l))
  intro z
  obtain ⟨⟨a, t⟩, ht⟩ := (pointedAwayMap (ratio u v)).surj z
  obtain ⟨n, hn⟩ := t.property
  change z * l t.val = l a at ht
  rw [← hn, map_pow] at ht
  refine ⟨i a * j (ratio v u) ^ n, ?_⟩
  change d (i a * j (ratio v u) ^ n) = z
  have ha : d (i a) = l a := DFunLike.congr_fun hi a
  have hr : d (j (ratio v u)) = k (ratio v u) := DFunLike.congr_fun hj (ratio v u)
  rw [map_mul, map_pow, ha, hr, ← ht, mul_assoc, ← mul_pow, hk, one_pow, mul_one]

section Valuation

variable {V K : Type d} [CommMonoidWithZero V] [CommGroupWithZero K]
    (e : V →*₀ K)

/-- Among finitely many values, one can choose a nonzero denominator dividing
all the values with quotient in the valuation monoid if one initial value is nonzero. -/
private theorem exists_valuation_denominator {ι : Type*} (x : ι → K) (i₀ : ι) (h₀ : x i₀ ≠ 0)
    (hV : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e)
    {T : Set ι} (hT : T.Finite) :
    ∃ j : ι, x j ≠ 0 ∧ ∀ i ∈ T, ∃ c : V, x j * e c = x i := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨i₀, h₀, fun _ hi => hi.elim⟩
  | @insert k _ _ _ ih =>
    obtain ⟨j, hj, hdiv⟩ := ih
    by_cases hk : x k = 0
    · exact ⟨j, hj, fun i hi => (Set.mem_insert_iff.mp hi).elim
        (fun h => ⟨0, by rw [h, hk, map_zero, mul_zero]⟩) (hdiv i)⟩
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hV (x k / x j) (div_ne_zero hk hj)
    · have hck : x j * e c = x k := by rw [hc, mul_comm, div_mul_cancel₀ _ hj]
      exact ⟨j, hj, fun i hi => (Set.mem_insert_iff.mp hi).elim
        (fun h => h ▸ ⟨c, hck⟩) (hdiv i)⟩
    · have hcj : x k * e c = x j := by rw [hc, inv_div, mul_comm, div_mul_cancel₀ _ hk]
      refine ⟨k, hk, ?_⟩
      intro i hi
      obtain rfl | hi := Set.mem_insert_iff.mp hi
      · exact ⟨1, by rw [map_one, mul_one]⟩
      · obtain ⟨b, hb⟩ := hdiv i hi
        exact ⟨c * b, by rw [map_mul, ← mul_assoc, hcj, hb]⟩

private theorem chart_valuation_extension (hS : S.Finite) (he : Function.Injective e)
    (hV : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e)
    (φ : A →*₀ V) (k : chart u →*₀ K) (hk : k.comp (coeff u) = e.comp φ) :
    ∃ (v : S) (g : chart v →*₀ V), g.comp (coeff v) = φ ∧
      affineMap e ≫ affineMap g ≫ affineBaseBlowupChart S v =
        affineMap k ≫ affineBaseBlowupChart S u := by
  let x (i : S) := k (ratio u i)
  have hself : ratio u u = 1 := by
    apply blowupChart_generator_cancellable (pointedAwayMap (u : A)) ⟨u, Submonoid.mem_powers _⟩ S
    rw [mul_one, blowupChartRatio_spec]
  have hxu : x u ≠ 0 := by simpa only [x, hself, map_one] using (one_ne_zero : (1 : K) ≠ 0)
  let := hS.fintype
  obtain ⟨v, hv, hall⟩ := exists_valuation_denominator e x u hxu hV
    (Set.finite_univ : (Set.univ : Set S).Finite)
  have H (c : Submonoid.powers (ratio u v)) : IsUnit (k c) := by
    obtain ⟨n, hn⟩ := c.property
    rw [← hn, map_pow]
    exact hv.isUnit.pow n
  let l := (pointedAwayMap (ratio u v)).lift₀ k H
  have hl (a : chart u) : l ((pointedAwayHom (ratio u v)) a) = k a :=
    Submonoid.LocalizationMap.lift_eq _ (g := k.toMonoidHom) H a
  let q := (l.comp (blowupChartPairTransition S v u)).comp (pointedAwayHom (ratio v u))
  have hcoeff : q.comp (coeff v) = e.comp φ := by
    change l.comp ((blowupChartPairTransition S v u).comp (base₂ v u)) = _
    rw [blowupChartPairTransition_over]
    ext a
    exact (hl ((coeff u) a)).trans (DFunLike.congr_fun hk a)
  have hratio (i : S) : q (ratio v i) ∈ Set.range e := by
    obtain ⟨c, hc⟩ := hall i trivial
    refine ⟨c, hv.isUnit.isRegular.left (hc.trans ?_)⟩
    simpa only [q, x, MonoidWithZeroHom.comp_apply, map_mul, hl] using
      (congrArg l (blowupChartOverlap_ratio_change S u v i)).symm
  let P := (MonoidHom.mrange e.toMonoidHom).comap q.toMonoidHom
  have gen : Submonoid.closure (Set.range (coeff v) ∪ Set.range (blowupChartRatio S v)) ≤ P := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨φ b, (DFunLike.congr_fun hcoeff b).symm⟩
    · exact hratio i
  rw [blowupChart_generators] at gen
  obtain ⟨g, hg⟩ := factorThroughInjective q e he (fun a => gen (Submonoid.mem_top a))
  have hbase : g.comp (coeff v) = φ :=
    MonoidWithZeroHom.ext (fun b => he ((hg _).trans (DFunLike.congr_fun hcoeff b)))
  refine ⟨v, g, hbase, ?_⟩
  have hq : e.comp g = q := MonoidWithZeroHom.ext hg
  have hl' : l.comp (pointedAwayHom (ratio u v)) = k := MonoidWithZeroHom.ext hl
  rw [← Category.assoc, ← affineMap_comp_eq, hq, ← hl']
  change affineMap ((l.comp (blowupChartPairTransition S v u)).comp
    (pointedAwayHom (ratio v u))) ≫ _ = _
  rw [affineMap_comp_eq, affineMap_comp_eq, affineMap_comp_eq, Category.assoc, Category.assoc,
    Category.assoc]
  exact congrArg (affineMap l ≫ ·) (affineBaseBlowup_overlap S u v).symm

/-- Existence in the valuative diagram for a finite family of affine blowup
charts. The generic morphism is arbitrary, including over the center. -/
theorem affineBaseBlowup_valuative_exists (hS : S.Finite) (he : Function.Injective e)
    (hV : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e)
    (φ : A →*₀ V) (f : affine K ⟶ affineBaseBlowup S)
    (hf : f ≫ affineBaseBlowupMap S = affineMap e ≫ affineMap φ) :
    ∃ l : affine V ⟶ affineBaseBlowup S,
      l ≫ affineBaseBlowupMap S = affineMap φ ∧ affineMap e ≫ l = f := by
  obtain ⟨i, k, rfl⟩ := affineBaseBlowup_factors_chart S f
  rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq, ← affineMap_comp_eq] at hf
  obtain ⟨v, g, hg, heq⟩ := chart_valuation_extension S i e hS he hV φ k
    (affineSheafedSpaceMap_injective (congrArg Subtype.val hf))
  refine ⟨affineMap g ≫ affineBaseBlowupChart S v, ?_, heq⟩
  rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq, hg]

/-- Equal maps into the glued scheme from two charts induce coordinates on
their common overlap. This uses the fiber product of the charts in the glued space. -/
private theorem exists_overlap_of_chart_eq {B : Type d} [CommMonoidWithZero B]
    (k : chart u →*₀ B) (h : chart v →*₀ B)
    (eq : affineMap k ≫ affineBaseBlowupChart S u = affineMap h ≫ affineBaseBlowupChart S v) :
    ∃ r : R u v →*₀ B, r.comp (pointedAwayHom (ratio u v)) = k ∧
      (r.comp (blowupChartPairTransition S v u)).comp (pointedAwayHom (ratio v u)) = h := by
  let D := (blowupChartGlueData S).toGlueData
  have comm : affineSheafedSpaceMap k ≫ D.ι u = affineSheafedSpaceMap h ≫ D.ι v := by
    have eq' := congrArg Subtype.val eq
    change affineSheafedSpaceMap k ≫ 𝟙 (D.U u) ≫ D.ι u =
      affineSheafedSpaceMap h ≫ 𝟙 (D.U v) ≫ D.ι v at eq'
    calc
      _ = affineSheafedSpaceMap k ≫ 𝟙 (D.U u) ≫ D.ι u :=
        congrArg (affineSheafedSpaceMap k ≫ ·) (Category.id_comp (D.ι u)).symm
      _ = _ := eq'
      _ = _ := congrArg (affineSheafedSpaceMap h ≫ ·) (Category.id_comp (D.ι v))
  obtain ⟨l, hl, hr⟩ := PullbackCone.IsLimit.lift'
    ((blowupChartGlueData S).vPullbackConeIsLimit u v) _ _ comm
  change l ≫ chartOpen S u v = affineSheafedSpaceMap k at hl
  change l ≫ affineSheafedSpaceMap (blowupChartPairTransition S v u) ≫ chartOpen S v u =
    affineSheafedSpaceMap h at hr
  have hloc : PointedMonoidSheafedSpace.IsLocal l :=
    @PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion (affineSheafedSpace B)
      (affineSheafedSpace (R u v)) (affineSheafedSpace (chart u)) l (chartOpen S u v)
      (principalLocalization_isOpenImmersion _ (pointedAwayMap (ratio u v)))
      (hl ▸ (affineMap k).property)
  have el : affineSheafedSpaceMap (coordinateMap l) = l :=
    affineSheafedSpaceMap_coordinateMap l hloc
  refine ⟨coordinateMap l, affineSheafedSpaceMap_injective ?_, affineSheafedSpaceMap_injective ?_⟩
  · rw [affineSheafedSpaceMap_comp, el]
    exact hl
  · rw [affineSheafedSpaceMap_comp, affineSheafedSpaceMap_comp, el]
    exact (Category.assoc l _ _).trans hr

/-- Two morphisms from an affine test into the blowup coincide if they agree
after an injective map of test monoids. No restriction on the generic support is required. -/
theorem affineBaseBlowup_injective_test {B L : Type d}
    [CommMonoidWithZero B] [CommMonoidWithZero L] (e : B →*₀ L) (he : Function.Injective e)
    (f g : affine B ⟶ affineBaseBlowup S) (eq : affineMap e ≫ f = affineMap e ≫ g) : f = g := by
  cases subsingleton_or_nontrivial B with
  | inl _ => exact emptyAffine_hom_ext f g
  | inr _ =>
    obtain ⟨i, k, rfl⟩ := affineBaseBlowup_factors_chart S f
    obtain ⟨j, h, rfl⟩ := affineBaseBlowup_factors_chart S g
    rw [← Category.assoc, ← affineMap_comp_eq, ← Category.assoc, ← affineMap_comp_eq] at eq
    obtain ⟨r, hr₁, hr₂⟩ := exists_overlap_of_chart_eq S i j (e.comp k) (e.comp h) eq
    have hself : ratio i i = 1 := by
      apply blowupChart_generator_cancellable (pointedAwayMap (i : A)) ⟨i, Submonoid.mem_powers _⟩ S
      rw [mul_one, blowupChartRatio_spec]
    have hmul : k (ratio i j) * h (ratio j i) = 1 := by
      apply he
      rw [map_mul, map_one]
      have H := congrArg r (blowupChartOverlap_ratio_change S i j i)
      rw [hself, map_one, map_one, map_mul] at H
      exact ((congrArg₂ (· * ·) (DFunLike.congr_fun hr₁ (ratio i j))
        (DFunLike.congr_fun hr₂ (ratio j i))).symm).trans H
    have units (c : Submonoid.powers (ratio i j)) : IsUnit (k c) := by
      obtain ⟨n, hn⟩ := c.property
      rw [← hn, map_pow]
      exact (IsUnit.of_mul_eq_one _ hmul).pow n
    let t := (pointedAwayMap (ratio i j)).lift₀ k units
    have ht : t.comp (pointedAwayHom (ratio i j)) = k :=
      MonoidWithZeroHom.ext (Submonoid.LocalizationMap.lift_eq _ (g := k.toMonoidHom) units)
    have et : e.comp t = r := by
      apply PointedMonoidSpectrum.localization_hom_ext (pointedAwayMap (ratio i j))
      intro a
      exact (congrArg e (DFunLike.congr_fun ht a)).trans (DFunLike.congr_fun hr₁ a).symm
    have ht' : (t.comp (blowupChartPairTransition S j i)).comp
        (pointedAwayHom (ratio j i)) = h := by
      apply (MonoidWithZeroHom.cancel_left he).mp
      change ((e.comp t).comp (blowupChartPairTransition S j i)).comp (pointedAwayHom (ratio j i)) =
        e.comp h
      rw [et, hr₂]
    rw [← ht, ← ht', affineMap_comp_eq, affineMap_comp_eq, affineMap_comp_eq, Category.assoc,
      Category.assoc, affineBaseBlowup_overlap, Category.assoc]

/-- The finite standard chart blowup admits exactly one lift in every
valuative diagram over the affine base, including diagrams over the center. -/
theorem affineBaseBlowup_valuative_existsUnique (hS : S.Finite) (he : Function.Injective e)
    (hV : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e)
    (φ : A →*₀ V) (f : affine K ⟶ affineBaseBlowup S)
    (hf : f ≫ affineBaseBlowupMap S = affineMap e ≫ affineMap φ) :
    ∃! l : affine V ⟶ affineBaseBlowup S,
      l ≫ affineBaseBlowupMap S = affineMap φ ∧ affineMap e ≫ l = f := by
  obtain ⟨l, hl, hl'⟩ := affineBaseBlowup_valuative_exists S e hS he hV φ f hf
  exact ⟨l, ⟨hl, hl'⟩, fun m hm => affineBaseBlowup_injective_test S e he m l (hm.2.trans hl'.symm)⟩

end Valuation

/-- The two standard blowup charts meet in their specified affine overlap as
schemes, with the full pullback property for arbitrary test schemes. -/
theorem blowupChart_isPullback_overlap :
    IsPullback (affineMap (pointedAwayHom (ratio u v)))
      (affineMap ((blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u))))
      (affineBaseBlowupChart S u) (affineBaseBlowupChart S v) := by
  let a := pointedAwayHom (ratio u v)
  let b := (blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u))
  apply isPullback_of_affine_tests
  · rw [affineMap_comp_eq, Category.assoc]
    exact affineBaseBlowup_overlap S u v
  intro E f g he
  let k := coordinateMap f.val
  let h := coordinateMap g.val
  have fk : affineMap k = f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ f.property)
  have gh : affineMap h = g := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ g.property)
  obtain ⟨r, hra, hrb⟩ := exists_overlap_of_chart_eq S u v k h
    ((congrArg (· ≫ affineBaseBlowupChart S u) fk).trans
      (he.trans (congrArg (· ≫ affineBaseBlowupChart S v) gh.symm)))
  have hl : affineMap r ≫ affineMap a = f := (affineMap_comp_eq a r).symm.trans
    ((congrArg affineMap hra).trans fk)
  have rr : r.comp b = h := hrb
  have hright : affineMap r ≫ affineMap b = g := (affineMap_comp_eq b r).symm.trans
    ((congrArg affineMap rr).trans gh)
  refine ⟨affineMap r, ⟨hl, hright⟩, fun m H => Subtype.ext ?_⟩
  have : AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineMap a).val :=
    principalLocalization_isOpenImmersion _ (pointedAwayMap (ratio u v))
  apply (cancel_mono (affineMap a).val).mp
  exact congrArg Subtype.val (H.1.trans hl.symm)

/-- Equality of two maps that land in fixed standard charts is cut out on
any affine test by a surjective homomorphism of pointed monoids. -/
private theorem affineBaseBlowup_chart_eq_locus {F : Type d} [CommMonoidWithZero F]
    (x : chart u →*₀ F) (y : chart v →*₀ F) (w : x.comp (coeff u) = y.comp (coeff v)) :
    ∃ (C : PointedCommMonCat.{d}) (q : F →*₀ C), Function.Surjective q ∧
      affineMap q ≫ affineMap x ≫ affineBaseBlowupChart S u =
        affineMap q ≫ affineMap y ≫ affineBaseBlowupChart S v ∧
      ∀ (T : PointedMonoidScheme.{d}) (t : T ⟶ affine F),
        t ≫ affineMap x ≫ affineBaseBlowupChart S u = t ≫ affineMap y ≫ affineBaseBlowupChart S v →
        ∃! l : T ⟶ affine C, l ≫ affineMap q = t := by
  let d := blowupChartDiagonalMap S u v
  let m := pointedPushoutDesc _ _ x y w
  let i := pointedPushoutInl (coeff u) (coeff v)
  let j := pointedPushoutInr (coeff u) (coeff v)
  let a := pointedAwayHom (ratio u v)
  let b := (blowupChartPairTransition S v u).comp (pointedAwayHom (ratio v u))
  let q := pointedPushoutInr d m
  let z := affineMap (pointedPushoutInl d m)
  have H := affine_pushout_isPullback d m
  have P := affine_pushout_isPullback (coeff u) (coeff v)
  have overlap := blowupChart_isPullback_overlap S u v
  have compare {T : PointedMonoidScheme.{d}} (l : T ⟶ affine (R u v)) (t : T ⟶ affine F) :
      l ≫ affineMap d = t ≫ affineMap m ↔
        l ≫ affineMap a = t ≫ affineMap x ∧ l ≫ affineMap b = t ≫ affineMap y := by
    have hi : affineMap d ≫ affineMap i = affineMap a := (affineMap_comp_eq _ _).symm.trans
      (congrArg affineMap (pointedPushoutDesc_inl _ _ _ _ _))
    have hj : affineMap d ≫ affineMap j = affineMap b := (affineMap_comp_eq _ _).symm.trans
      (congrArg affineMap (pointedPushoutDesc_inr _ _ _ _ _))
    have hx : affineMap m ≫ affineMap i = affineMap x := (affineMap_comp_eq _ _).symm.trans
      (congrArg affineMap (pointedPushoutDesc_inl _ _ _ _ _))
    have hy : affineMap m ≫ affineMap j = affineMap y := (affineMap_comp_eq _ _).symm.trans
      (congrArg affineMap (pointedPushoutDesc_inr _ _ _ _ _))
    constructor
    · intro eq
      exact ⟨(congrArg (l ≫ ·) hi.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ affineMap i) eq).trans ((Category.assoc _ _ _).trans
          (congrArg (t ≫ ·) hx)))),
        (congrArg (l ≫ ·) hj.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ affineMap j) eq).trans ((Category.assoc _ _ _).trans
          (congrArg (t ≫ ·) hy))))⟩
    · rintro ⟨h₁, h₂⟩
      apply P.hom_ext
      · change (l ≫ affineMap d) ≫ affineMap i = (t ≫ affineMap m) ≫ affineMap i
        simpa only [Category.assoc, hi, hx] using h₁
      · change (l ≫ affineMap d) ≫ affineMap j = (t ≫ affineMap m) ≫ affineMap j
        simpa only [Category.assoc, hj, hy] using h₂
  have Hz : z ≫ affineMap d = affineMap q ≫ affineMap m := H.w
  have both := (compare z (affineMap q)).mp Hz
  refine ⟨PointedCommMonCat.of (pointedPushout d m), q, pointedPushoutInr_surjective _ _
    (blowupChartDiagonalMap_surjective S u v), ?_, ?_⟩
  · calc
      _ = (z ≫ affineMap a) ≫ affineBaseBlowupChart S u := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ affineBaseBlowupChart S u) both.1.symm)
      _ = z ≫ affineMap b ≫ affineBaseBlowupChart S v :=
        (Category.assoc _ _ _).trans (congrArg (z ≫ ·) overlap.w)
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ affineBaseBlowupChart S v)
        both.2).trans (Category.assoc _ _ _))
  · intro T t he
    have he' : (t ≫ affineMap x) ≫ affineBaseBlowupChart S u =
        (t ≫ affineMap y) ≫ affineBaseBlowupChart S v := by simpa only [Category.assoc] using he
    obtain ⟨s, hs₁, hs₂⟩ := overlap.exists_lift (t ≫ affineMap x) (t ≫ affineMap y) he'
    obtain ⟨r, _, hr⟩ := H.exists_lift s t ((compare s t).mpr ⟨hs₁, hs₂⟩)
    have hq : Function.Surjective q := pointedPushoutInr_surjective _ _
      (blowupChartDiagonalMap_surjective S u v)
    exact ⟨r, hr, fun l hl => (affineMap_mono_of_surjective q hq).right_cancellation l r
      (hl.trans hr.symm)⟩

/-- The relative diagonal of the affine-base blowup is representably closed
on all affine tests. This assertion does not require finite generation. -/
theorem affineBaseBlowup_hasClosedDiagonal : HasClosedDiagonal (affineBaseBlowupMap S) := by
  intro B f g w
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    let k := MonoidWithZeroHom.id B
    have ik : affineMap k = 𝟙 _ := Subtype.ext affineSheafedSpaceMap_id
    refine ⟨B, k, Function.surjective_id, emptyAffine_hom_ext _ _, ?_⟩
    intro T t _
    rw [ik]
    exact ⟨t, Category.comp_id _, fun l h => (Category.comp_id l).symm.trans h⟩
  | inr _ =>
    obtain ⟨u, k, rfl⟩ := affineBaseBlowup_factors_chart S f
    obtain ⟨v, h, rfl⟩ := affineBaseBlowup_factors_chart S g
    rw [Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq,
      Category.assoc, affineBaseBlowupChart_over, ← affineMap_comp_eq] at w
    exact affineBaseBlowup_chart_eq_locus S u v k h
      (affineSheafedSpaceMap_injective (congrArg Subtype.val w))


/-- On every affine open of the test scheme the extended pointed ideal is
generated by a cancellable element. The inserted zero includes the empty family. -/
def HasInvertibleExtendedIdeal (T : PointedMonoidScheme.{d}) (f : T ⟶ affine A) : Prop :=
  ∀ (B : PointedCommMonCat.{d}) (j : affine B ⟶ T), AlgebraicGeometry.SheafedSpace.IsOpenImmersion
    j.val → ∃ b : B, IsLeftRegular b ∧
      SemigroupIdeal.closure (insert 0 ((coordinateMap (j ≫ f).val) '' S)) =
        SemigroupIdeal.closure {b}

/-- The glued affine-base blowup has the unique lifting property for arbitrary
pointed monoid schemes with affine-locally invertible extended ideal. -/
theorem affineBaseBlowup_existsUnique_schemeLift (T : PointedMonoidScheme.{d})
    (f : T ⟶ affine A) (hI : HasInvertibleExtendedIdeal S T f) :
    ∃! l : T ⟶ affineBaseBlowup S, l ≫ affineBaseBlowupMap S = f := by
  apply existsUnique_lift_of_affine_opens
  intro B j hj
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    obtain ⟨g⟩ := emptyAffine_exists_hom (B := B) (affineBaseBlowup S)
    exact ⟨g, emptyAffine_hom_ext _ _, fun _ _ => emptyAffine_hom_ext _ _⟩
  | inr _ =>
    let φ := coordinateMap (j ≫ f).val
    have eq : affineMap φ = j ≫ f :=
      Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j ≫ f).property)
    obtain ⟨b, hb, hgen⟩ := hI B j hj
    change SemigroupIdeal.closure (insert 0 (φ '' S)) = _ at hgen
    have hmem : b ∈ SemigroupIdeal.closure (insert 0 (φ '' S)) :=
      hgen.symm ▸ SemigroupIdeal.subset_closure (Set.mem_singleton b)
    obtain ⟨c, z, hz, eqb⟩ := SemigroupIdeal.mem_closure''.mp hmem
    rcases hz with hz | hz
    · subst z
      rw [mul_zero] at eqb
      subst b
      exact (zero_ne_one (hb (show (0 : B) * 0 = 0 * 1 by simp))).elim
    · obtain ⟨a, ha, _⟩ := hz
      have hzero : (0 : B) ∈ SemigroupIdeal.closure (φ '' S) := by
        apply SemigroupIdeal.mem_closure''.mpr
        exact ⟨0, φ a, ⟨a, ha, rfl⟩, zero_mul _⟩
      have heq : SemigroupIdeal.closure (insert 0 (φ '' S)) = SemigroupIdeal.closure (φ '' S) :=
        le_antisymm (SemigroupIdeal.closure_le.mpr
          (Set.insert_subset hzero SemigroupIdeal.subset_closure))
          (SemigroupIdeal.closure_mono (Set.subset_insert _ _))
      rw [← eq]
      exact affineBaseBlowup_existsUnique_lift_of_principal S φ b hb (heq.symm.trans hgen)

/-- Restriction to an affine open preserves a cancellable coefficient. -/
theorem affineOpen_preserves_cancellable {C B : Type d} [CommMonoidWithZero C]
    [CommMonoidWithZero B] (k : C →*₀ B)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineMap k).val]
    (b : C) (hb : IsLeftRegular b) : IsLeftRegular (k b) := by
  cases subsingleton_or_nontrivial B with
  | inl _ => exact fun _ _ _ => Subsingleton.elim _ _
  | inr _ =>
    have : Nonempty (affine B).toSheafedSpace := ⟨maximalPoint⟩
    obtain ⟨a, e, he⟩ := affine_open_is_principal (affine B) (isAffine_affine B) (affineMap k)
    let t := pointedAwayHom a
    let q := e ≪≫ (principalOpenIso a (pointedAwayMap a)).symm
    have hq : q.hom ≫ affineMap t = affineMap k := (Category.assoc _ _ _).trans he
    let g := coordinateMap q.inv.val
    let h := coordinateMap q.hom.val
    have hg : affineMap g = q.inv :=
      Subtype.ext (affineSheafedSpaceMap_coordinateMap _ q.inv.property)
    have hh : affineMap h = q.hom :=
      Subtype.ext (affineSheafedSpaceMap_coordinateMap _ q.hom.property)
    have inv : h.comp g = MonoidWithZeroHom.id B := by
      apply affineSheafedSpaceMap_injective
      change (affineMap (h.comp g)).val = (affineMap (MonoidWithZeroHom.id B)).val
      rw [affineMap_comp_eq, hh, hg, q.hom_inv_id]
      exact affineSheafedSpaceMap_id.symm
    have inj : Function.Injective g := fun x y eq =>
      (DFunLike.congr_fun inv x).symm.trans ((congrArg h eq).trans (DFunLike.congr_fun inv y))
    have gk : g.comp k = t := by
      apply affineSheafedSpaceMap_injective
      change (affineMap (g.comp k)).val = _
      rw [affineMap_comp_eq, hg, ← hq, q.inv_hom_id_assoc]
      rfl
    intro x y eq
    apply inj
    apply cancellable_in_localization _ (pointedAwayMap a) b (fun _ _ H => hb H)
    change t b * g x = t b * g y
    rw [← DFunLike.congr_fun gk b]
    simpa only [MonoidWithZeroHom.comp_apply, ← map_mul] using congrArg g eq

/-- On every affine open of the blowup the extended ideal is generated by
a cancellable coefficient, including on the empty affine open. -/
theorem affineBaseBlowup_hasInvertibleExtendedIdeal :
    HasInvertibleExtendedIdeal S (affineBaseBlowup S) (affineBaseBlowupMap S) := by
  intro B j hj
  let φ := coordinateMap (j ≫ affineBaseBlowupMap S).val
  change ∃ b : B, IsLeftRegular b ∧ SemigroupIdeal.closure (insert 0 (φ '' S)) = _
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    refine ⟨0, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    congr 1
    ext x
    rw [Subsingleton.elim x 0]
    simp
  | inr _ =>
    obtain ⟨i, k, eq⟩ := affineBaseBlowup_factors_chart S j
    let c := (affineBaseBlowupChart S i).val
    have hop : AlgebraicGeometry.SheafedSpace.IsOpenImmersion c :=
      affineBaseBlowupChart_isOpenImmersion S i
    have fac : (affineMap k).val ≫ c = j.val := congrArg Subtype.val eq
    have hr : Set.range j.val.hom.base ⊆ Set.range c.hom.base := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(affineMap k).val.hom.base x, congrArg (fun m => m.hom.base x) fac⟩
    let l := PointedMonoidSheafedSpace.openImmersionLift c j.val hr
    have hl : l ≫ c = j.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
    have hlk : (affineMap k).val = l := (cancel_mono c).mp (fac.trans hl.symm)
    have : AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineMap k).val :=
      hlk.symm ▸ PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion c j.val hr
    have hφ : k.comp (coeff i) = φ := by
      apply affineSheafedSpaceMap_injective
      change (affineMap (k.comp (coeff i))).val = _
      rw [affineMap_comp_eq, ← affineBaseBlowupChart_over S i, ← Category.assoc, eq]
      exact (affineSheafedSpaceMap_coordinateMap _ (j ≫ affineBaseBlowupMap S).property).symm
    have hi : IsLeftRegular (φ i) := by
      rw [← hφ]
      exact affineOpen_preserves_cancellable k _ (fun _ _ H =>
        blowupChart_generator_cancellable _ _ _ _ _ H)
    refine ⟨φ i, hi, le_antisymm (SemigroupIdeal.closure_le.mpr ?_)
      (SemigroupIdeal.closure_le.mpr ?_)⟩
    · apply Set.insert_subset
      · exact SemigroupIdeal.mem_closure''.mpr ⟨0, φ i, Set.mem_singleton _, zero_mul _⟩
      · rintro x ⟨a, ha, rfl⟩
        refine SemigroupIdeal.mem_closure''.mpr ⟨k (ratio i ⟨a, ha⟩), φ i, Set.mem_singleton _, ?_⟩
        rw [← hφ, mul_comm]
        exact (map_mul k _ _).symm.trans (congrArg k (blowupChartRatio_spec S i ⟨a, ha⟩))
    · intro x hx
      obtain rfl : x = φ i := hx
      exact SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ ⟨i, i.property, rfl⟩)

theorem HasInvertibleExtendedIdeal.precomp_open {T X : PointedMonoidScheme.{d}}
    {p : X ⟶ affine A} (h : HasInvertibleExtendedIdeal S X p) (o : T ⟶ X)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion o.val] :
    HasInvertibleExtendedIdeal S T (o ≫ p) := by
  intro B j hj
  have hj' : AlgebraicGeometry.SheafedSpace.IsOpenImmersion (j ≫ o).val :=
    inferInstanceAs (AlgebraicGeometry.SheafedSpace.IsOpenImmersion (j.val ≫ o.val))
  simpa only [← Category.assoc] using h B (j ≫ o) hj'

/-- Extending the generator family along two maps gives the same pointed ideal
as extending along the composite. -/
theorem hasInvertibleExtendedIdeal_comp_iff {C : Type d} [CommMonoidWithZero C]
    (k : A →*₀ C) (T : PointedMonoidScheme.{d}) (g : T ⟶ affine C) :
    HasInvertibleExtendedIdeal S T (g ≫ affineMap k) ↔
      HasInvertibleExtendedIdeal (k '' S) T g := by
  have eq (B : PointedCommMonCat.{d}) (j : affine B ⟶ T) :
      coordinateMap (j ≫ g ≫ affineMap k).val = (coordinateMap (j ≫ g).val).comp k := by
    apply affineSheafedSpaceMap_injective
    rw [affineSheafedSpaceMap_coordinateMap _ (j ≫ g ≫ affineMap k).property,
      affineSheafedSpaceMap_comp, affineSheafedSpaceMap_coordinateMap _ (j ≫ g).property]
    exact congrArg Subtype.val (Category.assoc j g (affineMap k)).symm
  unfold HasInvertibleExtendedIdeal
  simp only [eq, Set.image_image]
  rfl

/-- The canonical comparison from the blowup of the extended family to the
blowup of the original family, for any homomorphism of pointed monoids. -/
noncomputable def affineBaseBlowupMapOfImage {C : Type d} [CommMonoidWithZero C]
    (k : A →*₀ C) : affineBaseBlowup (k '' S) ⟶ affineBaseBlowup S :=
  (affineBaseBlowup_existsUnique_schemeLift S _ (affineBaseBlowupMap (k '' S) ≫ affineMap k)
    ((hasInvertibleExtendedIdeal_comp_iff S k _ _).mpr
      (affineBaseBlowup_hasInvertibleExtendedIdeal (k '' S)))).choose

theorem affineBaseBlowupMapOfImage_over {C : Type d} [CommMonoidWithZero C] (k : A →*₀ C) :
    affineBaseBlowupMapOfImage S k ≫ affineBaseBlowupMap S =
      affineBaseBlowupMap (k '' S) ≫ affineMap k :=
  (affineBaseBlowup_existsUnique_schemeLift S _ _
    ((hasInvertibleExtendedIdeal_comp_iff S k _ _).mpr
      (affineBaseBlowup_hasInvertibleExtendedIdeal (k '' S)))).choose_spec.1

/-- The blowup commutes with restriction to any affine open of an affine
base, including opens disjoint from every generator open. -/
theorem affineBaseBlowup_isPullback_affineOpen {C : Type d} [CommMonoidWithZero C]
    (k : A →*₀ C) [AlgebraicGeometry.SheafedSpace.IsOpenImmersion (affineMap k).val] :
    IsPullback (affineBaseBlowupMapOfImage S k) (affineBaseBlowupMap (k '' S))
      (affineBaseBlowupMap S) (affineMap k) := by
  let p := affineBaseBlowupMap S
  let i := affineMap k
  let p' := affineBaseBlowupMap (k '' S)
  let v := affineBaseBlowupMapOfImage S k
  let r := openBaseChangeFst p i
  let s := openBaseChangeSnd p i
  have hr : IsPullback r s p i := openBaseChange_isPullback p i
  have hv : v ≫ p = p' ≫ i := affineBaseBlowupMapOfImage_over S k
  let a := hr.lift v p' hv
  have har : a ≫ r = v := hr.lift_fst _ _ _
  have has : a ≫ s = p' := hr.lift_snd _ _ _
  have hR := (affineBaseBlowup_hasInvertibleExtendedIdeal S).precomp_open S r
  have hRs : HasInvertibleExtendedIdeal (k '' S) _ s :=
    (hasInvertibleExtendedIdeal_comp_iff S k _ s).mp (hr.w ▸ hR)
  obtain ⟨b, hb, _⟩ := affineBaseBlowup_existsUnique_schemeLift (k '' S) _ s hRs
  have hbr : b ≫ v = r := (affineBaseBlowup_existsUnique_schemeLift S _ _ hR).unique
    ((Category.assoc b v p).trans ((congrArg (b ≫ ·) hv).trans
      ((Category.assoc b p' i).symm.trans ((congrArg (· ≫ i) hb).trans hr.w.symm)))) rfl
  have hab : a ≫ b = 𝟙 _ :=
    (affineBaseBlowup_existsUnique_schemeLift (k '' S) _ _
      (affineBaseBlowup_hasInvertibleExtendedIdeal (k '' S))).unique
      ((Category.assoc a b p').trans ((congrArg (a ≫ ·) hb).trans has)) (Category.id_comp _)
  apply IsPullback.of_isLimit' ⟨hv⟩
  apply PullbackCone.isLimitAux'
  intro c
  let l := hr.lift c.fst c.snd c.condition
  have hlr : l ≫ r = c.fst := hr.lift_fst _ _ _
  have hls : l ≫ s = c.snd := hr.lift_snd _ _ _
  refine ⟨l ≫ b, (Category.assoc l b v).trans ((congrArg (l ≫ ·) hbr).trans hlr),
    (Category.assoc l b p').trans ((congrArg (l ≫ ·) hb).trans hls), ?_⟩
  intro m hm₁ hm₂
  have hma : m ≫ a = l := hr.hom_ext
    ((Category.assoc m a r).trans ((congrArg (m ≫ ·) har).trans (hm₁.trans hlr.symm)))
    ((Category.assoc m a s).trans ((congrArg (m ≫ ·) has).trans (hm₂.trans hls.symm)))
  change m = l ≫ b
  exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) hab.symm).trans
    ((Category.assoc m a b).symm.trans (congrArg (· ≫ b) hma)))

namespace PointedMonoidScheme.IdealSheaf

open AlgebraicGeometry

/-- Every point has an affine open neighborhood on which the ideal is isomorphic
to the structure sheaf as a sheaf of pointed sets with its scalar action. -/
def IsInvertible {X : PointedMonoidScheme.{d}} (J : IdealSheaf X) : Prop :=
  ∀ x : X.toSheafedSpace, ∃ (B : PointedCommMonCat.{d}) (o : affine B ⟶ X),
    SheafedSpace.IsOpenImmersion o.val ∧ x ∈ Set.range o.val.hom.base ∧ (J.extend o).IsFreeOfRankOne

/-- A chart containing the image of the maximal point contains the entire affine open.
The induced coordinate morphism is again an open immersion. -/
theorem _root_.NagataVerification.PointedMonoidScheme.affineOpen_factor_at_maximal {B C : Type d} [CommMonoidWithZero B]
    [Nontrivial B] [CommMonoidWithZero C] {X : PointedMonoidScheme.{d}}
    (j : affine B ⟶ X) (o : affine C ⟶ X) [SheafedSpace.IsOpenImmersion j.val]
    [ho : SheafedSpace.IsOpenImmersion o.val]
    (hp : j.val.hom.base maximalPoint ∈ Set.range o.val.hom.base) :
    ∃ k : C →*₀ B, affineMap k ≫ o = j ∧ SheafedSpace.IsOpenImmersion (affineMap k).val := by
  have eq := open_eq_univ_of_mem_maximalPoint (j.val.hom.base ⁻¹' Set.range o.val.hom.base)
    (ho.base_open.isOpen_range.preimage j.val.hom.base.hom.continuous) hp
  have hr : Set.range j.val.hom.base ⊆ Set.range o.val.hom.base := by
    rintro _ ⟨x, rfl⟩
    exact Set.eq_univ_iff_forall.mp eq x
  let l := PointedMonoidSheafedSpace.openImmersionLift o.val j.val hr
  have hl : l ≫ o.val = j.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  have hloc := PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion l o.val (hl ▸ j.property)
  have hco := affineSheafedSpaceMap_coordinateMap l hloc
  refine ⟨coordinateMap l, Subtype.ext ?_, ?_⟩
  · change affineSheafedSpaceMap (coordinateMap l) ≫ o.val = j.val
    exact (congrArg (· ≫ o.val) hco).trans hl
  · change SheafedSpace.IsOpenImmersion (affineSheafedSpaceMap (coordinateMap l))
    exact hco.symm ▸ PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion o.val j.val hr

/-- Over a pointed monoid scheme, local freeness of rank one for an ideal can
be tested on every affine open. A nonempty affine open is contained in an affine
neighborhood trivializing the ideal at its maximal point. -/
theorem isInvertible_iff_onAffineOpens {X : PointedMonoidScheme.{d}} (J : IdealSheaf X) :
    J.IsInvertible ↔ J.IsInvertibleOnAffineOpens := by
  constructor
  · intro h B j hj
    cases subsingleton_or_nontrivial B with
    | inl _ =>
      have all (I K : IdealSheaf (affine B)) : I = K := by
        apply IdealSheaf.ext
        intro U
        apply SetLike.ext
        intro s
        have hs (L : IdealSheaf (affine B)) : s ∈ L.sections U :=
          L.locality U s (fun x => ((spectrum_isEmpty_of_subsingleton (A := B)).false x.val).elim)
        exact ⟨fun _ => hs K, fun _ => hs I⟩
      rw [all (J.extend j) (affineGenerated {(1 : B)})]
      exact isFreeOfRankOne_principal 1 (isUnit_one.isRegular.left)
    | inr _ =>
      obtain ⟨C, o, ho, hx, hfree⟩ := h (j.val.hom.base maximalPoint)
      obtain ⟨k, hfac, hk⟩ := affineOpen_factor_at_maximal j o hx
      obtain ⟨b, hb, H⟩ := (free_iff_exists_principal _).mp hfree
      rw [← hfac, extend_comp, H, affineGenerated_extend, Set.image_singleton]
      exact isFreeOfRankOne_principal _ (affineOpen_preserves_cancellable k b hb)
  · intro h x
    obtain ⟨B, j, hj, y, hy⟩ := exists_affineChart X x
    exact ⟨B, j, hj, ⟨y, hy⟩, h B j hj⟩

end PointedMonoidScheme.IdealSheaf

open PointedMonoidScheme.IdealSheaf

/-- The affine-coordinate lifting condition is precisely invertibility of
the extended ideal sheaf in pointed sets with the structure-sheaf action. -/
theorem hasInvertibleExtendedIdeal_iff_sheaf (T : PointedMonoidScheme.{d})
    (f : T ⟶ affine A) :
    HasInvertibleExtendedIdeal S T f ↔ ((affineGenerated S).extend f).IsInvertible := by
  rw [isInvertible_iff_onAffineOpens]
  have eq (B : PointedCommMonCat.{d}) (j : affine B ⟶ T) :
      ((affineGenerated S).extend f).extend j =
        affineGenerated ((coordinateMap (j ≫ f).val) '' S) := by
    rw [← extend_comp]
    let k := coordinateMap (j ≫ f).val
    have hk : affineMap k = j ≫ f :=
      Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j ≫ f).property)
    exact (congrArg (fun q => (affineGenerated S).extend q) hk.symm).trans
      (affineGenerated_extend S k)
  unfold HasInvertibleExtendedIdeal IsInvertibleOnAffineOpens
  simp only [eq, affineGenerated_free_iff]

/-- Over an affine base the Rees chart blowup is itself an object with invertible
extended ideal and is terminal among all such morphisms of pointed monoid schemes. -/
theorem affineBaseBlowup_terminal :
    ((affineGenerated S).extend (affineBaseBlowupMap S)).IsInvertible ∧
    ∀ (T : PointedMonoidScheme.{d}) (f : T ⟶ affine A),
      ((affineGenerated S).extend f).IsInvertible →
      ∃! l : T ⟶ affineBaseBlowup S, l ≫ affineBaseBlowupMap S = f :=
  ⟨(hasInvertibleExtendedIdeal_iff_sheaf S _ _).mp (affineBaseBlowup_hasInvertibleExtendedIdeal S),
   fun T f h => affineBaseBlowup_existsUnique_schemeLift S T f
     ((hasInvertibleExtendedIdeal_iff_sheaf S T f).mpr h)⟩

end Atlas

end NagataVerification

namespace NagataVerification

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PointedMonoidScheme
open PointedMonoidScheme.IdealSheaf
universe d
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem PointedMonoidScheme.IdealSheaf.IsInvertible.extend_open
    {T X : PointedMonoidScheme.{d}} {I : IdealSheaf X} (hI : I.IsInvertible)
    (j : T ⟶ X) [SheafedSpace.IsOpenImmersion j.val] : (I.extend j).IsInvertible := by
  apply (isInvertible_iff_onAffineOpens _).mpr
  intro B t ht
  rw [← extend_comp]
  exact (isInvertible_iff_onAffineOpens _).mp hI B (t ≫ j)
    (inferInstanceAs (SheafedSpace.IsOpenImmersion (t.val ≫ j.val)))

/-- Affine presentations of an ideal sheaf on a cover of the base. -/
structure AffineBlowupCover {Y : PointedMonoidScheme.{d}} (I : IdealSheaf Y) where
  index : Type d
  coord : index → PointedCommMonCat.{d}
  incl : ∀ i, affine (coord i) ⟶ Y
  isOpen : ∀ i, SheafedSpace.IsOpenImmersion (incl i).val
  covers : ∀ x : Y.toSheafedSpace, ∃ i, x ∈ Set.range (incl i).val.hom.base
  generators : ∀ i, Set (coord i)
  presents : ∀ i, I.extend (incl i) = affineGenerated (generators i)

namespace AffineBlowupCover

variable {Y : PointedMonoidScheme.{d}} {I : IdealSheaf Y} (D : AffineBlowupCover I)
attribute [instance] AffineBlowupCover.isOpen

private noncomputable abbrev piece (i : D.index) := affineBaseBlowup (D.generators i)
private noncomputable abbrev projection (i : D.index) := affineBaseBlowupMap (D.generators i)
private noncomputable abbrev baseMap (i : D.index) := D.projection i ≫ D.incl i

private theorem piece_invertible (i : D.index) : (I.extend (D.baseMap i)).IsInvertible := by
  rw [baseMap, extend_comp, D.presents]
  exact (affineBaseBlowup_terminal _).1

private theorem uniqueLift {T : PointedMonoidScheme.{d}} (i : D.index) (t : T ⟶ affine (D.coord i))
    (H : (I.extend (t ≫ D.incl i)).IsInvertible) :
    ∃! l : T ⟶ D.piece i, l ≫ D.projection i = t := by
  rw [extend_comp, D.presents] at H
  exact (affineBaseBlowup_terminal _).2 _ _ H

private theorem piece_ext {T : PointedMonoidScheme.{d}} (i : D.index) (f g : T ⟶ D.piece i)
    (H : (I.extend (f ≫ D.baseMap i)).IsInvertible)
    (eq : f ≫ D.baseMap i = g ≫ D.baseMap i) : f = g := by
  apply (D.uniqueLift i (f ≫ D.projection i) (by simpa only [Category.assoc] using H)).unique rfl
  apply (cancel_mono (D.incl i)).mp
  simpa only [Category.assoc] using eq.symm

private noncomputable abbrev pair (i j : D.index) := openBaseChange (D.baseMap i) (D.incl j)
private noncomputable abbrev left (i j : D.index) := openBaseChangeFst (D.baseMap i) (D.incl j)
private noncomputable abbrev right (i j : D.index) := openBaseChangeSnd (D.baseMap i) (D.incl j)
private noncomputable abbrev pairBase (i j : D.index) := D.left i j ≫ D.baseMap i

private theorem square (i j : D.index) :
    IsPullback (D.left i j) (D.right i j) (D.baseMap i) (D.incl j) :=
  openBaseChange_isPullback _ _

private theorem pair_invertible (i j : D.index) : (I.extend (D.pairBase i j)).IsInvertible := by
  rw [pairBase, extend_comp]
  exact (D.piece_invertible i).extend_open _

private noncomputable def changePiece (i j : D.index) : D.pair i j ⟶ D.piece j :=
  (D.uniqueLift j (D.right i j) ((D.square i j).w ▸ D.pair_invertible i j)).choose

private theorem changePiece_over (i j : D.index) :
    D.changePiece i j ≫ D.baseMap j = D.pairBase i j := by
  have H := (D.uniqueLift j (D.right i j) ((D.square i j).w ▸ D.pair_invertible i j)).choose_spec.1
  change D.changePiece i j ≫ D.projection j ≫ D.incl j = _
  rw [← Category.assoc]
  exact (congrArg (· ≫ D.incl j) H).trans (D.square i j).w.symm

private noncomputable def transition (i j : D.index) : D.pair i j ⟶ D.pair j i :=
  (D.square j i).lift (D.changePiece i j) (D.left i j ≫ D.projection i)
    ((D.changePiece_over i j).trans (Category.assoc _ _ _).symm)

private theorem transition_over (i j : D.index) :
    D.transition i j ≫ D.pairBase j i = D.pairBase i j :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.baseMap j) ((D.square j i).lift_fst _ _ _)).trans (D.changePiece_over i j))

private theorem pair_ext {T : PointedMonoidScheme.{d}} (i j : D.index) (f g : T ⟶ D.pair i j)
    (H : (I.extend (f ≫ D.pairBase i j)).IsInvertible)
    (eq : f ≫ D.pairBase i j = g ≫ D.pairBase i j) : f = g := by
  apply (cancel_mono (D.left i j)).mp
  apply D.piece_ext i
  · simpa only [Category.assoc] using H
  · simpa only [Category.assoc] using eq

private theorem transition_self (i : D.index) : D.transition i i = 𝟙 _ := by
  apply D.pair_ext i i
  · rw [D.transition_over]
    exact D.pair_invertible i i
  · rw [D.transition_over, Category.id_comp]

private theorem left_self_iso (i : D.index) : IsIso (D.left i i).val := by
  let a := (D.square i i).lift (𝟙 _) (D.projection i) (Category.id_comp _)
  have h₁ : a ≫ D.left i i = 𝟙 _ := (D.square i i).lift_fst _ _ _
  have h₂ : D.left i i ≫ a = 𝟙 _ := by
    apply (cancel_mono (D.left i i)).mp
    rw [Category.assoc, h₁, Category.comp_id, Category.id_comp]
  exact ⟨⟨a.val, congrArg Subtype.val h₂, congrArg Subtype.val h₁⟩⟩

private noncomputable abbrev triple (i j k : D.index) := openBaseChange (D.left i j) (D.left i k)
private noncomputable abbrev fst (i j k : D.index) := openBaseChangeFst (D.left i j) (D.left i k)
private noncomputable abbrev snd (i j k : D.index) := openBaseChangeSnd (D.left i j) (D.left i k)
private noncomputable abbrev tripleBase (i j k : D.index) := D.fst i j k ≫ D.pairBase i j
private theorem tripleSquare (i j k : D.index) :
    IsPullback (D.fst i j k) (D.snd i j k) (D.left i j) (D.left i k) :=
  openBaseChange_isPullback _ _

private theorem triple_invertible (i j k : D.index) :
    (I.extend (D.tripleBase i j k)).IsInvertible := by
  rw [tripleBase, extend_comp]
  exact (D.pair_invertible i j).extend_open _

private theorem tripleOverThird (i j k : D.index) :
    D.tripleBase i j k = (D.snd i j k ≫ D.right i k) ≫ D.incl k := by
  calc
    _ = (D.fst i j k ≫ D.left i j) ≫ D.baseMap i := (Category.assoc _ _ _).symm
    _ = (D.snd i j k ≫ D.left i k) ≫ D.baseMap i :=
      congrArg (· ≫ D.baseMap i) (D.tripleSquare i j k).w
    _ = _ := (Category.assoc _ _ _).trans
      ((congrArg (D.snd i j k ≫ ·) (D.square i k).w).trans (Category.assoc _ _ _).symm)

private noncomputable def cycle (i j k : D.index) : D.triple i j k ⟶ D.triple j k i := by
  let h := D.fst i j k ≫ D.transition i j
  let a := h ≫ D.left j i
  have over : a ≫ D.baseMap j = D.tripleBase i j k := by
    change ((D.fst i j k ≫ D.transition i j) ≫ D.left j i) ≫ _ = _
    rw [Category.assoc, Category.assoc]
    exact congrArg (D.fst i j k ≫ ·) (D.transition_over i j)
  let q := (D.square j k).lift a (D.snd i j k ≫ D.right i k) (over.trans (D.tripleOverThird i j k))
  exact (D.tripleSquare j k i).lift q h ((D.square j k).lift_fst _ _ _)

private theorem cycle_fac (i j k : D.index) :
    D.cycle i j k ≫ D.snd j k i = D.fst i j k ≫ D.transition i j :=
  (D.tripleSquare j k i).lift_snd _ _ _

private theorem cycle_over (i j k : D.index) :
    D.cycle i j k ≫ D.tripleBase j k i = D.tripleBase i j k := by
  have h := congrArg (· ≫ D.baseMap j) (D.tripleSquare j k i).w
  calc
    _ = D.cycle i j k ≫ D.snd j k i ≫ D.pairBase j i := congrArg (D.cycle i j k ≫ ·)
      (by simpa only [Category.assoc] using h)
    _ = (D.fst i j k ≫ D.transition i j) ≫ D.pairBase j i :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.pairBase j i) (D.cycle_fac i j k))
    _ = _ := (Category.assoc _ _ _).trans (congrArg (D.fst i j k ≫ ·) (D.transition_over i j))

private theorem cycle_cocycle (i j k : D.index) :
    D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j = 𝟙 _ := by
  apply (cancel_mono (D.fst i j k)).mp
  apply D.pair_ext i j
  · have eq : ((D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j) ≫ D.fst i j k) ≫
        D.pairBase i j = D.tripleBase i j k := by
      simp only [Category.assoc]
      change D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j ≫ D.tripleBase i j k = _
      rw [D.cycle_over, D.cycle_over, D.cycle_over]
    exact eq.symm ▸ D.triple_invertible i j k
  · simp only [Category.assoc, Category.id_comp]
    change D.cycle i j k ≫ D.cycle j k i ≫ D.cycle k i j ≫ D.tripleBase i j k = _
    rw [D.cycle_over, D.cycle_over, D.cycle_over]

/-- Pairwise restrictions of the affine blowups glue by their universal
properties, also when intersections of affine opens of the base are nonaffine. -/
noncomputable def glueData : SheafedSpace.GlueData PointedCommMonCat.{d} where
  J := D.index
  U i := (D.piece i).toSheafedSpace
  V ij := (D.pair ij.1 ij.2).toSheafedSpace
  f i j := (D.left i j).val
  f_id := D.left_self_iso
  t i j := (D.transition i j).val
  t_id i := congrArg Subtype.val (D.transition_self i)
  t' i j k := (D.cycle i j k).val
  t_fac i j k := congrArg Subtype.val (D.cycle_fac i j k)
  cocycle i j k := congrArg Subtype.val (D.cycle_cocycle i j k)
  f_open i j := inferInstanceAs (SheafedSpace.IsOpenImmersion (D.left i j).val)

/-- The blowup obtained by gluing the blowups of the affine presentations. -/
noncomputable def blowup : PointedMonoidScheme.{d} :=
  PointedMonoidScheme.glue D.glueData D.piece (fun _ => Iso.refl _)

/-- Inclusion of the blowup of one member of the base cover. -/
noncomputable def inclusion (i : D.index) : D.piece i ⟶ D.blowup :=
  PointedMonoidScheme.glueι D.glueData D.piece (fun _ => Iso.refl _) i

instance inclusion_open (i : D.index) : SheafedSpace.IsOpenImmersion (D.inclusion i).val :=
  PointedMonoidScheme.glueι_isOpenImmersion _ _ _ _

theorem inclusion_covers (x : D.blowup.toSheafedSpace) :
    ∃ i, x ∈ Set.range (D.inclusion i).val.hom.base :=
  PointedMonoidScheme.glueι_jointly_surjective D.glueData D.piece (fun _ => Iso.refl _) x

private theorem base_compatible (i j : D.index) :
    D.glueData.f i j ≫ (Iso.refl _).inv ≫ (D.baseMap i).val =
      D.glueData.t i j ≫ D.glueData.f j i ≫ (Iso.refl _).inv ≫ (D.baseMap j).val := by
  simp only [Iso.refl_inv, Category.id_comp]
  exact congrArg Subtype.val (D.transition_over i j).symm

/-- The structural morphism to the original scheme. -/
noncomputable def blowupMap : D.blowup ⟶ Y :=
  PointedMonoidScheme.glueDesc D.glueData D.piece (fun _ => Iso.refl _) Y D.baseMap
    D.base_compatible

theorem inclusion_over (i : D.index) : D.inclusion i ≫ D.blowupMap = D.baseMap i :=
  PointedMonoidScheme.glueι_glueDesc _ _ _ _ _ _ _

private theorem glued_transition (i j : D.index) :
    D.left i j ≫ D.inclusion i = D.transition i j ≫ D.left j i ≫ D.inclusion j := by
  apply Subtype.ext
  have H := D.glueData.toGlueData.glue_condition i j
  change (D.left i j).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι i =
    (D.transition i j).val ≫ (D.left j i).val ≫ 𝟙 _ ≫ D.glueData.toGlueData.ι j
  simp only [Category.id_comp]
  exact H.symm

/-- The ideal extended to the glued blowup is locally free of rank one. -/
theorem blowup_invertible : (I.extend D.blowupMap).IsInvertible := by
  intro x
  obtain ⟨i, y, hy⟩ := D.inclusion_covers x
  obtain ⟨B, j, hj, ⟨z, hz⟩, H⟩ := D.piece_invertible i y
  refine ⟨B, j ≫ D.inclusion i,
    inferInstanceAs (SheafedSpace.IsOpenImmersion (j.val ≫ (D.inclusion i).val)),
    ⟨z, (congrArg (D.inclusion i).val.hom.base hz).trans hy⟩, ?_⟩
  rw [← extend_comp, Category.assoc, D.inclusion_over, extend_comp]
  exact H

private theorem affine_universal {B : Type d} [CommMonoidWithZero B] (f : affine B ⟶ Y)
    (H : (I.extend f).IsInvertible) : ∃! l : affine B ⟶ D.blowup, l ≫ D.blowupMap = f := by
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    obtain ⟨l⟩ := emptyAffine_exists_hom (B := B) D.blowup
    exact ⟨l, emptyAffine_hom_ext _ _, fun _ _ => emptyAffine_hom_ext _ _⟩
  | inr _ =>
    obtain ⟨i, hi⟩ := D.covers (f.val.hom.base PointedMonoidSpectrum.maximalPoint)
    obtain ⟨a, ha⟩ := affine_factors_open f (D.incl i) hi
    obtain ⟨u, hu, _⟩ := D.uniqueLift i a (ha.symm ▸ H)
    have huf : u ≫ D.baseMap i = f :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.incl i) hu).trans ha)
    refine ⟨u ≫ D.inclusion i, (Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) (D.inclusion_over i)).trans huf), ?_⟩
    intro m hm
    obtain ⟨j, hj⟩ := D.inclusion_covers (m.val.hom.base PointedMonoidSpectrum.maximalPoint)
    obtain ⟨v, hv⟩ := affine_factors_open m (D.inclusion j) hj
    have hvf : v ≫ D.baseMap j = f :=
      (congrArg (v ≫ ·) (D.inclusion_over j).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ D.blowupMap) hv).trans hm))
    obtain ⟨l, hl, _⟩ := (D.square j i).exists_lift v a (hvf.trans ha.symm)
    let n := l ≫ D.transition j i ≫ D.left i j
    have en : n ≫ D.baseMap i = f := by
      calc
        _ = l ≫ D.transition j i ≫ D.pairBase i j := by simp only [n, Category.assoc, pairBase]
        _ = l ≫ D.pairBase j i := congrArg (l ≫ ·) (D.transition_over j i)
        _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.baseMap j) hl).trans hvf)
    have hnu : n = u := D.piece_ext i n u (en.symm ▸ H) (en.trans huf.symm)
    calc
      m = v ≫ D.inclusion j := hv.symm
      _ = (l ≫ D.left j i) ≫ D.inclusion j := congrArg (· ≫ D.inclusion j) hl.symm
      _ = l ≫ D.transition j i ≫ D.left i j ≫ D.inclusion i :=
        (Category.assoc _ _ _).trans (congrArg (l ≫ ·) (D.glued_transition j i))
      _ = n ≫ D.inclusion i := by simp only [n, Category.assoc]
      _ = _ := congrArg (· ≫ D.inclusion i) hnu

/-- Terminality of the global blowup among schemes on which the extended
ideal is invertible as a sheaf with its pointed scalar action. -/
theorem blowup_terminal (T : PointedMonoidScheme.{d}) (f : T ⟶ Y) (H : (I.extend f).IsInvertible) :
    ∃! l : T ⟶ D.blowup, l ≫ D.blowupMap = f := by
  apply existsUnique_lift_of_affine_opens
  intro B j hj
  exact D.affine_universal (j ≫ f) ((extend_comp I j f).symm ▸ H.extend_open j)


private theorem pair_point (i j : D.index) (a : (D.piece i).toSheafedSpace)
    (b : (affine (D.coord j)).toSheafedSpace)
    (eq : (D.baseMap i).val.hom.base a = (D.incl j).val.hom.base b) :
    ∃ z : (D.pair i j).toSheafedSpace, (D.left i j).val.hom.base z = a := by
  let F := SheafedSpace.forget PointedCommMonCat.{d}
  let f := (D.baseMap i).val
  let g := (D.incl j).val
  let e := (TopCat.pullbackConeIsLimit (F.map f) (F.map g)).conePointUniqueUpToIso
    (isLimitOfHasPullbackOfPreservesLimit F f g)
  let z : (TopCat.pullbackCone (F.map f) (F.map g)).pt := ⟨⟨a, b⟩, eq⟩
  exact ⟨e.hom z, ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp (TopCat.pullbackConeIsLimit _ _)
      (isLimitOfHasPullbackOfPreservesLimit F f g) WalkingCospan.left) z⟩

/-- The affine-base blowup pieces are the full inverse images of the opens
on which the original ideal was presented. -/
theorem inclusion_range (i : D.index) : Set.range (D.inclusion i).val.hom.base =
    D.blowupMap.val.hom.base ⁻¹' Set.range (D.incl i).val.hom.base := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(D.projection i).val.hom.base a, (congrArg (fun m : D.piece i ⟶ Y =>
      m.val.hom.base a) (D.inclusion_over i)).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨j, a, rfl⟩ := D.inclusion_covers x
    obtain ⟨z, hz⟩ := D.pair_point j i a b ((congrArg (fun m : D.piece j ⟶ Y =>
      m.val.hom.base a) (D.inclusion_over j)).symm.trans hb.symm)
    refine ⟨(D.transition j i ≫ D.left i j).val.hom.base z, ?_⟩
    exact (congrArg (fun m : D.pair j i ⟶ D.blowup => m.val.hom.base z)
      (D.glued_transition j i).symm).trans (congrArg (D.inclusion j).val.hom.base hz)

/-- Restriction of the global blowup recovers the blowup of each affine
presentation in a Cartesian square of pointed monoid schemes. -/
theorem isPullback (i : D.index) :
    IsPullback (D.inclusion i) (D.projection i) D.blowupMap (D.incl i) := by
  apply IsPullback.of_isLimit' ⟨D.inclusion_over i⟩
  apply PullbackCone.isLimitAux'
  intro c
  have hr : Set.range c.fst.val.hom.base ⊆ Set.range (D.inclusion i).val.hom.base := by
    rw [D.inclusion_range]
    rintro _ ⟨x, rfl⟩
    exact ⟨c.snd.val.hom.base x, (congrArg (fun m : c.pt ⟶ Y => m.val.hom.base x) c.condition).symm⟩
  let l := PointedMonoidSheafedSpace.openImmersionLift (D.inclusion i).val c.fst.val hr
  have hl : l ≫ (D.inclusion i).val = c.fst.val :=
    PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  let q : c.pt ⟶ D.piece i := ⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _
    (hl ▸ c.fst.property)⟩
  have hq : q ≫ D.inclusion i = c.fst := Subtype.ext hl
  refine ⟨q, hq, (cancel_mono (D.incl i)).mp ?_, fun {_} hm _ =>
    (cancel_mono (D.inclusion i)).mp (hm.trans hq.symm)⟩
  calc
    (q ≫ D.projection i) ≫ D.incl i = q ≫ D.baseMap i := Category.assoc _ _ _
    _ = (q ≫ D.inclusion i) ≫ D.blowupMap := (congrArg (q ≫ ·) (D.inclusion_over i).symm).trans
      (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ D.blowupMap) hq).trans c.condition

/-- Unique valuative lifting on an arbitrary base for a family of locally
finite affine presentations, including generic maps into the center. -/
theorem valuative_existsUnique (hfin : ∀ i, (D.generators i).Finite)
    {V K : Type d} [CommMonoidWithZero V] [CommGroupWithZero K] (e : V →*₀ K)
    (he : Function.Injective e) (hV : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e)
    (g : affine V ⟶ Y) (f : affine K ⟶ D.blowup)
    (w : f ≫ D.blowupMap = affineMap e ≫ g) :
    ∃! l : affine V ⟶ D.blowup, l ≫ D.blowupMap = g ∧ affineMap e ≫ l = f := by
  have : Nontrivial V := ⟨0, 1, fun eq => zero_ne_one (α := K)
    ((map_zero e).symm.trans ((congrArg e eq).trans (map_one e)))⟩
  obtain ⟨i, hi⟩ := D.covers (g.val.hom.base PointedMonoidSpectrum.maximalPoint)
  obtain ⟨a, ha⟩ := affine_factors_open g (D.incl i) hi
  let φ := PointedMonoidSpectrum.coordinateMap a.val
  have eqa : affineMap φ = a := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap a.val a.property)
  have wf : f ≫ D.blowupMap = (affineMap e ≫ a) ≫ D.incl i :=
    w.trans ((congrArg (affineMap e ≫ ·) ha.symm).trans (Category.assoc _ _ _).symm)
  obtain ⟨k, hf, hk⟩ := (D.isPullback i).exists_lift f (affineMap e ≫ a) wf
  have H := affineBaseBlowup_valuative_existsUnique (D.generators i) e (hfin i) he hV φ k
    (hk.trans (congrArg (affineMap e ≫ ·) eqa.symm))
  obtain ⟨v, hv, _⟩ := H
  have hv' : v ≫ D.projection i = a := hv.1.trans eqa
  refine ⟨v ≫ D.inclusion i, ⟨(Category.assoc _ _ _).trans
    ((congrArg (v ≫ ·) (D.inclusion_over i)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.incl i) hv').trans ha))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.inclusion i) hv.2).trans hf)⟩, ?_⟩
  intro m hm
  obtain ⟨r, hr, hr'⟩ := (D.isPullback i).exists_lift m a (hm.1.trans ha.symm)
  have eg : affineMap e ≫ r = k := (cancel_mono (D.inclusion i)).mp
    ((Category.assoc _ _ _).trans ((congrArg (affineMap e ≫ ·) hr).trans (hm.2.trans hf.symm)))
  have rv := affineBaseBlowup_injective_test (D.generators i) e he r v (eg.trans hv.2.symm)
  exact hr.symm.trans (congrArg (· ≫ D.inclusion i) rv)

/-- Every point has compatible affine source and target charts on which the
blowup is given by a finite-type homomorphism of pointed monoids. -/
theorem locally_finiteType (hfin : ∀ i, (D.generators i).Finite) (x : D.blowup.toSheafedSpace) :
    ∃ (A B : PointedCommMonCat.{d}) (j : affine B ⟶ D.blowup) (i : affine A ⟶ Y) (k : A →*₀ B),
      SheafedSpace.IsOpenImmersion j.val ∧ SheafedSpace.IsOpenImmersion i.val ∧
        x ∈ Set.range j.val.hom.base ∧ j ≫ D.blowupMap = affineMap k ≫ i ∧ MonoidFiniteType k := by
  obtain ⟨i, y, hy⟩ := D.inclusion_covers x
  obtain ⟨u, z, hz⟩ := affineBaseBlowupChart_cover (D.generators i) y
  let j := affineBaseBlowupChart (D.generators i) u
  refine ⟨D.coord i, PointedCommMonCat.of _, j ≫ D.inclusion i, D.incl i, _, ?_,
    D.isOpen i, ⟨z, (congrArg (D.inclusion i).val.hom.base hz).trans hy⟩, ?_,
    blowupChartCoefficientMap_finiteType (D.generators i) u (hfin i)⟩
  · exact inferInstanceAs (SheafedSpace.IsOpenImmersion (j.val ≫ (D.inclusion i).val))
  · rw [Category.assoc, D.inclusion_over]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ D.incl i) (affineBaseBlowupChart_over (D.generators i) u))

private theorem preimage_open_image (i : D.index) (W : Set (PointedMonoidSpectrum (D.coord i))) :
    D.blowupMap.val.hom.base ⁻¹' ((D.incl i).val.hom.base '' W) =
      (D.inclusion i).val.hom.base '' ((D.projection i).val.hom.base ⁻¹' W) := by
  ext x
  constructor
  · rintro ⟨y, hy, eq⟩
    have hx : x ∈ Set.range (D.inclusion i).val.hom.base := (D.inclusion_range i).symm ▸ ⟨y, eq⟩
    obtain ⟨a, rfl⟩ := hx
    refine ⟨a, ?_, rfl⟩
    have h := (D.isOpen i).base_open.injective (eq.trans (congrArg
      (fun m : D.piece i ⟶ Y => m.val.hom.base a) (D.inclusion_over i)))
    change (D.projection i).val.hom.base a ∈ W
    exact h ▸ hy
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(D.projection i).val.hom.base a, ha, (congrArg
      (fun m : D.piece i ⟶ Y => m.val.hom.base a) (D.inclusion_over i)).symm⟩

/-- For an ideal with finite generating families on its affine cover, the
preimage of every quasi-compact open of the base is quasi-compact. -/
theorem isCompact_preimage (hfin : ∀ i, (D.generators i).Finite)
    (U : Set Y.toSheafedSpace) (hU : IsOpen U) (hc : IsCompact U) :
    IsCompact (D.blowupMap.val.hom.base ⁻¹' U) := by
  classical
  have h (x : U) : ∃ (W : Set Y.toSheafedSpace), x.val ∈ W ∧ W ⊆ U ∧ IsOpen W ∧
      IsCompact (D.blowupMap.val.hom.base ⁻¹' W) := by
    obtain ⟨i, y, hy⟩ := D.covers x.val
    let o := (D.incl i).val.hom.base
    have hpre : y ∈ o ⁻¹' U := by
      change (D.incl i).val.hom.base y ∈ U
      exact hy.symm ▸ x.property
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
      PointedMonoidSpectrum.principalOpen_basis.exists_subset_of_mem_open hpre
        (hU.preimage o.hom.continuous)
    let V := PointedMonoidSpectrum.basicOpen a
    refine ⟨o '' V, ⟨y, ha, hy⟩, Set.image_subset_iff.mpr hsub,
      (D.isOpen i).base_open.isOpenMap _ (PointedMonoidSpectrum.isOpen_basicOpen a), ?_⟩
    rw [D.preimage_open_image]
    exact (affineBaseBlowup_isCompact_preimage_basicOpen (D.generators i) (hfin i) a).image
      (D.inclusion i).val.hom.base.hom.continuous
  choose W hw hsub hop hk using h
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover W hop (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hw _⟩)
  have eq : U = ⋃ x ∈ t, W x :=
    ht.antisymm (Set.iUnion_subset fun x => Set.iUnion_subset fun _ => hsub x)
  rw [eq, Set.preimage_iUnion₂]
  exact t.finite_toSet.isCompact_biUnion (fun x _ => hk x)

/-- The relative diagonal of the global blowup is representably closed on
affine tests. Over a base chart the closed equalizer is the affine quotient
computed by the two standard chart coordinates. -/
theorem hasClosedDiagonal : HasClosedDiagonal D.blowupMap := by
  intro B f g w
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    let k := MonoidWithZeroHom.id B
    have ik : affineMap k = 𝟙 _ := Subtype.ext PointedMonoidSpectrum.affineSheafedSpaceMap_id
    refine ⟨B, k, Function.surjective_id, emptyAffine_hom_ext _ _, ?_⟩
    intro T t _
    rw [ik]
    exact ⟨t, Category.comp_id _, fun l h => (Category.comp_id l).symm.trans h⟩
  | inr _ =>
    let base := f ≫ D.blowupMap
    obtain ⟨i, hi⟩ := D.covers (base.val.hom.base PointedMonoidSpectrum.maximalPoint)
    obtain ⟨a, ha⟩ := affine_factors_open base (D.incl i) hi
    obtain ⟨l, hl, hl'⟩ := (D.isPullback i).exists_lift f a ha.symm
    obtain ⟨r, hr, hr'⟩ := (D.isPullback i).exists_lift g a (w.symm.trans ha.symm)
    obtain ⟨C, k, hk, eq, lift⟩ := affineBaseBlowup_hasClosedDiagonal (D.generators i) B l r
      (hl'.trans hr'.symm)
    have comp {T : PointedMonoidScheme.{d}} (m : T ⟶ affine B) :
        m ≫ f = m ≫ g ↔ m ≫ l = m ≫ r := by
      rw [← hl, ← hr, ← Category.assoc, ← Category.assoc]
      exact cancel_mono (D.inclusion i)
    exact ⟨C, k, hk, (comp (affineMap k)).mpr eq, fun T t H => lift T t ((comp t).mp H)⟩

/-- On every open subscheme where the ideal is already invertible, its inverse
image in the blowup is that open subscheme itself. -/
theorem isPullback_of_invertible {U : PointedMonoidScheme.{d}} (o : U ⟶ Y)
    [SheafedSpace.IsOpenImmersion o.val] (H : (I.extend o).IsInvertible) :
    ∃ l : U ⟶ D.blowup, IsPullback l (𝟙 _) D.blowupMap o := by
  obtain ⟨l, hl, _⟩ := D.blowup_terminal U o H
  let r := openBaseChangeFst D.blowupMap o
  let s := openBaseChangeSnd D.blowupMap o
  have pb : IsPullback r s D.blowupMap o := openBaseChange_isPullback _ _
  have hR : (I.extend (r ≫ D.blowupMap)).IsInvertible :=
    (extend_comp I r D.blowupMap).symm ▸ D.blowup_invertible.extend_open r
  have eq : s ≫ l = r := (D.blowup_terminal _ _ hR).unique
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hl).trans pb.w.symm)) rfl
  refine ⟨l, IsPullback.of_isLimit' ⟨hl.trans (Category.id_comp _).symm⟩ ?_⟩
  apply PullbackCone.isLimitAux'
  intro c
  let a := pb.lift c.fst c.snd c.condition
  have ha : a ≫ r = c.fst := pb.lift_fst _ _ _
  have ha' : a ≫ s = c.snd := pb.lift_snd _ _ _
  exact ⟨c.snd, (congrArg (· ≫ l) ha'.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) eq).trans ha)), Category.comp_id _, fun {m} _ hm =>
      (Category.comp_id m).symm.trans hm⟩

/-- In particular the structure map is the identity over every distinguished
generator open of every affine presentation. -/
theorem isPullback_generator (i : D.index) (u : D.generators i) :
    IsPullback (affineBaseBlowupPrincipalSection (D.generators i) u ≫ D.inclusion i) (𝟙 _)
      D.blowupMap (affineMap (MonoidWithZeroHom.ofClass
        (Localization.Away.monoidOf (u : D.coord i))) ≫ D.incl i) :=
  (affineBaseBlowup_isPullback_principal (D.generators i) u).paste_horiz (D.isPullback i)


end AffineBlowupCover

/-- Finite affine presentations of an ideal sheaf. The sheaf on each member of
the covering is the associated ideal sheaf of a finite set of coefficients. -/
def PointedMonoidScheme.IdealSheaf.HasFiniteAffinePresentations {Y : PointedMonoidScheme.{d}}
    (I : IdealSheaf Y) : Prop :=
  ∀ y : Y.toSheafedSpace, ∃ (A : PointedCommMonCat.{d}) (o : affine A ⟶ Y) (S : Set A),
    SheafedSpace.IsOpenImmersion o.val ∧ y ∈ Set.range o.val.hom.base ∧ S.Finite ∧
      I.extend o = affineGenerated S

/-- A sheaf with finite affine presentations admits a global terminal blowup.
Its structure map is of finite type and has unique valuative lifts. -/
theorem exists_blowup_of_finite_affine_presentations {Y : PointedMonoidScheme.{d}}
    (I : IdealSheaf Y) (h : I.HasFiniteAffinePresentations) :
    ∃ D : AffineBlowupCover I, (∀ i, (D.generators i).Finite) ∧
      (I.extend D.blowupMap).IsInvertible ∧
        ∀ (T : PointedMonoidScheme.{d}) (f : T ⟶ Y), (I.extend f).IsInvertible →
          ∃! l : T ⟶ D.blowup, l ≫ D.blowupMap = f := by
  choose A o S ho hr hf he using h
  let D : AffineBlowupCover I :=
    ⟨Y.toSheafedSpace, A, o, ho, fun y => ⟨y, hr y⟩, S, he⟩
  exact ⟨D, hf, D.blowup_invertible, D.blowup_terminal⟩

end NagataVerification


namespace NagataVerification.AffineBlowupCover

open PointedMonoidScheme CategoryTheory Limits
universe u
variable {Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y} (D : AffineBlowupCover I)

/-- The finite affine presentation hypothesis gives finite type in the sense of Definition 3.7. -/
theorem ofFiniteType (hfin : ∀ i, (D.generators i).Finite) : OfFiniteType D.blowupMap :=
  ⟨D.locally_finiteType hfin, D.isCompact_preimage hfin⟩

/-- Every valuation square has a lift, including when its generic map kills the ideal. -/
theorem hasValuativeExistence (hfin : ∀ i, (D.generators i).Finite) :
    HasValuativeExistence D.blowupMap := by
  intro R K _ _ e he b a w
  exact (D.valuative_existsUnique hfin e he.injective he.total b a w).exists

/-- The projection is closed on the congruence spaces of the blowup and its base. -/
theorem isClosedMap (hfin : ∀ i, (D.generators i).Finite) :
    IsClosedMap (CongruencePoint.map D.blowupMap) :=
  (D.hasValuativeExistence hfin).isClosedMap (D.ofFiniteType hfin).2

/-- The projection of every pullback square of the blowup is closed on congruence spaces. -/
theorem isClosedMap_baseChange (hfin : ∀ i, (D.generators i).Finite)
    {T P : PointedMonoidScheme.{u}} {g : T ⟶ Y} {a : P ⟶ D.blowup} {b : P ⟶ T}
    (sq : IsPullback a b D.blowupMap g) : IsClosedMap (CongruencePoint.map b) :=
  (D.hasValuativeExistence hfin).isClosedMap_baseChange (D.ofFiniteType hfin).2 sq

/-- The Rees-chart blowup of a finitely presented ideal is proper in the
sense of the article: separated, of finite type, and universally closed on
congruence spaces. -/
theorem isProper (hfin : ∀ i, (D.generators i).Finite) : IsProper D.blowupMap :=
  ⟨D.hasClosedDiagonal.isSeparated D.blowupMap, D.ofFiniteType hfin,
    (D.hasValuativeExistence hfin).isUniversallyClosed (D.ofFiniteType hfin).2⟩

end NagataVerification.AffineBlowupCover

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Over the complement of its vanishing locus, any ideal pulls back to
the unit ideal and is therefore locally free of rank one. -/
theorem isInvertible_extend_of_range_unitLocus (I : IdealSheaf Y) (f : X ⟶ Y)
    (h : Set.range f.val.hom.base ⊆ I.unitLocus) : (I.extend f).IsInvertible := by
  apply (isInvertible_iff_onAffineOpens _).mpr
  intro B j hj
  rw [← extend_comp]
  have hr : Set.range (j ≫ f).val.hom.base ⊆ I.unitLocus := by
    rintro _ ⟨x, rfl⟩
    exact h ⟨j.val.hom.base x, rfl⟩
  have h1 := I.one_mem_extend_of_range_unitLocus (j ≫ f) hr
  have h2 : 1 ∈ (affineGenerated {(1 : B)}).sections ⊤ := by
    have ht := (affineGenerated_le_iff {(1 : B)} _).mp le_rfl 1 (Set.mem_singleton _)
    exact (map_one (coefficientSection (⊤ : TopologicalSpace.Opens (PointedMonoidSpectrum B)))).symm ▸ ht
  have eq : I.extend (j ≫ f) = affineGenerated {(1 : B)} := by
    apply le_antisymm
    · exact fun U s _ => mem_of_one_mem_top _ h2 U s
    · exact fun U s _ => mem_of_one_mem_top _ h1 U s
  rw [eq]
  exact isFreeOfRankOne_principal 1 isUnit_one.isRegular.left

/-- Finite affine presentations can equivalently be tested on every affine open. -/
theorem hasFiniteAffinePresentations_iff_onAffineOpens (I : IdealSheaf X) :
    I.HasFiniteAffinePresentations ↔ ∀ (B : PointedCommMonCat.{u}) (j : affine B ⟶ X),
      SheafedSpace.IsOpenImmersion j.val → ∃ S : Set B, S.Finite ∧ I.extend j = affineGenerated S := by
  constructor
  · intro h B j hj
    cases subsingleton_or_nontrivial B with
    | inl _ =>
      refine ⟨∅, Set.finite_empty, ?_⟩
      apply IdealSheaf.ext
      intro U
      apply SetLike.ext
      intro s
      have hs (L : IdealSheaf (affine B)) : s ∈ L.sections U :=
        L.locality U s (fun x => ((spectrum_isEmpty_of_subsingleton (A := B)).false x.val).elim)
      exact ⟨fun _ => hs _, fun _ => hs _⟩
    | inr _ =>
      obtain ⟨C, o, S, ho, hx, hfin, hpres⟩ := h (j.val.hom.base maximalPoint)
      obtain ⟨k, hfac, _⟩ := affineOpen_factor_at_maximal j o hx
      refine ⟨k '' S, hfin.image k, ?_⟩
      rw [← hfac, extend_comp, hpres, affineGenerated_extend]
  · intro h x
    obtain ⟨B, j, hj, y, hy⟩ := exists_affineChart X x
    obtain ⟨S, hfin, hpres⟩ := h B j hj
    exact ⟨B, j, S, hj, ⟨y, hy⟩, hfin, hpres⟩

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.AffineBlowupCover

open CategoryTheory Limits PointedMonoidScheme
universe u
variable {Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y} (D : AffineBlowupCover I)

/-- The identity of the ordinary open complement of the center represents the
base change of the global blowup over this open. -/
theorem isPullback_unitLocus :
    ∃ l : Y.restrict I.unitLocus ⟶ D.blowup,
      IsPullback l (𝟙 _) D.blowupMap (Y.ofRestrict I.unitLocus) := by
  apply D.isPullback_of_invertible
  apply I.isInvertible_extend_of_range_unitLocus
  rintro _ ⟨x, rfl⟩
  exact x.property

end NagataVerification.AffineBlowupCover

namespace NagataVerification

open CategoryTheory CategoryTheory.Limits PointedMonoidScheme
universe u

/-- The global assertions of Lemma 4.4 in a single statement. The map is proper,
is terminal for invertible extensions of the ideal, and pulls back to the
identity over the complement of the ordinary vanishing locus. -/
theorem exists_proper_blowup {Y : PointedMonoidScheme.{u}} (I : IdealSheaf Y)
    (h : I.HasFiniteAffinePresentations) :
    ∃ D : AffineBlowupCover I, IsProper D.blowupMap ∧ (I.extend D.blowupMap).IsInvertible ∧
      (∀ (T : PointedMonoidScheme.{u}) (f : T ⟶ Y), (I.extend f).IsInvertible →
        ∃! l : T ⟶ D.blowup, l ≫ D.blowupMap = f) ∧
      ∃ l : Y.restrict I.unitLocus ⟶ D.blowup,
        IsPullback l (𝟙 _) D.blowupMap (Y.ofRestrict I.unitLocus) := by
  obtain ⟨D, hfin, hI, hUniversal⟩ := exists_blowup_of_finite_affine_presentations I h
  exact ⟨D, D.isProper hfin, hI, hUniversal, D.isPullback_unitLocus⟩

end NagataVerification
