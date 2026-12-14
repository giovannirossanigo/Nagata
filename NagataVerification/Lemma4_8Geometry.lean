import NagataVerification.Lemma4_4

set_option linter.style.header false

/-!
# Lemma 4.8 — the two scheme charts

The affine-coordinate witness in Lemma4_8.lean describes the designated standard
opens of the two glued blowups constructed in Lemma4_4.lean.
-/

namespace NagataVerification

open CategoryTheory PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u

private abbrev Chart {A : Type u} [CommMonoidWithZero A] (S : Set A) (a : S) :=
  blowupChart (Localization.Away.monoidOf a.val) ⟨a.val, Submonoid.mem_powers _⟩ S

/-- Two injective monoid homomorphisms with the same image identify their
sources, compatibly with the embeddings. -/
private theorem equiv_of_same_image {C P L : Type u}
    [CommMonoidWithZero C] [CommMonoidWithZero P] [CommMonoidWithZero L]
    (b : C →*₀ L) (k : P →*₀ L) (hb : Function.Injective b) (hk : Function.Injective k)
    (he : Set.range b = Set.range k) : ∃ e : C ≃* P, ∀ c, k (e c) = b c := by
  obtain ⟨g, hg⟩ := factorThroughInjective b k hk (fun c => by
    change b c ∈ Set.range k
    rw [← he]
    exact Set.mem_range_self c)
  have inj : Function.Injective g := fun a c eq =>
    hb ((hg a).symm.trans ((congrArg k eq).trans (hg c)))
  have sur : Function.Surjective g := by
    intro p
    have h : k p ∈ Set.range b := by rw [he]; exact Set.mem_range_self p
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hk ((hg c).trans hc)⟩
  exact ⟨MulEquiv.ofBijective g.toMonoidHom ⟨inj,sur⟩, hg⟩

private theorem affine_chart_iso {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (e : A ≃* B) : ∃ i : affine B ≅ affine A, i.hom = affineMap e.toMonoidWithZeroHom := by
  refine ⟨⟨affineMap e.toMonoidWithZeroHom, affineMap e.symm.toMonoidWithZeroHom, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    exact (affineSheafedSpaceMap_comp _ _).symm.trans
      ((congrArg affineSheafedSpaceMap (show e.toMonoidWithZeroHom.comp e.symm.toMonoidWithZeroHom =
        MonoidWithZeroHom.id B from MonoidWithZeroHom.ext e.apply_symm_apply)).trans affineSheafedSpaceMap_id)
  · apply Subtype.ext
    exact (affineSheafedSpaceMap_comp _ _).symm.trans
      ((congrArg affineSheafedSpaceMap (show e.symm.toMonoidWithZeroHom.comp e.toMonoidWithZeroHom =
        MonoidWithZeroHom.id A from MonoidWithZeroHom.ext e.symm_apply_apply)).trans affineSheafedSpaceMap_id)

/-- The gluing map of a specified Rees chart is an open immersion over the base,
also when its coordinates are presented using a different localization. -/
private theorem chart_iso_over {A B L M : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero L] [CommMonoidWithZero M] (S : Set A) (a : S)
    (f : Submonoid.LocalizationMap.AwayMap a.val L) (b : L →*₀ M) (hb : Function.Injective b)
    (k : B →*₀ M) (hk : Function.Injective k)
    (g : A →*₀ B) (fac : ∀ x, k (g x) = b (f x))
    (eq : (blowupChart f ⟨a.val, Submonoid.mem_powers _⟩ S).map b.toMonoidHom = MonoidHom.mrange k) :
    ∃ e : affine B ≅ affine (Chart S a),
      e.hom ≫ affineBaseBlowupChart S a ≫ affineBaseBlowupMap S = affineMap g := by
  let E := Localization.mulEquivOfQuotient f
  have he (x : A) : E ((Localization.Away.monoidOf a.val) x) = f x :=
    Localization.mulEquivOfQuotient_monoidOf x
  let m : Chart S a →*₀ M := (b.comp E.toMonoidWithZeroHom).comp
    { toFun := Subtype.val, map_one' := rfl, map_zero' := rfl, map_mul' := fun _ _ => rfl }
  have H (z : Localization.Away a.val) : z ∈ Chart S a ↔
      E z ∈ blowupChart f ⟨a.val, Submonoid.mem_powers _⟩ S := by
    rw [mem_blowupChart_iff, mem_blowupChart_iff]
    constructor
    · rintro ⟨n,b,hb,eq⟩
      exact ⟨n,b,hb,by simpa only [map_mul, he] using congrArg E eq⟩
    · rintro ⟨n,b,hb,eq⟩
      exact ⟨n,b,hb,E.injective (by simpa only [map_mul, he] using eq)⟩
  have range : Set.range m = Set.range k := by
    ext z
    change (∃ c : Chart S a, b (E c.val) = z) ↔ z ∈ MonoidHom.mrange k
    rw [← eq]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨E c.val, (H _).mp c.property, hc⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨E.symm v,(H _).mpr (by rw [E.apply_symm_apply]; exact hv)⟩, congrArg b (E.apply_symm_apply v)⟩
  obtain ⟨e, co⟩ := equiv_of_same_image m k (hb.comp (E.injective.comp Subtype.val_injective)) hk range
  obtain ⟨i, hi⟩ := affine_chart_iso e
  refine ⟨i, ?_⟩
  rw [hi, affineBaseBlowupChart_over]
  apply Subtype.ext
  exact (affineSheafedSpaceMap_comp _ _).symm.trans (congrArg affineSheafedSpaceMap
    (MonoidWithZeroHom.ext fun x => hk ((co _).trans ((congrArg b (he x)).trans (fac x).symm))))

end NagataVerification
namespace NagataVerification

open CategoryTheory PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u

private theorem open_of_chart_iso {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (S : Set A) (a : S) (g : A →*₀ B) (e : affine B ≅ affine (Chart S a))
    (fac : e.hom ≫ affineBaseBlowupChart S a ≫ affineBaseBlowupMap S = affineMap g) :
    ∃ j : affine B ⟶ affineBaseBlowup S, SheafedSpace.IsOpenImmersion j.val ∧
      Set.range j.val.hom.base = Set.range (affineBaseBlowupChart S a).val.hom.base ∧
      j ≫ affineBaseBlowupMap S = affineMap g := by
  let c := affineBaseBlowupChart S a
  have iso : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
  refine ⟨e.hom ≫ c, inferInstanceAs (SheafedSpace.IsOpenImmersion (e.hom.val ≫ c.val)), ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨e.hom.val.hom.base x, rfl⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨e.inv.val.hom.base y, congrArg (fun m : affine (Chart S a) ⟶ affineBaseBlowup S =>
        m.val.hom.base y) (e.inv_hom_id_assoc c)⟩
  · exact (Category.assoc _ _ _).trans fac

/-- The two coordinate identifications of Lemma 4.8 are identifications with
the specified open charts of the scheme blowups. Each chart map commutes with
its structural map to the base of that blowup. -/
theorem monoid_fraction_charts_schemes {A B AS L LB : Type u}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero AS]
    [CommMonoidWithZero L] [CommMonoidWithZero LB] (g : A →*₀ B) (t s : A)
    (fS : Submonoid.LocalizationMap.AwayMap s AS)
    (fA : Submonoid.LocalizationMap.AwayMap (t * s) L)
    (fB : Submonoid.LocalizationMap.AwayMap (g t) LB)
    (e : LB ≃* L) (he : ∀ a, e (fB (g a)) = fA a)
    (htA : ∀ a b : A, t * a = t * b → a = b) (htB : ∀ a b : B, g t * a = g t * b → a = b)
    (fg : MonoidFiniteType g) :
    ∃ w : FractionChartsWitness g t s fS fA
        ((MonoidWithZeroHom.ofClass e).comp (MonoidWithZeroHom.ofClass fB)),
      (∃ j : affine w.P ⟶ affineBaseBlowup {t ^ w.m, s}, SheafedSpace.IsOpenImmersion j.val ∧
        Set.range j.val.hom.base =
          Set.range (affineBaseBlowupChart {t ^ w.m,s} ⟨s,by simp⟩).val.hom.base ∧
        j ≫ affineBaseBlowupMap _ = affineMap w.coefficient) ∧
      (let n := (w.coefficient t) ^ w.N
       let S := insert n (Set.range w.numerators)
       ∃ j : affine B ⟶ affineBaseBlowup S, SheafedSpace.IsOpenImmersion j.val ∧
         Set.range j.val.hom.base = Set.range (affineBaseBlowupChart S ⟨n,Set.mem_insert _ _⟩).val.hom.base ∧
         j ≫ affineBaseBlowupMap _ = affineMap w.inclusion) := by
  obtain ⟨w⟩ := monoid_fraction_charts g t s fS fA fB e he htA htB fg
  refine ⟨w, ?_, ?_⟩
  · let u : ({t ^ w.m, s} : Set A) := ⟨s, by simp⟩
    obtain ⟨i, eq⟩ := chart_iso_over _ u fS w.fromAS w.fromAS_injective
      (MonoidWithZeroHom.ofClass w.localization) w.localization_injective w.coefficient
      (fun x => (w.base_compatibility x).trans (w.fromAS_compatibility x).symm) w.first_chart
    exact open_of_chart_iso _ u _ i eq
  · let n := (w.coefficient t) ^ w.N
    let S := insert n (Set.range w.numerators)
    let u : S := ⟨n, Set.mem_insert _ _⟩
    let loc : Submonoid.LocalizationMap.AwayMap n L :=
      { w.localization.toMonoidHom with isLocalizationMap := w.second_localization }
    let k := (MonoidWithZeroHom.ofClass e).comp (MonoidWithZeroHom.ofClass fB)
    have chart : (blowupChart loc ⟨u.val, Submonoid.mem_powers _⟩ S).map
        (MonoidWithZeroHom.id L).toMonoidHom = MonoidHom.mrange k := by
      rw [show (MonoidWithZeroHom.id L).toMonoidHom = MonoidHom.id L from rfl, Submonoid.map_id]
      rw [← w.second_chart]
      apply SetLike.ext
      intro z
      rw [mem_blowupChart_iff, mem_blowupChart_iff]
      rfl
    obtain ⟨i, hi⟩ := chart_iso_over S u loc (MonoidWithZeroHom.id L) Function.injective_id k
      w.ambient_injective w.inclusion w.localization_compatibility chart
    exact open_of_chart_iso S u _ i hi

end NagataVerification
