import NagataVerification.PointedMonoidSchemes

set_option linter.style.header false

/-!
# Definition 2.37 — ideal sheaves

This module constructs ideal sheaves from local section ideals, their
restriction and gluing, extension and contraction, and the affine criterion
for freeness of rank one. It identifies sections over principal opens with
localized coordinate ideals. Definition2_37Subobject proves that these ideals
are exactly the categorical subobjects of the regular pointed action.
-/

namespace NagataVerification.PointedMonoidSpectrum

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable (A : Type u) [CommMonoidWithZero A]

/-- An ideal subsheaf on an affine spectrum, expressed by local membership in section ideals. -/
structure AffineIdealSheaf where
  sections : ∀ U : Opens (PointedMonoidSpectrum A), SemigroupIdeal (structureSections U)
  zero_mem : ∀ U, 0 ∈ sections U
  restriction_mem : ∀ {U V : Opens (PointedMonoidSpectrum A)} (h : V ≤ U)
    (s : structureSections U), s ∈ sections U → structureRestriction h s ∈ sections V
  locality : ∀ (U : Opens (PointedMonoidSpectrum A)) (s : structureSections U),
    (∀ x : U, ∃ (V : Opens (PointedMonoidSpectrum A)) (h : V ≤ U),
      x.val ∈ V ∧ structureRestriction h s ∈ sections V) → s ∈ sections U

namespace AffineIdealSheaf

variable {A} (I : AffineIdealSheaf A)

/-- Sections of the ideal, as a pointed set. -/
abbrev Sections (U : Opens (PointedMonoidSpectrum A)) := I.sections U

instance (U : Opens (PointedMonoidSpectrum A)) : Zero (I.Sections U) :=
  ⟨⟨0, I.zero_mem U⟩⟩

/-- Restriction of ideal sections. -/
noncomputable def restriction {U V : Opens (PointedMonoidSpectrum A)} (h : V ≤ U)
    (s : I.Sections U) : I.Sections V :=
  ⟨structureRestriction h s.val, I.restriction_mem h s.val s.property⟩

/-- The ideal presheaf with its actual restriction maps. -/
noncomputable def presheaf : TopCat.Presheaf (Type u) (TopCat.of (PointedMonoidSpectrum A)) where
  obj U := I.Sections U.unop
  map i := ↾(I.restriction i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Ideal sections glue uniquely, using local membership and the structure-sheaf gluing theorem. -/
theorem unique_gluing {ι : Type u} (U : ι → Opens (PointedMonoidSpectrum A))
    (s : ∀ i, I.Sections (U i))
    (h : ∀ i j, I.restriction (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      I.restriction (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! gl : I.Sections (iSup U), ∀ i, I.restriction (le_iSup U i) gl = s i := by
  obtain ⟨gl, hgl, hu⟩ := structureSections_unique_gluing U (fun i => (s i).val)
    (fun i j => congrArg Subtype.val (h i j))
  have hmem : gl ∈ I.sections (iSup U) := by
    apply I.locality
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    exact ⟨U i, le_iSup U i, hi, (hgl i).symm ▸ (s i).property⟩
  refine ⟨⟨gl, hmem⟩, fun i => Subtype.ext (hgl i), ?_⟩
  intro t ht
  apply Subtype.ext
  exact hu t.val (fun i => congrArg Subtype.val (ht i))

/-- The section ideals form a genuine sheaf of sets. -/
theorem presheaf_isSheaf : I.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro ι U s h
  exact I.unique_gluing U s h

/-- The underlying sheaf of the affine ideal. -/
noncomputable def sheaf : TopCat.Sheaf (Type u) (TopCat.of (PointedMonoidSpectrum A)) :=
  ⟨I.presheaf, I.presheaf_isSheaf⟩

/-- Inclusion into the actual structure sheaf. -/
noncomputable def inclusion : I.sheaf ⟶ structureSheaf A :=
  ⟨{ app := fun _ => ↾Subtype.val
     naturality := fun _ _ _ => rfl }⟩

/-- Inclusion of ideal sections is injective on every open. -/
theorem inclusion_injective (U : Opens (PointedMonoidSpectrum A)) :
    Function.Injective (I.inclusion.hom.app (op U)) :=
  Subtype.val_injective

/-- The inclusion is a monomorphism of actual sheaves. -/
instance inclusion_mono : Mono I.inclusion where
  right_cancellation g h he := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact congrArg (fun k => k.hom.app U s) he

/-- Restriction preserves the distinguished zero section. -/
theorem restriction_zero {U V : Opens (PointedMonoidSpectrum A)} (h : V ≤ U) :
    I.restriction h 0 = 0 := Subtype.ext (map_zero (structureRestriction h))

/-- Multiplication by regular sections gives the ideal its structure-sheaf action. -/
def action (U : Opens (PointedMonoidSpectrum A)) (a : structureSections U)
    (s : I.Sections U) : I.Sections U :=
  ⟨a * s.val, (I.sections U).mul_mem a s.property⟩

theorem action_one (U : Opens (PointedMonoidSpectrum A)) (s : I.Sections U) :
    I.action U 1 s = s := Subtype.ext (one_mul s.val)

theorem action_mul (U : Opens (PointedMonoidSpectrum A)) (a b : structureSections U)
    (s : I.Sections U) : I.action U (a * b) s = I.action U a (I.action U b s) :=
  Subtype.ext (mul_assoc a b s.val)

theorem action_zero (U : Opens (PointedMonoidSpectrum A)) (s : I.Sections U) :
    I.action U 0 s = 0 := Subtype.ext (zero_mul s.val)

theorem action_restrict {U V : Opens (PointedMonoidSpectrum A)} (h : V ≤ U)
    (a : structureSections U) (s : I.Sections U) :
    I.restriction h (I.action U a s) =
      I.action V (structureRestriction h a) (I.restriction h s) :=
  Subtype.ext (map_mul (structureRestriction h) a s.val)

end AffineIdealSheaf
end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
noncomputable section
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Extension of a coordinate ideal to the localization at a prime. -/
def primeIdealExtension (I : SemigroupIdeal A) (p : PointedMonoidSpectrum A) :
    SemigroupIdeal (PrimeLocalization p) :=
  SemigroupIdeal.closure (Localization.monoidOf p.primeComplement '' (I : Set A))

/-- The zero germ belongs to every extension of a pointed ideal. -/
theorem primeIdealExtension_zero (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (p : PointedMonoidSpectrum A) : 0 ∈ primeIdealExtension I p := by
  apply SemigroupIdeal.subset_closure
  exact ⟨0, hI, map_zero (Localization.monoidOf p.primeComplement)⟩

/-- The ideal sheaf associated with a coordinate ideal, using membership at every prime. -/
def idealSheafOfIdeal (I : SemigroupIdeal A) (hI : 0 ∈ I) : AffineIdealSheaf A where
  sections U :=
    { carrier := {s | ∀ p : U, s.val p ∈ primeIdealExtension I p.val}
      smul_mem' a s hs := fun p => (primeIdealExtension I p.val).mul_mem (a.val p) (hs p) }
  zero_mem U := fun p => primeIdealExtension_zero I hI p.val
  restriction_mem h s hs := fun p => hs ⟨p.val, h p.property⟩
  locality U s hs := by
    intro p
    obtain ⟨V, hVU, hpV, hv⟩ := hs p
    exact hv ⟨p.val, hpV⟩

/-- A coefficient from the coordinate ideal gives an ideal section on every open. -/
theorem coefficient_mem_idealSheafOfIdeal (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (U : Opens (PointedMonoidSpectrum A)) (a : A) (ha : a ∈ I) :
    coefficientSection U a ∈ (idealSheafOfIdeal I hI).sections U := by
  intro p
  exact SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩

/-- Inclusion of coordinate ideals induces inclusion of their associated section ideals. -/
theorem idealSheafOfIdeal_mono {I J : SemigroupIdeal A} (hI : 0 ∈ I) (hJ : 0 ∈ J)
    (h : I ≤ J) (U : Opens (PointedMonoidSpectrum A)) :
    (idealSheafOfIdeal I hI).sections U ≤ (idealSheafOfIdeal J hJ).sections U := by
  intro s hs p
  apply SemigroupIdeal.closure_mono (Set.image_mono h) (hs p)

end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
noncomputable section
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- A homomorphism sends a generated ideal into any ideal containing the generator images. -/
theorem map_mem_idealClosure (f : A →*₀ B) (S : Set A) (J : SemigroupIdeal B)
    (h : ∀ a ∈ S, f a ∈ J) {z : A} (hz : z ∈ SemigroupIdeal.closure S) : f z ∈ J := by
  obtain ⟨b, a, ha, rfl⟩ := SemigroupIdeal.mem_closure''.mp hz
  rw [map_mul]
  exact J.mul_mem (f b) (h a ha)

/-- The localization at the nonunit prime has a pointed retraction to the coordinate monoid. -/
def maximalLocalizationRetraction [Nontrivial A] :
    PrimeLocalization (maximalPoint (A := A)) →*₀ A :=
  (Localization.monoidOf (maximalPoint (A := A)).primeComplement).lift₀
    (MonoidWithZeroHom.id A) (fun s => by
      by_contra h
      exact s.property h)

/-- The maximal-prime retraction fixes coefficients. -/
theorem maximalLocalizationRetraction_coefficient [Nontrivial A] (a : A) :
    maximalLocalizationRetraction
      (Localization.monoidOf (maximalPoint (A := A)).primeComplement a) = a :=
  (Localization.monoidOf (maximalPoint (A := A)).primeComplement).lift_eq _ a

/-- Global coefficient membership in the associated ideal sheaf recovers the original ideal. -/
theorem coefficient_mem_idealSheafOfIdeal_top_iff (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (a : A) : coefficientSection ⊤ a ∈ (idealSheafOfIdeal I hI).sections ⊤ ↔ a ∈ I := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact (Subsingleton.elim (0 : A) a) ▸ hI
    · let _ := hA
      have hp := h ⟨maximalPoint, trivial⟩
      have hm := map_mem_idealClosure maximalLocalizationRetraction
        (Localization.monoidOf (maximalPoint (A := A)).primeComplement '' (I : Set A)) I
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact (maximalLocalizationRetraction_coefficient b).symm ▸ hb) hp
      exact (maximalLocalizationRetraction_coefficient a) ▸ hm
  · exact coefficient_mem_idealSheafOfIdeal I hI ⊤ a

end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
noncomputable section
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- Retraction from the maximal stalk on D(t) to the principal localization. -/
def principalMaximalRetraction (t : A) [Nontrivial (Localization.Away t)] :
    PrimeLocalization (principalMaximalPoint t).val →*₀ Localization.Away t :=
  (Localization.monoidOf (principalMaximalPoint t).val.primeComplement).lift₀
    (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t))
    (fun s => (unit_iff_avoids_principalMaximalPoint t s.val).mp s.property)

/-- The retraction from the maximal principal stalk preserves coefficients. -/
theorem principalMaximalRetraction_coefficient (t a : A)
    [Nontrivial (Localization.Away t)] :
    principalMaximalRetraction t
      (Localization.monoidOf (principalMaximalPoint t).val.primeComplement a) =
        Localization.Away.monoidOf t a :=
  (Localization.monoidOf (principalMaximalPoint t).val.primeComplement).lift_eq _ a

/-- Evaluating a principal section at its maximal point and retracting recovers its coordinate. -/
theorem principalMaximalRetraction_section (t : A) [Nontrivial (Localization.Away t)]
    (z : Localization.Away t) :
    principalMaximalRetraction t ((principalSectionMap t z).val (principalMaximalPoint t)) = z := by
  have h := localization_hom_ext (Localization.Away.monoidOf t)
    ((principalMaximalRetraction t).comp
      ((sectionEvaluation _ (principalMaximalPoint t)).comp (principalSectionMap t)))
    (MonoidWithZeroHom.id _) (fun a => by
      change principalMaximalRetraction t
        ((principalSectionMap t (Localization.Away.monoidOf t a)).val _) = _
      rw [principalSectionMap_coefficient]
      exact principalMaximalRetraction_coefficient t a)
  exact DFunLike.congr_fun h z

/-- The associated ideal sheaf has the expected localized ideal on every principal open. -/
theorem principalSection_mem_idealSheafOfIdeal_iff (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (t : A) (z : Localization.Away t) :
    principalSectionMap t z ∈ (idealSheafOfIdeal I hI).sections
      ⟨basicOpen t, isOpen_basicOpen t⟩ ↔
    z ∈ SemigroupIdeal.closure (Localization.Away.monoidOf t '' (I : Set A)) := by
  constructor
  · intro hz
    rcases subsingleton_or_nontrivial (Localization.Away t) with ht | ht
    · have hzero : (0 : Localization.Away t) ∈
          SemigroupIdeal.closure (Localization.Away.monoidOf t '' (I : Set A)) :=
        SemigroupIdeal.subset_closure ⟨0, hI, map_zero (Localization.Away.monoidOf t)⟩
      exact (Subsingleton.elim (0 : Localization.Away t) z) ▸ hzero
    · let _ := ht
      have hp := hz (principalMaximalPoint t)
      have hm := map_mem_idealClosure (principalMaximalRetraction t)
        (Localization.monoidOf (principalMaximalPoint t).val.primeComplement '' (I : Set A))
        (SemigroupIdeal.closure (Localization.Away.monoidOf t '' (I : Set A)))
        (by
          rintro _ ⟨a, ha, rfl⟩
          rw [principalMaximalRetraction_coefficient]
          exact SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩) hp
      exact (principalMaximalRetraction_section t z) ▸ hm
  · intro hz p
    exact map_mem_idealClosure ((sectionEvaluation _ p).comp (principalSectionMap t))
      (Localization.Away.monoidOf t '' (I : Set A)) (primeIdealExtension I p.val)
      (by
        rintro _ ⟨a, ha, rfl⟩
        change (principalSectionMap t (Localization.Away.monoidOf t a)).val p ∈ _
        rw [principalSectionMap_coefficient]
        exact SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩) hz

end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
noncomputable section
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- Extension of a finitely generated monoid ideal remains finitely generated. -/
theorem idealExtension_fg (f : A →*₀ B) (I : SemigroupIdeal A) (hI : I.FG) :
    (SemigroupIdeal.closure (f '' (I : Set A))).FG := by
  obtain ⟨S, hS, rfl⟩ := hI
  refine ⟨f '' S, hS.image f, ?_⟩
  apply le_antisymm
  · apply SemigroupIdeal.closure_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact map_mem_idealClosure f S (SemigroupIdeal.closure (f '' S))
      (fun b hb => SemigroupIdeal.subset_closure ⟨b, hb, rfl⟩) ha
  · apply SemigroupIdeal.closure_mono
    exact Set.image_mono SemigroupIdeal.subset_closure

/-- Actual ideal sections on D(t) are identified with the extended ideal in A[t⁻¹]. -/
def principalIdealSectionsEquiv (I : SemigroupIdeal A) (hI : 0 ∈ I) (t : A) :
    (SemigroupIdeal.closure (Localization.Away.monoidOf t '' (I : Set A))) ≃
      (idealSheafOfIdeal I hI).Sections ⟨basicOpen t, isOpen_basicOpen t⟩ where
  toFun z := ⟨principalSectionMap t z.val,
    (principalSection_mem_idealSheafOfIdeal_iff I hI t z.val).mpr z.property⟩
  invFun s := ⟨(principalSectionsEquiv t).symm s.val, by
    apply (principalSection_mem_idealSheafOfIdeal_iff I hI t _).mp
    have h := (principalSectionsEquiv t).apply_symm_apply s.val
    exact h.symm ▸ s.property⟩
  left_inv z := Subtype.ext ((principalSectionsEquiv t).symm_apply_apply z.val)
  right_inv s := Subtype.ext ((principalSectionsEquiv t).apply_symm_apply s.val)

/-- The principal-open coordinates of a finitely generated ideal sheaf are finitely generated. -/
theorem idealSheafOfIdeal_principal_fg (I : SemigroupIdeal A) (hI : I.FG) (t : A) :
    (SemigroupIdeal.closure (Localization.Away.monoidOf t '' (I : Set A))).FG :=
  idealExtension_fg (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)) I hI

end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidSpectrum

open TopologicalSpace
noncomputable section
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- On each principal open, ideal sections are generated by the original coefficient sections. -/
theorem idealSheafOfIdeal_sections_principal (I : SemigroupIdeal A) (hI : 0 ∈ I) (t : A) :
    (idealSheafOfIdeal I hI).sections ⟨basicOpen t, isOpen_basicOpen t⟩ =
      SemigroupIdeal.closure
        (coefficientSection ⟨basicOpen t, isOpen_basicOpen t⟩ '' (I : Set A)) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨z, rfl⟩ := (principalSectionMap_bijective t).surjective s
    have hz := (principalSection_mem_idealSheafOfIdeal_iff I hI t z).mp hs
    apply map_mem_idealClosure (principalSectionMap t)
      (Localization.Away.monoidOf t '' (I : Set A)) _ ?_ hz
    rintro _ ⟨a, ha, rfl⟩
    rw [principalSectionMap_coefficient]
    exact SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩
  · apply SemigroupIdeal.closure_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact coefficient_mem_idealSheafOfIdeal I hI _ a ha

/-- A finitely generated coordinate ideal gives finitely generated sections
on every principal open. -/
theorem idealSheafOfIdeal_sections_principal_fg (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (hfg : I.FG) (t : A) :
    ((idealSheafOfIdeal I hI).sections ⟨basicOpen t, isOpen_basicOpen t⟩).FG := by
  rw [idealSheafOfIdeal_sections_principal]
  exact idealExtension_fg (coefficientSection _) I hfg

end
end NagataVerification.PointedMonoidSpectrum

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable (X : PointedMonoidScheme.{u})

/-- The underlying set-valued structure sheaf of any pointed monoid scheme. -/
def structureSheafTypes : TopCat.Sheaf (Type u) X.toSheafedSpace.carrier :=
  ⟨X.toSheafedSpace.presheaf ⋙ forget PointedCommMonCat,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget PointedCommMonCat)
      X.toSheafedSpace.presheaf).mp X.toSheafedSpace.IsSheaf⟩

/-- An ideal sheaf on an arbitrary scheme, specified by its local section ideals. -/
structure IdealSheaf where
  sections : ∀ U : Opens X.toSheafedSpace,
    SemigroupIdeal (X.toSheafedSpace.presheaf.obj (op U))
  zero_mem : ∀ U, 0 ∈ sections U
  restriction_mem : ∀ {U V : Opens X.toSheafedSpace} (h : V ≤ U)
    (s : X.toSheafedSpace.presheaf.obj (op U)), s ∈ sections U →
      X.toSheafedSpace.presheaf.map (homOfLE h).op s ∈ sections V
  locality : ∀ (U : Opens X.toSheafedSpace) (s : X.toSheafedSpace.presheaf.obj (op U)),
    (∀ x : U, ∃ (V : Opens X.toSheafedSpace) (h : V ≤ U),
      x.val ∈ V ∧ X.toSheafedSpace.presheaf.map (homOfLE h).op s ∈ sections V) →
        s ∈ sections U

namespace IdealSheaf

variable {X} (I : IdealSheaf X)

abbrev Sections (U : Opens X.toSheafedSpace) := I.sections U

instance (U : Opens X.toSheafedSpace) : Zero (I.Sections U) := ⟨⟨0, I.zero_mem U⟩⟩

/-- Restrictions on the underlying ideal sections. -/
def restriction {U V : Opens X.toSheafedSpace} (h : V ≤ U)
    (s : I.Sections U) : I.Sections V :=
  ⟨X.toSheafedSpace.presheaf.map (homOfLE h).op s.val,
    I.restriction_mem h s.val s.property⟩

/-- The ideal's underlying presheaf on the whole scheme. -/
def presheaf : TopCat.Presheaf (Type u) X.toSheafedSpace.carrier where
  obj U := I.Sections U.unop
  map i := ↾(I.restriction i.unop.le)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (X.toSheafedSpace.presheaf.map_id U) s.val
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (X.toSheafedSpace.presheaf.map_comp i j) s.val

/-- Local ideal membership and the structure sheaf imply unique gluing on any scheme. -/
theorem presheaf_isSheaf : I.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro ι U s hs
  have hc : (structureSheafTypes X).presheaf.IsCompatible U (fun i => (s i).val) :=
    fun i j => congrArg Subtype.val (hs i j)
  obtain ⟨gl, hgl, hu⟩ := (structureSheafTypes X).existsUnique_gluing U
    (fun i => (s i).val) hc
  have hmem : gl ∈ I.sections (iSup U) := by
    apply I.locality
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    exact ⟨U i, le_iSup U i, hi, (hgl i).symm ▸ (s i).property⟩
  refine ⟨⟨gl, hmem⟩, fun i => Subtype.ext (hgl i), ?_⟩
  intro t ht
  apply Subtype.ext
  exact hu t.val (fun i => congrArg Subtype.val (ht i))

/-- The actual sheaf of ideal sections. -/
def sheaf : TopCat.Sheaf (Type u) X.toSheafedSpace.carrier :=
  ⟨I.presheaf, I.presheaf_isSheaf⟩

/-- Inclusion into the underlying structure sheaf. -/
def inclusion : I.sheaf ⟶ structureSheafTypes X :=
  ⟨{ app := fun _ => ↾Subtype.val
     naturality := fun _ _ _ => rfl }⟩

instance inclusion_mono : Mono I.inclusion where
  right_cancellation g h he := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact congrArg (fun k => k.hom.app U s) he

/-- Restrictions preserve the distinguished zero on a general ideal sheaf. -/
theorem restriction_zero {U V : Opens X.toSheafedSpace} (h : V ≤ U) :
    I.restriction h 0 = 0 :=
  Subtype.ext (map_zero (show X.toSheafedSpace.presheaf.obj (op U) →*₀
    X.toSheafedSpace.presheaf.obj (op V) from X.toSheafedSpace.presheaf.map (homOfLE h).op))

/-- Multiplication by regular sections acts on ideal sections. -/
def action (U : Opens X.toSheafedSpace) (a : X.toSheafedSpace.presheaf.obj (op U))
    (s : I.Sections U) : I.Sections U :=
  ⟨a * s.val, (I.sections U).mul_mem a s.property⟩

theorem action_one (U : Opens X.toSheafedSpace) (s : I.Sections U) :
    I.action U 1 s = s := Subtype.ext (one_mul s.val)

theorem action_mul (U : Opens X.toSheafedSpace)
    (a b : X.toSheafedSpace.presheaf.obj (op U)) (s : I.Sections U) :
    I.action U (a * b) s = I.action U a (I.action U b s) := Subtype.ext (mul_assoc a b s.val)

theorem action_zero (U : Opens X.toSheafedSpace) (s : I.Sections U) :
    I.action U 0 s = 0 := Subtype.ext (zero_mul s.val)

theorem action_restrict {U V : Opens X.toSheafedSpace} (h : V ≤ U)
    (a : X.toSheafedSpace.presheaf.obj (op U)) (s : I.Sections U) :
    I.restriction h (I.action U a s) =
      I.action V (X.toSheafedSpace.presheaf.map (homOfLE h).op a) (I.restriction h s) :=
  Subtype.ext (map_mul (show X.toSheafedSpace.presheaf.obj (op U) →*₀
    X.toSheafedSpace.presheaf.obj (op V) from X.toSheafedSpace.presheaf.map (homOfLE h).op) a s.val)

end IdealSheaf
end
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidSpectrum.AffineIdealSheaf

universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- The affine construction is an ideal sheaf on the corresponding actual monoid scheme. -/
noncomputable def toIdealSheaf (I : AffineIdealSheaf A) :
    PointedMonoidScheme.IdealSheaf (PointedMonoidScheme.affine A) where
  sections := I.sections
  zero_mem := I.zero_mem
  restriction_mem := I.restriction_mem
  locality := I.locality

/-- Passing to the general scheme definition preserves every section ideal exactly. -/
theorem toIdealSheaf_sections (I : AffineIdealSheaf A)
    (U : TopologicalSpace.Opens (PointedMonoidSpectrum A)) :
    I.toIdealSheaf.sections U = I.sections U := rfl

end NagataVerification.PointedMonoidSpectrum.AffineIdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : PointedMonoidScheme.{u}}

/-- Ideal sheaves are determined by their section ideals. -/
@[ext] theorem ext {I J : IdealSheaf X} (h : ∀ U, I.sections U = J.sections U) : I = J := by
  cases I
  cases J
  cases funext h
  rfl

/-- Restriction of an ideal sheaf to the actual open subscheme. -/
def restrict (I : IdealSheaf X) (U : Opens X.toSheafedSpace) : IdealSheaf (X.restrict U) where
  sections V := I.sections ((Opens.isOpenEmbedding U).functor.obj V)
  zero_mem V := I.zero_mem _
  restriction_mem h s hs := I.restriction_mem
    ((Opens.isOpenEmbedding U).functor.map (homOfLE h)).le s hs
  locality V s hs := by
    apply I.locality
    intro x
    obtain ⟨p, hpV, hpx⟩ := x.property
    obtain ⟨W, hWV, hpW, hmem⟩ := hs ⟨p, hpV⟩
    refine ⟨(Opens.isOpenEmbedding U).functor.obj W,
      ((Opens.isOpenEmbedding U).functor.map (homOfLE hWV)).le, ?_, hmem⟩
    exact ⟨p, hpW, hpx⟩

/-- Restricting an ideal uses exactly the section ideals on the corresponding ambient opens. -/
theorem restrict_sections (I : IdealSheaf X) (U : Opens X.toSheafedSpace)
    (V : Opens (X.restrict U).toSheafedSpace) :
    (I.restrict U).sections V = I.sections ((Opens.isOpenEmbedding U).functor.obj V) := rfl

/-- Ideal-sheaf membership can be checked after restriction to an open cover. -/
theorem mem_of_cover (I : IdealSheaf X) {ι : Type u} (U : ι → Opens X.toSheafedSpace)
    (hU : iSup U = ⊤) (V : Opens X.toSheafedSpace)
    (s : X.toSheafedSpace.presheaf.obj (op V))
    (hs : ∀ i, X.toSheafedSpace.presheaf.map
      (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op s ∈ I.sections (V ⊓ U i)) :
    s ∈ I.sections V := by
  apply I.locality
  intro x
  have hx : x.val ∈ iSup U := hU.symm ▸ (show x.val ∈ (⊤ : Opens X.toSheafedSpace) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨V ⊓ U i, inf_le_left, ⟨x.property, hi⟩, hs i⟩

/-- Equality of ideal sheaves can be verified on all subopens of an open cover. -/
theorem ext_of_cover {I J : IdealSheaf X} {ι : Type u}
    (U : ι → Opens X.toSheafedSpace) (hU : iSup U = ⊤)
    (h : ∀ i (V : Opens X.toSheafedSpace), V ≤ U i → I.sections V = J.sections V) : I = J := by
  apply ext
  intro V
  apply SetLike.ext
  intro s
  constructor
  · intro hs
    apply J.mem_of_cover U hU V s
    intro i
    rw [← h i (V ⊓ U i) inf_le_right]
    exact I.restriction_mem inf_le_left s hs
  · intro hs
    apply I.mem_of_cover U hU V s
    intro i
    rw [h i (V ⊓ U i) inf_le_right]
    exact J.restriction_mem inf_le_left s hs

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- Contraction of an ideal sheaf along section pullback, an ideal on the target scheme. -/
def contract (I : IdealSheaf X) (f : X ⟶ Y) : IdealSheaf Y where
  sections U :=
    { carrier := {s | f.val.hom.c.app (op U) s ∈
        I.sections ((Opens.map f.val.hom.base).obj U)}
      smul_mem' a s hs := by
        change f.val.hom.c.app (op U) (a * s) ∈ I.sections _
        have h := (I.sections _).mul_mem (f.val.hom.c.app (op U) a) hs
        exact (map_mul (show Y.toSheafedSpace.presheaf.obj (op U) →*₀
          X.toSheafedSpace.presheaf.obj (op ((Opens.map f.val.hom.base).obj U)) from
            f.val.hom.c.app (op U)) a s).symm ▸ h }
  zero_mem U := by
    change f.val.hom.c.app (op U) 0 ∈ I.sections _
    have h := I.zero_mem ((Opens.map f.val.hom.base).obj U)
    exact (map_zero (show Y.toSheafedSpace.presheaf.obj (op U) →*₀
      X.toSheafedSpace.presheaf.obj (op ((Opens.map f.val.hom.base).obj U)) from
        f.val.hom.c.app (op U))).symm ▸ h
  restriction_mem h s hs := by
    change f.val.hom.c.app _ (Y.toSheafedSpace.presheaf.map (homOfLE h).op s) ∈ I.sections _
    have hn := f.val.hom.c.naturality_apply (homOfLE h).op s
    have hm := I.restriction_mem ((Opens.map f.val.hom.base).map (homOfLE h)).le
      (f.val.hom.c.app _ s) hs
    exact hn.symm ▸ hm
  locality U s hs := by
    apply I.locality
    intro x
    obtain ⟨V, hVU, hxV, hm⟩ := hs ⟨f.val.hom.base x.val, x.property⟩
    refine ⟨(Opens.map f.val.hom.base).obj V,
      ((Opens.map f.val.hom.base).map (homOfLE hVU)).le, hxV, ?_⟩
    have hn := f.val.hom.c.naturality_apply (homOfLE hVU).op s
    exact hn ▸ hm

/-- Membership in the contracted ideal is exactly membership of the pulled-back section. -/
theorem mem_contract_iff (I : IdealSheaf X) (f : X ⟶ Y) (U : Opens Y.toSheafedSpace)
    (s : Y.toSheafedSpace.presheaf.obj (op U)) :
    s ∈ (I.contract f).sections U ↔
      f.val.hom.c.app (op U) s ∈ I.sections ((Opens.map f.val.hom.base).obj U) := Iff.rfl

/-- Contraction along the identity recovers the original ideal sheaf. -/
theorem contract_id (I : IdealSheaf X) : I.contract (𝟙 X) = I := by
  apply ext
  intro U
  apply SetLike.ext
  intro s
  rfl

/-- Contraction along a composite agrees with successive contraction. -/
theorem contract_comp (I : IdealSheaf X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    I.contract (f ≫ g) = (I.contract f).contract g := by
  apply ext
  intro U
  apply SetLike.ext
  intro s
  rfl

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u v
variable {X : PointedMonoidScheme.{u}}

/-- Intersections of ideal sheaves are computed on section ideals. -/
def intersection {ι : Type v} (I : ι → IdealSheaf X) : IdealSheaf X where
  sections U :=
    { carrier := {s | ∀ i, s ∈ (I i).sections U}
      smul_mem' a s hs := fun i => ((I i).sections U).mul_mem a (hs i) }
  zero_mem U := fun i => (I i).zero_mem U
  restriction_mem h s hs := fun i => (I i).restriction_mem h s (hs i)
  locality U s hs := by
    intro i
    apply (I i).locality
    intro x
    obtain ⟨V, h, hx, hm⟩ := hs x
    exact ⟨V, h, hx, hm i⟩

/-- The ideal sheaf generated by prescribed families of sections. -/
def generated (S : ∀ U : Opens X.toSheafedSpace,
    Set (X.toSheafedSpace.presheaf.obj (op U))) : IdealSheaf X :=
  intersection (fun I : {I : IdealSheaf X // ∀ U, S U ⊆ I.sections U} => I.val)

/-- Every prescribed generator belongs to the generated ideal sheaf. -/
theorem mem_generated (S : ∀ U : Opens X.toSheafedSpace,
    Set (X.toSheafedSpace.presheaf.obj (op U))) (U : Opens X.toSheafedSpace)
    (s : X.toSheafedSpace.presheaf.obj (op U)) (hs : s ∈ S U) :
    s ∈ (generated S).sections U := fun I => I.property U hs

/-- The generated ideal sheaf is the smallest ideal sheaf containing the prescribed sections. -/
theorem generated_le (S : ∀ U : Opens X.toSheafedSpace,
    Set (X.toSheafedSpace.presheaf.obj (op U))) (I : IdealSheaf X)
    (h : ∀ U, S U ⊆ I.sections U) (U : Opens X.toSheafedSpace) :
    (generated S).sections U ≤ I.sections U := fun _ hs => hs ⟨I, h⟩

/-- The ideal sheaf generated by the union of two ideal sheaves. -/
def join (I J : IdealSheaf X) : IdealSheaf X :=
  generated (fun U => (I.sections U : Set _) ∪ (J.sections U : Set _))

/-- The join contains both input ideal sheaves on every open. -/
theorem join_contains (I J : IdealSheaf X) (U : Opens X.toSheafedSpace) :
    I.sections U ≤ (I.join J).sections U ∧ J.sections U ≤ (I.join J).sections U :=
  ⟨fun s hs => mem_generated _ U s (Or.inl hs),
    fun s hs => mem_generated _ U s (Or.inr hs)⟩

/-- Any ideal sheaf containing both inputs contains their join. -/
theorem join_le (I J K : IdealSheaf X)
    (hI : ∀ U, I.sections U ≤ K.sections U) (hJ : ∀ U, J.sections U ≤ K.sections U)
    (U : Opens X.toSheafedSpace) : (I.join J).sections U ≤ K.sections U :=
  generated_le _ K (fun V _ hs => hs.elim (fun h => hI V h) (fun h => hJ V h)) U

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : PointedMonoidScheme.{u}}

/-- Transport between equal opens preserves ideal membership. -/
theorem map_eq_mem_iff (I : IdealSheaf X) {U V : Opens X.toSheafedSpace}
    (h : V = U) (s : X.toSheafedSpace.presheaf.obj (op U)) :
    X.toSheafedSpace.presheaf.map (eqToHom h).op s ∈ I.sections V ↔ s ∈ I.sections U := by
  subst V
  simp only [eqToHom_refl, op_id]
  have hs : X.toSheafedSpace.presheaf.map (𝟙 (op U)) s = s :=
    ConcreteCategory.congr_hom (X.toSheafedSpace.presheaf.map_id (op U)) s
  rw [hs]

/-- Contracting an ideal from an open subscheme and restricting it back recovers that ideal. -/
theorem restrict_contract_ofRestrict (U : Opens X.toSheafedSpace)
    (I : IdealSheaf (X.restrict U)) :
    (I.contract (X.ofRestrict U)).restrict U = I := by
  apply ext
  intro V
  apply SetLike.ext
  intro s
  let W := (Opens.isOpenEmbedding U).functor.obj V
  have h : (Opens.map U.inclusion').obj W = V := Opens.map_functor_eq V
  have hc : (X.ofRestrict U).val.hom.c.app (op W) =
      (X.restrict U).toSheafedSpace.presheaf.map (eqToHom h).op := by
    change X.toSheafedSpace.presheaf.map _ = X.toSheafedSpace.presheaf.map _
    congr 1
  change (X.ofRestrict U).val.hom.c.app (op W) s ∈
    I.sections ((Opens.map U.inclusion').obj W) ↔ s ∈ I.sections V
  rw [hc]
  exact I.map_eq_mem_iff h s

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : PointedMonoidScheme.{u}}

/-- Membership in a contracted open ideal is determined on the intersection with that open. -/
theorem mem_contract_ofRestrict_iff (U : Opens X.toSheafedSpace)
    (I : IdealSheaf (X.restrict U)) (V : Opens X.toSheafedSpace)
    (s : X.toSheafedSpace.presheaf.obj (op V)) :
    s ∈ (I.contract (X.ofRestrict U)).sections V ↔
      X.toSheafedSpace.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s ∈
        (I.contract (X.ofRestrict U)).sections (V ⊓ U) := by
  constructor
  · exact (I.contract (X.ofRestrict U)).restriction_mem inf_le_left s
  · intro hs
    let f := X.ofRestrict U
    have he : (Opens.map U.inclusion').obj (V ⊓ U) = (Opens.map U.inclusion').obj V := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
    have hn := f.val.hom.c.naturality_apply
      (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s
    have hm : (X.restrict U).toSheafedSpace.presheaf.map (eqToHom he).op
        (f.val.hom.c.app (op V) s) ∈ I.sections ((Opens.map U.inclusion').obj (V ⊓ U)) := by
      exact hn ▸ hs
    exact (I.map_eq_mem_iff he _).mp hm

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : PointedMonoidScheme.{u}} {ι : Type u}

/-- Compatibility of locally defined ideals on all subopens of pairwise overlaps. -/
def Compatible (U : ι → Opens X.toSheafedSpace) (I : ∀ i, IdealSheaf (X.restrict (U i))) : Prop :=
  ∀ i j (V : Opens X.toSheafedSpace), V ≤ U i ⊓ U j →
    ((I i).contract (X.ofRestrict (U i))).sections V =
      ((I j).contract (X.ofRestrict (U j))).sections V

/-- Glue locally defined ideals by intersecting their contractions to the ambient scheme. -/
def glue (U : ι → Opens X.toSheafedSpace) (I : ∀ i, IdealSheaf (X.restrict (U i))) :
    IdealSheaf X :=
  intersection (fun i => (I i).contract (X.ofRestrict (U i)))

/-- The glued ideal restricts to each of the supplied compatible local ideals. -/
theorem glue_restrict (U : ι → Opens X.toSheafedSpace)
    (I : ∀ i, IdealSheaf (X.restrict (U i))) (hI : Compatible U I) (i : ι) :
    (glue U I).restrict (U i) = I i := by
  calc
    (glue U I).restrict (U i) =
        ((I i).contract (X.ofRestrict (U i))).restrict (U i) := by
      apply ext
      intro V
      apply SetLike.ext
      intro s
      let W := (Opens.isOpenEmbedding (U i)).functor.obj V
      change (∀ j, s ∈ ((I j).contract (X.ofRestrict (U j))).sections W) ↔
        s ∈ ((I i).contract (X.ofRestrict (U i))).sections W
      constructor
      · exact fun h => h i
      · intro hs j
        apply (mem_contract_ofRestrict_iff (U j) (I j) W s).mpr
        have hsub : W ⊓ U j ≤ U i ⊓ U j := by
          intro x hx
          obtain ⟨p, _, hp⟩ := hx.1
          exact ⟨hp ▸ p.property, hx.2⟩
        rw [← hI i j (W ⊓ U j) hsub]
        exact ((I i).contract (X.ofRestrict (U i))).restriction_mem inf_le_left s hs
    _ = I i := restrict_contract_ofRestrict (U i) (I i)

/-- Equality of actual restrictions on an open cover determines an ideal sheaf. -/
theorem ext_of_restrict_cover {I J : IdealSheaf X} (U : ι → Opens X.toSheafedSpace)
    (hU : iSup U = ⊤) (h : ∀ i, I.restrict (U i) = J.restrict (U i)) : I = J := by
  apply ext_of_cover U hU
  intro i V hV
  let W := (Opens.map (U i).inclusion').obj V
  have he := congrArg (fun K : IdealSheaf (X.restrict (U i)) => K.sections W) (h i)
  change I.sections ((Opens.isOpenEmbedding (U i)).functor.obj W) =
    J.sections ((Opens.isOpenEmbedding (U i)).functor.obj W) at he
  have hw : (Opens.isOpenEmbedding (U i)).functor.obj W = V :=
    (Opens.functor_map_eq_inf (U i) V).trans (inf_eq_left.mpr hV)
  exact hw ▸ he

/-- Compatible ideals on an open cover glue to a unique ideal sheaf on the whole scheme. -/
theorem existsUnique_glue (U : ι → Opens X.toSheafedSpace) (hU : iSup U = ⊤)
    (I : ∀ i, IdealSheaf (X.restrict (U i))) (hI : Compatible U I) :
    ∃! J : IdealSheaf X, ∀ i, J.restrict (U i) = I i := by
  refine ⟨glue U I, glue_restrict U I hI, ?_⟩
  intro J hJ
  apply ext_of_restrict_cover U hU
  intro i
  exact (hJ i).trans (glue_restrict U I hI i).symm

end
end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : PointedMonoidScheme.{u}}

/-- On opens contained in U, contraction of a restricted ideal recovers its section ideal. -/
theorem contract_restrict_sections (I : IdealSheaf X) (U V : Opens X.toSheafedSpace)
    (hV : V ≤ U) :
    ((I.restrict U).contract (X.ofRestrict U)).sections V = I.sections V := by
  apply SetLike.ext
  intro s
  let W := (Opens.isOpenEmbedding U).functor.obj ((Opens.map U.inclusion').obj V)
  have hw : W = V := (Opens.functor_map_eq_inf U V).trans (inf_eq_left.mpr hV)
  have hc : (X.ofRestrict U).val.hom.c.app (op V) =
      X.toSheafedSpace.presheaf.map (eqToHom hw).op := by
    change X.toSheafedSpace.presheaf.map _ = X.toSheafedSpace.presheaf.map _
    congr 1
  change (X.ofRestrict U).val.hom.c.app (op V) s ∈ I.sections W ↔ s ∈ I.sections V
  rw [hc]
  exact I.map_eq_mem_iff hw s

/-- Restrictions of a global ideal satisfy the overlap compatibility required for gluing. -/
theorem compatible_restrict (I : IdealSheaf X) {ι : Type u}
    (U : ι → Opens X.toSheafedSpace) : Compatible U (fun i => I.restrict (U i)) := by
  intro i j V hV
  exact (contract_restrict_sections I (U i) V (hV.trans inf_le_left)).trans
    (contract_restrict_sections I (U j) V (hV.trans inf_le_right)).symm

/-- Gluing the restrictions of a global ideal recovers it exactly. -/
theorem glue_restrict_eq (I : IdealSheaf X) {ι : Type u}
    (U : ι → Opens X.toSheafedSpace) (hU : iSup U = ⊤) :
    glue U (fun i => I.restrict (U i)) = I := by
  apply ext_of_restrict_cover U hU
  intro i
  exact glue_restrict U (fun j => I.restrict (U j)) (compatible_restrict I U) i

end
end NagataVerification.PointedMonoidScheme.IdealSheaf
namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite PointedMonoidSpectrum
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- Ideal sheaves are ordered by inclusion on each open. -/
instance : PartialOrder (IdealSheaf X) where
  le I J := ∀ U, I.sections U ≤ J.sections U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k U := (h U).trans (k U)
  le_antisymm _ _ h k := ext (fun U => le_antisymm (h U) (k U))

/-- The ideal generated by inverse images of sections of an ideal on the target. -/
def extend (I : IdealSheaf Y) (f : X ⟶ Y) : IdealSheaf X :=
  intersection (fun J : {J : IdealSheaf X // I ≤ J.contract f} => J.val)

theorem le_contract_extend (I : IdealSheaf Y) (f : X ⟶ Y) : I ≤ (I.extend f).contract f :=
  fun U _ hs J => J.property U hs

theorem extend_le_iff (I : IdealSheaf Y) (f : X ⟶ Y) (J : IdealSheaf X) :
    I.extend f ≤ J ↔ I ≤ J.contract f :=
  ⟨fun h U _ hs => h _ (le_contract_extend I f U hs), fun h _ _ hs => hs ⟨J, h⟩⟩

theorem extend_id (I : IdealSheaf X) : I.extend (𝟙 X) = I := by
  apply le_antisymm
  · rw [extend_le_iff, contract_id]
  · simpa only [contract_id] using le_contract_extend I (𝟙 X)

theorem extend_comp (I : IdealSheaf Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    I.extend (f ≫ g) = (I.extend g).extend f := by
  have h (J : IdealSheaf X) : I.extend (f ≫ g) ≤ J ↔ (I.extend g).extend f ≤ J := by
    rw [extend_le_iff, contract_comp, ← extend_le_iff, ← extend_le_iff]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The associated ideal sheaf is the smallest ideal sheaf containing its global
coefficient sections. It suffices to test the assertion on principal neighborhoods. -/
theorem associated_le_iff (I : SemigroupIdeal A) (hI : 0 ∈ I)
    (J : IdealSheaf (affine A)) :
    (idealSheafOfIdeal I hI).toIdealSheaf ≤ J ↔
      ∀ a ∈ I, coefficientSection ⊤ a ∈ J.sections ⊤ := by
  refine ⟨fun h a ha => h _ (coefficient_mem_idealSheafOfIdeal I hI _ a ha), ?_⟩
  intro h U s hs
  apply J.locality
  intro x
  obtain ⟨_, ⟨t, rfl⟩, hx, hU⟩ := principalOpen_basis.exists_subset_of_mem_open x.property U.isOpen
  let V : Opens (PointedMonoidSpectrum A) := ⟨basicOpen t, isOpen_basicOpen t⟩
  have hv : V ≤ U := hU
  refine ⟨V, hv, hx, ?_⟩
  have hV := (idealSheafOfIdeal I hI).restriction_mem hv s hs
  rw [idealSheafOfIdeal_sections_principal] at hV
  apply (SemigroupIdeal.closure_le.mpr ?_) hV
  rintro _ ⟨a, ha, rfl⟩
  exact J.restriction_mem (show V ≤ ⊤ from le_top) (coefficientSection ⊤ a) (h a ha)

/-- The affine ideal sheaf of an arbitrary family includes its zero section. -/
noncomputable def affineGenerated (S : Set A) : IdealSheaf (affine A) :=
  (idealSheafOfIdeal (SemigroupIdeal.closure (insert 0 S))
    (SemigroupIdeal.subset_closure (Set.mem_insert _ _))).toIdealSheaf

theorem affineGenerated_le_iff (S : Set A) (J : IdealSheaf (affine A)) :
    affineGenerated S ≤ J ↔ ∀ a ∈ S, coefficientSection ⊤ a ∈ J.sections ⊤ := by
  rw [affineGenerated, associated_le_iff]
  refine ⟨fun h a ha => h a (SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ ha)), ?_⟩
  intro h a ha
  apply map_mem_idealClosure (coefficientSection ⊤) _ (J.sections ⊤) _ ha
  rintro z (rfl | hz)
  · rw [map_zero]
    exact J.zero_mem _
  · exact h z hz

/-- Sheaf-theoretic extension along a morphism of affine monoid schemes agrees
with extending the original family of ideal generators in coordinates. -/
theorem affineGenerated_extend (S : Set A) (f : A →*₀ B) :
    (affineGenerated S).extend (affineMap f) = affineGenerated (f '' S) := by
  have h (J : IdealSheaf (affine B)) :
      (affineGenerated S).extend (affineMap f) ≤ J ↔ affineGenerated (f '' S) ≤ J := by
    rw [extend_le_iff, affineGenerated_le_iff, affineGenerated_le_iff]
    have hc (a : A) : coefficientSection ⊤ a ∈ (J.contract (affineMap f)).sections ⊤ ↔
        coefficientSection ⊤ (f a) ∈ J.sections ⊤ := by
      change affineSectionMap f ⊤ (coefficientSection ⊤ a) ∈ J.sections ⊤ ↔ _
      rw [affineSectionMap_coefficient]
      rfl
    simp only [hc, Set.forall_mem_image]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end NagataVerification.PointedMonoidScheme.IdealSheaf
namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite PointedMonoidSpectrum
universe u
variable {X : PointedMonoidScheme.{u}} {A : Type u} [CommMonoidWithZero A]

/-- An ideal is free of rank one as a sheaf of pointed sets with its structure
sheaf action. Equivariance also implies preservation of zero, by acting with zero. -/
def IsFreeOfRankOne (J : IdealSheaf X) : Prop :=
  ∃ e : structureSheafTypes X ≅ J.sheaf,
    ∀ (U : Opens X.toSheafedSpace) (a x : X.toSheafedSpace.presheaf.obj (op U)),
      e.hom.hom.app (op U) (a * x) = J.action U a (e.hom.hom.app (op U) x)

private noncomputable def principalMultiplication (b : A) :
    structureSheafTypes (affine A) ⟶ (affineGenerated {b}).sheaf :=
  ⟨{ app := fun U => ↾fun (x : structureSections U.unop) => ⟨x * coefficientSection U.unop b,
        ((affineGenerated {b}).sections U.unop).mul_mem x
          (coefficient_mem_idealSheafOfIdeal _ (SemigroupIdeal.subset_closure (Set.mem_insert _ _))
            U.unop b
            (SemigroupIdeal.subset_closure (Set.mem_insert_of_mem 0 (Set.mem_singleton b))))⟩
     naturality := fun _ _ _ => rfl }⟩

/-- Multiplication by a cancellable generator identifies the structure sheaf
with its principal ideal, respecting the action on every open. -/
theorem isFreeOfRankOne_principal (b : A) (hb : IsLeftRegular b) :
    (affineGenerated {b}).IsFreeOfRankOne := by
  let m := principalMultiplication b
  let V (t : A) : Opens (PointedMonoidSpectrum A) := ⟨basicOpen t, isOpen_basicOpen t⟩
  have basis : Opens.IsBasis (Set.range V) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    obtain ⟨_, ⟨t, rfl⟩, ht, hU⟩ := principalOpen_basis.exists_subset_of_mem_open hx U.isOpen
    exact ⟨V t, ⟨t, rfl⟩, ht, hU⟩
  have hm : IsIso m := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis basis
    intro t
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro s r eq
      apply Subtype.ext
      funext x
      have H := congrArg (fun z : (affineGenerated {b}).Sections (V t) => z.val.val x) eq
      have reg := ((Localization.monoidOf x.val.primeComplement).map_isRegular
        ((Commute.isRegular_iff (Commute.all b)).2 hb)).right
      exact reg H
    · intro s
      have hmem := s.property
      change s.val ∈ (idealSheafOfIdeal (SemigroupIdeal.closure (insert 0 {b}))
        (SemigroupIdeal.subset_closure (Set.mem_insert _ _))).sections (V t) at hmem
      rw [idealSheafOfIdeal_sections_principal] at hmem
      obtain ⟨c, _, ⟨z, hz, rfl⟩, eq⟩ := SemigroupIdeal.mem_closure''.mp hmem
      obtain ⟨d, z', hz', hd⟩ := SemigroupIdeal.mem_closure''.mp hz
      let c₁ : structureSections (V t) := c
      change c₁ * coefficientSection (V t) z = s.val at eq
      rcases hz' with rfl | hz'
      · refine ⟨(0 : structureSections (V t)), Subtype.ext ?_⟩
        change 0 * coefficientSection (V t) b = s.val
        rw [mul_zero] at hd
        rw [← eq, ← hd, map_zero, mul_zero, zero_mul]
      · have he : z' = b := hz'
        subst z'
        refine ⟨c₁ * coefficientSection (V t) d, Subtype.ext ?_⟩
        change (c₁ * coefficientSection (V t) d) * coefficientSection (V t) b = s.val
        rw [← eq, ← hd, map_mul, mul_assoc]
  refine ⟨asIso m, fun U a x => Subtype.ext ?_⟩
  exact mul_assoc a x (coefficientSection U b)

/-- Any free ideal sheaf with its scalar action on an affine pointed monoid
scheme is generated by a single cancellable global coefficient. -/
theorem free_iff_exists_principal (J : IdealSheaf (affine A)) :
    J.IsFreeOfRankOne ↔ ∃ b : A, IsLeftRegular b ∧ J = affineGenerated {b} := by
  refine ⟨?_, fun ⟨b, hb, eq⟩ => eq.symm ▸ isFreeOfRankOne_principal b hb⟩
  rintro ⟨e, he⟩
  let m (U : Opens (PointedMonoidSpectrum A)) : structureSections U → J.Sections U :=
    e.hom.hom.app (op U)
  have bij (U) : Function.Bijective (m U) := ConcreteCategory.bijective_of_isIso
    (((evaluation _ _).obj (op U)).mapIso ((sheafToPresheaf _ _).mapIso e)).hom
  obtain ⟨b, hmb⟩ := coefficientSection_top_bijective.surjective (m ⊤ 1).val
  have hm (U : Opens (PointedMonoidSpectrum A)) : (m U 1).val = coefficientSection U b := by
    have n := e.hom.hom.naturality_apply (homOfLE (show U ≤ ⊤ from le_top)).op
      (1 : structureSections (⊤ : Opens (PointedMonoidSpectrum A)))
    change m U (structureRestriction (show U ≤ ⊤ from le_top) 1) =
      J.restriction (show U ≤ ⊤ from le_top) (m ⊤ 1) at n
    rw [map_one] at n
    exact (congrArg Subtype.val n).trans (congrArg (structureRestriction (show U ≤ ⊤ from le_top))
      hmb.symm)
  have ev (U : Opens (PointedMonoidSpectrum A)) (x : structureSections U) :
      (m U x).val = x * coefficientSection U b := by
    have H := congrArg Subtype.val (he U x 1)
    let y : structureSections U := (m U 1).val
    have hy : y = coefficientSection U b := hm U
    change (m U (x * 1)).val = x * y at H
    simpa only [mul_one, hy] using H
  have regular : IsLeftRegular b := by
    intro x y eq
    apply coefficientSection_top_bijective.injective
    apply (bij ⊤).injective
    apply Subtype.ext
    rw [ev, ev, ← map_mul, ← map_mul, mul_comm x b, mul_comm y b]
    exact congrArg (coefficientSection ⊤) eq
  refine ⟨b, regular, le_antisymm ?_ ?_⟩
  · intro U x hx
    obtain ⟨s, hs⟩ := (bij U).surjective ⟨x, hx⟩
    have hbU : coefficientSection U b ∈ (affineGenerated {b}).sections U :=
      coefficient_mem_idealSheafOfIdeal _ (SemigroupIdeal.subset_closure (Set.mem_insert _ _))
        U b (SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton b)))
    have eq : s * coefficientSection U b = x := (ev U s).symm.trans (congrArg Subtype.val hs)
    rw [← eq]
    exact ((affineGenerated {b}).sections U).mul_mem s hbU
  · apply (affineGenerated_le_iff _ _).mpr
    intro a ha
    obtain rfl : a = b := ha
    exact hm ⊤ ▸ (m ⊤ 1).property

/-- Equality of affine ideal sheaves is detected on their coordinate ideals. -/
theorem affineGenerated_eq_iff (S R : Set A) :
    affineGenerated S = affineGenerated R ↔
      SemigroupIdeal.closure (insert 0 S) = SemigroupIdeal.closure (insert 0 R) := by
  constructor
  · intro eq
    apply SetLike.ext
    intro a
    have h (E : Set A) : coefficientSection ⊤ a ∈ (affineGenerated E).sections ⊤ ↔
        a ∈ SemigroupIdeal.closure (insert 0 E) :=
      coefficient_mem_idealSheafOfIdeal_top_iff _ (SemigroupIdeal.subset_closure
        (Set.mem_insert _ _)) a
    rw [← h, ← h, eq]
  · intro eq
    unfold affineGenerated
    congr 2

/-- For an ideal given by affine generators, freeness as a sheaf with action
is equivalent to the coordinate ideal having a cancellable generator. -/
theorem affineGenerated_free_iff (S : Set A) :
    (affineGenerated S).IsFreeOfRankOne ↔
      ∃ b : A, IsLeftRegular b ∧
        SemigroupIdeal.closure (insert 0 S) = SemigroupIdeal.closure {b} := by
  rw [free_iff_exists_principal]
  have h (b : A) : SemigroupIdeal.closure (insert 0 ({b} : Set A)) =
      SemigroupIdeal.closure {b} := by
    have hzero : (0 : A) ∈ SemigroupIdeal.closure {b} :=
      SemigroupIdeal.mem_closure''.mpr ⟨0, b, Set.mem_singleton _, zero_mul _⟩
    exact le_antisymm (SemigroupIdeal.closure_le.mpr (Set.insert_subset hzero
      SemigroupIdeal.subset_closure)) (SemigroupIdeal.closure_mono (Set.subset_insert _ _))
  simp only [affineGenerated_eq_iff, h]

/-- A sectionwise formulation of affine-local invertibility using actual
isomorphisms of sheaves with their scalar actions on affine open charts. -/
def IsInvertibleOnAffineOpens (I : IdealSheaf X) : Prop :=
  ∀ (B : PointedCommMonCat.{u}) (j : affine B ⟶ X),
    AlgebraicGeometry.SheafedSpace.IsOpenImmersion j.val → (I.extend j).IsFreeOfRankOne

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}} {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- Extension of an ideal along the inclusion of an open subscheme agrees
with ordinary restriction of its section ideals. -/
theorem extend_ofRestrict (I : IdealSheaf X) (U : Opens X.toSheafedSpace) :
    I.extend (X.ofRestrict U) = I.restrict U := by
  apply le_antisymm
  · apply (extend_le_iff ..).mpr
    intro V s hs
    apply (mem_contract_ofRestrict_iff U _ V s).mpr
    rw [contract_restrict_sections I U (V ⊓ U) inf_le_right]
    exact I.restriction_mem inf_le_left s hs
  · have h := I.le_contract_extend (X.ofRestrict U)
    have h' : I.restrict U ≤ ((I.extend (X.ofRestrict U)).contract (X.ofRestrict U)).restrict U :=
      fun V => h ((Opens.isOpenEmbedding U).functor.obj V)
    rwa [restrict_contract_ofRestrict] at h'

theorem extend_mono {I J : IdealSheaf Y} (h : I ≤ J) (f : X ⟶ Y) :
    I.extend f ≤ J.extend f := (extend_le_iff ..).mpr (h.trans (J.le_contract_extend f))

/-- The affine-coordinate ideal of the given generator family includes zero. -/
abbrev coordinateIdeal (S : Set A) : SemigroupIdeal A := SemigroupIdeal.closure (insert 0 S)

theorem affineGenerated_le_iff_coordinate (S T : Set A) :
    affineGenerated S ≤ affineGenerated T ↔ coordinateIdeal S ≤ coordinateIdeal T := by
  rw [affineGenerated_le_iff]
  have eq (a : A) : coefficientSection ⊤ a ∈ (affineGenerated T).sections ⊤ ↔
      a ∈ coordinateIdeal T :=
    coefficient_mem_idealSheafOfIdeal_top_iff _ (SemigroupIdeal.subset_closure (Set.mem_insert _ _)) a
  constructor
  · intro h
    exact SemigroupIdeal.closure_le.mpr (Set.insert_subset
      (SemigroupIdeal.subset_closure (Set.mem_insert _ _)) (fun a ha => (eq a).mp (h a ha)))
  · exact fun h a ha => (eq a).mpr (h (SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ ha)))

theorem coordinateIdeal_image (f : A →*₀ B) (S : Set A) :
    coordinateIdeal (f '' S) = SemigroupIdeal.closure (f '' (coordinateIdeal S : Set A)) := by
  apply le_antisymm
  · apply SemigroupIdeal.closure_le.mpr
    rintro b (rfl | ⟨a, ha, rfl⟩)
    · exact SemigroupIdeal.subset_closure ⟨0, SemigroupIdeal.subset_closure (Set.mem_insert _ _), map_zero f⟩
    · exact SemigroupIdeal.subset_closure ⟨_, SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ ha), rfl⟩
  · apply SemigroupIdeal.closure_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    apply map_mem_idealClosure f (insert 0 S) _ _ ha
    rintro b (rfl | hb)
    · exact (map_zero f).symm ▸ SemigroupIdeal.subset_closure (Set.mem_insert _ _)
    · exact SemigroupIdeal.subset_closure (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Equality of ideals can be tested after extension to any open immersion
cover, including covers presented by affine spectra. -/
theorem ext_of_openImmersion_cover {ι : Type u} {V : ι → PointedMonoidScheme.{u}}
    (j : ∀ i, V i ⟶ X) (hj : ∀ i, SheafedSpace.IsOpenImmersion (j i).val)
    (cover : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base)
    {I J : IdealSheaf X} (eq : ∀ i, I.extend (j i) = J.extend (j i)) : I = J := by
  let U (i : ι) : Opens X.toSheafedSpace :=
    ⟨Set.range (j i).val.hom.base, (hj i).base_open.isOpen_range⟩
  apply ext_of_restrict_cover U
  · apply top_unique
    intro x _
    obtain ⟨i, hx⟩ := cover x
    exact Opens.mem_iSup.mpr ⟨i, hx⟩
  · intro i
    obtain ⟨r, hr⟩ := factor_through_open (j i) (X.ofRestrict (U i)) (by
      rintro _ ⟨x, rfl⟩
      exact x.property)
    rw [← extend_ofRestrict, ← extend_ofRestrict, ← hr, extend_comp, extend_comp, eq i]

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- An ideal is quasi-coherent if it comes from coefficients on every affine open. -/
def IsQuasiCoherent (I : IdealSheaf X) : Prop :=
  ∀ (A : PointedCommMonCat.{u}) (j : affine A ⟶ X),
    SheafedSpace.IsOpenImmersion j.val → ∃ S : Set A, I.extend j = affineGenerated S

/-- Restriction followed by contraction along the same open immersion
extends any prescribed ideal on the open. -/
theorem extend_contract_open (j : Y ⟶ X) [hj : SheafedSpace.IsOpenImmersion j.val]
    (J : IdealSheaf Y) : (J.contract j).extend j = J := by
  let U : Opens X.toSheafedSpace := ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩
  let o := X.ofRestrict U
  obtain ⟨r, hr⟩ := factor_through_open j o (by rintro _ ⟨x, rfl⟩; exact x.property)
  obtain ⟨s, hs⟩ := factor_through_open o j (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩)
  have sr : s ≫ r = 𝟙 _ := (cancel_mono j).mp (by rw [Category.assoc, hr, hs, Category.id_comp])
  let H := (J.extend r).contract o
  have eq : H.extend j = J := by
    rw [← hs, extend_comp]
    change (((J.extend r).contract (X.ofRestrict U)).extend (X.ofRestrict U)).extend s = J
    rw [extend_ofRestrict, restrict_contract_ofRestrict, ← extend_comp, sr, extend_id]
  apply le_antisymm ((extend_le_iff ..).mpr le_rfl)
  have h : H ≤ J.contract j := (extend_le_iff ..).mp eq.le
  exact eq.ge.trans (extend_mono h _)

/-- Equality after restriction to an open can be used along every morphism
whose image lies in that open. -/
theorem extend_eq_of_range_subset {I J : IdealSheaf X} (o : Y ⟶ X)
    [SheafedSpace.IsOpenImmersion o.val] (eq : I.extend o = J.extend o)
    (f : Z ⟶ X) (h : Set.range f.val.hom.base ⊆ Set.range o.val.hom.base) :
    I.extend f = J.extend f := by
  obtain ⟨a, rfl⟩ := factor_through_open o f h
  rw [extend_comp, extend_comp, eq]

theorem restrict_eq_of_extend {I J : IdealSheaf X} (o : Y ⟶ X)
    [SheafedSpace.IsOpenImmersion o.val] (eq : I.extend o = J.extend o)
    (U : Opens X.toSheafedSpace) (h : U.carrier ⊆ Set.range o.val.hom.base) :
    I.restrict U = J.restrict U := by
  rw [← extend_ofRestrict, ← extend_ofRestrict]
  exact extend_eq_of_range_subset o eq _ (by rintro _ ⟨x, rfl⟩; exact h x.property)

theorem extend_eq_of_restrict {I J : IdealSheaf X} (U : Opens X.toSheafedSpace)
    (eq : I.restrict U = J.restrict U) (f : Y ⟶ X) (h : Set.range f.val.hom.base ⊆ U) :
    I.extend f = J.extend f := by
  rw [← extend_ofRestrict, ← extend_ofRestrict] at eq
  exact extend_eq_of_range_subset _ eq _ (fun x hx => ⟨⟨x, h hx⟩, rfl⟩)

/-- Gluing two ambient ideals on open subsets where they agree on the intersection
gives an ideal on the whole scheme with the specified restrictions. -/
theorem glue_two_restrictions (I J : IdealSheaf X) (U V : Opens X.toSheafedSpace)
    (h : I.restrict (U ⊓ V) = J.restrict (U ⊓ V)) :
    ∃ H : IdealSheaf X, H.restrict U = I.restrict U ∧ H.restrict V = J.restrict V := by
  let O : ULift.{u} Bool → Opens X.toSheafedSpace := fun i => if i.down then U else V
  let L : ULift.{u} Bool → IdealSheaf X := fun i => if i.down then I else J
  let K := fun i => (L i).restrict (O i)
  have e (W : Opens X.toSheafedSpace) (hw : W ≤ U ⊓ V) : I.sections W = J.sections W := by
    rw [← contract_restrict_sections I _ W hw, ← contract_restrict_sections J _ W hw, h]
  have comp : Compatible O K := by
    intro i j W hW
    change (((L i).restrict (O i)).contract _).sections W = (((L j).restrict (O j)).contract _).sections W
    rw [contract_restrict_sections _ _ _ (hW.trans inf_le_left),
      contract_restrict_sections _ _ _ (hW.trans inf_le_right)]
    rcases i with ⟨b⟩
    rcases j with ⟨c⟩
    cases b <;> cases c
    · rfl
    · exact (e W (le_inf (hW.trans inf_le_right) (hW.trans inf_le_left))).symm
    · exact e W hW
    · rfl
  exact ⟨glue O K, glue_restrict O K comp ⟨true⟩, glue_restrict O K comp ⟨false⟩⟩

/-- Intersection with an ambient ideal preserves any prescribed open
restriction already contained in the restriction of that ambient ideal. -/
def infIdeal (I J : IdealSheaf X) : IdealSheaf X where
  sections U := I.sections U ⊓ J.sections U
  zero_mem U := ⟨I.zero_mem U, J.zero_mem U⟩
  restriction_mem h s m := ⟨I.restriction_mem h s m.1, J.restriction_mem h s m.2⟩
  locality U s h := ⟨I.locality U s (fun x => by
    obtain ⟨V, hv, hx, hm⟩ := h x
    exact ⟨V, hv, hx, hm.1⟩), J.locality U s (fun x => by
    obtain ⟨V, hv, hx, hm⟩ := h x
    exact ⟨V, hv, hx, hm.2⟩)⟩

theorem infIdeal_le_right (I J : IdealSheaf X) : infIdeal I J ≤ J := fun _ _ hs => hs.2

theorem restrict_infIdeal_of_le (I J : IdealSheaf X) (U : Opens X.toSheafedSpace)
    (h : I.restrict U ≤ J.restrict U) : (infIdeal I J).restrict U = I.restrict U := by
  apply ext
  exact fun V => inf_eq_left.mpr (h V)

/-- An open immersion tests inclusion of two ideal sheaves on each open
contained in its image. -/
theorem restrict_le_of_extend {I J : IdealSheaf X} (o : Y ⟶ X)
    [SheafedSpace.IsOpenImmersion o.val] (le : I.extend o ≤ J.extend o)
    (U : Opens X.toSheafedSpace) (h : U.carrier ⊆ Set.range o.val.hom.base) :
    I.restrict U ≤ J.restrict U := by
  obtain ⟨r, hr⟩ := factor_through_open o (X.ofRestrict U) (by
    rintro _ ⟨x, rfl⟩
    exact h x.property)
  rw [← extend_ofRestrict, ← extend_ofRestrict, ← hr, extend_comp, extend_comp]
  exact extend_mono le r

end NagataVerification.PointedMonoidScheme.IdealSheaf
