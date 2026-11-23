import NagataVerification.Definition2_19
import NagataVerification.Construction2_20

set_option linter.style.header false

/-!
# Construction 2.20 — schematic image over an affine target

The coordinate quotient is formed from the actual pullback of global sections.
Its spectrum represents the smallest closed subobject through which the given
scheme morphism factors, for an arbitrary source scheme.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits Opposite AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}
variable {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- Pullback of affine coefficients to global sections of an arbitrary source. -/
noncomputable def globalCoefficientMap (f : X ⟶ affine A) :
    A →*₀ X.toSheafedSpace.presheaf.obj (op ⊤) :=
  (show structureSections (⊤ : TopologicalSpace.Opens (PointedMonoidSpectrum A)) →*₀
    X.toSheafedSpace.presheaf.obj (op ⊤) from f.val.hom.c.app (op ⊤)).comp (coefficientSection ⊤)

theorem globalCoefficientMap_comp_affineMap (g : X ⟶ affine B) (k : A →*₀ B) :
    globalCoefficientMap (g ≫ affineMap k) = (globalCoefficientMap g).comp k := by
  ext a
  exact congrArg (g.val.hom.c.app (op ⊤)) (affineSectionMap_coefficient k ⊤ a)

private theorem factor_hom_of_surjective (k : A →*₀ B) (hk : Function.Surjective k) (r : A →*₀ C)
    (h : Con.ker k ≤ Con.ker r) : ∃ q : B →*₀ C, q.comp k = r := by
  let e := Con.quotientKerEquivOfSurjective k.toMonoidHom hk
  let l := congruenceQuotientLift (Con.ker k) r (fun _ _ eq => h eq)
  refine ⟨l.comp e.symm.toMonoidWithZeroHom,?_⟩
  ext a
  exact congrArg l (e.symm_apply_apply (congruenceQuotientMap (Con.ker k) a))

/-- A map from any scheme to an affine base factors through an affine
closed quotient exactly when its global sections identify all the relations. -/
theorem factors_affine_quotient_iff (f : X ⟶ affine A) (k : A →*₀ B) (hk : Function.Surjective k) :
    (∃ l : X ⟶ affine B, l ≫ affineMap k = f) ↔ Con.ker k ≤ Con.ker (globalCoefficientMap f) := by
  constructor
  · rintro ⟨l,rfl⟩
    rw [globalCoefficientMap_comp_affineMap]
    exact fun a b eq => congrArg (globalCoefficientMap l) eq
  · intro h
    have : Mono (affineMap k) := (affineMap_isClosedImmersion k hk).mono
    apply ExistsUnique.exists
    apply existsUnique_lift_of_affine_opens
    intro C j _
    let r := coordinateMap (j ≫ f).val
    have hr : affineMap r = j ≫ f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j ≫ f).property)
    have ker : Con.ker k ≤ Con.ker r := by
      intro a b eq
      apply coefficientSection_top_bijective.injective
      exact (coordinateMap_coefficient (j ≫ f).val a).trans
        ((congrArg (j.val.hom.c.app (op ⊤)) (h eq)).trans (coordinateMap_coefficient (j ≫ f).val b).symm)
    obtain ⟨q,hq⟩ := factor_hom_of_surjective k hk r ker
    have fac : affineMap q ≫ affineMap k = j ≫ f :=
      (Subtype.ext (affineSheafedSpaceMap_comp k q).symm).trans ((congrArg affineMap hq).trans hr)
    exact ⟨affineMap q,fac,fun m hm => (cancel_mono (affineMap k)).mp (hm.trans fac.symm)⟩

/-- The spectrum of the kernel quotient of the section map is the schematic
image over an affine base. The universal property quantifies over all closed
subschemes of the base. -/
theorem exists_schematicImage_affine (f : X ⟶ affine A) :
    let c := Con.ker (globalCoefficientMap f)
    ∃ l : X ⟶ affine c.Quotient, IsSchematicImage f l (affineMap (congruenceQuotientMap c)) := by
  let c := Con.ker (globalCoefficientMap f)
  let q := congruenceQuotientMap c
  have hq := congruenceQuotientMap_surjective c
  obtain ⟨l,lf⟩ := (factors_affine_quotient_iff f q hq).mpr (fun a b eq =>
    (congruenceQuotientMap_eq_iff c a b).mp eq)
  refine ⟨l,affineMap_isClosedImmersion q hq,lf,?_⟩
  intro T g j hj fac
  obtain ⟨B,k,i,hk,sq⟩ := hj.affine_test (.of A) (𝟙 (affine A))
  obtain ⟨v,_,vk⟩ := sq.exists_lift g f (by simpa using fac)
  have ker := (factors_affine_quotient_iff f k hk).mp ⟨v,vk⟩
  obtain ⟨r,hr⟩ := factor_hom_of_surjective k hk q (fun a b eq =>
    (congruenceQuotientMap_eq_iff c a b).mpr (ker eq))
  have wi : i ≫ j = affineMap k := sq.w.trans (Category.comp_id _)
  have eq : (affineMap r ≫ i) ≫ j = affineMap q := by
    rw [Category.assoc,wi]
    exact (Subtype.ext (affineSheafedSpaceMap_comp k r).symm).trans (congrArg affineMap hr)
  have : Mono j := hj.mono
  exact ⟨affineMap r ≫ i,⟨eq,(cancel_mono j).mp (by rw [Category.assoc,eq,lf,fac])⟩,
    fun n hn => (cancel_mono j).mp (hn.1.trans eq.symm)⟩

end NagataVerification.PointedMonoidScheme
