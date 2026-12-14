import NagataVerification.Definition2_37

set_option linter.style.header false

/-!
# Notation 2.38 — the ordinary vanishing locus

The affine vanishing locus consists of the primes containing every generator.
-/

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- The open where the ideal contains the unit section locally. -/
def unitLocus (I : IdealSheaf Y) : Opens Y.toSheafedSpace where
  carrier := {x | ∃ U : Opens Y.toSheafedSpace, x ∈ U ∧ 1 ∈ I.sections U}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, hx, hU⟩
    exact Filter.mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => ⟨U, hy, hU⟩)

/-- The ordinary vanishing locus of an ideal sheaf on the underlying prime spectrum. -/
def vanishingLocus (I : IdealSheaf Y) : Set Y.toSheafedSpace := (I.unitLocus : Set _)ᶜ

theorem isClosed_vanishingLocus (I : IdealSheaf Y) : IsClosed I.vanishingLocus :=
  I.unitLocus.isOpen.isClosed_compl

/-- On an affine scheme, the ordinary vanishing locus consists precisely of primes
containing every coordinate generator. -/
theorem mem_vanishingLocus_affineGenerated {A : Type u} [CommMonoidWithZero A]
    (S : Set A) (p : PointedMonoidSpectrum A) :
    p ∈ (affineGenerated S).vanishingLocus ↔ S ⊆ p.asIdeal := by
  constructor
  · intro hp a ha
    by_contra hn
    obtain ⟨U, hU, hx, hu⟩ := (coefficientSection_isUnitAt_iff ⊤ a p (by trivial)).mpr hn
    have hc := (affineGenerated_le_iff S _).mp le_rfl a ha
    have hs := (affineGenerated S).restriction_mem hU _ hc
    have hu' : IsUnit ((affine A).toSheafedSpace.presheaf.map (homOfLE hU).op (coefficientSection ⊤ a)) := hu
    obtain ⟨u, h⟩ := hu'
    have hu_mem : u.val ∈ (affineGenerated S).sections U := h.symm ▸ hs
    have hm := ((affineGenerated S).sections U).mul_mem u.inv hu_mem
    exact hp ⟨U, hx, u.inv_val ▸ hm⟩
  · intro hS
    rintro ⟨U, hx, hu⟩
    have h1 : (1 : PrimeLocalization p) ∈
        primeIdealExtension (SemigroupIdeal.closure (insert 0 S)) p := hu ⟨p, hx⟩
    obtain ⟨c, _, ⟨a, ha, rfl⟩, eq⟩ := SemigroupIdeal.mem_closure''.mp h1
    have unit := isUnit_of_mul_isUnit_right (eq.symm ▸ isUnit_one)
    have hnot := (primeLocalization_isUnit_fraction_iff p a 1).mp
      (((Localization.monoidOf p.primeComplement).mk'_one a).symm ▸ unit)
    exact hnot ((SemigroupIdeal.closure_le.mpr (Set.insert_subset p.zero_mem hS)) ha)

/-- An ideal containing the global unit contains all sections on every open. -/
theorem mem_of_one_mem_top (I : IdealSheaf X) (h : 1 ∈ I.sections ⊤)
    (U : Opens X.toSheafedSpace) (s : X.toSheafedSpace.presheaf.obj (op U)) :
    s ∈ I.sections U := by
  have hU := I.restriction_mem (show U ≤ ⊤ from le_top) 1 h
  have hr := map_one (show X.toSheafedSpace.presheaf.obj (op ⊤) →*₀
    X.toSheafedSpace.presheaf.obj (op U) from X.toSheafedSpace.presheaf.map (homOfLE le_top).op)
  have h1 : 1 ∈ I.sections U := hr ▸ hU
  simpa only [mul_one] using (I.sections U).mul_mem s h1

/-- Pullback of the ideal along a map into the unit locus contains the global unit. -/
theorem one_mem_extend_of_range_unitLocus (I : IdealSheaf Y) (f : X ⟶ Y)
    (h : Set.range f.val.hom.base ⊆ I.unitLocus) : 1 ∈ (I.extend f).sections ⊤ := by
  apply (I.extend f).locality
  intro x
  obtain ⟨V, hx, hv⟩ := h ⟨x.val, rfl⟩
  let W := (Opens.map f.val.hom.base).obj V
  refine ⟨W, le_top, hx, ?_⟩
  have H := I.le_contract_extend f V hv
  change f.val.hom.c.app (op V) 1 ∈ (I.extend f).sections W at H
  have hf := map_one (show Y.toSheafedSpace.presheaf.obj (op V) →*₀
    X.toSheafedSpace.presheaf.obj (op W) from f.val.hom.c.app (op V))
  have hr := map_one (show X.toSheafedSpace.presheaf.obj (op ⊤) →*₀
    X.toSheafedSpace.presheaf.obj (op W) from X.toSheafedSpace.presheaf.map (homOfLE le_top).op)
  have h1 : 1 ∈ (I.extend f).sections W := hf ▸ H
  exact hr.symm ▸ h1

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- The inverse image of a point in the unit locus belongs to the unit locus
of the extended ideal. -/
theorem mem_unitLocus_extend (I : IdealSheaf X) (f : Y ⟶ X) (y : Y.toSheafedSpace)
    (h : f.val.hom.base y ∈ I.unitLocus) : y ∈ (I.extend f).unitLocus := by
  obtain ⟨U, hy, hU⟩ := h
  let V := (Opens.map f.val.hom.base).obj U
  refine ⟨V, hy, ?_⟩
  have H := I.le_contract_extend f U hU
  have hf := map_one (show X.toSheafedSpace.presheaf.obj (op U) →*₀
    Y.toSheafedSpace.presheaf.obj (op V) from f.val.hom.c.app (op U))
  exact hf ▸ H

theorem mem_unitLocus_restrict_iff (I : IdealSheaf X) (U : Opens X.toSheafedSpace) (x : U) :
    x ∈ (I.restrict U).unitLocus ↔ x.val ∈ I.unitLocus := by
  constructor
  · rintro ⟨V, hx, hV⟩
    exact ⟨(Opens.isOpenEmbedding U).functor.obj V, ⟨x,hx,rfl⟩, hV⟩
  · intro h
    rw [← extend_ofRestrict]
    exact mem_unitLocus_extend I (X.ofRestrict U) x h

/-- Membership in the unit locus can be tested in an open subscheme. -/
theorem mem_unitLocus_extend_open_iff (I : IdealSheaf X) (f : Y ⟶ X)
    [hf : SheafedSpace.IsOpenImmersion f.val] (y : Y.toSheafedSpace) :
    y ∈ (I.extend f).unitLocus ↔ f.val.hom.base y ∈ I.unitLocus := by
  refine ⟨?_, mem_unitLocus_extend I f y⟩
  intro hy
  let U : Opens X.toSheafedSpace := ⟨Set.range f.val.hom.base, hf.base_open.isOpen_range⟩
  let x : U := ⟨f.val.hom.base y, y, rfl⟩
  obtain ⟨r, hr⟩ := factor_through_open f (X.ofRestrict U)
    (by rintro _ ⟨p, rfl⟩; exact p.property)
  have ry : r.val.hom.base x = y := hf.base_open.injective
    (congrArg (fun m : X.restrict U ⟶ X => m.val.hom.base x) hr)
  have h := mem_unitLocus_extend (I.extend f) r x (ry ▸ hy)
  rw [← extend_comp, hr, extend_ofRestrict] at h
  exact (mem_unitLocus_restrict_iff I U x).mp h

/-- The unit ideal of a pointed monoid scheme. -/
def unitIdeal (X : PointedMonoidScheme.{u}) : IdealSheaf X where
  sections _ := ⊤
  zero_mem _ := trivial
  restriction_mem _ _ _ := trivial
  locality _ _ _ := trivial

theorem mem_unitLocus_unitIdeal (x : X.toSheafedSpace) : x ∈ (unitIdeal X).unitLocus :=
  ⟨⊤, trivial, trivial⟩

theorem unitIdeal_extend_affine {A : Type u} [CommMonoidWithZero A] (f : affine A ⟶ X) :
    (unitIdeal X).extend f = affineGenerated {(1 : A)} := by
  have h1 := (unitIdeal X).one_mem_extend_of_range_unitLocus f
    (fun x _ => mem_unitLocus_unitIdeal x)
  have h2 : 1 ∈ (affineGenerated {(1 : A)}).sections ⊤ := by
    have ht := (affineGenerated_le_iff {(1 : A)} _).mp le_rfl 1 (Set.mem_singleton _)
    exact (map_one (coefficientSection (⊤ : Opens (PointedMonoidSpectrum A)))).symm ▸ ht
  exact le_antisymm (fun U s _ => mem_of_one_mem_top _ h2 U s)
    (fun U s _ => mem_of_one_mem_top _ h1 U s)

end NagataVerification.PointedMonoidScheme.IdealSheaf
