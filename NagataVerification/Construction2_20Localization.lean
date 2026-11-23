import NagataVerification.Construction2_20Geometry
import NagataVerification.Definition2_21

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits Opposite TopologicalSpace PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X : PointedMonoidScheme.{u}} {A B L C : Type u}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero L] [CommMonoidWithZero C]

private abbrev principal (t : A) : Opens (PointedMonoidSpectrum A) := ⟨basicOpen t,isOpen_basicOpen t⟩

private theorem global_sections_ext_open_cover {s t : X.toSheafedSpace.presheaf.obj (op ⊤)}
    (h : ∀ x : X.toSheafedSpace, ∃ (V : PointedMonoidScheme.{u}) (i : V ⟶ X),
      SheafedSpace.IsOpenImmersion i.val ∧ x ∈ Set.range i.val.hom.base ∧
      i.val.hom.c.app (op ⊤) s = i.val.hom.c.app (op ⊤) t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext X.toSheafedSpace.IsSheaf
  intro x _
  obtain ⟨V,i,hi,⟨y,hy⟩,eq⟩ := h x
  let W := hi.base_open.functor.obj ⊤
  have : IsIso (i.val.hom.c.app (op W)) := hi.c_iso ⊤
  refine ⟨W,le_top,⟨y,trivial,hy⟩,(ConcreteCategory.bijective_of_isIso (i.val.hom.c.app (op W))).injective ?_⟩
  exact (i.val.hom.c.naturality_apply (homOfLE (show W ≤ ⊤ from le_top)).op s).trans
    ((congrArg (_ : _ → _) eq).trans (i.val.hom.c.naturality_apply (homOfLE (show W ≤ ⊤ from le_top)).op t).symm)

private def equalOnBasic (f : X ⟶ affine A) (u a b : A) : Prop :=
  f.val.hom.c.app (op (principal u)) (coefficientSection (principal u) a) =
    f.val.hom.c.app (op (principal u)) (coefficientSection (principal u) b)

private theorem equalOnBasic_comp {f : X ⟶ affine A} {u a b : A} (h : equalOnBasic f u a b)
    (j : affine B ⟶ X) : equalOnBasic (j ≫ f) u a b :=
  congrArg (j.val.hom.c.app (op ((Opens.map f.val.hom.base).obj (principal u)))) h

private theorem power_clears_on_chart {r : A →*₀ B} {u a b : A} (h : equalOnBasic (affineMap r) u a b) :
    ∃ n : ℕ, r (u ^ n * a) = r (u ^ n * b) := by
  change affineSectionMap r (principal u) _ = affineSectionMap r (principal u) _ at h
  simp only [affineSectionMap_coefficient] at h
  have he : Localization.Away.monoidOf (r u) (r a) = Localization.Away.monoidOf (r u) (r b) := by
    apply (principalSectionsEquiv (r u)).injective
    rw [principalSectionsEquiv_coefficient,principalSectionsEquiv_coefficient]
    exact h
  obtain ⟨d,hd⟩ := (Localization.Away.monoidOf (r u)).exists_of_eq he
  obtain ⟨n,hn⟩ := d.property
  exact ⟨n,by simpa only [← hn,map_mul,map_pow] using hd⟩

/-- On a quasi-compact source a single power of a target coefficient clears
an equality on its principal open. The exponent is the maximum over a finite
affine cover of the source. -/
theorem exists_power_of_equal_on_principal (f : X ⟶ affine A) (cX : IsQuasiCompactScheme X)
    (u a b : A)
    (eq : let V : Opens (PointedMonoidSpectrum A) := ⟨basicOpen u,isOpen_basicOpen u⟩
          f.val.hom.c.app (op V) (coefficientSection V a) = f.val.hom.c.app (op V) (coefficientSection V b)) :
    ∃ n : ℕ, globalCoefficientMap f (u ^ n * a) = globalCoefficientMap f (u ^ n * b) := by
  classical
  obtain ⟨B,j,s,hj,cover⟩ := exists_finite_affine_cover (Set.univ : Set X.toSheafedSpace) isOpen_univ cX
  let r := fun y => coordinateMap (j y ≫ f).val
  have power (y) : ∃ n : ℕ, r y (u ^ n * a) = r y (u ^ n * b) := by
    have H := equalOnBasic_comp (show equalOnBasic f u a b from eq) (j y)
    have fac : affineMap (r y) = j y ≫ f :=
      Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (j y ≫ f).property)
    rw [← fac] at H
    exact power_clears_on_chart H
  choose n hn using power
  let N := s.sup n
  refine ⟨N,global_sections_ext_open_cover ?_⟩
  intro x
  obtain ⟨y,hit⟩ := Set.mem_iUnion.mp (cover ▸ (Set.mem_univ x))
  obtain ⟨hy,hx⟩ := Set.mem_iUnion.mp hit
  have le : n y ≤ N := Finset.le_sup hy
  have fact : ∀ v : A, u ^ N * v = u ^ (N - n y) * (u ^ n y * v) := fun v => by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le]
  have eq' : r y (u ^ N * a) = r y (u ^ N * b) := by
    rw [fact a,fact b,map_mul (r y) _ (u ^ n y * a),map_mul (r y) _ (u ^ n y * b),hn y]
  refine ⟨_,j y,hj y,hx,?_⟩
  exact (coordinateMap_coefficient (j y ≫ f).val _).symm.trans
    ((congrArg (coefficientSection ⊤) eq').trans (coordinateMap_coefficient (j y ≫ f).val _))

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite TopologicalSpace PointedMonoidSpectrum
universe u
variable {X : PointedMonoidScheme.{u}} {A B L : Type u}
    [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero L]

private theorem injective_localization_hom (t : A) (loc : Submonoid.LocalizationMap.AwayMap t L)
    (g : L →*₀ B) (test : ∀ a b : A, g (loc a) = g (loc b) → loc a = loc b) :
    Function.Injective g := by
  intro x y h
  obtain ⟨⟨a,d⟩,ha⟩ := loc.surj x
  obtain ⟨⟨b,e⟩,hb⟩ := loc.surj y
  have eq : g (loc (a * e)) = g (loc (b * d)) := by
    rw [map_mul loc,map_mul loc,← ha,← hb]
    simp only [map_mul,h]
    simp only [mul_left_comm,mul_comm]
  have raw := test _ _ eq
  rw [map_mul loc,map_mul loc,← ha,← hb] at raw
  apply ((loc.map_units d).mul (loc.map_units e)).mul_left_inj.mp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using raw

/-- For a quasi-compact source, injectivity on global coefficients of an
affine target implies injectivity on the entire structure sheaf. -/
theorem injectiveOnSections_of_injective_globalCoefficients (f : X ⟶ affine A)
    (cX : IsQuasiCompactScheme X) (hf : Function.Injective (globalCoefficientMap f)) :
    InjectiveOnSections f := by
  have basic (u : A) : Function.Injective (f.val.hom.c.app (op (principal u))) := by
    let m : structureSections (principal u) →*₀ _ := f.val.hom.c.app (op (principal u))
    let g := m.comp (principalSectionsEquiv u).toMonoidWithZeroHom
    have h : Function.Injective g := by
      apply injective_localization_hom u (Localization.Away.monoidOf u)
      intro a b e
      change m (principalSectionsEquiv u _) = m (principalSectionsEquiv u _) at e
      rw [principalSectionsEquiv_coefficient,principalSectionsEquiv_coefficient] at e
      obtain ⟨n,hn⟩ := exists_power_of_equal_on_principal f cX u a b e
      exact (Localization.Away.monoidOf u).eq_iff_exists.mpr ⟨⟨u ^ n,⟨n,rfl⟩⟩, hf hn⟩
    intro s t eq
    obtain ⟨s,rfl⟩ := (principalSectionsEquiv u).surjective s
    obtain ⟨t,rfl⟩ := (principalSectionsEquiv u).surjective t
    exact congrArg (principalSectionsEquiv u) (h eq)
  intro V s t eq
  apply TopCat.Presheaf.IsSheaf.section_ext (affine A).toSheafedSpace.IsSheaf
  intro x hx
  obtain ⟨_,⟨u,rfl⟩,hu,hsub⟩ := principalOpen_basis.exists_subset_of_mem_open hx V.isOpen
  have sub : principal u ≤ V := hsub
  refine ⟨principal u,sub,hu,basic u ?_⟩
  exact (f.val.hom.c.naturality_apply (homOfLE sub).op s).trans
    ((congrArg (_ : _ → _) eq).trans (f.val.hom.c.naturality_apply (homOfLE sub).op t).symm)

/-- The affine-target schematic image is schematically dominant when the
source is quasi-compact. In particular it stays dominant after open restriction. -/
theorem exists_schematicImage_affine_with_injective_sections (f : X ⟶ affine A)
    (cX : IsQuasiCompactScheme X) :
    let c := Con.ker (globalCoefficientMap f)
    ∃ l : X ⟶ affine c.Quotient, IsSchematicImage f l (affineMap (congruenceQuotientMap c)) ∧
      InjectiveOnSections l := by
  let c := Con.ker (globalCoefficientMap f)
  let q := congruenceQuotientMap c
  obtain ⟨l,h⟩ := exists_schematicImage_affine f
  refine ⟨l,h,injectiveOnSections_of_injective_globalCoefficients l cX ?_⟩
  have rel : (globalCoefficientMap l).comp q = globalCoefficientMap f :=
    (globalCoefficientMap_comp_affineMap l q).symm.trans (congrArg globalCoefficientMap h.fac)
  intro x y eq
  obtain ⟨a,rfl⟩ := congruenceQuotientMap_surjective c x
  obtain ⟨b,rfl⟩ := congruenceQuotientMap_surjective c y
  exact (congruenceQuotientMap_eq_iff c a b).mpr
    ((DFunLike.congr_fun rel a).symm.trans (eq.trans (DFunLike.congr_fun rel b)))

end NagataVerification.PointedMonoidScheme
