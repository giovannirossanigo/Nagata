import NagataVerification.RealizationAffineGeometry
import Mathlib.AlgebraicGeometry.Limits

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Construction 2.26 — realization of a pointed monoid scheme

The affine opens form a basis of the space. Their ordinary realizations form
a locally directed diagram of open immersions. The colimit glues the ordinary
affine schemes along all their overlaps.
-/

namespace NagataVerification.Realization

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open PointedMonoidScheme PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {X Y Z : PointedMonoidScheme.{u}}

/-- An affine presentation of a nonempty open subset. -/
structure ChartPresentation (X : PointedMonoidScheme.{u}) (U : Opens X.toSheafedSpace) where
  A : PointedCommMonCat.{u}
  nontrivial : Nontrivial A
  j : affine A ⟶ X
  isOpen : SheafedSpace.IsOpenImmersion j.val
  range_eq : Set.range j.val.hom.base = U

/-- The small poset of nonempty affine opens. -/
abbrev Chart (X : PointedMonoidScheme.{u}) :=
  {U : Opens X.toSheafedSpace // Nonempty (ChartPresentation X U)}

namespace Chart

noncomputable abbrev presentation (i : Chart X) := i.property.some
noncomputable abbrev alg (i : Chart X) := i.presentation.A
noncomputable abbrev ι (i : Chart X) := i.presentation.j
noncomputable instance (i : Chart X) : Nontrivial i.alg := i.presentation.nontrivial
noncomputable instance (i : Chart X) : SheafedSpace.IsOpenImmersion i.ι.val := i.presentation.isOpen

theorem mem_iff (i : Chart X) (x : X.toSheafedSpace) :
    x ∈ i.val ↔ x ∈ Set.range i.ι.val.hom.base := by rw [i.presentation.range_eq]; rfl

theorem exists_inside (U : Opens X.toSheafedSpace) (x : X.toSheafedSpace) (hx : x ∈ U) :
    ∃ i : Chart X, x ∈ i.val ∧ i.val ≤ U := by
  obtain ⟨A,j,ho,hin,hsub⟩ := exists_affine_in_open X U U.isOpen x hx
  have hnt : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with h | h
    · obtain ⟨z,_⟩ := hin
      exact (spectrum_isEmpty_of_subsingleton (A := A)).false z |>.elim
    · exact h
  let V : Opens X.toSheafedSpace := ⟨Set.range j.val.hom.base, ho.base_open.isOpen_range⟩
  exact ⟨⟨V, ⟨⟨A,hnt,j,ho,rfl⟩⟩⟩,hin,hsub⟩

private theorem transition_sub (i j : Chart X) (h : i ≤ j) :
    Set.range i.ι.val.hom.base ⊆ Set.range j.ι.val.hom.base := by
  rw [i.presentation.range_eq, j.presentation.range_eq]
  exact h

/-- The affine morphism induced by inclusion of two charts. -/
noncomputable def transition {i j : Chart X} (h : i ≤ j) : affine i.alg ⟶ affine j.alg := by
  let l := PointedMonoidSheafedSpace.openImmersionLift j.ι.val i.ι.val (transition_sub i j h)
  have hf : l ≫ j.ι.val = i.ι.val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
  exact ⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (hf ▸ i.ι.property)⟩

instance {i j : Chart X} (h : i ≤ j) :
    SheafedSpace.IsOpenImmersion (transition h).val :=
  PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion _ _ _

theorem transition_fac {i j : Chart X} (h : i ≤ j) :
    transition h ≫ j.ι = i.ι :=
  Subtype.ext (PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _)

theorem transition_id (i : Chart X) : transition (le_refl i) = 𝟙 _ :=
  (cancel_mono i.ι).mp ((transition_fac _).trans (Category.id_comp _).symm)

theorem transition_comp {i j l : Chart X} (f : i ≤ j) (g : j ≤ l) :
    transition (f.trans g) = transition f ≫ transition g :=
  (cancel_mono l.ι).mp (by rw [transition_fac, Category.assoc, transition_fac, transition_fac])

end Chart

/-- The diagram of realized charts over a fixed pointed monoid scheme. -/
noncomputable def chartDiagram (X : PointedMonoidScheme.{u}) : Chart X ⥤ Scheme.{u} where
  obj i := affineScheme k i.alg
  map f := aff k (Chart.transition (leOfHom f))
  map_id i := by rw [Chart.transition_id, aff_id]
  map_comp f g := by rw [Chart.transition_comp (leOfHom f) (leOfHom g), aff_comp]

instance {i j : Chart X} (f : i ⟶ j) :
    AlgebraicGeometry.IsOpenImmersion ((chartDiagram k X).map f) :=
  (affine_open k (Chart.transition (leOfHom f))).1

theorem chartRange {i j : Chart X} (f : i ⟶ j) (x : affineScheme k j.alg) :
    x ∈ Set.range ((chartDiagram k X).map f) ↔ j.ι.val.hom.base (center k x) ∈ i.val := by
  refine (Set.ext_iff.mp (affine_open k (A := i.alg) (B := j.alg)
    (Chart.transition (leOfHom f))).2 x).trans <| Iff.trans ?_ (i.mem_iff _).symm
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, (congrArg (fun h : affine i.alg ⟶ X => h.val.hom.base z) (Chart.transition_fac (leOfHom f))).symm.trans
      (congrArg j.ι.val.hom.base hz)⟩
  · rintro ⟨z,hz⟩
    refine ⟨z, (inferInstance : SheafedSpace.IsOpenImmersion j.ι.val).base_open.injective ?_⟩
    exact (congrArg (fun h : affine i.alg ⟶ X => h.val.hom.base z) (Chart.transition_fac (leOfHom f))).trans hz

theorem center_ι {i j : Chart X} (g : i ⟶ j) (x : affineScheme k i.alg) :
    j.ι.val.hom.base (center k (((chartDiagram k X).map g) x)) = i.ι.val.hom.base (center k x) := by
  exact (congrArg j.ι.val.hom.base
    (center_naturality k (A := i.alg) (B := j.alg) (Chart.transition (leOfHom g)) x)).trans
    (congrArg (fun h : affine i.alg ⟶ X => h.val.hom.base (center k x)) (Chart.transition_fac (leOfHom g)))

instance : ((chartDiagram k X) ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j l fi fj xi xj H
    change (chartDiagram k X).map fi xi = (chartDiagram k X).map fj xj at H
    let x := i.ι.val.hom.base (center k xi)
    have hx : x = j.ι.val.hom.base (center k xj) :=
      (center_ι k fi xi).symm.trans ((congrArg (fun p => l.ι.val.hom.base (center k p)) H).trans
        (center_ι k fj xj))
    obtain ⟨m, hm, hsub⟩ := Chart.exists_inside (i.val ⊓ j.val) x
      ⟨(i.mem_iff x).2 ⟨_,rfl⟩, (j.mem_iff x).2 ⟨_,hx.symm⟩⟩
    let mi : m ⟶ i := homOfLE (show m ≤ i from hsub.trans inf_le_left)
    let mj : m ⟶ j := homOfLE (show m ≤ j from hsub.trans inf_le_right)
    obtain ⟨z,hz⟩ := (chartRange k mi xi).2 hm
    refine ⟨m,mi,mj,z,hz,?_⟩
    apply ((chartDiagram k X).map fj).isOpenEmbedding.injective
    rw [← H, ← hz]
    change ((chartDiagram k X).map mj ≫ (chartDiagram k X).map fj) z =
      ((chartDiagram k X).map mi ≫ (chartDiagram k X).map fi) z
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2

/-- Gluing the ordinary affine chart spectra gives the realization at the object level. -/
noncomputable def realize (X : PointedMonoidScheme.{u}) : Scheme.{u} :=
  colimit (chartDiagram k X)

/-- Every affine chart embeds into the glued ordinary scheme. -/
noncomputable def chartι (i : Chart X) : affineScheme k i.alg ⟶ realize k X :=
  colimit.ι (chartDiagram k X) i

instance (i : Chart X) : AlgebraicGeometry.IsOpenImmersion (chartι k i) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (colimit.ι _ i))

theorem chart_cover (x : realize k X) :
    ∃ (i : Chart X) (xi : affineScheme k i.alg), chartι k i xi = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective _ x

section Functoriality

variable {A B : PointedCommMonCat.{u}} [Nontrivial A] [Nontrivial B]

/-- An affine-source morphism factors through some affine chart at its closed point. -/
theorem exists_chart_factor (f : affine A ⟶ X) :
    ∃ (i : Chart X) (g : affine A ⟶ affine i.alg), g ≫ i.ι = f := by
  obtain ⟨i, hi,_⟩ := Chart.exists_inside (⊤ : Opens X.toSheafedSpace)
    (f.val.hom.base maximalPoint) trivial
  obtain ⟨g,hg⟩ := affine_factors_open f i.ι ((i.mem_iff _).mp hi)
  exact ⟨i,g,hg⟩

/-- The realized map from an affine chart to an arbitrary realization. -/
noncomputable def fromAffine (f : affine A ⟶ X) : affineScheme k A ⟶ realize k X :=
  let i := (exists_chart_factor f).choose
  aff k (exists_chart_factor f).choose_spec.choose ≫ chartι k i

private theorem chart_naturality {i j : Chart X} (h : i ≤ j) :
    aff k (Chart.transition h) ≫ chartι k j = chartι k i :=
  colimit.w (chartDiagram k X) (homOfLE h)

private theorem chart_factor_independent (f : affine A ⟶ X)
    {i j : Chart X} (gi : affine A ⟶ affine i.alg) (gj : affine A ⟶ affine j.alg)
    (hi : gi ≫ i.ι = f) (hj : gj ≫ j.ι = f) :
    aff k gi ≫ chartι k i = aff k gj ≫ chartι k j := by
  let x := f.val.hom.base maximalPoint
  have hi' : x ∈ i.val := (i.mem_iff _).2
    ⟨gi.val.hom.base maximalPoint,congrArg (fun p : affine A ⟶ X => p.val.hom.base maximalPoint) hi⟩
  have hj' : x ∈ j.val := (j.mem_iff _).2
    ⟨gj.val.hom.base maximalPoint,congrArg (fun p : affine A ⟶ X => p.val.hom.base maximalPoint) hj⟩
  obtain ⟨l, hx, hl⟩ := Chart.exists_inside (i.val ⊓ j.val) x ⟨hi', hj'⟩
  obtain ⟨g,hg⟩ := affine_factors_open f l.ι ((l.mem_iff _).mp hx)
  have li : l ≤ i := hl.trans inf_le_left
  have lj : l ≤ j := hl.trans inf_le_right
  have vi : g ≫ Chart.transition li = gi :=
    (cancel_mono i.ι).mp (by rw [Category.assoc, Chart.transition_fac, hg, hi])
  have vj : g ≫ Chart.transition lj = gj :=
    (cancel_mono j.ι).mp (by rw [Category.assoc, Chart.transition_fac, hg, hj])
  rw [← vi, ← vj, aff_comp, aff_comp, Category.assoc, Category.assoc,
    chart_naturality, chart_naturality]

theorem fromAffine_eq (f : affine A ⟶ X) (i : Chart X) (g : affine A ⟶ affine i.alg)
    (hf : g ≫ i.ι = f) : fromAffine k f = aff k g ≫ chartι k i :=
  chart_factor_independent k f _ g (exists_chart_factor f).choose_spec.choose_spec hf

theorem fromAffine_precomp (f : affine A ⟶ affine B) (g : affine B ⟶ X) :
    fromAffine k (f ≫ g) = aff k f ≫ fromAffine k g := by
  obtain ⟨j,h,he⟩ := exists_chart_factor g
  rw [fromAffine_eq k g j h he, fromAffine_eq k (f ≫ g) j (f ≫ h)
    (by rw [Category.assoc, he]), aff_comp, Category.assoc]

theorem fromAffine_chart (i : Chart X) : fromAffine k i.ι = chartι k i := by
  rw [fromAffine_eq k i.ι i (𝟙 _) (Category.id_comp _), aff_id, Category.id_comp]

/-- Realize a morphism by gluing its affine-source restrictions. -/
noncomputable def realizeMap (f : X ⟶ Y) : realize k X ⟶ realize k Y :=
  colimit.desc (chartDiagram k X) {
    pt := realize k Y
    ι := {
      app := fun i => fromAffine k (i.ι ≫ f)
      naturality := by
        intro i j h
        change aff k (Chart.transition (leOfHom h)) ≫ fromAffine k (j.ι ≫ f) = _ ≫ 𝟙 _
        rw [Category.comp_id, ← fromAffine_precomp, ← Category.assoc, Chart.transition_fac] } }

theorem realizeMap_chart (f : X ⟶ Y) (i : Chart X) :
    chartι k i ≫ realizeMap k f = fromAffine k (i.ι ≫ f) :=
  colimit.ι_desc _ _

theorem fromAffine_comp (g : affine A ⟶ X) (f : X ⟶ Y) :
    fromAffine k g ≫ realizeMap k f = fromAffine k (g ≫ f) := by
  obtain ⟨i,h,he⟩ := exists_chart_factor g
  rw [fromAffine_eq k g i h he, Category.assoc, realizeMap_chart, ← fromAffine_precomp,
    ← Category.assoc, he]

/-- The realization functor on all pointed monoid schemes. -/
noncomputable def functor : PointedMonoidScheme.{u} ⥤ Scheme.{u} where
  obj := realize k
  map := realizeMap k
  map_id X := by
    apply colimit.hom_ext
    intro i
    change chartι k i ≫ realizeMap k (𝟙 X) = chartι k i ≫ 𝟙 _
    rw [realizeMap_chart, Category.comp_id, Category.comp_id, fromAffine_chart]
  map_comp f g := by
    apply colimit.hom_ext
    intro i
    change chartι k i ≫ realizeMap k (f ≫ g) = chartι k i ≫ realizeMap k f ≫ realizeMap k g
    rw [← Category.assoc, realizeMap_chart, realizeMap_chart, fromAffine_comp, Category.assoc]

end Functoriality

/-- The canonical structural morphism from every realized affine to the coefficient spectrum. -/
noncomputable abbrev affineBase (A : PointedCommMonCat.{u}) :
    affineScheme k A ⟶ Spec (CommRingCat.of k) :=
  Spec.algebraMap k (PointedMonoidAlgebra k A)

theorem aff_over {A B : PointedCommMonCat.{u}} (f : affine A ⟶ affine B) :
    aff k f ≫ affineBase k B = affineBase k A := by
  let h := coordinateMap f.val
  have eh : affineMap h = f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ f.property)
  rw [← eh, aff_affineMap]
  change Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map k h).toRingHom) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext ((PointedMonoidAlgebra.map k h).commutes))

/-- The realization has its canonical structure as a scheme over the coefficient ring. -/
noncomputable def base (X : PointedMonoidScheme.{u}) : realize k X ⟶ Spec (CommRingCat.of k) :=
  colimit.desc (chartDiagram k X) {
    pt := Spec (CommRingCat.of k)
    ι := {
      app := fun i => affineBase k i.alg
      naturality := by
        intro i j h
        change aff k (Chart.transition (leOfHom h)) ≫ affineBase k j.alg = _ ≫ 𝟙 _
        rw [Category.comp_id, aff_over] } }

theorem base_chart (i : Chart X) : chartι k i ≫ base k X = affineBase k i.alg :=
  colimit.ι_desc _ _

theorem realizeMap_over (f : X ⟶ Y) : realizeMap k f ≫ base k Y = base k X := by
  apply colimit.hom_ext
  intro i
  change chartι k i ≫ realizeMap k f ≫ base k Y = chartι k i ≫ base k X
  obtain ⟨j,g,hg⟩ := exists_chart_factor (i.ι ≫ f)
  rw [← Category.assoc, realizeMap_chart, fromAffine_eq k _ j g hg, Category.assoc,
    base_chart, aff_over, base_chart]

/-- Construction 2.26, with the target expressed as the actual category of schemes over Spec k. -/
noncomputable def overFunctor :
    PointedMonoidScheme.{u} ⥤ Over (Spec (CommRingCat.of k)) where
  obj X := Over.mk (base k X)
  map f := Over.homMk (realizeMap k f) (realizeMap_over k f)
  map_id X := Over.OverMorphism.ext ((functor k).map_id X)
  map_comp f g := Over.OverMorphism.ext ((functor k).map_comp f g)

/-- The comparison from the global affine-chart colimit to the original affine model. -/
noncomputable def toAffine (A : PointedCommMonCat.{u}) :
    realize k (affine A) ⟶ affineScheme k A :=
  colimit.desc (chartDiagram k (affine A)) {
    pt := affineScheme k A
    ι := {
      app := fun i => aff k i.ι
      naturality := by
        intro i j h
        change aff k (Chart.transition (leOfHom h)) ≫ aff k j.ι = _ ≫ 𝟙 _
        rw [Category.comp_id, ← aff_comp, Chart.transition_fac] } }

theorem toAffine_chart {A : PointedCommMonCat.{u}} (i : Chart (affine A)) :
    chartι k i ≫ toAffine k A = aff k i.ι := colimit.ι_desc _ _

theorem fromAffine_toAffine {A B : PointedCommMonCat.{u}} [Nontrivial A]
    (g : affine A ⟶ affine B) : fromAffine k g ≫ toAffine k B = aff k g := by
  obtain ⟨j,h,he⟩ := exists_chart_factor g
  rw [fromAffine_eq k g j _ he, Category.assoc, toAffine_chart, ← aff_comp, he]

/-- On a nonempty affine scheme, global realization recovers Spec of the contracted algebra. -/
noncomputable def affineComparison (A : PointedCommMonCat.{u}) [Nontrivial A] :
    realize k (affine A) ≅ affineScheme k A where
  hom := toAffine k A
  inv := fromAffine k (𝟙 (affine A))
  hom_inv_id := by
    apply colimit.hom_ext
    intro i
    change chartι k i ≫ toAffine k A ≫ fromAffine k (𝟙 (affine A)) = chartι k i ≫ 𝟙 _
    rw [← Category.assoc, toAffine_chart, ← fromAffine_precomp, Category.comp_id,
      fromAffine_chart, Category.comp_id]
  inv_hom_id := (fromAffine_toAffine k _).trans (aff_id k A)


/-- Trivial pointed monoids have the zero contracted ring. -/
theorem algebra_subsingleton (A : PointedCommMonCat.{u}) [Subsingleton A] :
    Subsingleton (PointedMonoidAlgebra k A) :=
  subsingleton_of_zero_eq_one <|
    (map_zero (PointedMonoidAlgebra.monomial k A)).symm.trans <|
      (congrArg (PointedMonoidAlgebra.monomial k A) (Subsingleton.elim (0 : A) 1)).trans
        (map_one _)

/-- The affine comparison also covers the empty affine scheme, for which both
sides are initial. -/
noncomputable def affineComparisonAll (A : PointedCommMonCat.{u}) :
    realize k (affine A) ≅ affineScheme k A := by
  classical
  by_cases h : Subsingleton A
  · let : Subsingleton A := h
    let : Subsingleton (PointedMonoidAlgebra k A) := algebra_subsingleton k A
    let : IsEmpty (affineScheme k A) := inferInstanceAs (IsEmpty (PrimeSpectrum (PointedMonoidAlgebra k A)))
    exact asIso (toAffine k A)
  · let : Nontrivial A := not_subsingleton_iff_nontrivial.mp h
    exact affineComparison k A

end NagataVerification.Realization
