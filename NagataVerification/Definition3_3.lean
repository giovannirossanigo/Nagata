import NagataVerification.Definition2_11
import NagataVerification.Lemma4_7
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

set_option linter.style.header false

/-!
# Definition 3.3 — finite type and separation

The diagonal conditions explicitly require the relative self-product to exist.
-/

namespace NagataVerification.PointedMonoidScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Finite generation of coordinates on compatible affine neighborhoods. -/
def LocallyOfFiniteType (f : X ⟶ Y) : Prop :=
  ∀ x : X.toSheafedSpace,
    ∃ (A B : PointedCommMonCat.{u}) (j : affine B ⟶ X) (i : affine A ⟶ Y) (k : A →*₀ B),
      SheafedSpace.IsOpenImmersion j.val ∧ SheafedSpace.IsOpenImmersion i.val ∧
      x ∈ Set.range j.val.hom.base ∧ j ≫ f = affineMap k ≫ i ∧ MonoidFiniteType k

/-- Quasi-compactness of the inverse images of quasi-compact opens. -/
def IsQuasiCompact (f : X ⟶ Y) : Prop :=
  ∀ U : Set Y.toSheafedSpace, IsOpen U → IsCompact U → IsCompact (f.val.hom.base ⁻¹' U)

def OfFiniteType (f : X ⟶ Y) : Prop := LocallyOfFiniteType f ∧ IsQuasiCompact f

def IsQuasiSeparated (f : X ⟶ Y) : Prop :=
  ∃ _ : HasPullback f f, IsQuasiCompact (pullback.diagonal f)

def IsSeparated (f : X ⟶ Y) : Prop :=
  ∃ _ : HasPullback f f, IsClosedImmersion (pullback.diagonal f)

/-- The affine equality-locus criterion proves separatedness once the self-product exists. -/
theorem HasClosedDiagonal.isSeparated (f : X ⟶ Y) [h : HasPullback f f]
    (hf : HasClosedDiagonal f) : IsSeparated f :=
  ⟨h, hf.isClosedImmersion _ _ (.of_hasPullback f f) _ (pullback.diagonal_fst f)
    (pullback.diagonal_snd f)⟩

end NagataVerification.PointedMonoidScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y U P : PointedMonoidScheme.{u}}

open PointedMonoidSpectrum

theorem affineSpectrum_isCompact {B : Type u} [CommMonoidWithZero B] :
    IsCompact (Set.univ : Set (PointedMonoidSpectrum B)) := by
  classical
  cases subsingleton_or_nontrivial B with
  | inl h =>
    have he := spectrum_isEmpty_of_subsingleton (A := B)
    rw [show (Set.univ : Set (PointedMonoidSpectrum B)) = ∅ from
      Set.ext (fun x => (he.false x).elim)]
    exact isCompact_empty
  | inr h =>
    apply isCompact_iff_finite_subcover.mpr
    intro ι U hopen hcov
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (maximalPoint (A := B))))
    have hfull := open_eq_univ_of_mem_maximalPoint _ (hopen i) hi
    refine ⟨{i}, fun x hx => Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by simp, ?_⟩⟩⟩
    exact hfull.symm ▸ hx

/-- A closed immersion is quasi-compact. -/
theorem IsClosedImmersion.isQuasiCompact {f : X ⟶ Y} (hf : IsClosedImmersion f) :
    IsQuasiCompact f := by
  classical
  intro W hop hc
  let V : Opens Y.toSheafedSpace := ⟨W, hop⟩
  have cover (x : V) : ∃ (N : Set Y.toSheafedSpace), x.val ∈ N ∧ N ⊆ W ∧ IsOpen N ∧
      IsCompact (f.val.hom.base ⁻¹' N) := by
    obtain ⟨A, o, ho, a, ha⟩ := exists_affineChart (Y.restrict V) x
    let j := o ≫ Y.ofRestrict V
    have hj : SheafedSpace.IsOpenImmersion j.val := by
      change SheafedSpace.IsOpenImmersion (o.val ≫ (Y.ofRestrict V).val)
      infer_instance
    obtain ⟨B, k, l, _, sq⟩ := hf A j hj
    refine ⟨Set.range j.val.hom.base, ⟨a, congrArg Subtype.val ha⟩, ?_,
      hj.base_open.isOpen_range, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (o.val.hom.base a).property
    · rw [← (openPullback_properties sq).2, ← Set.image_univ]
      exact affineSpectrum_isCompact.image l.val.hom.base.hom.continuous
  choose N hn hsub hopen hcomp using cover
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover N hopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hn _⟩)
  have e : W = ⋃ x ∈ s, N x := hs.antisymm
    (Set.iUnion_subset fun x => Set.iUnion_subset fun _ => hsub x)
  rw [e, Set.preimage_iUnion₂]
  exact s.finite_toSet.isCompact_biUnion (fun x _ => hcomp x)

theorem IsSeparated.isQuasiSeparated {f : X ⟶ Y} (hf : IsSeparated f) :
    IsQuasiSeparated f := by
  obtain ⟨h, hd⟩ := hf
  exact ⟨h, hd.isQuasiCompact⟩

end NagataVerification.PointedMonoidScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace NagataVerification.PointedMonoidScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
variable {X Y S T P : PointedMonoidScheme.{u}}

/-- The product of a pair of open charts over a common open of the base
has image the intersection of their ordinary inverse images. -/
theorem chartProduct_range {U V W Q : PointedMonoidScheme.{u}}
    {f : X ⟶ S} {g : T ⟶ S} {a : P ⟶ X} {b : P ⟶ T} (sq : IsPullback a b f g)
    (i : U ⟶ X) (j : V ⟶ T) (o : W ⟶ S)
    [hi : SheafedSpace.IsOpenImmersion i.val] [hj : SheafedSpace.IsOpenImmersion j.val]
    [ho : SheafedSpace.IsOpenImmersion o.val] (l : U ⟶ W) (r : V ⟶ W)
    (el : i ≫ f = l ≫ o) (er : j ≫ g = r ≫ o)
    {u : Q ⟶ U} {v : Q ⟶ V} (localSquare : IsPullback u v l r) :
    ∃ m : Q ⟶ P, m ≫ a = u ≫ i ∧ m ≫ b = v ≫ j ∧
      Set.range m.val.hom.base =
        a.val.hom.base ⁻¹' Set.range i.val.hom.base ∩ b.val.hom.base ⁻¹' Set.range j.val.hom.base := by
  have w : (u ≫ i) ≫ f = (v ≫ j) ≫ g := by
    rw [Category.assoc, Category.assoc, el, er, ← Category.assoc, localSquare.w, Category.assoc]
  obtain ⟨m,ma,mb⟩ := sq.exists_lift _ _ w
  refine ⟨m,ma,mb,Set.ext (fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨q,rfl⟩
    exact ⟨⟨u.val.hom.base q, (congrArg (fun t : Q ⟶ X => t.val.hom.base q) ma).symm⟩,
      ⟨v.val.hom.base q, (congrArg (fun t : Q ⟶ T => t.val.hom.base q) mb).symm⟩⟩
  · intro hz
    let N : Opens P.toSheafedSpace := ⟨_, (hi.base_open.isOpen_range.preimage
      a.val.hom.base.hom.continuous).inter (hj.base_open.isOpen_range.preimage b.val.hom.base.hom.continuous)⟩
    let n := P.ofRestrict N
    have ni : Set.range (n ≫ a).val.hom.base ⊆ Set.range i.val.hom.base := by
      rintro _ ⟨x,rfl⟩; exact x.property.1
    have nj : Set.range (n ≫ b).val.hom.base ⊆ Set.range j.val.hom.base := by
      rintro _ ⟨x,rfl⟩; exact x.property.2
    obtain ⟨i', ei⟩ := factor_through_open i _ ni
    obtain ⟨j', ej⟩ := factor_through_open j _ nj
    have compat : i' ≫ l = j' ≫ r := by
      apply Subtype.ext
      apply (cancel_mono o.val).mp
      apply congrArg Subtype.val (show (i' ≫ l) ≫ o = (j' ≫ r) ≫ o from ?_)
      rw [Category.assoc,Category.assoc,← el,← er,← Category.assoc,ei,Category.assoc,sq.w,
        ← Category.assoc,← ej,Category.assoc]
    obtain ⟨d,du,dv⟩ := localSquare.exists_lift i' j' compat
    have dm : d ≫ m = n := sq.hom_ext (by rw [Category.assoc,ma,← Category.assoc,du,ei])
      (by rw [Category.assoc,mb,← Category.assoc,dv,ej])
    exact ⟨d.val.hom.base ⟨z,hz⟩, congrArg (fun t : P.restrict N ⟶ P => t.val.hom.base ⟨z,hz⟩) dm⟩

private theorem isCompact_preimage_chart {f : X ⟶ S} {g : T ⟶ S} {a : P ⟶ X} {b : P ⟶ T}
    (sq : IsPullback a b f g) (hc : IsQuasiCompact f)
    {A C : PointedCommMonCat.{u}} (o : affine A ⟶ S) (j : affine C ⟶ T)
    [ho : SheafedSpace.IsOpenImmersion o.val] [hj : SheafedSpace.IsOpenImmersion j.val]
    (r : A →*₀ C) (er : j ≫ g = affineMap r ≫ o) :
    IsCompact (b.val.hom.base ⁻¹' Set.range j.val.hom.base) := by
  classical
  let U := f.val.hom.base ⁻¹' Set.range o.val.hom.base
  have hU : IsOpen U := ho.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous
  have cU : IsCompact U := hc _ ho.base_open.isOpen_range (by
    rw [← Set.image_univ]
    exact affineSpectrum_isCompact.image o.val.hom.base.hom.continuous)
  choose B i hi hit sub using fun x : U => exists_affine_in_open X U hU x x.property
  have compact (x : U) : IsCompact (a.val.hom.base ⁻¹' Set.range (i x).val.hom.base ∩
      b.val.hom.base ⁻¹' Set.range j.val.hom.base) := by
    have im : Set.range (i x ≫ f).val.hom.base ⊆ Set.range o.val.hom.base := by
      rintro _ ⟨z,rfl⟩
      exact sub x ⟨z,rfl⟩
    obtain ⟨l,hl⟩ := factor_through_open o _ im
    let s := PointedMonoidSpectrum.coordinateMap l.val
    have es : affineMap s = l := Subtype.ext
      (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap l.val l.property)
    obtain ⟨m,_,_,he⟩ := chartProduct_range sq (i x) j o (affineMap s) (affineMap r)
      (by rw [es,hl]) er (affine_pushout_isPullback s r)
    rw [← he, ← Set.image_univ]
    exact affineSpectrum_isCompact.image m.val.hom.base.hom.continuous
  obtain ⟨s, hs⟩ := cU.elim_finite_subcover (fun x => Set.range (i x).val.hom.base)
    (fun x => (hi x).base_open.isOpen_range) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hit _⟩)
  have eq : b.val.hom.base ⁻¹' Set.range j.val.hom.base = ⋃ x ∈ s,
      a.val.hom.base ⁻¹' Set.range (i x).val.hom.base ∩ b.val.hom.base ⁻¹' Set.range j.val.hom.base := by
    ext p
    constructor
    · intro hp
      obtain ⟨z, ez⟩ := hp
      have h : a.val.hom.base p ∈ U := by
        refine ⟨(affineMap r).val.hom.base z, ?_⟩
        exact (congrArg (fun t : affine C ⟶ S => t.val.hom.base z) er).symm.trans
          ((congrArg g.val.hom.base ez).trans (congrArg (fun t : P ⟶ S => t.val.hom.base p) sq.w).symm)
      obtain ⟨x,hh⟩ := Set.mem_iUnion.mp (hs h)
      obtain ⟨hx,hh⟩ := Set.mem_iUnion.mp hh
      exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,hh,z,ez⟩⟩
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨_,hh⟩ := Set.mem_iUnion.mp hx
      exact hh.2
  rw [eq]
  exact s.finite_toSet.isCompact_biUnion (fun x _ => compact x)

/-- Quasi-compactness of pointed monoid scheme morphisms is preserved by every base change. -/
theorem IsQuasiCompact.baseChange {f : X ⟶ S} {g : T ⟶ S} {a : P ⟶ X} {b : P ⟶ T}
    (hf : IsQuasiCompact f) (sq : IsPullback a b f g) : IsQuasiCompact b := by
  classical
  intro W hopen hc
  have cover (t : W) : ∃ (N : Set T.toSheafedSpace), t.val ∈ N ∧ N ⊆ W ∧ IsOpen N ∧
      IsCompact (b.val.hom.base ⁻¹' N) := by
    obtain ⟨A,o,ho,hit⟩ := exists_affineChart S (g.val.hom.base t)
    let Q := W ∩ g.val.hom.base ⁻¹' Set.range o.val.hom.base
    have hQ : IsOpen Q := hopen.inter (ho.base_open.isOpen_range.preimage g.val.hom.base.hom.continuous)
    obtain ⟨B,j,hj,hz,sub⟩ := exists_affine_in_open T Q hQ t ⟨t.property,hit⟩
    have h : Set.range (j ≫ g).val.hom.base ⊆ Set.range o.val.hom.base := by
      rintro _ ⟨z,rfl⟩; exact (sub ⟨z,rfl⟩).2
    obtain ⟨k,hk⟩ := factor_through_open o _ h
    let r := PointedMonoidSpectrum.coordinateMap k.val
    have eq : affineMap r = k := Subtype.ext
      (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap k.val k.property)
    exact ⟨Set.range j.val.hom.base,hz,fun _ hy => (sub hy).1,hj.base_open.isOpen_range,
      isCompact_preimage_chart sq hf o j r (by rw [eq,hk])⟩
  choose N hn hsub hop hcompact using cover
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover N hop (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hn _⟩)
  have eq : W = ⋃ x ∈ s, N x := hs.antisymm
    (Set.iUnion_subset fun x => Set.iUnion_subset fun _ => hsub x)
  rw [eq, Set.preimage_iUnion₂]
  exact s.finite_toSet.isCompact_biUnion (fun x _ => hcompact x)


end NagataVerification.PointedMonoidScheme
