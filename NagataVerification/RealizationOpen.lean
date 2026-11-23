import NagataVerification.RealizationGluing
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # The support of a realization and preservation of open immersions

The chartwise contraction maps glue to the original pointed monoid scheme. Its
inverse image of a chart is precisely the corresponding ordinary chart. This
allows open immersions to be recognized directly on realizations.
-/

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open PointedMonoidScheme PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {X Y Z : PointedMonoidScheme.{u}}

private theorem equal_centers {i j : Chart X} {xi : affineScheme k i.alg} {xj : affineScheme k j.alg}
    (h : chartι k i xi = chartι k j xj) :
    i.ι.val.hom.base (center k xi) = j.ι.val.hom.base (center k xj) := by
  obtain ⟨m,mi,mj,z,ei,ej⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (chartDiagram k X)).mp h
  exact (congrArg (fun x => i.ι.val.hom.base (center k x)) ei.symm).trans <|
    (center_ι k mi z).trans <| (center_ι k mj z).symm.trans
      (congrArg (fun x => j.ι.val.hom.base (center k x)) ej)

/-- The support in the pointed monoid scheme of a point of its ordinary realization. -/
noncomputable def support (p : realize k X) : X.toSheafedSpace :=
  let i := (chart_cover k p).choose
  i.ι.val.hom.base (center k (chart_cover k p).choose_spec.choose)

theorem support_chart (i : Chart X) (x : affineScheme k i.alg) :
    support k (chartι k i x) = i.ι.val.hom.base (center k x) :=
  equal_centers k (chart_cover k (chartι k i x)).choose_spec.choose_spec

theorem chart_range_iff (i : Chart X) (p : realize k X) :
    p ∈ Set.range (chartι k i) ↔ support k p ∈ i.val := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [support_chart]
    exact (i.mem_iff _).mpr ⟨_,rfl⟩
  · obtain ⟨j,y,rfl⟩ := chart_cover k p
    rw [support_chart]
    intro hi
    let x := j.ι.val.hom.base (center k y)
    have hj : x ∈ j.val := (j.mem_iff x).mpr ⟨_,rfl⟩
    obtain ⟨l,hx,hsub⟩ := Chart.exists_inside (i.val ⊓ j.val) x ⟨hi,hj⟩
    let li : l ⟶ i := homOfLE (show l ≤ i from hsub.trans inf_le_left)
    let lj : l ⟶ j := homOfLE (show l ≤ j from hsub.trans inf_le_right)
    obtain ⟨z,hz⟩ := (chartRange k lj y).2 hx
    refine ⟨(chartDiagram k X).map li z,?_⟩
    rw [← hz]
    exact (congrArg (fun f : affineScheme k l.alg ⟶ realize k X => f z) (colimit.w (chartDiagram k X) li)).trans
      (congrArg (fun f : affineScheme k l.alg ⟶ realize k X => f z) (colimit.w (chartDiagram k X) lj)).symm

theorem support_naturality (f : X ⟶ Y) (x : realize k X) :
    support k (realizeMap k f x) = f.val.hom.base (support k x) := by
  obtain ⟨i,y,rfl⟩ := chart_cover k x
  obtain ⟨j,g,hg⟩ := exists_chart_factor (i.ι ≫ f)
  rw [support_chart, ← Scheme.Hom.comp_apply, realizeMap_chart, fromAffine_eq k _ _ g hg]
  change support k (chartι k j (aff k g y)) = _
  rw [support_chart, center_naturality]
  exact congrArg (fun h : affine i.alg ⟶ Y => h.val.hom.base (center k y)) hg

/-- Cancelling an open embedding on the target preserves the open immersion condition. -/
private theorem open_left (g : X ⟶ Y) (j : Y ⟶ Z) [SheafedSpace.IsOpenImmersion j.val]
    [h : SheafedSpace.IsOpenImmersion (g ≫ j).val] : SheafedSpace.IsOpenImmersion g.val := by
  have sub : Set.range (g ≫ j).val.hom.base ⊆ Set.range j.val.hom.base := by
    rintro _ ⟨z,rfl⟩; exact ⟨g.val.hom.base z,rfl⟩
  let l := PointedMonoidSheafedSpace.openImmersionLift j.val (g ≫ j).val sub
  have eq : l = g.val := (cancel_mono j.val).mp (PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _)
  exact eq ▸ (PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion _ _ sub)

theorem fromAffine_isOpenImmersion {A : PointedCommMonCat.{u}} [Nontrivial A]
    (g : affine A ⟶ Y) [hg : SheafedSpace.IsOpenImmersion g.val] :
    AlgebraicGeometry.IsOpenImmersion (fromAffine k g) := by
  obtain ⟨i,h,fac⟩ := exists_chart_factor g
  have : SheafedSpace.IsOpenImmersion (h ≫ i.ι).val := fac.symm ▸ hg
  have := open_left h i.ι
  have := (affine_open k h).1
  rw [fromAffine_eq k _ _ h fac]
  infer_instance

/-- Realization takes every open immersion to an open immersion of ordinary schemes. -/
theorem realizeMap_isOpenImmersion (f : X ⟶ Y) [hf : SheafedSpace.IsOpenImmersion f.val] :
    AlgebraicGeometry.IsOpenImmersion (realizeMap k f) := by
  have localOpen (i : Chart X) : AlgebraicGeometry.IsOpenImmersion
      (chartι k i ≫ realizeMap k f) := by
    rw [realizeMap_chart]
    have : SheafedSpace.IsOpenImmersion (i.ι ≫ f).val :=
      inferInstanceAs (SheafedSpace.IsOpenImmersion (i.ι.val ≫ f.val))
    exact fromAffine_isOpenImmersion k _
  apply AlgebraicGeometry.IsOpenImmersion.of_openCover_source (realizeMap k f)
    (Scheme.IsLocallyDirected.openCover (chartDiagram k X)) _ localOpen
  intro x y eq
  have hxy : support k x = support k y := hf.base_open.injective <|
    (support_naturality k f x).symm.trans <|
      (congrArg (support k) eq).trans (support_naturality k f y)
  obtain ⟨i,hx,_⟩ := Chart.exists_inside (⊤ : Opens X.toSheafedSpace) (support k x) trivial
  obtain ⟨px,rfl⟩ := (chart_range_iff k i x).mpr hx
  obtain ⟨py,rfl⟩ := (chart_range_iff k i y).mpr (hxy ▸ hx)
  have := localOpen i
  exact congrArg (chartι k i) ((chartι k i ≫ realizeMap k f).isOpenEmbedding.injective eq)

end NagataVerification.Realization
