import NagataVerification.Lemma4_4
import NagataVerification.MonoidGrading

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Construction 2.35 — gluing a diagram of homogeneous affine charts

Finite sets of chart indices give symmetric labels for intersections.
The algebraic localization maps determine the overlap isomorphisms and
their triple cocycles. The empty index set supplies the base monoid.
-/

namespace NagataVerification

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u

/-- Affine chart coordinates, functorial on finite intersections.
In a singleton chart the overlap with any finite intersection is the
principal open obtained by inverting the product of its transition ratios. -/
structure HomogeneousChartDiagram (J : Type u) [DecidableEq J] where
  ring : Finset J → PointedCommMonCat.{u}
  res : ∀ {s t : Finset J}, s ⊆ t → ring s →*₀ ring t
  res_id : ∀ s, res (Finset.Subset.refl s) = MonoidWithZeroHom.id _
  res_comp : ∀ {s t v : Finset J} (h : s ⊆ t) (h' : t ⊆ v), (res h').comp (res h) = res (h.trans h')
  ratio : ∀ i : J, J → ring {i}
  loc : ∀ i s, i ∈ s → Submonoid.LocalizationMap.AwayMap (∏ j ∈ s, ratio i j) (ring s)
  loc_apply : ∀ i s (hi : i ∈ s) z, loc i s hi z = res (Finset.singleton_subset_iff.mpr hi) z

namespace HomogeneousChartDiagram

variable {J : Type u} [DecidableEq J] (D : HomogeneousChartDiagram J)
noncomputable section

private abbrev s₁ (i : J) : Finset J := {i}
private abbrev s₂ (i j : J) : Finset J := {i,j}
private abbrev s₃ (i j k : J) : Finset J := {i,j,k}

private abbrev geom {s t : Finset J} (h : s ⊆ t) := affineSheafedSpaceMap (D.res h)

private theorem geom_id (s : Finset J) : D.geom (Finset.Subset.refl s) = 𝟙 _ := by
  rw [geom,D.res_id,affineSheafedSpaceMap_id]

private theorem geom_comp {s t v : Finset J} (h : s ⊆ t) (h' : t ⊆ v) :
    D.geom h' ≫ D.geom h = D.geom (h.trans h') := by
  rw [geom,geom,← affineSheafedSpaceMap_comp,D.res_comp]

private theorem geom_open (i : J) (s : Finset J) (h : s₁ i ⊆ s) :
    SheafedSpace.IsOpenImmersion (D.geom h) := by
  let l := D.loc i s (Finset.singleton_subset_iff.mp h)
  have eq : D.res h = MonoidWithZeroHom.ofClass l := MonoidWithZeroHom.ext (fun z => (D.loc_apply _ s _ z).symm)
  rw [geom,eq]
  exact principalLocalization_isOpenImmersion _ l

private theorem geom_range (i : J) (s : Finset J) (h : s₁ i ⊆ s) :
    Set.range (D.geom h).hom.base = {p | ∀ j ∈ s, p ∈ basicOpen (D.ratio i j)} := by
  let l := D.loc i s (Finset.singleton_subset_iff.mp h)
  have eq : D.res h = MonoidWithZeroHom.ofClass l := MonoidWithZeroHom.ext (fun z => (D.loc_apply _ s _ z).symm)
  change Set.range (spectrumContinuousMap (D.res h)) = _
  rw [eq,principalLocalization_range _ l]
  ext p
  clear l eq h
  induction s using Finset.induction_on with
  | empty => simp [basicOpen_one]
  | @insert a s ha ih => simp [Finset.prod_insert ha,basicOpen_mul,ih]

private abbrev left (i j : J) := D.geom (show s₁ i ⊆ s₂ i j by simp [s₁,s₂])
private abbrev swap (i j : J) := D.geom (show s₂ j i ⊆ s₂ i j by simp [s₂,Finset.subset_iff])
private abbrev top (i j k : J) := D.geom (show s₁ i ⊆ s₃ i j k by simp [s₁,s₃])
private abbrev first (i j k : J) := D.geom (show s₂ i j ⊆ s₃ i j k by simp [s₂,s₃,Finset.subset_iff])
private abbrev second (i j k : J) := D.geom (show s₂ i k ⊆ s₃ i j k by simp [s₂,s₃,Finset.subset_iff])
private abbrev rotate (i j k : J) := D.geom (show s₃ j k i ⊆ s₃ i j k by simp [s₃,Finset.subset_iff])

private instance left_open (i j : J) : SheafedSpace.IsOpenImmersion (D.left i j) := D.geom_open _ _ _
private instance top_open (i j k : J) : SheafedSpace.IsOpenImmersion (D.top i j k) := D.geom_open _ _ _

private theorem left_iso (i : J) : IsIso (D.left i i) := by
  let g := D.geom (show s₂ i i ⊆ s₁ i by simp [s₁,s₂])
  refine ⟨g, (D.geom_comp _ _).trans (D.geom_id _), (D.geom_comp _ _).trans (D.geom_id _)⟩

private theorem top_range (i j k : J) : Set.range (D.top i j k).hom.base =
    Set.range (D.left i j).hom.base ∩ Set.range (D.left i k).hom.base := by
  change Set.range (D.geom _).hom.base = Set.range (D.geom _).hom.base ∩ Set.range (D.geom _).hom.base
  rw [D.geom_range,D.geom_range,D.geom_range]
  ext p
  change (∀ x ∈ s₃ i j k, p ∈ basicOpen (D.ratio i x)) ↔
    (∀ x ∈ s₂ i j, p ∈ basicOpen (D.ratio i x)) ∧ (∀ x ∈ s₂ i k, p ∈ basicOpen (D.ratio i x))
  simp [s₂,s₃]
  tauto

private def liftTriple (i j k : J) : affineSheafedSpace (D.ring (s₃ i j k)) ≅
    pullback (D.left i j) (D.left i k) :=
  PointedMonoidSheafedSpace.openIntersectionPullbackIso _ _ (D.top i j k) (D.first i j k)
    (D.second i j k) (D.geom_comp _ _) (D.geom_comp _ _) (D.top_range i j k)

private abbrev triple (i j k : J) :=
  (D.liftTriple i j k).inv ≫ D.rotate i j k ≫ (D.liftTriple j k i).hom

private theorem triple_fac (i j k : J) : D.triple i j k ≫ pullback.snd _ _ =
    pullback.fst _ _ ≫ D.swap i j := by
  apply (cancel_epi (D.liftTriple i j k).hom).mp
  simp only [triple, Iso.hom_inv_id_assoc, Category.assoc]
  rw [← Category.assoc (D.liftTriple i j k).hom]
  change D.rotate i j k ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ =
    (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
  rw [pullback.lift_snd,pullback.lift_fst,D.geom_comp,D.geom_comp]

private theorem triple_cocycle (i j k : J) :
    D.triple i j k ≫ D.triple j k i ≫ D.triple k i j = 𝟙 _ := by
  apply (cancel_epi (D.liftTriple i j k).hom).mp
  simp only [triple, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← Category.assoc (D.rotate j k i),D.geom_comp,← Category.assoc,D.geom_comp,
    D.geom_id,Category.id_comp]

/-- Canonical gluing datum for the affine homogeneous charts. -/
def glueData : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := J
  U i := affineSheafedSpace (D.ring (s₁ i))
  V ij := affineSheafedSpace (D.ring (s₂ ij.1 ij.2))
  f := D.left
  f_id := D.left_iso
  t := D.swap
  t_id i := D.geom_id _
  t' := D.triple
  t_fac := D.triple_fac
  cocycle := D.triple_cocycle
  f_open := D.left_open

/-- The scheme obtained by gluing the homogeneous standard charts. -/
private abbrev piece (i : J) := PointedMonoidScheme.affine (D.ring (s₁ i))

def scheme : PointedMonoidScheme.{u} :=
  PointedMonoidScheme.glue D.glueData D.piece (fun _ => Iso.refl _)

/-- The affine chart inclusion into the glued projective model. -/
def chart (i : J) : PointedMonoidScheme.affine (D.ring (s₁ i)) ⟶ D.scheme :=
  PointedMonoidScheme.glueι D.glueData D.piece (fun _ => Iso.refl _) i

instance chart_open (i : J) : SheafedSpace.IsOpenImmersion (D.chart i).val :=
  PointedMonoidScheme.glueι_isOpenImmersion D.glueData D.piece (fun _ => Iso.refl _) i

theorem covers (x : D.scheme.toSheafedSpace) : ∃ i, x ∈ Set.range (D.chart i).val.hom.base :=
  PointedMonoidScheme.glueι_jointly_surjective D.glueData D.piece (fun _ => Iso.refl _) x

/-- The first projection of a pairwise intersection. -/
def overlapLeft (i j : J) : PointedMonoidScheme.affine (D.ring {i,j}) ⟶ D.piece i :=
  PointedMonoidScheme.affineMap (D.res (show s₁ i ⊆ s₂ i j by simp [s₁,s₂]))

/-- The second projection of a pairwise intersection. -/
def overlapRight (i j : J) : PointedMonoidScheme.affine (D.ring {i,j}) ⟶ D.piece j :=
  PointedMonoidScheme.affineMap (D.res (show s₁ j ⊆ s₂ i j by simp [s₁,s₂]))

private theorem swap_left (i j : J) : D.swap i j ≫ D.left j i = (D.overlapRight i j).val :=
  D.geom_comp _ _

/-- The algebraic two-index chart is exactly the intersection of its
two affine charts in the glued scheme. -/
theorem overlapSquare (i j : J) :
    IsPullback (D.overlapLeft i j) (D.overlapRight i j) (D.chart i) (D.chart j) := by
  have hl : SheafedSpace.IsOpenImmersion (D.overlapLeft i j).val := D.left_open _ _
  have comm : D.overlapLeft i j ≫ D.chart i = D.overlapRight i j ≫ D.chart j := by
    apply Subtype.ext
    have h := D.glueData.toGlueData.glue_condition i j
    change D.swap i j ≫ D.left j i ≫ D.glueData.toGlueData.ι j = D.left i j ≫ D.glueData.toGlueData.ι i at h
    change D.left i j ≫ (𝟙 _ ≫ D.glueData.toGlueData.ι i) =
      (D.overlapRight i j).val ≫ (𝟙 _ ≫ D.glueData.toGlueData.ι j)
    have hs : D.left i j ≫ D.glueData.toGlueData.ι i =
        (D.overlapRight i j).val ≫ D.glueData.toGlueData.ι j :=
      h.symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ D.glueData.toGlueData.ι j) (D.swap_left i j)))
    exact (congrArg (D.left i j ≫ ·) (Category.id_comp _)).trans
      (hs.trans (congrArg ((D.overlapRight i j).val ≫ ·) (Category.id_comp _)).symm)
  apply IsPullback.of_isLimit' ⟨comm⟩
  apply PullbackCone.isLimitAux'
  intro c
  have h := congrArg Subtype.val c.condition
  change c.fst.val ≫ (𝟙 _ ≫ D.glueData.toGlueData.ι i) =
    c.snd.val ≫ (𝟙 _ ≫ D.glueData.toGlueData.ι j) at h
  have cond := ((congrArg (c.fst.val ≫ ·) (Category.id_comp (D.glueData.toGlueData.ι i))).symm.trans h).trans
    (congrArg (c.snd.val ≫ ·) (Category.id_comp (D.glueData.toGlueData.ι j)))
  obtain ⟨l, left, right⟩ := PullbackCone.IsLimit.lift' (D.glueData.vPullbackConeIsLimit i j) c.fst.val c.snd.val cond
  change l ≫ (D.overlapLeft i j).val = c.fst.val at left
  change l ≫ D.swap i j ≫ D.left j i = c.snd.val at right
  rw [D.swap_left] at right
  let m : c.pt ⟶ PointedMonoidScheme.affine (D.ring {i,j}) :=
    ⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (left ▸ c.fst.property)⟩
  have hm : m ≫ D.overlapLeft i j = c.fst := Subtype.ext left
  exact ⟨m,hm,Subtype.ext right,fun {_} eq _ => (cancel_mono (D.overlapLeft i j)).mp (eq.trans hm.symm)⟩

private theorem mem_self (i : J) (p : PointedMonoidSpectrum (D.ring {i})) : p ∈ basicOpen (D.ratio i i) := by
  have h : p ∈ Set.range (D.geom (Finset.Subset.refl (s₁ i))).hom.base := ⟨p,by rw [D.geom_id]; rfl⟩
  rw [D.geom_range] at h
  exact h i (by simp [s₁])

/-- In the i-th affine chart, its intersection with chart j is the
principal open of their transition ratio. -/
theorem overlapRange (i j : J) :
    Set.range (D.overlapLeft i j).val.hom.base = basicOpen (D.ratio i j) := by
  change Set.range (D.left i j).hom.base = _
  rw [left,D.geom_range]
  ext p
  change (∀ x ∈ s₂ i j, p ∈ basicOpen (D.ratio i x)) ↔ _
  simp [s₂,D.mem_self]

private theorem over (i j : J) :
    D.glueData.f i j ≫ (Iso.refl _).inv ≫ (PointedMonoidScheme.affineMap
      (D.res (Finset.empty_subset (s₁ i)))).val =
    D.glueData.t i j ≫ D.glueData.f j i ≫ (Iso.refl _).inv ≫ (PointedMonoidScheme.affineMap
      (D.res (Finset.empty_subset (s₁ j)))).val := by
  simp only [Iso.refl_inv,Category.id_comp]
  change D.left i j ≫ D.geom _ = D.swap i j ≫ D.left j i ≫ D.geom _
  rw [D.geom_comp,D.geom_comp,D.geom_comp]

/-- The morphism to the spectrum of the degree-zero base. -/
def toBase : D.scheme ⟶ PointedMonoidScheme.affine (D.ring ∅) :=
  PointedMonoidScheme.glueDesc D.glueData D.piece (fun _ => Iso.refl _) (PointedMonoidScheme.affine (D.ring ∅))
    (fun i => PointedMonoidScheme.affineMap (D.res (Finset.empty_subset (s₁ i)))) D.over

theorem chart_toBase (i : J) : D.chart i ≫ D.toBase =
    PointedMonoidScheme.affineMap (D.res (Finset.empty_subset (s₁ i))) :=
  PointedMonoidScheme.glueι_glueDesc D.glueData D.piece (fun _ => Iso.refl _) _
    (fun j => PointedMonoidScheme.affineMap (D.res (Finset.empty_subset (s₁ j)))) D.over i

end
end HomogeneousChartDiagram
end NagataVerification
