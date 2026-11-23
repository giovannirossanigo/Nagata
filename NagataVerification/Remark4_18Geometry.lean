import NagataVerification.Remark4_18
import NagataVerification.Remark4_18Fan
import NagataVerification.Theorem4_17
import NagataVerification.Proposition3_10

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Remark 4.18 — absolute and relative existence and the rank-one toric model

The absolute/relative existence statements specialize the main theorem and
its graph argument to the base F₁. For a rank-one lattice we additionally
construct the compactification inside the projective line: the two rational
rays select its two affine charts, and their common torus is identified by
inverting the coordinate.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X S : PointedMonoidScheme.{u}}

/-- Every prime of F₁ contains zero and omits one; these conditions determine it. -/
theorem specFieldOne_subsingleton :
    Subsingleton (PointedMonoidSpectrum PointedCommMonCat.fieldOne.{u}) := by
  constructor
  intro p q
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro a
  cases a with
  | none => exact iff_of_true p.zero_mem q.zero_mem
  | some t =>
    cases t
    exact iff_of_false p.one_notMem q.one_notMem

/-- The one-point scheme Spec F₁ is quasi-separated. -/
theorem specFieldOne_quasiSeparatedScheme :
    IsQuasiSeparatedScheme (affine PointedCommMonCat.fieldOne.{u}) := by
  let : Subsingleton (affine PointedCommMonCat.fieldOne.{u}).toSheafedSpace :=
    specFieldOne_subsingleton
  intro A B i j _ _
  exact (Set.toFinite _).isCompact

/-- Absolute compactification over F₁, including all the toric inputs of the remark. -/
theorem fieldOne_absolute_compactification
    (sep : IsSeparated (specFieldOneIsTerminal.from X))
    (ft : OfFiniteType (specFieldOneIsTerminal.from X)) :
    HasCompactification (specFieldOneIsTerminal.from X) := by
  obtain ⟨P,j,p,ho,fac,hp,qc,_⟩ := nagata_compactification _ sep ft affineSpectrum_isCompact
    specFieldOne_quasiSeparatedScheme
  exact ⟨P,j,p,ho,qc,hp,fac⟩

/-- The graph of any morphism from a separated finite-type F₁-scheme to a
separated F₁-scheme has a relative compactification. -/
theorem fieldOne_relative_compactification (f : X ⟶ S)
    (sep : IsSeparated (specFieldOneIsTerminal.from X))
    (ft : OfFiniteType (specFieldOneIsTerminal.from X))
    (sepS : IsSeparated (specFieldOneIsTerminal.from S)) : HasCompactification f := by
  obtain ⟨P,j,p,ho,qc,proper,_⟩ := fieldOne_absolute_compactification sep ft
  have : SheafedSpace.IsOpenImmersion j.val := ho
  obtain ⟨Z,l,i,_,dense,qcl,pr,eq,_⟩ := relative_compactification_by_graph_closure j qc p proper
    (specFieldOneIsTerminal.from S) sepS f (specFieldOneIsTerminal.hom_ext _ _)
  exact ⟨Z,l,i ≫ pullback.snd _ _,dense.1,qcl,pr,eq⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.RankOneFan

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidScheme PointedMonoidSpectrum
open ProjectiveSpace

/-- The scheme for the complete rank-one fan is the two-chart projective line. -/
noncomputable abbrev projectiveLine := ProjectiveSpace.absolute Bool

private noncomputable abbrev lineToPoint := ProjectiveSpace.toPoint Bool

theorem projectiveLine_proper : IsProper lineToPoint :=
  (affineBaseBlowup_isProper (ProjectiveSpace.center Bool) (Set.finite_range _)).baseChange
    (IsPullback.of_hasPullback _ _)

/-- The invariant affine open belonging to a ray. Its coordinate monoid is free on
the sole remaining index; its coordinate is the corresponding homogeneous ratio. -/
noncomputable def rayChart (i : Bool) : Opens projectiveLine.toSheafedSpace :=
  ⟨Set.range (absoluteChart Bool i).val.hom.base,
    (inferInstance : SheafedSpace.IsOpenImmersion (absoluteChart Bool i).val).base_open.isOpen_range⟩

/-- The zero cone corresponds to the common principal open of the two affine charts. -/
noncomputable abbrev torusOpen := rayChart false ⊓ rayChart true

theorem torus_principal :
    (absoluteChart Bool false).val.hom.base ⁻¹' (rayChart true).carrier =
      basicOpen (ratio Bool false true) :=
  absoluteChart_overlap Bool false true

/-- On the common principal open the two ray coordinates multiply to one. -/
theorem inverse_coordinates {B : Type} [CommMonoidWithZero B]
    (p : freeChart Bool false →*₀ B) (q : freeChart Bool true →*₀ B)
    (h : affineMap p ≫ absoluteChart Bool false = affineMap q ≫ absoluteChart Bool true) :
    p (ratio Bool false true) * q (ratio Bool true false) = 1 := by
  have self : ratio Bool false false = 1 := by simp [ratio]
  exact (changeDenominator Bool p q h false).trans ((congrArg p self).trans (map_one p))

/-- The toric open associated to a rank-one fan: it contains the torus,
and contains a ray chart exactly when the corresponding ray is included. -/
noncomputable def toricOpen (fan : Set Cone) : Opens projectiveLine.toSheafedSpace := by
  classical
  exact (if (⊥ : Cone) ∈ fan then torusOpen else ⊥) ⊔ (if positive ∈ fan then rayChart false else ⊥) ⊔
    (if negative ∈ fan then rayChart true else ⊥)

theorem toricOpen_compact (fan : Set Cone) : IsCompact (toricOpen fan).carrier := by
  classical
  have qs := projectiveLine_proper.1.isQuasiSeparated.source specFieldOne_quasiSeparatedScheme
  have tor : IsCompact torusOpen.carrier := qs (.of (freeChart Bool false))
    (.of (freeChart Bool true)) (absoluteChart Bool false) (absoluteChart Bool true)
    inferInstance inferInstance
  have ray (i : Bool) : IsCompact (rayChart i).carrier := isCompact_range_affine _
  have compactChoice (H : Prop) (W : Opens projectiveLine.toSheafedSpace) (hw : IsCompact W.carrier) :
      IsCompact (if H then W else ⊥ : Opens projectiveLine.toSheafedSpace).carrier := by
    by_cases h : H
    · simpa [h] using hw
    · simpa [h] using (isCompact_empty : IsCompact (∅ : Set projectiveLine.toSheafedSpace))
  exact ((compactChoice _ _ tor).union (compactChoice _ _ (ray false))).union (compactChoice _ _ (ray true))

/-- Completing both rays realizes the entire projective line. -/
theorem complete_open : toricOpen completion = ⊤ := by
  classical
  have hp : positive ∈ completion := Or.inr (Or.inl rfl)
  have hn : negative ∈ completion := Or.inr (Or.inr rfl)
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := absoluteChart_cover Bool x
  cases i
  · exact (show rayChart false ≤ toricOpen completion from by
      simp only [toricOpen, if_pos hp, if_pos hn]; exact le_sup_of_le_left le_sup_right) hi
  · exact (show rayChart true ≤ toricOpen completion from by
      simp only [toricOpen, if_pos hp, if_pos hn]; exact le_sup_right) hi

/-- The chosen compactifying model is P¹ for every rank-one toric open,
including the torus, either affine line and the full complete model. -/
theorem toricOpen_compactification (fan : Set Cone) :
    HasCompactification (specFieldOneIsTerminal.from (projectiveLine.restrict (toricOpen fan))) := by
  let j := projectiveLine.ofRestrict (toricOpen fan)
  have qs := projectiveLine_proper.1.isQuasiSeparated.source specFieldOne_quasiSeparatedScheme
  have range : Set.range j.val.hom.base = (toricOpen fan).carrier :=
    Subtype.range_coe (s := (toricOpen fan).carrier)
  have compact := qs.isQuasiCompact_open j (range.symm ▸ toricOpen_compact fan)
  exact ⟨projectiveLine,j,lineToPoint,inferInstanceAs (SheafedSpace.IsOpenImmersion j.val),
    compact,projectiveLine_proper,specFieldOneIsTerminal.hom_ext _ _⟩

end NagataVerification.RankOneFan
