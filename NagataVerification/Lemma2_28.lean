import NagataVerification.Definition2_27Geometry
import NagataVerification.Proposition4_3Ambient

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- A finite affine cover reduces a morphism with quasi-compact source
to the affine-source case. No quasi-separatedness of the source is required. -/
theorem IsQuasiSeparatedScheme.isQuasiCompact_fromCompact
    (qs : IsQuasiSeparatedScheme Y) (qc : IsQuasiCompactScheme X) (f : X ⟶ Y) :
    IsQuasiCompact f := by
  obtain ⟨A,j,t,hj,cover⟩ := exists_finite_affine_cover
    (Set.univ : Set X.toSheafedSpace) isOpen_univ qc
  intro U hU cU
  have eq : f.val.hom.base ⁻¹' U =
      ⋃ x ∈ t, (j x).val.hom.base '' ((j x ≫ f).val.hom.base ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      have hit : z ∈ ⋃ x ∈ t, Set.range (j x).val.hom.base := cover ▸ Set.mem_univ z
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hit
      obtain ⟨ht,y,hy⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨ht,y,by
        change f.val.hom.base ((j x).val.hom.base y) ∈ U
        rwa [hy],hy⟩⟩
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨_,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      exact hy
  rw [eq]
  exact t.isCompact_biUnion fun x _ =>
    ((qs.isQuasiCompact_fromAffine (j x ≫ f)) U hU cU).image
      (j x).val.hom.base.hom.continuous

/-- Affine schemes are quasi-separated: pull an affine open back to a second
one, then take its image under the open inclusion. -/
theorem affine_quasiSeparatedScheme (A : Type u) [CommMonoidWithZero A] :
    IsQuasiSeparatedScheme (affine A) := by
  intro B C i j hi hj
  let k := coordinateMap j.val
  have eq : affineMap k = j := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ j.property)
  have qc : IsQuasiCompact j := eq ▸ isQuasiCompact_affineMap k
  have h := (qc _ hi.base_open.isOpen_range (isCompact_range_affine i)).image
    j.val.hom.base.hom.continuous
  rwa [Set.image_preimage_eq_inter_range] at h

/-- The diagonal of a quasi-separated scheme is quasi-compact. The proof
uses products of affine charts as an open cover of the target. -/
theorem IsQuasiSeparatedScheme.diagonal (qs : IsQuasiSeparatedScheme X) :
    IsQuasiCompact (pullback.diagonal (specFieldOneIsTerminal.from X)) := by
  let f := specFieldOneIsTerminal.from X
  let d := pullback.diagonal f
  apply IsQuasiCompact.of_targetOpenCover
  intro z
  obtain ⟨A,i,hi,xi,hxi⟩ := exists_affineChart X ((pullback.fst f f).val.hom.base z)
  obtain ⟨B,j,hj,xj,hxj⟩ := exists_affineChart X ((pullback.snd f f).val.hom.base z)
  let a := PointedCommMonCat.fieldOneIsInitial.to A
  let b := PointedCommMonCat.fieldOneIsInitial.to B
  have ea : i ≫ f = affineMap a ≫ 𝟙 _ := specFieldOneIsTerminal.hom_ext _ _
  have eb : j ≫ f = affineMap b ≫ 𝟙 _ := specFieldOneIsTerminal.hom_ext _ _
  have idOpen : SheafedSpace.IsOpenImmersion
      (𝟙 (affine PointedCommMonCat.fieldOne.{u}) :
        affine PointedCommMonCat.fieldOne.{u} ⟶ affine PointedCommMonCat.fieldOne.{u}).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine PointedCommMonCat.fieldOne.{u}).toSheafedSpace))
  obtain ⟨m,hm,_,range⟩ := chartProduct_open (IsPullback.of_hasPullback f f)
    i j (𝟙 _) (affineMap a) (affineMap b) ea eb (affine_pushout_isPullback a b)
  let sq := openBaseChange_isPullback d m
  obtain ⟨hl,rl⟩ := openPullback_properties sq
  have eq : Set.range (openBaseChangeFst d m).val.hom.base =
      Set.range i.val.hom.base ∩ Set.range j.val.hom.base := by
    rw [rl,range,Set.preimage_inter]
    ext x
    have h1 := congrArg (fun t : X ⟶ X => t.val.hom.base x) (pullback.diagonal_fst f)
    have h2 := congrArg (fun t : X ⟶ X => t.val.hom.base x) (pullback.diagonal_snd f)
    change ((_ ∈ Set.range i.val.hom.base) ∧ (_ ∈ Set.range j.val.hom.base)) ↔ _
    change (pullback.fst f f).val.hom.base (d.val.hom.base x) = x at h1
    change (pullback.snd f f).val.hom.base (d.val.hom.base x) = x at h2
    rw [h1,h2]
    rfl
  have qc : IsQuasiCompactScheme (openBaseChange d m) := by
    unfold IsQuasiCompactScheme
    rw [hl.base_open.isEmbedding.isCompact_iff,Set.image_univ,eq]
    exact qs A B i j hi hj
  exact ⟨_,_,m,_,_,hm,range.symm ▸ ⟨⟨xi,hxi⟩,⟨xj,hxj⟩⟩,sq,
    (affine_quasiSeparatedScheme _).isQuasiCompact_fromCompact qc _⟩

/-- The absolute diagonal criterion for quasi-separatedness. -/
theorem quasiSeparatedScheme_iff_diagonal :
    IsQuasiSeparatedScheme X ↔
      IsQuasiCompact (pullback.diagonal (specFieldOneIsTerminal.from X)) := by
  refine ⟨fun h => h.diagonal,fun h => ?_⟩
  exact (show IsQuasiSeparated (specFieldOneIsTerminal.from X) from ⟨inferInstance,h⟩).source
    (affine_quasiSeparatedScheme _)

end NagataVerification.PointedMonoidScheme
