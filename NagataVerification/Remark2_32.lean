import NagataVerification.Definition2_31
import NagataVerification.Lemma4_4
import NagataVerification.Lemma4_12

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- On every affine open, a locally cancellable boundary is cut out by a
single cancellable element. This uses the distinguished point of an affine
pointed monoid scheme. -/
theorem HasCancellableBoundary.on_affine_open {W : Opens Y.toSheafedSpace} (h : HasCancellableBoundary Y W)
    {A : Type u} [CommMonoidWithZero A] (j : affine A ⟶ Y) [SheafedSpace.IsOpenImmersion j.val] :
    ∃ t : A, IsLeftRegular t ∧ j.val.hom.base ⁻¹' (W : Set _) = basicOpen t := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _,Set.ext (fun x => ((spectrum_isEmpty_of_subsingleton
      (A := A)).false x).elim)⟩
  | inr _ =>
    obtain ⟨B,i,t,hi,hit,ht,e⟩ := h (j.val.hom.base maximalPoint)
    obtain ⟨k,fac,hk⟩ := affineOpen_factor_at_maximal j i hit
    refine ⟨k t,affineOpen_preserves_cancellable k t (fun _ _ H => ht _ _ H),?_⟩
    rw [← fac]
    change comap k ⁻¹' (i.val.hom.base ⁻¹' (W : Set _)) = _
    exact (congrArg (Set.preimage (comap k)) e).trans (comap_preimage_basicOpen k t)

/-- Pulling a locally cancellable boundary back along an open immersion
preserves its local form. -/
theorem HasCancellableBoundary.extend_open {W : Opens Y.toSheafedSpace} (h : HasCancellableBoundary Y W)
    (j : X ⟶ Y) [SheafedSpace.IsOpenImmersion j.val] :
    HasCancellableBoundary X ((Opens.map j.val.hom.base).obj W) := by
  intro x
  obtain ⟨A,i,hi,y,hy⟩ := exists_affineChart X x
  have : SheafedSpace.IsOpenImmersion (i ≫ j).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (i.val ≫ j.val))
  obtain ⟨t,ht,eq⟩ := h.on_affine_open (i ≫ j)
  exact ⟨A,i,t,hi,⟨y,hy⟩,fun _ _ H => ht H,eq⟩

/-- Remark 2.32. If the image of an open immersion is locally the basic open of a
cancellable coefficient, the comparison of structure sheaves is injective on every open. -/
theorem HasCancellableBoundary.isSchematicallyDense (j : X ⟶ Y) [hj : SheafedSpace.IsOpenImmersion j.val]
    (h : HasCancellableBoundary Y ⟨Set.range j.val.hom.base,hj.base_open.isOpen_range⟩) :
    IsSchematicallyDense j := by
  refine ⟨hj,injectiveOnSections_of_affine_tests j ?_⟩
  intro A i hi
  obtain ⟨t,ht,eq⟩ := h.on_affine_open i
  let loc := Localization.Away.monoidOf t
  let k := MonoidWithZeroHom.ofClass loc
  have sub : Set.range (affineMap k ≫ i).val.hom.base ⊆ Set.range j.val.hom.base := by
    rintro _ ⟨z,rfl⟩
    have hz : (affineMap k).val.hom.base z ∈ basicOpen t :=
      principalLocalization_range t loc ▸ (show (affineMap k).val.hom.base z ∈
        Set.range (spectrumContinuousMap k) from ⟨z,rfl⟩)
    exact (Set.ext_iff.mp eq ((affineMap k).val.hom.base z)).mpr hz
  obtain ⟨l,hl⟩ := factor_through_open j _ sub
  exact ⟨.of (Localization.Away t),k,l,
    (localizationMap_injective_iff_cancellable t loc).mpr (fun _ _ H => ht H),hl⟩

end NagataVerification.PointedMonoidScheme
