import NagataVerification.Definition3_4

set_option linter.style.header false

/-!
# Lemma 4.11 — density of a cancellable boundary complement

The affine proof uses the residue congruence of the twice-localized monoid.
-/

namespace NagataVerification

open PointedMonoidSpectrum

/-- The residue congruence collapses the nonunits and distinguishes the units. -/
def PrimeCongruence.residue (M : Type*) [CommMonoidWithZero M] [Nontrivial M] :
    PrimeCongruence M where
  relation := {
    r := fun x y => x = y ∨ (¬IsUnit x ∧ ¬IsUnit y)
    iseqv := ⟨fun _ => Or.inl rfl,
      fun {_ _} h => h.elim (fun e => Or.inl e.symm) (fun n => Or.inr n.symm),
      fun {_ _ _} h k => by
        rcases h with rfl | h
        · exact k
        rcases k with rfl | k
        · exact Or.inr h
        exact Or.inr ⟨h.1, k.2⟩⟩
    mul' := by
      intro a b c d h k
      rcases h with rfl | h
      · rcases k with rfl | k
        · exact Or.inl rfl
        · exact Or.inr ⟨fun u => k.1 ((Commute.all a c).isUnit_mul_iff.mp u).2,
            fun u => k.2 ((Commute.all a d).isUnit_mul_iff.mp u).2⟩
      · exact Or.inr ⟨fun u => h.1 ((Commute.all a c).isUnit_mul_iff.mp u).1,
          fun u => h.2 ((Commute.all b d).isUnit_mul_iff.mp u).1⟩ }
  proper h := h.elim zero_ne_one (fun h => h.2 isUnit_one)
  cancel t a b h := by
    by_cases ht : IsUnit t
    · right
      rcases h with e | ⟨ha, hb⟩
      · exact Or.inl (ht.isRegular.left e)
      · exact Or.inr ⟨fun ua => ha (ht.mul ua), fun ub => hb (ht.mul ub)⟩
    · exact Or.inl (Or.inr ⟨ht, not_isUnit_zero⟩)

/-- For a cancellable coefficient every affine congruence point has a
generalization where the coefficient is nonzero. -/
theorem exists_generalization_away {A : Type*} [CommMonoidWithZero A]
    (t : A) (ht : ∀ a b : A, t * a = t * b → a = b) (p : PrimeCongruence A) :
    ∃ q ∈ PrimeCongruence.inequality t 0, q ⤳ p := by
  let S := p.nullIdeal.primeComplement
  let C := Localization S
  let i := Localization.monoidOf S
  let D := Localization.Away (i t)
  let j := Localization.Away.monoidOf (i t)
  let k : A →*₀ D := (MonoidWithZeroHom.ofClass j).comp (MonoidWithZeroHom.ofClass i)
  have inj := (localizationMap_injective_iff_cancellable (i t) j).2
    (cancellable_in_localization S i t ht)
  have nz : Nontrivial C := by
    refine ⟨0, 1, fun h => ?_⟩
    have e : i 0 = i 1 := (map_zero i).trans (h.trans (map_one i).symm)
    obtain ⟨s, hs⟩ := (i.eq_iff_exists).mp e
    simp only [mul_zero, mul_one] at hs
    exact s.property (hs ▸ p.nullIdeal.zero_mem)
  have : Nontrivial D := ⟨j 0, j 1, fun e => zero_ne_one (inj e)⟩
  let q := PrimeCongruence.comap k (PrimeCongruence.residue D)
  have kt : IsUnit (k t) := j.map_units ⟨i t, Submonoid.mem_powers _⟩
  have avoids : q ∈ PrimeCongruence.inequality t 0 := by
    change ¬(k t = k 0 ∨ (¬ IsUnit (k t) ∧ ¬ IsUnit (k 0)))
    rw [map_zero]
    exact fun h => h.elim kt.ne_zero (fun n => n.1 kt)
  refine ⟨q, avoids, (PrimeCongruence.specializes_iff _ _).mpr ?_⟩
  intro a b h
  change k a = k b ∨ (¬ IsUnit (k a) ∧ ¬ IsUnit (k b)) at h
  rcases h with e | ⟨ha, hb⟩
  · obtain ⟨s, hs⟩ := (i.eq_iff_exists).mp (inj e)
    have eq := p.cancel (s : A) a b (hs ▸ p.relation.refl _)
    exact eq.resolve_left s.property
  · have vanishes (a : A) (ha : ¬IsUnit (k a)) : p.relation a 0 := by
      by_contra H
      exact ha ((i.map_units ⟨a, H⟩).map j)
    exact p.relation.trans (vanishes a ha) (p.relation.symm (vanishes b hb))

theorem dense_inequality_of_cancellable {A : Type*} [CommMonoidWithZero A] (t : A)
    (ht : ∀ a b : A, t * a = t * b → a = b) : Dense (PrimeCongruence.inequality t 0) := by
  intro p
  obtain ⟨q, hq, hs⟩ := exists_generalization_away t ht p
  exact (hs.mem_closed isClosed_closure) (subset_closure hq)

end NagataVerification

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory TopologicalSpace AlgebraicGeometry CongruencePoint
universe u
variable {X V : PointedMonoidScheme.{u}}

/-- The prescribed open is given near every point by inverting a cancellable coefficient. -/
def HasCancellableBoundary (X : PointedMonoidScheme.{u}) (U : Opens X.toSheafedSpace) : Prop :=
  ∀ x : X.toSheafedSpace, ∃ (A : PointedCommMonCat.{u}) (j : affine A ⟶ X) (t : A),
    SheafedSpace.IsOpenImmersion j.val ∧ x ∈ Set.range j.val.hom.base ∧
    (∀ a b : A, t * a = t * b → a = b) ∧
    j.val.hom.base ⁻¹' (U : Set X.toSheafedSpace) = PointedMonoidSpectrum.basicOpen t

/-- Every congruence point specializes from the prescribed open. -/
theorem HasCancellableBoundary.exists_generalization {U : Opens X.toSheafedSpace}
    (H : HasCancellableBoundary X U) (p : CongruencePoint X) :
    ∃ q : CongruencePoint X, q.point ∈ U ∧ q ⤳ p := by
  obtain ⟨A, j, t, hj, hx, ht, hU⟩ := H p.point
  have lift : p ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hx
  obtain ⟨r, rfl⟩ := lift
  let e := affineHomeomorph (A := A)
  obtain ⟨s, hs, hsp⟩ := exists_generalization_away t ht (e r)
  let q := e.symm s
  have eq : toAffine q = s := e.apply_symm_apply s
  have hit : j.val.hom.base q.point ∈ U := by
    change q.point ∈ j.val.hom.base ⁻¹' (U : Set _)
    rw [hU, ← nullIdeal_toAffine q, eq]
    exact hs
  refine ⟨map j q, hit, Specializes.map ?_ (continuous_map j)⟩
  simpa only [Homeomorph.symm_apply_apply] using hsp.map e.symm.continuous

theorem HasCancellableBoundary.dense {U : Opens X.toSheafedSpace}
    (H : HasCancellableBoundary X U) : Dense (point ⁻¹' (U : Set X.toSheafedSpace)) := by
  intro p
  obtain ⟨q, hq, hs⟩ := H.exists_generalization p
  exact hs.mem_closed isClosed_closure (subset_closure hq)

/-- An open immersion with closed congruence image and containing a cancellable
boundary complement is an isomorphism. -/
theorem HasCancellableBoundary.isIso_of_isClosed_range {U : Opens X.toSheafedSpace}
    (H : HasCancellableBoundary X U) (j : V ⟶ X) [SheafedSpace.IsOpenImmersion j.val]
    (contains : (U : Set X.toSheafedSpace) ⊆ Set.range j.val.hom.base)
    (closed : IsClosed (Set.range (map j))) : IsIso j := by
  have hsub : point ⁻¹' (U : Set X.toSheafedSpace) ⊆ Set.range (map j) := by
    rw [range_map_openImmersion]
    exact Set.preimage_mono contains
  have hfull := closure_minimal hsub closed
  rw [H.dense.closure_eq] at hfull
  have surj : Function.Surjective j.val.hom.base := by
    intro x
    have h := hfull (Set.mem_univ (ofPoint x))
    rw [range_map_openImmersion] at h
    exact h
  have : Epi j.val.hom.base := (TopCat.epi_iff_surjective _).mpr surj
  have : IsIso j.val := SheafedSpace.IsOpenImmersion.to_iso j.val
  let e := isoOfSheafedSpaceIso (X := V) (Y := X) (asIso j.val)
  have eq : e.hom = j := Subtype.ext rfl
  rw [← eq]
  infer_instance

/-- Every proper open immersion containing the prescribed open is an isomorphism. -/
theorem HasCancellableBoundary.isIso_of_proper {U : Opens X.toSheafedSpace}
    (H : HasCancellableBoundary X U) (j : V ⟶ X) [SheafedSpace.IsOpenImmersion j.val]
    (hj : IsProper j) (contains : (U : Set X.toSheafedSpace) ⊆ Set.range j.val.hom.base) :
    IsIso j :=
  H.isIso_of_isClosed_range j contains hj.isClosedMap.isClosed_range

end NagataVerification.PointedMonoidScheme
