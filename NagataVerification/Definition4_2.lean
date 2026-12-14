import NagataVerification.Lemma4_4
import NagataVerification.Proposition3_10

set_option linter.style.header false

/-!
# Definition 4.2 — modifications preserving an open subscheme

Finite sequences of Rees blowups whose centers are the unit ideal on the
inverse image of the designated open. A tower may be represented by an
isomorphic source over the base.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {Y X Z : PointedMonoidScheme.{u}}

/-- The original open represents the pullback of the map along its inclusion. -/
def IsIsoOver (p : Z ⟶ Y) (W : Opens Y.toSheafedSpace) : Prop :=
  ∃ l : Y.restrict W ⟶ Z, IsPullback l (𝟙 _) p (Y.ofRestrict W)

/-- A finite tower of blowups in ideals with finite affine presentations.
At each stage the new center is the unit ideal over the inverse image of the open. -/
inductive IsModificationPreserving {Y : PointedMonoidScheme.{u}} (W : Opens Y.toSheafedSpace) :
    {Z : PointedMonoidScheme.{u}} → (Z ⟶ Y) → Prop
  | id : IsModificationPreserving W (𝟙 Y)
  | blowup {Z : PointedMonoidScheme.{u}} {p : Z ⟶ Y} (prev : IsModificationPreserving W p)
      {I : IdealSheaf Z} (D : AffineBlowupCover I) (fin : ∀ i, (D.generators i).Finite)
      (unit : (Opens.map p.val.hom.base).obj W ≤ I.unitLocus) :
      IsModificationPreserving W (D.blowupMap ≫ p)
  | iso {Z T : PointedMonoidScheme.{u}} {p : Z ⟶ Y} (prev : IsModificationPreserving W p)
      (e : T ≅ Z) : IsModificationPreserving W (e.hom ≫ p)

/-- Every modification is proper and restricts to the identity over the original open. -/
theorem IsModificationPreserving.proper_and_isoOver {W : Opens Y.toSheafedSpace} {p : Z ⟶ Y}
    (h : IsModificationPreserving W p) : IsProper p ∧ IsIsoOver p W := by
  induction h with
  | id => exact ⟨(isClosedImmersion_of_isIso _).isProper,_,IsPullback.id_vert _⟩
  | @blowup Z p prev I D fin unit ih =>
    obtain ⟨hp,j,sq⟩ := ih
    have hj := (openPullback_properties sq).1
    have sub : Set.range j.val.hom.base ⊆ I.unitLocus := by
      rw [(openPullback_properties sq).2]
      intro z hz
      apply unit
      obtain ⟨w,hw⟩ := hz
      change p.val.hom.base z ∈ W
      exact hw ▸ w.property
    obtain ⟨k,above⟩ := D.isPullback_of_invertible j (I.isInvertible_extend_of_range_unitLocus j sub)
    exact ⟨(D.isProper fin).comp hp,k,by simpa only [Category.id_comp] using above.paste_vert sq⟩
  | @iso Z T p prev e ih =>
    obtain ⟨hp,j,sq⟩ := ih
    have above : IsPullback (j ≫ e.inv) (𝟙 _) e.hom j := by
      apply IsPullback.of_vert_isIso
      constructor
      simp
    exact ⟨(isClosedImmersion_of_isIso e.hom).isProper.comp hp,j ≫ e.inv,
      by simpa only [Category.id_comp] using above.paste_vert sq⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {Y X Z T : PointedMonoidScheme.{u}}

/-- Finite affine presentations of an ideal are preserved by arbitrary extension. -/
theorem IdealSheaf.HasFiniteAffinePresentations.extend {I : IdealSheaf Y}
    (h : I.HasFiniteAffinePresentations) (f : X ⟶ Y) : (I.extend f).HasFiniteAffinePresentations := by
  intro x
  obtain ⟨A,i,S,hi,hit,fin,eq⟩ := h (f.val.hom.base x)
  obtain ⟨B,j,hj,hx,sub⟩ := exists_affine_in_open X _
    (hi.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous) x hit
  obtain ⟨r,fac⟩ := factor_through_open i (j ≫ f) (by rintro _ ⟨z,rfl⟩; exact sub ⟨z,rfl⟩)
  let k := coordinateMap r.val
  have hk : affineMap k = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
  refine ⟨B,j,k '' S,hj,hx,fin.image _,?_⟩
  rw [← IdealSheaf.extend_comp, ← fac,IdealSheaf.extend_comp,eq,← hk,IdealSheaf.affineGenerated_extend]

/-- Towers concatenate, with the upper tower preserving the inverse image of the open. -/
theorem IsModificationPreserving.comp {W : Opens Y.toSheafedSpace} {p : Z ⟶ Y}
    (hp : IsModificationPreserving W p) {q : T ⟶ Z}
    (hq : IsModificationPreserving ((Opens.map p.val.hom.base).obj W) q) :
    IsModificationPreserving W (q ≫ p) := by
  induction hq with
  | id => simpa using hp
  | @blowup B r prev I D fin unit ih =>
    rw [Category.assoc]
    exact ih.blowup D fin unit
  | @iso B C r prev e ih =>
    rw [Category.assoc]
    exact ih.iso e

/-- After a modification of a new base, any base map lifts to a given blowup
tower. At each step one blows up the extended ideal and applies the universal
property of the original blowup. -/
theorem IsModificationPreserving.dominated_after_baseChange {W : Opens Y.toSheafedSpace}
    {p : Z ⟶ Y} (hp : IsModificationPreserving W p) (q : X ⟶ Y) :
    ∃ (T : PointedMonoidScheme.{u}) (a : T ⟶ X) (b : T ⟶ Z),
      IsModificationPreserving ((Opens.map q.val.hom.base).obj W) a ∧ b ≫ p = a ≫ q := by
  induction hp with
  | id => exact ⟨X,𝟙 _,q,.id,by simp⟩
  | @iso Z T p prev e ih =>
    obtain ⟨N,a,b,ha,fac⟩ := ih
    exact ⟨N,a,b ≫ e.inv,ha,by simpa using fac⟩
  | @blowup Z p prev I D fin unit ih =>
    obtain ⟨N,a,b,ha,fac⟩ := ih
    have hi : I.HasFiniteAffinePresentations := by
      intro z
      obtain ⟨i,hit⟩ := D.covers z
      exact ⟨_,D.incl i,D.generators i,D.isOpen i,hit,fin i,D.presents i⟩
    obtain ⟨E,fin',hinv,_⟩ := exists_blowup_of_finite_affine_presentations (I.extend b) (hi.extend b)
    have hv : (I.extend (E.blowupMap ≫ b)).IsInvertible := by
      rw [IdealSheaf.extend_comp]; exact hinv
    obtain ⟨v,hv',_⟩ := D.blowup_terminal _ _ hv
    have hu : (Opens.map a.val.hom.base).obj ((Opens.map q.val.hom.base).obj W) ≤ (I.extend b).unitLocus := by
      intro n hn
      apply IdealSheaf.mem_unitLocus_extend I b
      apply unit
      change (b ≫ p).val.hom.base n ∈ W
      rwa [fac]
    exact ⟨E.blowup,E.blowupMap ≫ a,v,ha.blowup E fin' hu,
      by rw [← Category.assoc,hv',Category.assoc,fac,Category.assoc]⟩

/-- The finite collection of modifications used in Proposition 4.9 admits a
common refinement which is itself a modification preserving the same open. -/
theorem exists_common_modification {ι : Type*} (W : Opens Y.toSheafedSpace) (T : ι → PointedMonoidScheme.{u})
    (p : ∀ i, T i ⟶ Y) (s : Finset ι) (h : ∀ i ∈ s, IsModificationPreserving W (p i)) :
    ∃ (Z : PointedMonoidScheme.{u}) (q : Z ⟶ Y), IsModificationPreserving W q ∧
      ∀ i ∈ s, ∃ b : Z ⟶ T i, b ≫ p i = q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Y,𝟙 _,.id,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Z,q,hq,hs⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨N,a,b,ha,fac⟩ := (h i (Finset.mem_insert_self _ _)).dominated_after_baseChange q
    refine ⟨N,a ≫ q,hq.comp ha,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨b,fac⟩
    · obtain ⟨r,hr⟩ := hs k hk
      exact ⟨a ≫ r,by rw [Category.assoc,hr]⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace
universe u
variable {Y : PointedMonoidScheme.{u}}

/-- The condition on a blowup center is equivalent to equality with the unit
ideal as an ideal sheaf on the specified open. -/
theorem restrict_eq_unitIdeal_iff (I : IdealSheaf Y) (W : Opens Y.toSheafedSpace) :
    I.restrict W = unitIdeal (Y.restrict W) ↔ W ≤ I.unitLocus := by
  constructor
  · intro eq y hy
    apply (mem_unitLocus_restrict_iff I W ⟨y,hy⟩).mp
    rw [eq]
    exact mem_unitLocus_unitIdeal _
  · intro sub
    have one := I.one_mem_extend_of_range_unitLocus (Y.ofRestrict W)
      (by rintro _ ⟨x,rfl⟩; exact sub x.property)
    rw [extend_ofRestrict] at one
    apply IdealSheaf.ext
    intro V
    ext s
    exact ⟨fun _ => trivial, fun _ => (I.restrict W).mem_of_one_mem_top one V s⟩

end NagataVerification.PointedMonoidScheme.IdealSheaf


