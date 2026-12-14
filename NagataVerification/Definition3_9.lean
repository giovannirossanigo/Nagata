import NagataVerification.Construction3_2
import NagataVerification.Definition3_7

set_option linter.style.header false

/-!
# Definition 3.9 — universal closedness and properness

All scheme base changes are required to exist. Their closed-map condition is
phrased for any representative of the pullback.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory CategoryTheory.Limits
universe u
variable {X S : PointedMonoidScheme.{u}}

/-- A morphism has all base changes, and each projection is closed on congruence spaces. -/
def IsUniversallyClosed (f : X ⟶ S) : Prop :=
  (∀ (T : PointedMonoidScheme.{u}) (g : T ⟶ S), HasPullback f g) ∧
    ∀ (T P : PointedMonoidScheme.{u}) (g : T ⟶ S) (a : P ⟶ X) (b : P ⟶ T),
      IsPullback a b f g → IsClosedMap (CongruencePoint.map b)

def IsProper (f : X ⟶ S) : Prop := IsSeparated f ∧ OfFiniteType f ∧ IsUniversallyClosed f

theorem IsUniversallyClosed.isClosedMap {f : X ⟶ S} (hf : IsUniversallyClosed f) :
    IsClosedMap (CongruencePoint.map f) :=
  hf.2 S X (𝟙 S) (𝟙 X) f (IsPullback.id_horiz f)

theorem IsProper.isClosedMap {f : X ⟶ S} (hf : IsProper f) :
    IsClosedMap (CongruencePoint.map f) := hf.2.2.isClosedMap

end NagataVerification.PointedMonoidScheme
