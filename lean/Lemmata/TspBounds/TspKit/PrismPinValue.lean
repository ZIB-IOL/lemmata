module

public import Lemmata.TspBounds.TspKit.PrismMap

@[expose] public section

namespace Lemmata.TspBounds

/-! The local packet sees precisely the flags, passes and sign
products from the global record. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest
open Typical (Row Slot Switch Contact Wiring Twists Route Short Shorts Longs pass decode
  Bits Node panel align index lift Arc Seat word source names endOf)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {l n : ℕ}

def face (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n) (i : Row l n) :=
  splitWord D (emitted D y p) i
def physicalBit (D : Draw l n) (p : Longs (5*l) n) (z : Slot (5*l) n) :=
  word (p (wire D z).1) (wire D z).2
def twistBit (D : Draw l n) (y : Twists (5*l) n) (z : Slot (5*l) n) :=
  y (source (wire D) z) ^^ endOf (wire D) z

lemma pin_bit (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n)
    (i : Row l n) (j : Pin) :
    pinbit ((splitLong D p).1 i) (face D y p i) j = physicalBit D p (pin l n (i,j)) := by
  rcases j with ⟨a,b⟩|c
  · rw [physicalBit,inner_pin D (i,a)]
    rfl
  rw [physicalBit,outer_pin D (i,c)]
  rfl

lemma pin_signal (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n)
    (i : Row l n) (j : Pin) :
    signbit ((splitTwist D y).1 i) (face D y p i) j = twistBit D y (pin l n (i,j)) := by
  rcases j with ⟨a,b⟩|c
  · rw [twistBit,source,endOf,inner_pin D (i,a)]
    rfl
  rw [twistBit,source,endOf,outer_pin D (i,c)]
  change signal (emit (y (outside (source D.2 (i,c)))) _ (endOf D.2 (i,c))) = _
  rw [signal_emit]
  rfl

lemma pass_at (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n)
    (hp : pass (wire D) p) (i : Row l n) :
    accepts ((splitLong D p).1 i) (face D y p i) := by
  intro r
  simp only [pin_bit,pin_of]
  exact hp (row l n (i,r))

lemma stamp_at (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n) (i : Row l n) :
    stamp ((splitTwist D y).1 i) (face D y p i) = signals D y i := by
  funext r
  simp only [stamp,pin_signal,pin_of]
  rfl

lemma flag_at (D : Draw l n) (y : Twists (5*l) n) (p : Longs (5*l) n) (i : Row l n)
    (a : Fin 6) :
    flag ((splitLong D p).1 i) (face D y p i) a = flagged (wire D) p (inside D (i,a)) := by
  have he (r) : LocalTest.empty ((splitLong D p).1 i) (face D y p i) r =
      test (wire D) p (row l n (i,r)) := by
    simp only [LocalTest.empty,pin_bit,pin_of]; rfl
  have hs (b) : (wire D).symm (socket (inside D (i,a)) b) = pin l n (i,.inl (a,b)) :=
    inner_slot _ _ _
  rw [flag,he,he,flagged,hs,hs]
  rfl

end Prism
