module

public import Lemmata.GF128Rank.PackedCodesCompute
public import Lemmata.GF128Rank.FieldWordOps

@[expose] public section

namespace Lemmata.GF128Rank

/-- An affine plane containing one, sorted in increasing mask order. -/
def wordPlane (b c : BitVec 7) : List (BitVec 7) := [1, b, c, 1 ^^^ b ^^^ c]

def normalizedPlanePair (b c : BitVec 7) : Prop :=
  1 < b.toNat ∧ b.toNat < c.toNat ∧ c.toNat < (1 ^^^ b ^^^ c).toNat

instance (b c : BitVec 7) : Decidable (normalizedPlanePair b c) := by
  unfold normalizedPlanePair
  infer_instance

/-- The mask action of the Frobenius powers used in the orbit data. -/
def frobeniusPowerWord : Nat → BitVec 7 → BitVec 7
  | 0, w => w
  | n + 1, w => squareWord (frobeniusPowerWord n w)

/-- The combined field-dilation and Frobenius action. -/
def wordPlaneAction (s : BitVec 7) (n : Nat) (p : List (BitVec 7)) : List (BitVec 7) :=
  p.map fun w => mulWord s (frobeniusPowerWord n w)

/-- Compare the vertex sets of two word lists. -/
def samePlaneWords (p q : List (BitVec 7)) : Bool :=
  p.all (fun w => q.contains w) && q.all (fun w => p.contains w)

/-- A witness maps a representative to the target normalized plane. -/
structure PlaneOrbitWitness where
  second : BitVec 7
  representative : Nat
  dilation : BitVec 7
  power : Nat

/-- The candidates for the second member of a normalized pair with prescribed
first member. -/
def normalizedPairSeconds (b : BitVec 7) : List (BitVec 7) :=
  ((List.range 128).map (BitVec.ofNat 7)).filter (fun c => decide (normalizedPlanePair b c))

def checkOrbitWitness (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (w : PlaneOrbitWitness) : Bool :=
  match reps[w.representative]? with
  | none => false
  | some (p, q) =>
    decide (normalizedPlanePair p q) && w.dilation != 0 && decide (w.power < 7) &&
      samePlaneWords (wordPlane b w.second) (wordPlaneAction w.dilation w.power (wordPlane p q))

/-- The candidate seconds must be listed in order, and every witness must
be valid. -/
def checkOrbitShard (reps : List (BitVec 7 × BitVec 7)) (b : BitVec 7)
    (ws : List PlaneOrbitWitness) : Bool :=
  (normalizedPairSeconds b == ws.map PlaneOrbitWitness.second) &&
    ws.all (checkOrbitWitness reps b)

end Lemmata.GF128Rank
