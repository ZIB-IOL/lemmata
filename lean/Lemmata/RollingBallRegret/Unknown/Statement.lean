module

public import Lemmata.RollingBallRegret.Statement

/-! Certification when the learner knows only that some positive radius is admitted. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown

variable {n : ℕ} {ι : Type*}

/-- The public anchor and the observed replies, including any repetitions. -/
def hull (a : Space n) (y : ι → Space n) : Set (Space n) :=
  convexHull ℝ (insert a (Set.range y))

/-- The same fixed selector must explain the whole record, including zero queries.
The index type can be empty. Neither the radius nor the selector is public. -/
def certifiedSet (a : Space n) (D : ℝ) (q y : ι → Space n) : Set (Space n) :=
  {x | ∀ r : ℝ, 0 < r → ∀ (C : Body a D r) (O : Oracle C),
    (∀ i, O.answer (q i) = y i) → x ∈ C.carrier}

/-- Lemma "Certified plays with an unknown radius" for every realizable finite record. -/
def HullCertification : Prop :=
  ∀ {n : ℕ} {a : Space n} {D r : ℝ} {ι : Type*} [Finite ι] (q y : ι → Space n),
    0 < r → ∀ (C : Body a D r) (O : Oracle C),
    (∀ i, O.answer (q i) = y i) → certifiedSet a D q y = hull a y

end Lemmata.RollingBallRegret.Unknown
