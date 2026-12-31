module

public import Lemmata.RollingBallRegret.Unknown.Maximum
public import Lemmata.RollingBallRegret.Unknown.Prefix
public import Lemmata.RollingBallRegret.Unknown.Rate
public import Lemmata.RollingBallRegret.AdaptiveMinimaxStatement

/-! Finite distributional version of the unknown-radius lower bound.
The hard instances have globally defined convex losses. Their subgradients
are selected by a measurable rule fixed before the seed is drawn. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Finset Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {D L r : ℝ} {S : Type*} [MeasurableSpace S]

structure Loss (n : ℕ) where
  value : Space n → ℝ
  gradient : Space n → Space n
  measurable : Measurable gradient
  convex : ConvexOn ℝ Set.univ value
  support : ∀ x u, value x - value u ≤ ⟪gradient x, x - u⟫

structure Oblivious (n T : ℕ) (D L r : ℝ) where
  body : Body (0 : Space n) D r
  oracle : Oracle body
  measurable_oracle : Measurable oracle.answer
  loss : ℕ → Loss n
  bounded : ∀ t < T, ∀ x, ‖(loss t).gradient x‖ ≤ L

namespace Oblivious
variable (e : Oblivious n T D L r)

/-- Use the original adaptive protocol, ignoring the history when selecting
the loss. Only the gradient selection sees the current play. -/
noncomputable def game (m : ℕ) : AdaptiveInstance n m T D L r where
  body := e.body
  oracle := e.oracle
  respond t _ x := ⟨(e.loss t).value, (e.loss t).gradient x.play⟩
  valid t ht _ x _ := ⟨(e.loss t).convex.subset (Set.subset_univ _) e.body.convex,
    e.bounded t ht x.play, fun u _ => (e.loss t).support x.play u⟩

def Exact : Prop := Metric.diam e.body.carrier = D ∧ MaximumRadius e.body

noncomputable def expected (μ : Measure S) (A : RandomStrategy S n m) : ℝ :=
  ∫ s, (e.game m).regret (A.policy s) ∂μ

end Oblivious

/-- Each interaction has its own full-measure event. On that event the play
belongs to *every* compatible body, including those with a smaller radius.
It suffices for the lower bound to require this on oblivious interactions. -/
def CertifiedAE (μ : Measure S) (A : RandomStrategy S n m) (T : ℕ) (D L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (e : Oblivious n T D L r) (t : ℕ), t < T →
    ∀ᵐ s ∂μ, ∀ b : ℝ, 0 < b → ∀ (B : Body (0 : Space n) D b) (F : Oracle B),
      (A.policy s).Consistent F ((e.game m).trace (A.policy s)) (t + 1) →
        ((e.game m).run (A.policy s) t).play ∈ B.carrier

/-- Uniform finite law, with repetitions allowed. The sum averages the
actual comparator supremum on each run over independent learner seeds. -/
def Hard {I : Type} [Fintype I] (E : I → Oblivious n T D L r) (m : ℕ) (b : ℝ) : Prop :=
  (∀ i, (E i).Exact) ∧
  ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms) [IsProbabilityMeasure μ]
    (A : @RandomStrategy S ms n m), CertifiedAE μ A T D L →
      (Fintype.card I : ℝ) * b ≤ ∑ i, (E i).expected μ A

def LowerAt (T m : ℕ) (D L r : ℝ) (dim : ℕ) (b : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ dim ∧ ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (E : I → Oblivious n T D L r), Hard E m b

/-- Target for the full lower bound, including the dimension requirement. -/
def DistributionalLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
    ∀ D L r : ℝ, 0 < L → 0 < r → 2 * r ≤ D →
      LowerAt T m D L r (K * (m * T) ^ 5) (c * rate D L T m r)

end Lemmata.RollingBallRegret.Unknown
