module

public import Lemmata.RollingBallRegret.Extension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Dimension-uniform minimax regret for independent learner randomness and
oblivious linear instances. The comparator supremum is taken on each run
before averaging over the learner's seed. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset
open scoped RealInnerProductSpace
variable {n m T : ℕ} {D L r : ℝ}

structure Instance (n T : ℕ) (D L r : ℝ) where
  body : Body (0 : Space n) D r
  oracle : Oracle body
  measurable_oracle : Measurable oracle.answer
  gradient : ℕ → Space n
  norm_gradient : ∀ t < T, ‖gradient t‖ ≤ L

noncomputable def Instance.play (e : Instance n T D L r) (A : Strategy (Space n) m) (t : ℕ) :=
  A.position 0 (A.run e.oracle e.gradient) t

noncomputable def Instance.loss (e : Instance n T D L r) (A : Strategy (Space n) m) (u : Space n) :=
  ∑ t ∈ range T, ⟪e.gradient t,e.play A t-u⟫

noncomputable def Instance.regret (e : Instance n T D L r) (A : Strategy (Space n) m) :=
  ⨆ u : e.body.carrier, e.loss A u

/-- The seed may have any probability law. Both operations are jointly
measurable in the seed and the observations available to that operation. -/
structure RandomStrategy (S : Type*) [MeasurableSpace S] (n m : ℕ) where
  policy : S → Strategy (Space n) m
  query_joint : ∀ t j, Measurable (fun x : S × ((Fin t → Round (Space n) m) × (Fin j.val → Space n)) =>
    (policy x.1).query t j x.2)
  play_joint : ∀ t, Measurable (fun x : S × ((Fin t → Round (Space n) m) × (Fin m → Space n)) =>
    (policy x.1).play t x.2)

variable {S : Type*} [MeasurableSpace S]

/-- Each fixed compatible instance has its own probability-one event.
This allows the exceptional seeds to depend on the body and its selector. -/
def RandomStrategy.Feasible (A : RandomStrategy S n m) (μ : Measure S) (T : ℕ) (D L r : ℝ) : Prop :=
  ∀ (e : Instance n T D L r) (t : ℕ), t < T → ∀ᵐ s ∂μ, e.play (A.policy s) t ∈ e.body.carrier

noncomputable def expected (μ : Measure S) (A : RandomStrategy S n m) (e : Instance n T D L r) : ℝ :=
  ∫ s, e.regret (A.policy s) ∂μ

/-- A strategy can depend on the public dimension and parameters. The bound is
uniform over dimensions. Expectation is over a seed independent of the instance. -/
def Achievable (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m, A.Feasible μ T D L r ∧
      ∀ e : Instance n T D L r, expected μ A e ≤ b

noncomputable def value (T m : ℕ) (D L r : ℝ) : ℝ :=
  sInf {b : ℝ | Achievable T m D L r b}

/-- One positive universal lower constant and the addendum's upper constant. -/
def TwoSidedMinimax : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (T m : ℕ), 0 < T → 0 < m → ∀ (D L r : ℝ),
    0 < L → 0 < r → 2*r ≤ D →
    c*rate D L r T m ≤ value T m D L r ∧ value T m D L r ≤ 72*rate D L r T m

end Lemmata.RollingBallRegret.Minimax
