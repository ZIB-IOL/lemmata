module

public import Lemmata.RollingBallRegret.MinimaxStatement

/-! The dimension-uniform game with adaptive convex losses. An adversary
observes the public past and the current play and oracle interaction before
returning the current loss and subgradient. The learner's seed stays private.
A bound on upper expectation also covers arbitrary fixed oracle selectors. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Minimax
open MeasureTheory Finset
open scoped RealInnerProductSpace
variable {n m T : ℕ} {D L r : ℝ}

/-- The first round has no queries. Its two slot arrays contain public padding. -/
structure Visible (n m : ℕ) where
  query : Fin m → Space n
  reply : Fin m → Space n
  play : Space n

structure Feedback (n : ℕ) where
  loss : Space n → ℝ
  gradient : Space n

structure Record (n m : ℕ) extends Visible n m, Feedback n

def Record.observation (s : Record n m) : Round (Space n) m := (s.reply,s.gradient)

/-- The adversary may use all earlier queries, replies, plays and feedback.
At a feasible current play it must return a bounded subgradient on the body. -/
structure AdaptiveInstance (n m T : ℕ) (D L r : ℝ) (a : Space n := 0) where
  body : Body a D r
  oracle : Oracle body
  respond : (t : ℕ) → (Fin t → Record n m) → Visible n m → Feedback n
  valid : ∀ t < T, ∀ h (x : Visible n m), x.play ∈ body.carrier →
    let f := respond t h x
    ConvexOn ℝ body.carrier f.loss ∧ ‖f.gradient‖ ≤ L ∧
      ∀ u ∈ body.carrier, f.loss x.play-f.loss u ≤ ⟪f.gradient,x.play-u⟫

namespace AdaptiveInstance
variable {a : Space n} (e : AdaptiveInstance n m T D L r a) (A : Strategy (Space n) m)

noncomputable def visible (t : ℕ) (past : Fin t → Round (Space n) m) : Visible n m :=
  let replies := A.slots e.oracle t past
  ⟨fun j => if t=0 then 0 else A.query t j (past,fun k => replies ⟨k.val,k.isLt.trans j.isLt⟩),
   replies,if t=0 then a else A.play t (past,replies)⟩

noncomputable def run (t : ℕ) : Record n m :=
  let h (i : Fin t) := run i.val
  let x := e.visible A t (fun i => (h i).observation)
  ⟨x,e.respond t h x⟩
termination_by t
decreasing_by exact i.isLt

noncomputable def trace (t : ℕ) := (e.run A t).observation

noncomputable def regret :=
  ⨆ u : e.body.carrier, ∑ t ∈ range T, ((e.run A t).loss (e.run A t).play - (e.run A t).loss u)

end AdaptiveInstance

/-- An upper bound on the upper expectation. For an integrable payoff this
is exactly the usual expectation bound. No measurability of ties or of an
adversary's arbitrary loss selection is required for a pathwise upper bound. -/
def UpperExpectationLE {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : S → ℝ, Integrable g μ ∧ (∀ᵐ s ∂μ, f s ≤ g s) ∧ (∫ s, g s ∂μ) ≤ b+ε

def AdaptiveAchievable (T m : ℕ) (D L r b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms),
    IsProbabilityMeasure μ ∧ ∃ A : @RandomStrategy S ms n m,
      ∀ e : AdaptiveInstance n m T D L r,
        (∀ t < T, ∀ᵐ s ∂μ, (e.run (A.policy s) t).play ∈ e.body.carrier) ∧
          UpperExpectationLE μ (fun s => e.regret (A.policy s)) b

noncomputable def adaptiveValue (T m : ℕ) (D L r : ℝ) :=
  sInf {b : ℝ | AdaptiveAchievable T m D L r b}

/-- One positive universal lower constant for both games. The upper endpoint
covers the entire adaptive convex game. -/
def AdaptiveTwoSidedMinimax : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (T m : ℕ), 0 < T → 0 < m → ∀ D L r : ℝ,
    0 < L → 0 < r → 2*r ≤ D →
    c*rate D L r T m ≤ value T m D L r ∧ value T m D L r ≤ adaptiveValue T m D L r ∧
      adaptiveValue T m D L r ≤ 72*rate D L r T m

end Lemmata.RollingBallRegret.Minimax
