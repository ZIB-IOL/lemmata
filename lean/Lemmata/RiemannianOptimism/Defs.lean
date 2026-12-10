module

public import Lemmata.Riemannian.Main

@[expose] public section

/-!
# Riemannian implicit optimistic online gradient descent: the algorithm

In round `t` of online learning the learner plays a point, then sees a loss function. An
optimistic method also has, before it plays, a *hint* function that is meant to predict the
loss. The method RIOD keeps a secondary point `x`. In a round it plays an approximate proximal
point `a` of `x` for the hint, and after the loss is revealed it moves `x` to an approximate
proximal point `b` of `x` for the loss. Both proximal problems are over a set `X`, and the
points are accurate relative to the distance from `x` to the exact proximal points `q` and `p`.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M]

/-- **A step of RIOD** from the secondary point `x`, with the loss `ℓ`, the hint `h`, the
proximal parameter `η` and the precision `ε`. The points `q` and `p` are proximal points of `x`
over `X` for the hint and for the loss. The played point `a` and the next secondary point `b`
lie in `X`, and the values of the two proximal problems at them exceed the minimal values by at
most `ε d(x, q)²` and `ε d(x, p)²`. -/
def IsRIODStep (X : Set M) (ℓ h : M → ℝ) (η ε : ℝ) (x q p a b : M) : Prop :=
  IsProximalPoint X h η x q ∧ IsProximalPoint X ℓ η x p ∧ a ∈ X ∧ b ∈ X ∧
    h a + dist a x ^ 2 / (2 * η) ≤ h q + dist q x ^ 2 / (2 * η) + ε * dist x q ^ 2 ∧
    ℓ b + dist b x ^ 2 / (2 * η) ≤ ℓ p + dist p x ^ 2 / (2 * η) + ε * dist x p ^ 2

/-- **A run of RIOD**: the secondary points `x t`, the exact proximal points `q t` and `p t`,
and the played points `a t`, for the losses `ℓ t`, the hints `h t` and the precisions `ε t`. The
step of round `t` leads from `x t` to `x (t + 1)`. -/
def IsRIODRun (X : Set M) (ℓ h : ℕ → M → ℝ) (η : ℝ) (ε : ℕ → ℝ) (x q p a : ℕ → M) : Prop :=
  x 0 ∈ X ∧ ∀ t, IsRIODStep X (ℓ t) (h t) η (ε t) (x t) (q t) (p t) (a t) (x (t + 1))

/-- **A run of RIOD with exact updates**: the played point `a t` is a proximal point of `x t`
for the hint, and `x (t + 1)` is a proximal point of `x t` for the loss. -/
def IsExactRIODRun (X : Set M) (ℓ h : ℕ → M → ℝ) (η : ℝ) (x a : ℕ → M) : Prop :=
  x 0 ∈ X ∧ ∀ t, IsProximalPoint X (h t) η (x t) (a t) ∧
    IsProximalPoint X (ℓ t) η (x t) (x (t + 1))

/-- **The constant of the error terms** of a step with relative precision `ε' = 2 η ε`:
`C = ε' / (1 - 4 ε') · (9 + 8 η² L² + Δ⁻¹ (4 + 2 η G² (E⁻¹ + 48 |κ| η)))`, where `G` is the norm
of the gradient of the hint at the played point, `κ ≤ 0` is the lower curvature bound, and
`Δ`, `E` are free parameters of the analysis. -/
noncomputable def riodConstant (η L κ ε' Δ E G : ℝ) : ℝ :=
  ε' / (1 - 4 * ε') * (9 + 8 * η ^ 2 * L ^ 2 + Δ⁻¹ * (4 + 2 * η * G ^ 2 * (E⁻¹ + 48 * -κ * η)))

/-- **The precision of RIOD** in round `t`, counted from zero:
`ε_t = (8 η · max {4, (t + 2)² (15 + 8 η² L² + 2 η² G² (D⁻² + 48 |κ|))})⁻¹`, for a bound `D` on
the diameter of the set and a bound `G` on the gradients of the hints. -/
noncomputable def riodPrecision (η L κ D G : ℝ) (t : ℕ) : ℝ :=
  (8 * η * max 4 (((t : ℝ) + 2) ^ 2 *
    (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))))⁻¹

end Lemmata.RiemannianOptimism
