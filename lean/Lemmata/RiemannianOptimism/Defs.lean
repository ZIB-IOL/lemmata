module

public import Lemmata.Riemannian.Main
public import Lemmata.RiemannianGD.Main

@[expose] public section

/-!
# Riemannian implicit optimistic online gradient descent: the algorithm

In round `t` of online learning the learner plays a point, then sees a loss function. An
optimistic method also has, before it plays, a *hint* function that is meant to predict the
loss. The method RIOD keeps a secondary point `x`. In a round it plays an approximate proximal
point `a` of `x` for the hint, and after the loss is revealed it moves `x` to an approximate
proximal point `b` of `x` for the loss. Both proximal problems are over a set `X`, and the
points are accurate relative to the distance from `x` to the exact proximal points `q` and `p`.

For a min-max problem `min_x max_y f(x, y)` the method RIODA runs RIOD for both players. The
player of `x` has the loss `f(·, b)` and the hint `f(·, y)`, where `y` is the secondary point
of the other player and `b` the point that the other player plays; the player of `y` has the
loss `-f(a, ·)` and the hint `-f(x, ·)`.

The proximal problems can be solved by the composite method of the entry on Riemannian
gradient descent and proximal point: the function is the smooth part, and the squared distance
`d(·, x)² / (2η)` is the other part.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open Lemmata.RiemannianGD (IsCompositeStep)
open scoped RealInnerProductSpace

universe u v u' v'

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

/-! ### Min-max problems -/

section MinMax

variable {N : Type u'} [MetricSpace N]

/-- **A step of RIODA** from the secondary points `x`, `y`: a step of RIOD for the player of
`x`, with the loss `f(·, b)` and the hint `f(·, y)`, and a step of RIOD for the player of `y`,
with the loss `-f(a, ·)` and the hint `-f(x, ·)`. The pair `(a, b)` is played, and `(x', y')`
are the next secondary points. -/
def IsRIODAStep (X : Set M) (Y : Set N) (f : M → N → ℝ) (η ε : ℝ) (x : M) (y : N)
    (qx px : M) (qy py : N) (a : M) (b : N) (x' : M) (y' : N) : Prop :=
  IsRIODStep X (fun z => f z b) (fun z => f z y) η ε x qx px a x' ∧
    IsRIODStep Y (fun w => -f a w) (fun w => -f x w) η ε y qy py b y'

/-- **A run of RIODA**: secondary points `(x t, y t)`, exact proximal points, and played points
`(a t, b t)`. -/
def IsRIODARun (X : Set M) (Y : Set N) (f : M → N → ℝ) (η : ℝ) (ε : ℕ → ℝ) (x : ℕ → M)
    (y : ℕ → N) (qx px : ℕ → M) (qy py : ℕ → N) (a : ℕ → M) (b : ℕ → N) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ Y ∧ ∀ t, IsRIODAStep X Y f η (ε t) (x t) (y t) (qx t) (px t) (qy t) (py t)
    (a t) (b t) (x (t + 1)) (y (t + 1))

/-- **A run of RIODA with exact updates**: the played points are proximal points for the hints
`f(·, y t)` and `-f(x t, ·)`, and the next secondary points are proximal points for the losses
`f(·, b t)` and `-f(a t, ·)`. -/
def IsExactRIODARun (X : Set M) (Y : Set N) (f : M → N → ℝ) (η : ℝ) (x : ℕ → M) (y : ℕ → N)
    (a : ℕ → M) (b : ℕ → N) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ Y ∧ ∀ t,
    IsProximalPoint X (fun z => f z (y t)) η (x t) (a t) ∧
    IsProximalPoint Y (fun w => -f (x t) w) η (y t) (b t) ∧
    IsProximalPoint X (fun z => f z (b t)) η (x t) (x (t + 1)) ∧
    IsProximalPoint Y (fun w => -f (a t) w) η (y t) (y (t + 1))

variable {T : M → Type v} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-- **Strongly convex-concave function with gradients**: `f(·, y)` is strongly convex on `X`
with modulus `μ` and the gradient `gx(·, y)` for every `y ∈ Y`, and `-f(x, ·)` is strongly
convex on `Y` with modulus `μ` and the gradient `-gy(x, ·)` for every `x ∈ X`. -/
def StronglyConvexConcaveOn (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x)
    (gy : M → ∀ y : N, S y) (μ : ℝ) : Prop :=
  (∀ y ∈ Y, StronglyGConvexOn X (fun x => f x y) (fun x => gx x y) μ) ∧
    ∀ x ∈ X, StronglyGConvexOn Y (fun y => -f x y) (fun y => -gy x y) μ

/-- **Lipschitz gradients of a function of two variables**: on `X × Y`, each of the two partial
gradients is `L`-Lipschitz in each of the two variables. -/
def SaddleLipschitzOn (X : Set M) (Y : Set N) (gx : ∀ x : M, N → T x) (gy : M → ∀ y : N, S y)
    (L : ℝ) : Prop :=
  (∀ y ∈ Y, GLipschitzGradOn X (fun x => gx x y) L) ∧
    (∀ x ∈ X, GLipschitzGradOn Y (fun y => gy x y) L) ∧
    (∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ‖gx x y - gx x y'‖ ≤ L * dist y y') ∧
    ∀ y ∈ Y, ∀ x ∈ X, ∀ x' ∈ X, ‖gy x y - gy x' y‖ ≤ L * dist x x'

/-! ### The composite method for the proximal problems -/

/-- **A run of the composite method for the proximal problem** of `x` with the parameter `η`,
for a function with the gradient `gh` that is `L`-smooth: the run starts at `x`, and every
point is a step of the composite method from the previous one, for the function and the
squared distance `d(·, x)² / (2η)`. So `y (s + 1)` minimizes over `X` the model
`w ↦ ⟪gh (y s), logMap (y s) w⟫ + (L/2) d(y s, w)² + d(w, x)² / (2η)`. -/
def IsCompositeProxRun (X : Set M) (gh : ∀ x, T x) (L η : ℝ) (x : M) (y : ℕ → M) : Prop :=
  y 0 = x ∧ ∀ s, IsCompositeStep X gh (fun w => dist w x ^ 2 / (2 * η)) L (y s) (y (s + 1))

/-- **A round of RIODA with the composite method**, with `η = 1 / (4 L)` and `τ + 1` steps for
each of the four proximal problems. From `(x, y)`, the runs `ya` and `yb` are for the hints
`f(·, y)` and `-f(x, ·)`; the points `ya (τ + 1)` and `yb (τ + 1)` are played; the runs `yx`
and `yy` are for the losses `f(·, yb (τ + 1))` and `-f(ya (τ + 1), ·)`. The exact proximal
points `qx`, `qy`, `px`, `py` of the four problems are part of the data; the method does not
compute them. -/
def IsCompositeRIODARound (X : Set M) (Y : Set N) (f : M → N → ℝ) (gx : ∀ x : M, N → T x)
    (gy : M → ∀ y : N, S y) (L : ℝ) (τ : ℕ) (x : M) (y : N) (qx px : M) (qy py : N)
    (ya yx : ℕ → M) (yb yy : ℕ → N) : Prop :=
  IsProximalPoint X (fun z => f z y) (1 / (4 * L)) x qx ∧
    IsProximalPoint Y (fun w => -f x w) (1 / (4 * L)) y qy ∧
    IsCompositeProxRun X (fun z => gx z y) L (1 / (4 * L)) x ya ∧
    IsCompositeProxRun Y (fun w => -gy x w) L (1 / (4 * L)) y yb ∧
    IsProximalPoint X (fun z => f z (yb (τ + 1))) (1 / (4 * L)) x px ∧
    IsProximalPoint Y (fun w => -f (ya (τ + 1)) w) (1 / (4 * L)) y py ∧
    IsCompositeProxRun X (fun z => gx z (yb (τ + 1))) L (1 / (4 * L)) x yx ∧
    IsCompositeProxRun Y (fun w => -gy (ya (τ + 1)) w) L (1 / (4 * L)) y yy

end MinMax

/-- **The precision of RIODA** with the proximal parameter `η = 1 / (4 L)`, for the parameters
`Δ` and `E` of the analysis and a bound `G` on the partial gradients:
`L · min {1/8, (Δ⁻¹ (40 + (G²/L) (E⁻¹ + 12 |κ| / L)))⁻¹}`. The convex-concave case uses
`Δ = (t + 2)⁻²` and `E = ε₀ / 6` in round `t`, the strongly convex-concave case uses
`Δ = min {(t + 2)⁻², μ / (16 L)}` and `E = ε₀ / 4`, for the target accuracy `ε₀`. -/
noncomputable def riodaPrecision (L κ G E Δ : ℝ) : ℝ :=
  L * min (1 / 8) ((Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)))⁻¹)

/-- **The precision of RIODA for unconstrained problems**, for a bound `R` on the initial
distance to the saddle point: `(L/8) · min {1, (c (37 + 2385 R² |κ|))⁻¹}`. The convex-concave
case uses `c = 2 (t + 2)²` in round `t`, the strongly convex-concave case uses `c = 8 L / μ`. -/
noncomputable def riodaPrecisionUnconstrained (L κ R c : ℝ) : ℝ :=
  L / 8 * min 1 ((c * (37 + 2385 * R ^ 2 * -κ))⁻¹)

/-- The composite stopping threshold for RIOD, to be compared with `θ * τ`. -/
noncomputable def riodCompositeThreshold (η L κ D G : ℝ) (t : ℕ) : ℝ :=
  Real.log (4 * L * η * max 4 (((t : ℝ) + 2) ^ 2 *
    (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))))

/-- The composite stopping threshold for constrained RIODA, to be compared with `4^τ`. -/
noncomputable def riodaCompositeThreshold (L κ G E Δ : ℝ) : ℝ :=
  Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)) / 2

/-- The composite stopping threshold for unconstrained RIODA, to be compared with `4^τ`. -/
noncomputable def riodaUnconstrainedCompositeThreshold (κ ρ c : ℝ) : ℝ :=
  4 * (c * (37 + 2385 * ρ ^ 2 * -κ))

end Lemmata.RiemannianOptimism
