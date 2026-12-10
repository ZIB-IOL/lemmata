module

public import Lemmata.Riemannian.Defs.Product
public import Lemmata.Riemannian.Defs.Functions

@[expose] public section

/-!
# Saddle functions

A function `f : M → N → ℝ` of two variables, to be minimized in the first and maximized in the
second, on a product `X × Y` of sets.

* `IsSaddlePointOn X Y f xs ys`: `f xs y ≤ f xs ys ≤ f x ys` for `x ∈ X`, `y ∈ Y`.
* `IsApproxSaddlePointOn X Y f ε x y`: `f x b - f a y ≤ ε` for `a ∈ X`, `b ∈ Y`.
* `ConvexConcaveOn X Y f`: geodesically convex in the first and concave in the second variable.
* `IsSaddleSubgradientOn X Y f μ z v`: the vector `v` at the point `z` of the product is a pair
  of a subgradient of `f (·, z.snd)` and a subgradient of `-f (z.fst, ·)`. This is the
  operator `(∂ₓ f, -∂_y f)` whose zeros are the saddle points.
* `IsSaddleProximalPoint X Y f η z p`: `p` is a saddle point of
  `f(x, y) + d(x, z.fst)² / (2η) - d(y, z.snd)² / (2η)` on `X × Y`.
-/

namespace Lemmata.Riemannian

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

omit [MetricSpace M] [MetricSpace N] in
/-- **Saddle point** of `f` on `X × Y`: `xs ∈ X` minimizes `f (·, ys)` over `X`, and `ys ∈ Y`
maximizes `f (xs, ·)` over `Y`. -/
def IsSaddlePointOn (X : Set M) (Y : Set N) (f : M → N → ℝ) (xs : M) (ys : N) : Prop :=
  xs ∈ X ∧ ys ∈ Y ∧ (∀ x ∈ X, f xs ys ≤ f x ys) ∧ ∀ y ∈ Y, f xs y ≤ f xs ys

omit [MetricSpace M] [MetricSpace N] in
/-- **`ε`-saddle point** of `f` on `X × Y`: `f x b - f a y ≤ ε` for all `a ∈ X` and `b ∈ Y`. -/
def IsApproxSaddlePointOn (X : Set M) (Y : Set N) (f : M → N → ℝ) (ε : ℝ) (x : M) (y : N) :
    Prop :=
  x ∈ X ∧ y ∈ Y ∧ ∀ a ∈ X, ∀ b ∈ Y, f x b - f a y ≤ ε

/-- **Convex-concave function**: `f (·, y)` is geodesically convex on `X` for every `y ∈ Y`,
and `-f (x, ·)` is geodesically convex on `Y` for every `x ∈ X`. -/
def ConvexConcaveOn (X : Set M) (Y : Set N) (f : M → N → ℝ) : Prop :=
  (∀ y ∈ Y, GeodesicallyConvexOn X fun x => f x y) ∧
    ∀ x ∈ X, GeodesicallyConvexOn Y fun y => -f x y

/-- **Saddle subgradient** with modulus `μ` at a point `z` of the product: a pair of a
subgradient of `f (·, z.snd)` at `z.fst` on `X` and a subgradient of `-f (z.fst, ·)` at `z.snd`
on `Y`. -/
def IsSaddleSubgradientOn (X : Set M) (Y : Set N) (f : M → N → ℝ) (μ : ℝ) (z : GProd M N)
    (w : ProdTangent T S z) : Prop :=
  IsSubgradientOn X (fun x => f x z.snd) μ z.fst w.fst ∧
    IsSubgradientOn Y (fun y => -f z.fst y) μ z.snd w.snd

/-- **Saddle proximal point**: `p.fst` is a proximal point of `z.fst` for `f (·, p.snd)` on
`X`, and `p.snd` is a proximal point of `z.snd` for `-f (p.fst, ·)` on `Y`. -/
def IsSaddleProximalPoint (X : Set M) (Y : Set N) (f : M → N → ℝ) (η : ℝ) (z p : GProd M N) :
    Prop :=
  IsProximalPoint X (fun x => f x p.snd) η z.fst p.fst ∧
    IsProximalPoint Y (fun y => -f p.fst y) η z.snd p.snd

end Lemmata.Riemannian
