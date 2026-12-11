module

public import Lemmata.RiemannianMinMax.Statement

@[expose] public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Set
open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- RCEG from a primary point `x`, through a probe `v`, to the next primary point `y`.
The correction uses the logarithm back to `x` at the probe. -/
def IsRCEGStep (g : ∀ a, T a) (η : ℝ) (x v y : M) : Prop :=
  logMap x v = -(η • g x) ∧ logMap v y = logMap v x - η • g v

/-- A finite corrected-extragradient run. `x` are the primary iterates and `v` the probes. -/
def IsRCEGRun (g : ∀ a, T a) (η : ℝ) (N : ℕ) (x v : ℕ → M) : Prop :=
  ∀ k < N, IsRCEGStep g η (x k) (v k) (x (k + 1))

variable {N : Type*} {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]

/-- The signed gradient field: minimization in the first factor, maximization in the second. -/
def saddleField (gx : ∀ x, N → T x) (gy : M → ∀ y, S y) (a : GProd M N) : ProdTangent T S a :=
  WithLp.toLp 2 (gx a.fst a.snd, -gy a.fst a.snd)

/-- The one-round comparison, with the probe penalty and geometry slack retained. -/
def RCEGStepBound : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {κmin κmax D η L μ : ℝ},
    CosineUpper M κmin → CosineLower M κmax → 0 < η → (0 < κmax → D * √κmax < Real.pi) →
    ∀ {g : ∀ a, T a} {x v y p : M}, (∀ t ∈ Icc (0 : ℝ) 1, dist p (geodesic v x t) ≤ D) →
      IsRCEGStep g η x v y → ‖g v - transport x v (g x)‖ ≤ L * dist x v →
      ∀ {gap : ℝ}, gap + μ / 2 * dist v p ^ 2 ≤ -⟪g v, logMap v p⟫ →
        2 * η * gap + dist y p ^ 2 + η * μ * dist v p ^ 2 +
          (delta κmax D - zeta κmin D * (η * L) ^ 2) * dist x v ^ 2 ≤ dist x p ^ 2

/-- **Proposition 5.** The radius does not have to be assumed for the iterates. With the
stated step size it follows inductively and yields a geometric squared-distance bound. -/
def RCEGSaddleRate : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {κmin κmax D η L μ r : ℝ},
    CosineUpper (GProd M N) κmin → CosineLower (GProd M N) κmax → 0 < η →
    0 ≤ L → 0 ≤ μ → 0 ≤ r → 4 * r ≤ D → (0 < κmax → D * √κmax < Real.pi) →
    zeta κmin D * (η * L) ^ 2 + η * μ ≤ delta κmax D →
    ∀ {X : Set M} {Y : Set N} {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y}
      {s : GProd M N}, IsSaddlePointOn X Y f s.fst s.snd → saddleField gx gy s = 0 →
      Metric.closedBall s (2 * r) ⊆ prodSet X Y →
      GLipschitzGradOn (Metric.closedBall s (2 * r)) (saddleField gx gy) L →
      (∀ b ∈ Y, StronglyGConvexOn X (fun a => f a b) (fun a => gx a b) μ) →
      (∀ a ∈ X, StronglyGConvexOn Y (fun b => -f a b) (fun b => -gy a b) μ) →
      ∀ {K : ℕ} {x v : ℕ → GProd M N}, dist (x 0) s ≤ r → IsRCEGRun (saddleField gx gy) η K x v →
        (∀ n ≤ K, dist (x n) s ≤ r ∧ dist (x n) s ^ 2 ≤ (1 - η * μ / 2) ^ n * dist (x 0) s ^ 2) ∧
          ∀ n < K, dist (v n) s ≤ 2 * r ∧ dist (x n) (v n) ≤ dist (x n) s

/-- The convex–concave bound on the gap of the uniform average against an eligible comparator. -/
def RCEGSaddleAverage : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {κmin κmax D η L r : ℝ},
    CosineUpper (GProd M N) κmin → CosineLower (GProd M N) κmax → 0 < η →
    0 ≤ L → 0 ≤ r → 4 * r ≤ D → (0 < κmax → D * √κmax < Real.pi) →
    zeta κmin D * (η * L) ^ 2 ≤ delta κmax D →
    ∀ {X : Set M} {Y : Set N} {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y}
      {s : GProd M N}, IsSaddlePointOn X Y f s.fst s.snd → saddleField gx gy s = 0 →
      Metric.closedBall s (2 * r) ⊆ prodSet X Y → GConvexSet X → GConvexSet Y →
      GLipschitzGradOn (Metric.closedBall s (2 * r)) (saddleField gx gy) L →
      (∀ b ∈ Y, GConvexOn X (fun a => f a b) (fun a => gx a b)) →
      (∀ a ∈ X, GConvexOn Y (fun b => -f a b) (fun b => -gy a b)) →
      ∀ {K : ℕ} {x v : ℕ → GProd M N}, dist (x 0) s ≤ r →
        IsRCEGRun (saddleField gx gy) η (K + 1) x v →
        let o := geodesicAverage (fun _ => 1) v K
        o ∈ prodSet X Y ∧ ∀ p ∈ prodSet X Y, dist p s + 2 * r ≤ D →
          f o.fst p.snd - f p.fst o.snd ≤ dist (x 0) p ^ 2 / (2 * η * (K + 1))

/-- The two logarithm equations of each round have witnesses if an exponential map exists. -/
def RCEGExists : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [HasExpMap M T]
    (g : ∀ a, T a) (η : ℝ) (x₀ : M) (N : ℕ), ∃ x v, x 0 = x₀ ∧ IsRCEGRun g η N x v

end Lemmata.RiemannianMinMax
