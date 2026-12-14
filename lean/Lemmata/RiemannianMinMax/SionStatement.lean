module

public import Lemmata.RiemannianMinMax.Statement
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Basic

@[expose] public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Set

universe u v u' v'

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Quasiconvexity on the feasible set: all feasible sublevel sets are geodesically convex. -/
def GeodesicallyQuasiconvexOn (X : Set M) (g : M → ℝ) : Prop :=
  ∀ b : ℝ, GConvexSet (X ∩ g ⁻¹' Iic b)

/-- Quasiconcavity on the feasible set: all feasible superlevel sets are geodesically convex. -/
def GeodesicallyQuasiconcaveOn (X : Set M) (g : M → ℝ) : Prop :=
  ∀ b : ℝ, GConvexSet (X ∩ g ⁻¹' Ici b)

/-- **Lemma 19.** If the feasible set has a finite strict cover by higher-level
superlevel sets, a single slice separates the feasible set at a lower level. -/
def FiniteSliceSeparation : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {X : Set M} {Y : Set N} {f : M → N → ℝ},
    GConvexSet Y → Y.Nonempty →
    (∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) →
    (∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y)) →
    (∀ x ∈ X, UpperSemicontinuousOn (f x) Y) → (∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x)) →
    ∀ {a b : ℝ}, a < b → ∀ s : Finset N, (∀ y ∈ s, y ∈ Y) →
      (∀ x ∈ X, ∃ y ∈ s, b < f x y) → ∃ y ∈ Y, ∀ x ∈ X, a < f x y

/-- **Theorem 3.** Generalized geodesic Sion theorem with compact anchor levels. -/
def GeodesicSion : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {X : Set M} {Y : Set N} {f : M → N → ℝ},
    GConvexSet Y →
    (∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) →
    (∀ y ∈ Y, GeodesicallyQuasiconvexOn X (fun x => f x y)) →
    (∀ x ∈ X, UpperSemicontinuousOn (f x) Y) → (∀ x ∈ X, GeodesicallyQuasiconcaveOn Y (f x)) →
    ∀ {x₀ : M}, x₀ ∈ X → ∀ {y₀ : N}, y₀ ∈ Y →
      (∀ b : ℝ, IsCompact (X ∩ (fun x => f x y₀) ⁻¹' Iic b)) →
      (∀ b : ℝ, IsCompact (Y ∩ f x₀ ⁻¹' Ici b)) → ∃ x y, IsSaddlePointOn X Y f x y

/-- The order-theoretic equality uses extended values away from the optimizing slices. -/
def SaddleERealValues : Prop :=
  ∀ {M : Type u} {N : Type u'} {X : Set M} {Y : Set N} {f : M → N → ℝ} {x : M} {y : N},
    IsSaddlePointOn X Y f x y →
      (⨅ a : X, ⨆ b : Y, (f a b : EReal)) = (f x y : EReal) ∧
        (⨆ b : Y, ⨅ a : X, (f a b : EReal)) = (f x y : EReal)

/-- A lower semicontinuous function with a positive quadratic support at one point of
a proper space has compact sublevels on a closed set. -/
def CompactSublevelOfStrongSupport : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] [ProperSpace M]
    {X : Set M} {g : M → ℝ} {μ : ℝ}, 0 < μ → IsClosed X → LowerSemicontinuousOn g X →
      ∀ {a : M} {v : T a}, IsSubgradientOn X g μ a v → ∀ b : ℝ, IsCompact (X ∩ g ⁻¹' Iic b)

/-- **Corollary 4.** Each domain may be compact, or closed with strongly convex anchor
support in the corresponding proper space. Only the supported slices need positive moduli. -/
def GeodesicSionConvexConcave : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    {X : Set M} {Y : Set N} {f : M → N → ℝ},
    GConvexSet X → GConvexSet Y → ConvexConcaveOn X Y f →
    (∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) → (∀ x ∈ X, UpperSemicontinuousOn (f x) Y) →
    ∀ {x₀ : M}, x₀ ∈ X → ∀ {y₀ : N}, y₀ ∈ Y →
      (IsCompact X ∨ ProperSpace M ∧ IsClosed X ∧
        ∃ μ > 0, ∃ v : T x₀, IsSubgradientOn X (fun x => f x y₀) μ x₀ v) →
      (IsCompact Y ∨ ProperSpace N ∧ IsClosed Y ∧
        ∃ μ > 0, ∃ v : S y₀, IsSubgradientOn Y (fun y => -f x₀ y) μ y₀ v) →
      ∃ x y, IsSaddlePointOn X Y f x y

end Lemmata.RiemannianMinMax
