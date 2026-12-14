module

public import Lemmata.RiemannianMinMax.Defs
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! # Value, response and gap statements (Lemmas 11, 36 and 40) -/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian
open scoped NNReal

universe u v u' v'

/-- **Lemma 40, minimizing response.** Only the first slice needs strong convexity, and the
cross-gradient estimate is needed only at the second response. -/
def MinResponseDist : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'} [MetricSpace N]
    (X : Set M) (f : M → N → ℝ) (g : ∀ x : M, N → T x) (μ L B₁ B₂ : ℝ)
    (y z : N) (a b : M), GConvexSet X → 0 < μ →
    StronglyGConvexOn X (fun x => f x y) (fun x => g x y) μ →
    GSmoothOn X (fun x => f x y) (fun x => g x y) B₁ →
    GSmoothOn X (fun x => f x z) (fun x => g x z) B₂ →
    ‖g b y - g b z‖ ≤ L * dist y z →
    IsMinResponse X f y a → IsMinResponse X f z b → dist a b ≤ L / μ * dist y z

/-- **Lemma 40, maximizing response.** The minimizing-response bound applied to the negatives
of the second-variable slices. -/
def MaxResponseDist : Prop :=
  ∀ {M : Type u} [MetricSpace M] {N : Type u'} [MetricSpace N] {S : N → Type v'}
    [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    (Y : Set N) (f : M → N → ℝ) (g : ∀ y : N, M → S y) (μ L B₁ B₂ : ℝ)
    (x z : M) (a b : N), GConvexSet Y → 0 < μ →
    StronglyGConvexOn Y (fun y => -f x y) (fun y => -g y x) μ →
    GSmoothOn Y (fun y => -f x y) (fun y => -g y x) B₁ →
    GSmoothOn Y (fun y => -f z y) (fun y => -g y z) B₂ →
    ‖g b x - g b z‖ ≤ L * dist x z →
    IsMaxResponse Y f x a → IsMaxResponse Y f z b → dist a b ≤ L / μ * dist x z

/-- **Lemmas 36 and 40, upper value.** A finite pointwise supremum of uniformly strongly
geodesically convex slices has the same modulus. The slices need not attain their extrema. -/
def UpperValueStronglyConvex : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {N : Type u'}
    (X : Set M) (Y : Set N) (f : M → N → ℝ) (μ : ℝ), Y.Nonempty →
    (∀ x ∈ X, BddAbove (f x '' Y)) →
    (∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) μ) →
    StronglyGeodesicallyConvexOn X (upperValue Y f) μ

/-- **Lemma 40, lower value.** A finite pointwise infimum of uniformly strongly geodesically
concave slices preserves the strong concavity modulus. -/
def LowerValueStronglyConcave : Prop :=
  ∀ {M : Type u} {N : Type u'} [MetricSpace N] {S : N → Type v'}
    [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    (X : Set M) (Y : Set N) (f : M → N → ℝ) (μ : ℝ), X.Nonempty →
    (∀ y ∈ Y, BddBelow ((fun x => f x y) '' X)) →
    (∀ x ∈ X, StronglyGeodesicallyConvexOn Y (fun y => -f x y) μ) →
    StronglyGeodesicallyConvexOn Y (fun y => -lowerValue X f y) μ

/-- **Attainment in Lemma 36.** It suffices that one superlevel set of the given slice be
nonempty and compact and that the slice be upper semicontinuous there. -/
def UpperValueAttained : Prop :=
  ∀ {M : Type u} {N : Type u'} [TopologicalSpace N] (Y : Set N) (f : M → N → ℝ) (x : M)
    (c : ℝ), let A := Y ∩ {y | c ≤ f x y}
    A.Nonempty → IsCompact A → UpperSemicontinuousOn (f x) A →
    ∃ b, IsMaxResponse Y f x b ∧ upperValue Y f x = f x b

/-- **Counterexample to the attainment argument of Lemma 36.** For `f(x,y)=x²+(2x-1)y`
with `x ∈ [0,1]`, `y ≥ 0`, all superlevels at `x=0` are compact but the slice at `x=1` is
unbounded above. The usual convexity and semicontinuity assumptions of the lemma hold. -/
def OneSliceSupCompactCounterexample : Prop :=
  let X := Set.Icc (0 : ℝ) 1
  let Y := Set.Ici (0 : ℝ)
  let f := fun x y : ℝ => x ^ 2 + (2 * x - 1) * y
  GConvexSet X ∧ GConvexSet Y ∧
    (∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) 2) ∧
    (∀ x ∈ X, GeodesicallyConvexOn Y (fun y => -f x y)) ∧
    (∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X) ∧
    (∀ x ∈ X, UpperSemicontinuousOn (f x) Y) ∧
    (∀ c : ℝ, IsCompact (Y ∩ {y | c ≤ f 0 y})) ∧ ¬ BddAbove (f 1 '' Y)

/-- **Lemma 11(i).** The duality gap at `(x,y)` is the sum of the two one-sided gaps relative
to the saddle value. Both summands are nonnegative. -/
def GapDecomposition : Prop :=
  ∀ {M : Type u} {N : Type u'} (X : Set M) (Y : Set N) (f : M → N → ℝ)
    (p x : M) (q y : N), IsSaddlePointOn X Y f p q →
    x ∈ X → y ∈ Y → BddAbove (f x '' Y) → BddBelow ((fun a => f a y) '' X) →
    let gx := upperValue Y f x - f p q
    let gy := f p q - lowerValue X f y
    gx + gy = dualityGap X Y f x y ∧ 0 ≤ gx ∧ 0 ≤ gy ∧
      gx ≤ dualityGap X Y f x y ∧ gy ≤ dualityGap X Y f x y

/-- A feasible pair with finite upper and lower values is an `ε`-saddle point in the
sense of the core exactly when its duality gap is at most `ε`. -/
def ApproxSaddleIffGap : Prop :=
  ∀ {M : Type u} {N : Type u'} (X : Set M) (Y : Set N) (f : M → N → ℝ)
    (x : M) (y : N) (ε : ℝ), x ∈ X → y ∈ Y →
    BddAbove (f x '' Y) → BddBelow ((fun a => f a y) '' X) →
    (IsApproxSaddlePointOn X Y f ε x y ↔ dualityGap X Y f x y ≤ ε)

/-- **Lemma 11(ii).** To bound distances from the one-sided gaps it is enough to use
quadratic growth on the two slices through the saddle point. -/
def GapControlsDistance : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    (X : Set M) (Y : Set N) (f : M → N → ℝ) (p x : M) (q y : N) (μx μy : ℝ),
    GConvexSet X → GConvexSet Y → IsSaddlePointOn X Y f p q → x ∈ X → y ∈ Y →
    0 < μx → 0 < μy → StronglyGeodesicallyConvexOn X (fun a => f a q) μx →
    StronglyGeodesicallyConvexOn Y (fun b => -f p b) μy →
    BddAbove (f x '' Y) → BddBelow ((fun a => f a y) '' X) →
    dist x p ^ 2 ≤ 2 / μx * (upperValue Y f x - f p q) ∧
      dist y q ^ 2 ≤ 2 / μy * (f p q - lowerValue X f y)

/-- **Lemma 11(iii).** Given a small one-sided gap in `y` and an approximate minimizing response
`x`, the paper's squared distance estimate with `K` the sensitivity of the exact response. -/
def ApproxMinResponseDistance : Prop :=
  ∀ {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ y, NormedAddCommGroup (S y)]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
    (X : Set M) (Y : Set N) (f : M → N → ℝ) (p x a : M) (q y : N) (μx μy K ε ε' : ℝ),
    GConvexSet X → GConvexSet Y → IsSaddlePointOn X Y f p q → x ∈ X → y ∈ Y →
    0 < μx → 0 < μy → StronglyGeodesicallyConvexOn X (fun u => f u y) μx →
    StronglyGeodesicallyConvexOn Y (fun v => -f p v) μy → IsMinResponse X f y a →
    f p q - lowerValue X f y ≤ ε → f x y - lowerValue X f y ≤ ε' →
    dist a p ≤ K * dist y q →
    dist x p ^ 2 + dist y q ^ 2 ≤ 4 * ε' / μx + (2 * K ^ 2 + 1) * (2 * ε / μy)

/-- **Lemma 11(iv).** Lipschitz bounds for the two current slices and bounds for the distances
of their exact responses from the saddle point give an upper bound on the gap. -/
def DistanceControlsGap : Prop :=
  ∀ {M : Type u} [MetricSpace M] {N : Type u'} [MetricSpace N]
    (X : Set M) (Y : Set N) (f : M → N → ℝ) (p x a : M) (q y b : N)
    (Lx Ly : ℝ≥0) (Kx Ky : ℝ), x ∈ X → y ∈ Y →
    IsMinResponse X f y a → IsMaxResponse Y f x b →
    LipschitzOnWith Lx (fun u => f u y) X → LipschitzOnWith Ly (f x) Y →
    dist a p ≤ Kx * dist y q → dist b q ≤ Ky * dist x p →
    dualityGap X Y f x y ≤
      dist y q * (Ly + Lx * Kx) + dist x p * (Lx + Ly * Ky)

end Lemmata.RiemannianMinMax
