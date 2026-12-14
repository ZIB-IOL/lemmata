module

public import Lemmata.LinearOracleStronglyConvex.Proof.AccelDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.EstimatorDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.HorizonFamilyDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.FCFWDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.UCComplexityDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.TightDefs
public import Lemmata.FrankWolfe.HilbertDefs
public import Mathlib.Analysis.Convex.Strong

@[expose] public section

/-!
# Statements: the optimal rate for linear-oracle optimization over strongly convex sets

The claims of this entry, without their proofs. The definitions they use are in the modules
`Proof/*Defs.lean`, which contain no theorems: the algorithms (`slidingSolve`, `certSolve`,
`compactSolve`, `accSolve`, `ucSlidingSolve`), the hard families (`hBody`, `tightBody`) with their
oracles and objectives, the horizon-dependent complexity (`VTrand`, `VTdet`) and the exact
fully-corrective Frank–Wolfe run (`IsExactFCFWRun`).

Sets, objectives and oracles are stated with the notions of the shared entry Frank–Wolfe: the core
wherever a statement concerns an arbitrary instance: uniformly convex sets
(`IsUniformlyConvexSet`), linear minimization oracles (`Hilbert.IsLinearMinimizationOracle`) and
strongly convex objectives (Mathlib's `StrongConvexOn`). The paper's `α`-strongly convex sets are
the convex `(α/2, 2)`-uniformly convex sets (`IsStronglyConvexSet`).

The algorithms are functions on exact real data. `atom p` is the support point in direction `p`,
that is `LMO(-p)`, and every algorithm returns its output together with the numbers of linear
minimizations and gradient evaluations it used, so the bounds on these counters are bounds on
oracle calls. Methods in the lower bounds are deterministic adaptive strategies indexed by a seed
(`DeterministicAdaptiveStrategy` of the entry on distributional lower bounds); a method that
makes at most `T` calls is padded to exactly `T` calls.

-- DOCS_BEGIN_STATEMENT
-/

namespace Lemmata.LinearOracleStronglyConvex

open Lemmata.FrankWolfe Lemmata.DistributionalLowerBounds.Proof Proof MeasureTheory
open scoped InnerProductSpace Gradient

universe u

/-! ### Sets and objectives -/

/-- **Definition 2.1** of the paper. `S` is `α`-strongly convex: for `x, z ∈ S` and `θ ∈ [0, 1]`
the ball of radius `(α/2) θ(1-θ) ‖x - z‖²` around `(1-θ) x + θ z` lies in `S`. Stated with the
core: `S` is convex and `(α/2, 2)`-uniformly convex (`StronglyConvexSetBalls` is the equivalence
with the balls). -/
def IsStronglyConvexSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E)
    (α : ℝ) : Prop :=
  Convex ℝ S ∧ IsUniformlyConvexSet S (α / 2) 2

/-- The objectives of the paper: `f` is differentiable, its gradient is `L`-Lipschitz (`f` is
`L`-smooth) and `f` is `μ`-strongly convex. -/
def IsObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith L.toNNReal (∇ f) ∧ StrongConvexOn Set.univ μ f

/-- **The two conventions for strongly convex sets.** For `α ≥ 0`, a set is `α`-strongly convex
in the sense above if and only if it contains the ball of radius `(α/2) θ(1-θ) ‖x - z‖²` around
`(1-θ) x + θ z` for all its points `x, z` and all `θ ∈ [0, 1]`, the formulation of Definition 2.1
(`Proof.Curved`). -/
def StronglyConvexSetBalls : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (α : ℝ), 0 ≤ α →
    (IsStronglyConvexSet S α ↔ Curved S α)

/-! ### The geometric lemmas -/

/-- **Lemma 2.2** (support points). Let `S` be `α`-strongly convex, `α > 0`.
(a) If `x ∈ S` maximizes `⟪ν, ·⟫` over `S` for a unit vector `ν`, then
`⟪ν, x - z⟫ ≥ (α/2) ‖x - z‖²` for `z ∈ S`, and `S ⊆ B(x - ν/α, 1/α)`.
(b) If `S` is compact and nonempty, there is a unique support point in every direction `p ≠ 0`.
(c) Support points `x, z` in directions `p, q ≠ 0` satisfy `α ‖x - z‖ ≤ ‖p/‖p‖ - q/‖q‖‖`.
(d) For every selection `v` of support points, the support function `q ↦ ⟪q, v(q)⟫` has the
gradient `v(p)` at every `p ≠ 0`.
(e) On a halfspace `{p : ⟪u, p⟫ ≥ h}` with `‖u‖ = 1` and `h > 0`, support points are
`1/(αh)`-Lipschitz in the direction. -/
def SupportPoints : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (α : ℝ), 0 < α →
    IsStronglyConvexSet S α →
    (∀ ν x : E, ‖ν‖ = 1 → Supports S ν x →
      (∀ z ∈ S, α / 2 * ‖x - z‖ ^ 2 ≤ ⟪ν, x - z⟫_ℝ) ∧ S ⊆ Metric.closedBall (x - α⁻¹ • ν) α⁻¹) ∧
    (IsCompact S → S.Nonempty → ∀ p : E, p ≠ 0 → ∃! x, Supports S p x) ∧
    (∀ p q x z : E, p ≠ 0 → q ≠ 0 → Supports S p x → Supports S q z →
      α * ‖x - z‖ ≤ ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖) ∧
    (∀ [CompleteSpace E] (v : E → E), (∀ q, Supports S q (v q)) → ∀ p : E, p ≠ 0 →
      HasGradientAt (fun q => ⟪q, v q⟫_ℝ) (v p) p) ∧
    (∀ (u p q x z : E) (h : ℝ), ‖u‖ = 1 → 0 < h → h ≤ ⟪u, p⟫_ℝ → h ≤ ⟪u, q⟫_ℝ →
      Supports S p x → Supports S q z → ‖x - z‖ ≤ ‖p - q‖ / (α * h))

/-- **Lemma 2.3** (a ball from two linear minimizations). Let `S` be compact and `α`-strongly
convex with diameter `D > 0`, `g ≠ 0`, and let `s₊`, `s₋` minimize `⟪g, ·⟫` and `⟪-g, ·⟫` over
`S`. With `c = (s₊ + s₋)/2` and `r = α ‖s₊ - s₋‖²/8`: `B(c, r) ⊆ S` and `α³D⁴/128 ≤ r ≤ D/2`. -/
def BallFromTwoMinimizations : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (α : ℝ), 0 < α →
    IsCompact S → IsStronglyConvexSet S α → 0 < Metric.diam S →
    ∀ g sp sm : E, g ≠ 0 → (sp ∈ S ∧ ∀ z ∈ S, ⟪g, sp⟫_ℝ ≤ ⟪g, z⟫_ℝ) →
      (sm ∈ S ∧ ∀ z ∈ S, ⟪-g, sm⟫_ℝ ≤ ⟪-g, z⟫_ℝ) →
      Metric.closedBall ((1 / 2 : ℝ) • sp + (1 / 2 : ℝ) • sm) (α * ‖sp - sm‖ ^ 2 / 8) ⊆ S ∧
        α ^ 3 * Metric.diam S ^ 4 / 128 ≤ α * ‖sp - sm‖ ^ 2 / 8 ∧
        α * ‖sp - sm‖ ^ 2 / 8 ≤ Metric.diam S / 2

/-- **Lemma A.1** (intersections and averages). Intersections of `1`-strongly convex sets (in the
ball formulation), weighted Minkowski averages `η A + (1-η) B` of two such sets, and closed unit
balls are `1`-strongly convex. -/
def IntersectionsAndAverages : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (∀ {ι : Type} (A : ι → Set E), (∀ i, Curved (A i) 1) → Curved (⋂ i, A i) 1) ∧
    (∀ (A B : Set E) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → Curved A 1 → Curved B 1 →
      Curved (mixSet η A B) 1) ∧
    (∀ c : E, Curved (Metric.closedBall c 1) 1)

/-! ### The upper bound -/

/-- **Theorem 3.1** (upper bound), for Algorithm 1 with Algorithm 2 as its projection routine
(`slidingSolve`). Let `S` be compact and `α`-strongly convex with diameter `D`, `f` an objective
with constants `0 < μ ≤ L`, `lmo` a linear minimization oracle of `S` and `xin ∈ S`. For every
`ε > 0` the output is feasible, has `f(x) ≤ f(z) + ε` for every `z ∈ S`, and with `κ = L/μ` the
algorithm uses at most `5 + 2080 (1 + 128/(αD)³) κ (κL/(α²ε))^{1/4}` oracle calls
(`= 5 + 2080 (1 + 128/(αD)³) κ^{5/4} (L/(α²ε))^{1/4}`), of which at most
`3 + 2κ log(2 + LD²/ε)` are gradient evaluations. -/
def UpperBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : Set E)
    (f : E → ℝ) (lmo : E → E) (L μ α D ε : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < D → 0 < ε →
    IsObjective f L μ → IsCompact S → IsStronglyConvexSet S α → Metric.diam S = D →
    Hilbert.IsLinearMinimizationOracle S lmo → ∀ xin ∈ S,
    let out := slidingSolve (fun p => lmo (-p)) (∇ f) xin L μ α D ε
    out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z + ε) ∧
      (out.atoms : ℝ) + out.grads ≤
        5 + 2080 * (1 + 128 / (α * D) ^ 3) * (L / μ) * fourth (L / μ * L / (α ^ 2 * ε)) ∧
      (out.grads : ℝ) ≤ 3 + 2 * (L / μ) * Real.log (2 + L * D ^ 2 / ε)

/-- **Proposition 4.1** (projection accuracy and LMO cost), for Algorithm 2 (`innerSolve`). Let
`S` be compact and `α`-strongly convex with diameter `D`, `B(c, r) ⊆ S` with `r > 0`, and
`0 < e ≤ D`. For every `y` and every `x̃ ∈ S` the output `x'` is feasible, satisfies
`‖x' - y‖²/2 ≤ ‖v - y‖²/2 + e²/2` for all `v ∈ S`, and is computed with at most
`256 (1 + D/r) / √(αe)` linear minimizations. -/
def ProjectionAccuracy : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (lmo : E → E)
    (α D r e : ℝ), 0 < α → IsCompact S → IsStronglyConvexSet S α →
    Hilbert.IsLinearMinimizationOracle S lmo → Metric.diam S = D → 0 < r → 0 < e → e ≤ D →
    ∀ y c x : E, x ∈ S → Metric.closedBall c r ⊆ S →
    let out := innerSolve (fun p => lmo (-p)) y c x r D α e
    out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v + e ^ 2 / 2) ∧
      (out.2 : ℝ) ≤ 256 * (1 + D / r) * Real.sqrt (α⁻¹ / e)

/-- **Proposition 4.2** (inexact projected gradient). Let `S` be convex, `f` an objective with
constants `0 < μ ≤ L`, and let `x_k ∈ S` with
`q_{y_k}(x_{k+1}) ≤ q_{y_k}(v) + δ_k` for all `v ∈ S`, where `y_k = x_k - ∇f(x_k)/L` and
`q_y(x) = ‖x - y‖²/2`. Then, with `ρ = 1 - μ/L`, for every `v ∈ S` and every `K`,
`f(x_K) - f(v) ≤ ρ^K (f(x_0) - f(v)) + L ∑_{j<K} ρ^{K-1-j} δ_j`. -/
def InexactProjectedGradient : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : Set E)
    (f : E → ℝ) (L μ : ℝ), 0 < μ → μ ≤ L → Convex ℝ S → IsObjective f L μ →
    ∀ (x : ℕ → E) (δ : ℕ → ℝ), (∀ k, x k ∈ S) →
      (∀ k, ∀ v ∈ S, qval (x k - L⁻¹ • ∇ f (x k)) (x (k + 1)) ≤
        qval (x k - L⁻¹ • ∇ f (x k)) v + δ k) →
    ∀ v ∈ S, ∀ K : ℕ,
      f (x K) - f v ≤ (1 - μ / L) ^ K * (f (x 0) - f v) +
        L * ∑ j ∈ Finset.range K, (1 - μ / L) ^ (K - 1 - j) * δ j

/-- **Proposition 4.3** (accelerated outer loop), for Algorithm 3 (`accSolve`). Under the
hypotheses of `UpperBound`, the output is feasible and `ε`-accurate, the number of gradient
evaluations is at most `1 + ⌈4√κ⌉ ⌈log₂(LD²/(2ε))⌉₊`, and the number of oracle calls is at most
`3 + (1 + 128/(αD)³) (4500 √(κ/(αD)) log(2 + LD²/ε) + 9100 κ^{3/8} (L/(α²ε))^{1/4})`
(`κ^{3/8}` is written `fourth (κ √κ)`). -/
def AcceleratedOuterLoop : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : Set E)
    (f : E → ℝ) (lmo : E → E) (L μ α D ε : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < D → 0 < ε →
    IsObjective f L μ → IsCompact S → IsStronglyConvexSet S α → Metric.diam S = D →
    Hilbert.IsLinearMinimizationOracle S lmo → ∀ xin ∈ S,
    let out := accSolve (fun p => lmo (-p)) (∇ f) xin L μ α D ε
    out.y ∈ S ∧ (∀ z ∈ S, f out.y ≤ f z + ε) ∧
      (out.grads : ℝ) ≤
        1 + (⌈4 * Real.sqrt (L / μ)⌉₊ : ℝ) * ⌈Real.logb 2 (L * D ^ 2 / (2 * ε))⌉₊ ∧
      (out.atoms : ℝ) + out.grads ≤ 3 + (1 + 128 / (α * D) ^ 3) *
        (4500 * Real.sqrt (L / μ / (α * D)) * Real.log (2 + L * D ^ 2 / ε)
          + 9100 * fourth (L / μ * Real.sqrt (L / μ)) * fourth (L / (α ^ 2 * ε)))

/-- **Proposition G.1** (stopping by the duality gap). (a) The projection routine that stops at
the first probe whose duality gap is at most `e²/2` (`certSolve`), which computes no radius,
returns a feasible point with projection error at most `e²/2` after at most
`1 + 256 (1 + D/r) / √(αe)` linear minimizations, for every ball `B(c, r) ⊆ S`.
(b) Algorithm 1 with this routine (`compactSolve`) is feasible and `ε`-accurate with at most
`3 + 2080 (1 + 128/(αD)³) κ (κL/(α²ε))^{1/4}` oracle calls, of which at most
`2 + 2κ log(2 + LD²/ε)` are gradient evaluations. -/
def DualityGapStopping : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : Set E)
    (lmo : E → E) (α D : ℝ), 0 < α → IsCompact S → IsStronglyConvexSet S α →
    Hilbert.IsLinearMinimizationOracle S lmo → Metric.diam S = D →
    (∀ (r e : ℝ) (y c : E), 0 < r → Metric.closedBall c r ⊆ S → 0 < e → e ≤ D →
      let out := certSolve (fun p => lmo (-p)) y c D α e
      out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v + e ^ 2 / 2) ∧
        (out.2 : ℝ) ≤ 1 + 256 * (1 + D / r) * Real.sqrt (α⁻¹ / e)) ∧
    (∀ (f : E → ℝ) (L μ ε : ℝ), 0 < μ → μ ≤ L → 0 < D → 0 < ε → IsObjective f L μ → ∀ xin ∈ S,
      let out := compactSolve (fun p => lmo (-p)) (∇ f) xin L μ α D ε
      out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z + ε) ∧
        (out.atoms : ℝ) + out.grads ≤
          3 + 2080 * (1 + 128 / (α * D) ^ 3) * (L / μ) * fourth (L / μ * L / (α ^ 2 * ε)) ∧
        (out.grads : ℝ) ≤ 2 + 2 * (L / μ) * Real.log (2 + L * D ^ 2 / ε))

/-! ### The lower bound -/

/-- **The hard family** (Section 5.2, Lemmas 5.2 and 5.4). For `0 < αD < 2`, `0 < μ ≤ L` and every
horizon `T`, with `d = 64(T+1)`: every set `K_π = hBody α D T π ⊆ ℝ^d × ℝ × ℝ` of the family is
compact and `α`-strongly convex, has diameter exactly `D`, and is not `β`-strongly convex for any
`β > α`. The common quadratic `f` (`liftObjective`, with gradient `liftGrad`) is differentiable
with an `L`-Lipschitz gradient and is `μ`-strongly convex in first-order form, and neither
constant can be improved. The point `y⋆_π = hStar α D T π` lies in `K_π`, and
`f(y) - f(y⋆_π) ≥ (L/2) ‖x - s u_π‖²` for every `y = (x, t, z) ∈ K_π`; in particular `y⋆_π`
minimizes `f` over `K_π`. -/
def HardFamily : Prop :=
  ∀ (L μ α D : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < α * D → α * D < 2 → ∀ T : ℕ,
    let d := linearProofDimension T
    let f := liftObjective (d := d) L μ (hSM α D T) (hTc L μ α D T)
    let g := liftGrad (d := d) L μ (hSM α D T) (hTc L μ α D T)
    ((∀ y, HasGradientAt f (g y) y) ∧ (∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖) ∧
      (∀ y z, model f g μ y z ≤ f z) ∧
      (∀ L' < L, ¬ ∀ y z, ‖g y - g z‖ ≤ L' * ‖y - z‖) ∧
      (∀ μ' > μ, ¬ ∀ y z, model f g μ' y z ≤ f z)) ∧
    ∀ π : Equiv.Perm (Fin d),
      IsCompact (hBody α D T π) ∧ IsStronglyConvexSet (hBody α D T π) α ∧
      Metric.diam (hBody α D T π) = D ∧
      (∀ β, α < β → ¬ IsStronglyConvexSet (hBody α D T π) β) ∧
      hStar α D T π ∈ hBody α D T π ∧
      ∀ y ∈ hBody α D T π,
        L / 2 * ∑ i, (hor y i - hS α D T * optimizerPoint (hardRho T) (hardTopWeight d)
          (permutedHardWeight d π) i) ^ 2 ≤ f y - f (hStar α D T π)

/-- **Lemma 5.1** (estimation after `T` original queries). For the permuted family of Grimmer and
Liu at horizon `T` (`d = 64(T+1)`, oracle `concreteOracle`) and every randomized procedure with
`T` queries whose estimate is measurable in the seed, the expected half squared error of the
estimate of `u_π` is at least `C²/(768 d²)`, with the average over the seed taken in `[0, ∞]`;
and `C²/(384 d²) ≥ 1/(768 d⁴)`. The estimate may take values anywhere in `ℝ^d`. -/
def Estimation : Prop :=
  (∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν] (T : ℕ)
    (s : U → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ)),
    (∀ π, AEMeasurable (fun u =>
      (s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T) ν) →
    ENNReal.ofReal
        (hardC (linearProofDimension T) ^ 2 / (768 * (linearProofDimension T : ℝ) ^ 2)) ≤
      ∑ π, ENNReal.ofReal ((FinitePMF.uniform _).weight π) *
        ∫⁻ u, ENNReal.ofReal (halfMSE (hardRho T) π
          ((s u).run (concreteOracle (linearProofDimension T) (hardRho T)) π T)) ∂ν) ∧
  ∀ d : ℕ, 2 ≤ d → 1 / (768 * (d : ℝ) ^ 4) ≤ hardC d ^ 2 / (384 * (d : ℝ) ^ 2)

/-- **Lemma 5.3** (one query suffices). Every exact linear minimization oracle `O` of `K_π` that
answers the direction `0` with `0` is given by `liftAnswer`: an explicit function of the direction
`P`, of public data, and of the single answer of the original oracle for the `x`-part of `P`. -/
def OneQuerySuffices : Prop :=
  ∀ (α D : ℝ), 0 < α → 0 < α * D → α * D < 2 → ∀ (T : ℕ)
    (π : Equiv.Perm (Fin (linearProofDimension T)))
    (O : Lifted (linearProofDimension T) → Lifted (linearProofDimension T)),
    Hilbert.IsLinearMinimizationOracle (hBody α D T π) O → O 0 = 0 →
    ∀ P, O P = liftAnswer (hardC (linearProofDimension T)) (hA α D T) (shapeRoot α D T)
      (hEta α D T) (1 / α) P (concreteLMO (linearProofDimension T) π (fun i => hor P i))

/-- **Theorem 3.2** (distributional lower bound). Let `0 < μ ≤ L`, `0 < αD < 2` and `T ≥ 0`, and
let `O π` be an exact linear minimization oracle of `K_π` with `O π 0 = 0`, for every `π`. For
every seed law `ν` and every family `S u` of deterministic adaptive methods whose output after `T`
calls to the oracle `(y, P) ↦ (f(y), ∇f(y), O π P)` is feasible for every instance and seed and
measurable in the seed, the expected error under the uniform permutation and the seed is at least
`c₀ L min{D²/(T+1)², (1 - αD/2)³/(α²(T+1)⁴)}` with `c₀ = lowerConst = 1/(6144·64⁴)`, and some
fixed permutation satisfies the same bound in expectation over the seed alone. -/
def LowerBound : Prop :=
  ∀ (L μ α D : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < α * D → α * D < 2 → ∀ (T : ℕ)
    (O : Equiv.Perm (Fin (linearProofDimension T)) →
      Lifted (linearProofDimension T) → Lifted (linearProofDimension T)),
    (∀ π, Hilbert.IsLinearMinimizationOracle (hBody α D T π) (O π)) → (∀ π, O π 0 = 0) →
    ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
      (S : U → DeterministicAdaptiveStrategy (LQuery (linearProofDimension T))
        (LAnswer (linearProofDimension T)) (Lifted (linearProofDimension T))),
    let f := liftObjective (d := linearProofDimension T) L μ (hSM α D T) (hTc L μ α D T)
    let out := fun u π => (S u).run (liftedOracle L μ (hSM α D T) (hTc L μ α D T) O) π T
    (∀ u π, out u π ∈ hBody α D T π) → (∀ π, Measurable fun u => out u π) →
    lowerRate lowerConst L α D T ≤
        (FinitePMF.uniform _).expect (fun π => ∫ u, (f (out u π) - f (hStar α D T π)) ∂ν) ∧
      ∃ π, lowerRate lowerConst L α D T ≤ ∫ u, (f (out u π) - f (hStar α D T π)) ∂ν

/-- **Proposition C.1** (a lower bound for all horizons). Let `0 < μ ≤ L` and `0 < αD < 2`. The
mixture `P = ∑_j p_j 𝒟_{2^j}`, `p_j = 6/(π²(j+1)²)`, of the uniform distributions `𝒟_T` on the
instances of horizon `T` is a probability measure; every instance in its support has diameter `D`
and largest strong convexity constant `α`; and every randomized method `m` (one seed-indexed
strategy per dimension, feasible and measurable outputs, call budget `m.budget`) with
`m.budget ≤ T`, `T ≥ 1`, has expected error under `P` at least
`3c₀/(8π²(2 + log₂ T)²) · L min{D²/(T+1)², (1 - αD/2)³/(α²(T+1)⁴)}`. -/
def HorizonFreeLowerBound : Prop :=
  ∀ (L μ α D : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < α * D → α * D < 2 →
    IsProbabilityMeasure (horizonMixture hDist) ∧
    (∀ x : HInst, Metric.diam (hBody α D x.1 x.2) = D ∧ IsStronglyConvexSet (hBody α D x.1 x.2) α ∧
      ∀ β, α < β → ¬ IsStronglyConvexSet (hBody α D x.1 x.2) β) ∧
    ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
      (m : LiftMethod L μ α D U) (T : ℕ), 1 ≤ T → m.budget ≤ T →
      ENNReal.ofReal (3 * lowerConst / (8 * Real.pi ^ 2 * (2 + Real.logb 2 T) ^ 2) * L *
          min (D ^ 2 / ((T : ℝ) + 1) ^ 2) ((1 - α * D / 2) ^ 3 / (α ^ 2 * ((T : ℝ) + 1) ^ 4)))
        ≤ ∫⁻ x, liftErr ν m x ∂horizonMixture hDist

/-! ### The oracle complexity -/

/-- The class of instances of equation (7) of the paper, in the vocabulary of the core: the
objective is differentiable with gradient `I.g`, `L`-smooth and `μ`-strongly convex; the set is
compact and `α`-strongly convex with diameter `D`; `I.lmo` is a linear minimization oracle of it;
and the starting point is feasible. `L`, `μ` and `α` are bounds, `D` is the diameter. -/
def IsInstance (L μ α D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  IsObjective I.f L μ ∧ I.g = ∇ I.f ∧ IsCompact I.S ∧ IsStronglyConvexSet I.S α ∧
    Metric.diam I.S = D ∧ Hilbert.IsLinearMinimizationOracle I.S I.lmo ∧ I.xin ∈ I.S

/-- The instances that attain the constants exactly: the gradient is not `L'`-Lipschitz for any
`L' < L`, the objective is not `μ'`-strongly convex for any `μ' > μ`, and the set is not
`β`-strongly convex for any `β > α`. -/
def IsExactInstance (L μ α D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  IsInstance L μ α D I ∧ (∀ L' < L, ¬ ∀ x z, ‖I.g x - I.g z‖ ≤ L' * ‖x - z‖) ∧
    (∀ μ' > μ, ¬ StrongConvexOn Set.univ μ' I.f) ∧ (∀ β, α < β → ¬ IsStronglyConvexSet I.S β)

/-- The same class with `(α, q)`-uniformly convex sets in place of `α`-strongly convex ones. -/
def IsUCInstance (L μ α q D : ℝ) {n : ℕ} (I : Inst n) : Prop :=
  IsObjective I.f L μ ∧ I.g = ∇ I.f ∧ IsCompact I.S ∧ Convex ℝ I.S ∧
    IsUniformlyConvexSet I.S α q ∧ Metric.diam I.S = D ∧
    Hilbert.IsLinearMinimizationOracle I.S I.lmo ∧ I.xin ∈ I.S

/-- **Corollary 3.3** (matching oracle complexity). Let `0 < μ ≤ L`, `0 < αD < 2` and `κ = L/μ`,
and let `V_T` be the horizon-dependent complexity (7): the infimum over randomized (`VTrand`) or
deterministic (`VTdet`) methods with `T` calls of the supremum over all dimensions and instances
of the expected error. With `c_lo = c₀ min{(αD)², (1 - αD/2)³}`,
`c_up = 16·2080⁴ (1 + 128/(αD)³)⁴ κ⁵` and `c_acc = 16·18200⁴ (1 + 128/(αD)³)⁴ κ^{3/2}`:
the four versions of `V_T` (randomized or deterministic methods; all instances or those attaining
the constants exactly) are ordered; `c_lo L/(α²(T+1)⁴) ≤ V_T` for every `T` already for randomized
methods on the exact instances; `V_T ≤ c_up L/(α²(T+1)⁴)` for every `T ≥ 2` and
`V_T ≤ c_acc L/(α²(T+1)⁴)` for every `T ≥ T₀`, for deterministic methods on all instances; and the
minimum number of calls `N_ε = callsFor V ε` for accuracy `ε` satisfies
`(c_lo L/(α²ε))^{1/4} ≤ N_ε + 1`, `N_ε ≤ max{2, ⌈(c_up L/(α²ε))^{1/4}⌉}` and
`N_ε ≤ max{T₀, ⌈(c_acc L/(α²ε))^{1/4}⌉}` for each of these versions `V`. -/
def MatchingComplexity : Prop :=
  ∀ (L μ α D : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < α * D → α * D < 2 →
    let κ := L / μ
    let cLow := lowerConst * min ((α * D) ^ 2) ((1 - α * D / 2) ^ 3)
    let cUp := 16 * 2080 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * κ ^ 5
    let cAcc := 16 * 18200 ^ 4 * (1 + 128 / (α * D) ^ 3) ^ 4 * (κ * Real.sqrt κ)
    let T₀ := ⌈(72000 * (1 + 128 / (α * D) ^ 3) * Real.sqrt (κ / (α * D)) + 3) ^ 2⌉₊
    (∀ T, VTrand (IsExactInstance L μ α D) T ≤ VTrand (IsInstance L μ α D) T ∧
      VTrand (IsInstance L μ α D) T ≤ VTdet (IsInstance L μ α D) T ∧
      VTrand (IsExactInstance L μ α D) T ≤ VTdet (IsExactInstance L μ α D) T ∧
      VTdet (IsExactInstance L μ α D) T ≤ VTdet (IsInstance L μ α D) T) ∧
    (∀ T : ℕ, ENNReal.ofReal (cLow * L / (α ^ 2 * ((T : ℝ) + 1) ^ 4)) ≤
      VTrand (IsExactInstance L μ α D) T) ∧
    (∀ T : ℕ, 2 ≤ T → VTdet (IsInstance L μ α D) T ≤
      ENNReal.ofReal (cUp * L / (α ^ 2 * ((T : ℝ) + 1) ^ 4))) ∧
    (∀ T : ℕ, T₀ ≤ T → VTdet (IsInstance L μ α D) T ≤
      ENNReal.ofReal (cAcc * L / (α ^ 2 * ((T : ℝ) + 1) ^ 4))) ∧
    (∀ V : ℕ → ENNReal, (∀ T, VTrand (IsExactInstance L μ α D) T ≤ V T) →
      (∀ T, V T ≤ VTdet (IsInstance L μ α D) T) → ∀ ε > 0,
        fourth (cLow * L / (α ^ 2 * ε)) ≤ (callsFor V ε : ℝ) + 1 ∧
        callsFor V ε ≤ max 2 ⌈fourth (cUp * L / (α ^ 2 * ε))⌉₊ ∧
        callsFor V ε ≤ max T₀ ⌈fourth (cAcc * L / (α ^ 2 * ε))⌉₊)

/-! ### Fully-corrective Frank–Wolfe -/

/-- **Theorem 6.1** (lower bound for exact fully-corrective Frank–Wolfe). For every `T ≥ 1` there
are a set `S ⊆ ℝ^{T+1}` that is compact with nonempty interior and diameter `32`, is
`1/128`-strongly convex and not `β`-strongly convex for any `β > 1/128`, and contains `0`, and an
exposed point `x₀ ∈ S`, such that exact fully-corrective Frank–Wolfe runs for `f(x) = ‖x‖²/2` from
`x₀` exist and every such run has `f(x_k) - f⋆ = f(x_k) = (2T - k)/(2T³)` for `k ≤ T`. In
particular no constant `C` bounds the error after `T` atom additions by `C/T⁴` on the class of
compact `1/128`-strongly convex sets of diameter `32`. -/
def FullyCorrectiveLowerBound : Prop :=
  (∀ T : ℕ, 1 ≤ T →
    ∃ (S : Set (EuclideanSpace ℝ (Fin (T + 1)))) (x₀ n₀ : EuclideanSpace ℝ (Fin (T + 1))),
      IsCompact S ∧ (interior S).Nonempty ∧ Metric.diam S = 32 ∧
      IsStronglyConvexSet S (1 / 128) ∧ (∀ β, 1 / 128 < β → ¬ IsStronglyConvexSet S β) ∧
      (0 : EuclideanSpace ℝ (Fin (T + 1))) ∈ S ∧
      x₀ ∈ S ∧ (∀ z ∈ S, z ≠ x₀ → ⟪n₀, x₀⟫_ℝ < ⟪n₀, z⟫_ℝ) ∧
      (∃ x A, IsExactFCFWRun S (fun y => ‖y‖ ^ 2 / 2) id x A ∧ x 0 = x₀) ∧
      ∀ x A, IsExactFCFWRun S (fun y => ‖y‖ ^ 2 / 2) id x A → x 0 = x₀ →
        ∀ k ≤ T, ‖x k‖ ^ 2 / 2 = (2 * T - k : ℝ) / (2 * T ^ 3)) ∧
  ¬ ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ S : Set (EuclideanSpace ℝ (Fin (T + 1))),
    IsCompact S → Metric.diam S = 32 → IsStronglyConvexSet S (1 / 128) →
    ∀ x A, IsExactFCFWRun S (fun y => ‖y‖ ^ 2 / 2) id x A → x 0 ∈ S →
      ∀ z ∈ S, ‖x T‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 ≤ C / T ^ 4

/-! ### Uniformly convex sets -/

/-- **Theorem 3.4 (i)** (upper bound for uniformly convex sets), for Algorithm 1 with the radius
and the stage constants of Appendix H.1 (`ucSlidingSolve`). Let `q ≥ 2`, let `S` be compact,
convex and `(α, q)`-uniformly convex with diameter `D`, `f` an objective with constants
`0 < μ ≤ L`, and `κ = L/μ`. For every `ε > 0` the output is feasible and `ε`-accurate after at most
`7 + 4κ log(2 + LD²/ε) + C κ (κLD²/ε)^{(q-1)/(q+2)}` oracle calls, of which at most
`3 + 2κ log(2 + LD²/ε)` are gradient evaluations. The constant `C = ucUpperK q α D` depends on `α`
and `D` only through `αD^{q-1}`. -/
def UCUpperBound : Prop :=
  (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : Set E)
    (f : E → ℝ) (lmo : E → E) (L μ α q D ε : ℝ), 0 < μ → μ ≤ L → 0 < α → 2 ≤ q → 0 < D →
    0 < ε → IsObjective f L μ → IsCompact S → Convex ℝ S → IsUniformlyConvexSet S α q →
    Metric.diam S = D → Hilbert.IsLinearMinimizationOracle S lmo → ∀ xin ∈ S,
    let out := ucSlidingSolve (fun p => lmo (-p)) (∇ f) xin L μ α q D ε
    out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z + ε) ∧
      (out.atoms : ℝ) + out.grads ≤ 7 + 4 * (L / μ) * Real.log (2 + L * D ^ 2 / ε) +
        ucUpperK q α D * (L / μ) * (L / μ * (L * D ^ 2 / ε)) ^ ((q - 1) / (q + 2)) ∧
      (out.grads : ℝ) ≤ 3 + 2 * (L / μ) * Real.log (2 + L * D ^ 2 / ε)) ∧
  ∀ q α D : ℝ, 0 < α → 2 ≤ q → 0 < D → ucUpperK q α D = ucUpperK q (α * D ^ (q - 1)) 1

/-- **Theorem 3.4 (ii)** (lower bound for uniformly convex sets). Let `q ≥ 2`, `0 < μ ≤ L` and
`2^q α D^{q-1} ≤ 1`, and let `T ≥ 0` and `d = 128(T+1)`. Every set `K̄_π = tightBody α q D T π`
of the modified family is compact, convex and `(α, q)`-uniformly convex with diameter exactly `D`;
the common quadratic `f` is `L`-smooth and `μ`-strongly convex in the sense of `HardFamily`, and
`tightStar α q D T π` minimizes it over `K̄_π`. For exact linear minimization oracles `O π` of
`K̄_π` with `O π 0 = 0` and every randomized method whose output after `T` calls is feasible and
measurable in the seed, the expected error is at least
`(L/36864) min{D²/(768 d), (2^{2q+4} 192^{q-2} α² d^{q+2})^{-1/(q-1)}}`, and some fixed member of
the family satisfies the same bound in expectation over the seed alone. -/
def UCLowerBound : Prop :=
  ∀ (L μ α q D : ℝ), 0 < μ → μ ≤ L → 0 < α → 2 ≤ q → 0 < D → 2 ^ q * α * D ^ (q - 1) ≤ 1 →
    ∀ T : ℕ,
    let d := tightDim T
    let f := liftObjective (d := d) L μ (tightSM α q D T) (tightTc L μ α q D T)
    let g := liftGrad (d := d) L μ (tightSM α q D T) (tightTc L μ α q D T)
    let rate := L / 36864 * min (D ^ 2 / (768 * (128 * ((T : ℝ) + 1))))
      (((2 : ℝ) ^ (2 * q + 4) * (192 : ℝ) ^ (q - 2) * α ^ 2 * (128 * ((T : ℝ) + 1)) ^ (q + 2))
        ^ (-1 / (q - 1)))
    ((∀ y, HasGradientAt f (g y) y) ∧ (∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖) ∧
      (∀ y z, model f g μ y z ≤ f z)) ∧
    (∀ π : Equiv.Perm (Fin d), IsCompact (tightBody α q D T π) ∧ Convex ℝ (tightBody α q D T π) ∧
      IsUniformlyConvexSet (tightBody α q D T π) α q ∧ Metric.diam (tightBody α q D T π) = D ∧
      tightStar α q D T π ∈ tightBody α q D T π ∧
      ∀ y ∈ tightBody α q D T π, f (tightStar α q D T π) ≤ f y) ∧
    ∀ (O : Equiv.Perm (Fin d) → Lifted d → Lifted d),
      (∀ π, Hilbert.IsLinearMinimizationOracle (tightBody α q D T π) (O π)) → (∀ π, O π 0 = 0) →
      ∀ {U : Type} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (S : U → DeterministicAdaptiveStrategy (LQuery d) (LAnswer d) (Lifted d)),
      let out := fun u π =>
        (S u).run (liftedOracle L μ (tightSM α q D T) (tightTc L μ α q D T) O) π T
      (∀ u π, out u π ∈ tightBody α q D T π) → (∀ π, Measurable fun u => out u π) →
      rate ≤ (FinitePMF.uniform _).expect
          (fun π => ∫ u, (f (out u π) - f (tightStar α q D T π)) ∂ν) ∧
        ∃ π, rate ≤ ∫ u, (f (out u π) - f (tightStar α q D T π)) ∂ν

/-- **Corollary 3.5** (oracle complexity on uniformly convex sets). Let `q ≥ 2`, `0 < μ ≤ L`,
`2^q α D^{q-1} ≤ 1`, `κ = L/μ`, `p = (q+2)/(q-1)` and `β = αD^{q-1}`, and let `V_T^{(q)}` be the
complexity (7) for the class of compact convex `(α, q)`-uniformly convex sets of diameter `D`.
With `c_lo = ucLowConst q β > 0` and `c_up = ucUpConst q κ β`, which depend only on `q`, `κ` and
`β`: randomized and deterministic complexity are ordered;
`c_lo L α^{-2/(q-1)} (T+1)^{-p} ≤ V_T^{(q)}` for every `T`, for randomized methods;
`V_T^{(q)} ≤ c_up L α^{-2/(q-1)} (T+1)^{-p}` for every `T ≥ 2`, for deterministic methods; and the
minimum number of calls for accuracy `ε` satisfies
`(c_lo L α^{-2/(q-1)}/ε)^{1/p} ≤ N_ε + 1` and `N_ε ≤ max{2, ⌈(c_up L α^{-2/(q-1)}/ε)^{1/p}⌉}`. -/
def UCMatchingComplexity : Prop :=
  ∀ (L μ α q D : ℝ), 0 < μ → μ ≤ L → 0 < α → 2 ≤ q → 0 < D → 2 ^ q * α * D ^ (q - 1) ≤ 1 →
    let κ := L / μ
    let p := (q + 2) / (q - 1)
    let cLow := ucLowConst q (α * D ^ (q - 1))
    let cUp := ucUpConst q κ (α * D ^ (q - 1))
    0 < cLow ∧
    (∀ T, VTrand (IsUCInstance L μ α q D) T ≤ VTdet (IsUCInstance L μ α q D) T) ∧
    (∀ T : ℕ, ENNReal.ofReal (cLow * L * α ^ (-2 / (q - 1)) / ((T : ℝ) + 1) ^ p) ≤
      VTrand (IsUCInstance L μ α q D) T) ∧
    (∀ T : ℕ, 2 ≤ T → VTdet (IsUCInstance L μ α q D) T ≤
      ENNReal.ofReal (cUp * L * α ^ (-2 / (q - 1)) / ((T : ℝ) + 1) ^ p)) ∧
    (∀ V : ℕ → ENNReal, (∀ T, VTrand (IsUCInstance L μ α q D) T ≤ V T) →
      (∀ T, V T ≤ VTdet (IsUCInstance L μ α q D) T) → ∀ ε > 0,
        (cLow * L * α ^ (-2 / (q - 1)) / ε) ^ (1 / p) ≤ (callsFor V ε : ℝ) + 1 ∧
        callsFor V ε ≤ max 2 ⌈(cUp * L * α ^ (-2 / (q - 1)) / ε) ^ (1 / p)⌉₊)

/-- **Corollary H.11** (strongly convex sets with small `αD`). Let `0 < μ ≤ L` and `αD ≤ 1/2`,
and let `T ≥ 0` and `d = 128(T+1)`. The complexity (7) of the class of `α`-strongly convex sets of
diameter `D` satisfies `V_T ≥ (L/36864) min{D²/(768 d), 1/(64 α² d⁴)}`, already for randomized
methods; the instances are the members of the modified family for `q = 2`, which are
`α`-strongly convex. -/
def SmallCurvatureLowerBound : Prop :=
  ∀ (L μ α D : ℝ), 0 < μ → μ ≤ L → 0 < α → 0 < D → α * D ≤ 1 / 2 → ∀ T : ℕ,
    (∀ π, IsStronglyConvexSet (tightBody (α / 2) 2 D T π) α) ∧
    ENNReal.ofReal (L / 36864 * min (D ^ 2 / (768 * (128 * ((T : ℝ) + 1))))
        (1 / (64 * α ^ 2 * (128 * ((T : ℝ) + 1)) ^ 4))) ≤ VTrand (IsInstance L μ α D) T

end Lemmata.LinearOracleStronglyConvex
