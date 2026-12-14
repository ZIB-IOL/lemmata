module

public import Lemmata.RiemannianOptimism.Proof.Unconstrained
public import Lemmata.RiemannianOptimism.Statement

@[expose] public section

/-!
# Implementing the updates with the composite method

The proximal problem of a point `x` for a convex and `L`-smooth function `h` is the
minimization of `h + d(·, x)² / (2η)`, which for an upper curvature bound `κ ≤ 0` is strongly
convex with modulus `1/η`. The composite method treats `h` as the smooth part. Its first step
from `x` reaches a value within `(L/2) d(x, q)²` of the minimum, where `q` is the proximal
point, and every further step contracts. So a number of steps that is logarithmic in the
required precision implements an update of RIOD and of RIODA.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open Lemmata.RiemannianGD (IsCompositeStep)
open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-! ### The composite method -/

/-- **Corollary 23, the warm start.** After a step of the composite method from `x`, the value
of `F = f + g` exceeds its value at any `z ∈ X` by at most `(L/2) d(x, z)²`. -/
theorem composite_warm_start_aux {X : Set M} {f g : M → ℝ} {gf : ∀ x, T x} {L : ℝ}
    (hc : GConvexOn X f gf) (hs : GSmoothOn X f gf L) {x x' : M} (hx : x ∈ X)
    (hstep : IsCompositeStep X gf g L x x') {z : M} (hz : z ∈ X) :
    f x' + g x' - (f z + g z) ≤ L / 2 * dist x z ^ 2 := by
  have h1 := hs x hx x' hstep.1
  have h2 := hstep.2 z hz
  have h3 := hc x hx z hz
  linarith

/-- **Corollary 24.** If `F = f + g` is strongly convex with modulus `μ` and `xs` minimizes it
over `X`, a step of the composite method satisfies `μ d(x', xs)² ≤ L d(x, xs)²`. -/
theorem composite_nonexpansive_aux {X : Set M} (hX : GConvexSet X) {f g : M → ℝ}
    {gf : ∀ x, T x} {L μ : ℝ} (hc : GConvexOn X f gf) (hs : GSmoothOn X f gf L)
    (hF : StronglyGeodesicallyConvexOn X (fun y => f y + g y) μ) {xs : M} (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs + g xs ≤ f y + g y) {x x' : M} (hx : x ∈ X)
    (hstep : IsCompositeStep X gf g L x x') : μ * dist x' xs ^ 2 ≤ L * dist x xs ^ 2 := by
  have h1 := composite_warm_start_aux hc hs hx hstep hxs
  have h2 : f xs + g xs + μ / 2 * dist xs x' ^ 2 ≤ f x' + g x' :=
    hF.add_le_of_isMinOn hX hxs hmin hstep.1
  rw [dist_comm xs x'] at h2
  linarith

/-! ### The proximal problem -/

/-- For an upper curvature bound `κ ≤ 0`, the function of the proximal problem of a
geodesically convex function is strongly convex with modulus `1/η`. -/
theorem prox_stronglyGeodesicallyConvexOn {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} {h : M → ℝ} (hh : GeodesicallyConvexOn X h) {η : ℝ} (hη : 0 < η) (x : M) :
    StronglyGeodesicallyConvexOn X (fun w => h w + dist w x ^ 2 / (2 * η)) (1 / η) := by
  intro a ha b hb t ht
  have h1 := hh a ha b hb t ht
  have h2 := hLow.sq_dist_geodesic_le hκ a b x ht
  rw [dist_comm x (geodesic a b t), dist_comm x a, dist_comm x b] at h2
  have h3 : dist (geodesic a b t) x ^ 2 / (2 * η) ≤
      ((1 - t) * dist a x ^ 2 + t * dist b x ^ 2 - t * (1 - t) * dist a b ^ 2) / (2 * η) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have e : ((1 - t) * dist a x ^ 2 + t * dist b x ^ 2 - t * (1 - t) * dist a b ^ 2) / (2 * η) =
      (1 - t) * (dist a x ^ 2 / (2 * η)) + t * (dist b x ^ 2 / (2 * η)) -
        1 / η / 2 * (t * (1 - t)) * dist a b ^ 2 := by
    field_simp
  rw [e] at h3
  change h (geodesic a b t) + dist (geodesic a b t) x ^ 2 / (2 * η) ≤
    (1 - t) * (h a + dist a x ^ 2 / (2 * η)) + t * (h b + dist b x ^ 2 / (2 * η)) -
      1 / η / 2 * (t * (1 - t)) * dist a b ^ 2
  linarith

/-- The arithmetic of the gradient criterion. -/
theorem gradient_criterion_real {η ε A Q P gap G2 : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (h1 : gap ≤ η / 2 * G2) (h2 : P / (2 * η) ≤ gap) (h3 : G2 ≤ ε * A / (η + 2 * η ^ 2 * ε))
    (h4 : A ≤ 2 * Q + 2 * P) : gap ≤ ε * Q := by
  have hd : 0 < 1 + 2 * (η * ε) := by positivity
  have e1 : η / 2 * (ε * A / (η + 2 * η ^ 2 * ε)) = ε * A / (2 * (1 + 2 * (η * ε))) := by
    field_simp
  have h5 : gap ≤ ε * A / (2 * (1 + 2 * (η * ε))) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ η / 2)
    rw [e1] at this
    linarith
  have h6 : P ≤ 2 * η * gap := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  rw [le_div_iff₀ (by positivity)] at h5
  -- `A ≤ 2 (1 + 2 η ε) Q`
  have h7 : A ≤ 2 * (1 + 2 * (η * ε)) * Q := by
    have h8 : P * (1 + 2 * (η * ε)) ≤ η * ε * A := by
      have := mul_le_mul_of_nonneg_left h5 hη.le
      nlinarith
    nlinarith
  have h9 : gap * (2 * (1 + 2 * (η * ε))) ≤ ε * Q * (2 * (1 + 2 * (η * ε))) := by
    have := mul_le_mul_of_nonneg_left h7 hε
    nlinarith
  exact le_of_mul_le_mul_right h9 (by positivity)

/-- **A criterion with the gradient.** Let `q` be the proximal point of `x` over `X` for a
convex function `h` with the gradient `gh`, for an upper curvature bound `κmax ≤ 0`. If `a ∈ X`
and the gradient `gh a - η⁻¹ • logMap a x` of the proximal problem at `a` satisfies
`‖gh a - η⁻¹ • logMap a x‖² ≤ ε d(x, a)² / (η + 2 η² ε)`, then `a` satisfies the criterion of
an update with the precision `ε`. -/
theorem prox_gradient_criterion_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hLow : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ}
    {gh : ∀ x, T x} {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (hc : GConvexOn X h gh) {x q a : M}
    (hq : IsProximalPoint X h η x q) (ha : a ∈ X)
    (hg : ‖gh a - η⁻¹ • logMap a x‖ ^ 2 ≤ ε * dist x a ^ 2 / (η + 2 * η ^ 2 * ε)) :
    h a + dist a x ^ 2 / (2 * η) ≤ h q + dist q x ^ 2 / (2 * η) + ε * dist x q ^ 2 := by
  -- strong convexity of the proximal problem, at `a` towards `q`
  have h1 := hc a ha q hq.1
  have h2 := hLow.of_nonpos hκ a q x
  have h3 := real_inner_le_norm (gh a - η⁻¹ • logMap a x) (-logMap a q)
  rw [norm_neg, norm_logMap, inner_neg_right, inner_sub_left, real_inner_smul_left] at h3
  have hinv : η⁻¹ = 1 / η := (one_div η).symm
  have hc0 : 0 < 1 / (2 * η) := by positivity
  have h4 : 1 / (2 * η) * (dist a q ^ 2 + dist a x ^ 2 - dist q x ^ 2) ≤
      1 / (2 * η) * (2 * ⟪logMap a q, logMap a x⟫) := mul_le_mul_of_nonneg_left h2 hc0.le
  have h5 : ‖gh a - η⁻¹ • logMap a x‖ * dist a q ≤
      η / 2 * ‖gh a - η⁻¹ • logMap a x‖ ^ 2 + 1 / (2 * η) * dist a q ^ 2 := by
    have h6 : 0 ≤ (η * ‖gh a - η⁻¹ • logMap a x‖ - dist a q) ^ 2 := sq_nonneg _
    have h7 : η / 2 * ‖gh a - η⁻¹ • logMap a x‖ ^ 2 + 1 / (2 * η) * dist a q ^ 2 -
        ‖gh a - η⁻¹ • logMap a x‖ * dist a q =
        1 / (2 * η) * (η * ‖gh a - η⁻¹ • logMap a x‖ - dist a q) ^ 2 := by
      field_simp
      ring
    have h8 := mul_nonneg hc0.le h6
    linarith
  have hgap : h a + dist a x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) ≤
      η / 2 * ‖gh a - η⁻¹ • logMap a x‖ ^ 2 := by
    have e1 : 1 / (2 * η) * (2 * ⟪logMap a q, logMap a x⟫) =
        η⁻¹ * ⟪logMap a x, logMap a q⟫ := by
      rw [real_inner_comm, hinv]
      field_simp
    have e2 : 1 / (2 * η) * (dist a q ^ 2 + dist a x ^ 2 - dist q x ^ 2) =
        1 / (2 * η) * dist a q ^ 2 + dist a x ^ 2 / (2 * η) - dist q x ^ 2 / (2 * η) := by
      field_simp
    rw [e1, e2] at h4
    linarith
  -- growth of the proximal problem at `q`
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX
    (geodesicallyConvexOn_iff.mp (hc.geodesicallyConvexOn hX)) hη hq
  have hgrow := hLow.prox_add_le_of_nonpos hκ hη hsub ha
  have hP : dist a q ^ 2 / (2 * η) ≤
      h a + dist a x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) := by
    rw [dist_comm a q]
    linarith
  have hA : dist x a ^ 2 ≤ 2 * dist x q ^ 2 + 2 * dist a q ^ 2 := by
    have t := dist_triangle x q a
    rw [dist_comm q a] at t
    nlinarith [pow_le_pow_left₀ (dist_nonneg (x := x) (y := a)) t 2,
      sq_nonneg (dist x q - dist a q)]
  have := gradient_criterion_real hη hε hgap hP hg hA
  linarith

section Run

variable {X : Set M} {h : M → ℝ} {gh : ∀ x, T x} {L η : ℝ} {x q : M} {y : ℕ → M}

/-- The points of a run of the composite method lie in the set. -/
theorem IsCompositeProxRun.mem (hx : x ∈ X) (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    y s ∈ X := by
  cases s with
  | zero =>
    rw [hrun.1]
    exact hx
  | succ s => exact (hrun.2 s).1

/-- **The distance to the proximal point contracts**: `d(y s, q)² ≤ (L η)ˢ d(x, q)²`. -/
theorem composite_prox_dist_le {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 ≤ L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    dist (y s) q ^ 2 ≤ (L * η) ^ s * dist x q ^ 2 := by
  have hF := prox_stronglyGeodesicallyConvexOn hLow hκ (hc.geodesicallyConvexOn hX) hη x
  induction s with
  | zero =>
    rw [hrun.1, pow_zero, one_mul]
  | succ s ih =>
    have h1 := composite_nonexpansive_aux (g := fun w => dist w x ^ 2 / (2 * η)) hX hc hs hF
      hq.1 hq.2 (hrun.mem hx s) (hrun.2 s)
    have h2 : dist (y (s + 1)) q ^ 2 ≤ L * η * dist (y s) q ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left h1 hη.le
      have e : η * (1 / η * dist (y (s + 1)) q ^ 2) = dist (y (s + 1)) q ^ 2 := by
        field_simp
      rw [e] at h3
      linarith
    calc dist (y (s + 1)) q ^ 2 ≤ L * η * dist (y s) q ^ 2 := h2
      _ ≤ L * η * ((L * η) ^ s * dist x q ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (L * η) ^ (s + 1) * dist x q ^ 2 := by
          rw [pow_succ]
          ring

/-- **The value of the proximal problem, first rate**: after `s + 1` steps it exceeds the
minimum by at most `(L/2) (L η)ˢ d(x, q)²`. -/
theorem composite_prox_value_le {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 ≤ L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    h (y (s + 1)) + dist (y (s + 1)) x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) ≤
      L / 2 * (L * η) ^ s * dist x q ^ 2 := by
  have h1 := composite_warm_start_aux (g := fun w => dist w x ^ 2 / (2 * η)) hc hs
    (hrun.mem hx s) (hrun.2 s) hq.1
  have h2 := composite_prox_dist_le hLow hκ hX hη hc hs hL hx hq hrun s
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ L / 2)
  beta_reduce at h1
  linarith

/-- **The value of the proximal problem, second rate** (display (39) of the paper): after
`s + 1` steps it exceeds the minimum by at most
`(L/2) (1 - min {1/(4 L η), 1/2})ˢ d(x, q)²`. -/
theorem composite_prox_value_le_rate {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 < L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    h (y (s + 1)) + dist (y (s + 1)) x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) ≤
      L / 2 * (1 - min (1 / (4 * L * η)) (1 / 2)) ^ s * dist x q ^ 2 := by
  have hF := prox_stronglyGeodesicallyConvexOn hLow hκ (hc.geodesicallyConvexOn hX) hη x
  have h1 := (RiemannianGD.composite_rate X h (fun w => dist w x ^ 2 / (2 * η)) gh L (1 / η) q
    (fun t => y (t + 1)) hX hc hs hL hF (by positivity) hq.1 hq.2 (hrun.mem hx 1)
    (fun t => hrun.2 (t + 1)) s).2.1
  have h2 := composite_warm_start_aux (g := fun w => dist w x ^ 2 / (2 * η)) hc hs
    (hrun.mem hx 0) (hrun.2 0) hq.1
  rw [hrun.1] at h2
  have e : 1 / η / (4 * L) = 1 / (4 * L * η) := by
    field_simp
  rw [e] at h1
  have hq0 : 0 ≤ (1 - min (1 / (4 * L * η)) (1 / 2)) ^ s := by
    have := min_le_right (1 / (4 * L * η)) (1 / 2 : ℝ)
    exact pow_nonneg (by linarith) s
  have h3 := mul_le_mul_of_nonneg_left h2 hq0
  linarith

/-- **The composite method for a proximal problem**: the points lie in the set, the distance
to the proximal point contracts, and the value converges at the better of the two rates. -/
theorem composite_prox_rate_aux {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 < L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    y s ∈ X ∧ dist (y s) q ^ 2 ≤ (L * η) ^ s * dist x q ^ 2 ∧
      h (y (s + 1)) + dist (y (s + 1)) x ^ 2 / (2 * η) - (h q + dist q x ^ 2 / (2 * η)) ≤
        L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ s) ((L * η) ^ s) * dist x q ^ 2 := by
  refine ⟨hrun.mem hx s, composite_prox_dist_le hLow hκ hX hη hc hs hL.le hx hq hrun s, ?_⟩
  rcases min_choice ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ s) ((L * η) ^ s) with hm | hm
  · rw [hm]
    exact composite_prox_value_le_rate hLow hκ hX hη hc hs hL hx hq hrun s
  · rw [hm]
    exact composite_prox_value_le hLow hκ hX hη hc hs hL.le hx hq hrun s

/-- **The composite method implements the criterion of an update**, in terms of the first
rate. -/
theorem composite_prox_criterion_pow {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 ≤ L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) {ε : ℝ} {τ : ℕ}
    (hτ : L / 2 * (L * η) ^ τ ≤ ε) :
    y (τ + 1) ∈ X ∧ h (y (τ + 1)) + dist (y (τ + 1)) x ^ 2 / (2 * η) ≤
      h q + dist q x ^ 2 / (2 * η) + ε * dist x q ^ 2 := by
  refine ⟨hrun.mem hx (τ + 1), ?_⟩
  have h1 := composite_prox_value_le hLow hκ hX hη hc hs hL hx hq hrun τ
  have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg (dist x q))
  linarith

/-- **The composite method implements the criterion of an update**, in terms of the better of
the two rates. -/
theorem composite_prox_criterion {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    (hX : GConvexSet X) (hη : 0 < η) (hc : GConvexOn X h gh) (hs : GSmoothOn X h gh L)
    (hL : 0 < L) (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hrun : IsCompositeProxRun X gh L η x y) {ε : ℝ} {τ : ℕ}
    (hτ : L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ τ) ((L * η) ^ τ) ≤ ε) :
    y (τ + 1) ∈ X ∧ h (y (τ + 1)) + dist (y (τ + 1)) x ^ 2 / (2 * η) ≤
      h q + dist q x ^ 2 / (2 * η) + ε * dist x q ^ 2 := by
  rcases min_choice ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ τ) ((L * η) ^ τ) with hm | hm
  · rw [hm] at hτ
    refine ⟨hrun.mem hx (τ + 1), ?_⟩
    have h1 := composite_prox_value_le_rate hLow hκ hX hη hc hs hL hx hq hrun τ
    have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg (dist x q))
    linarith
  · rw [hm] at hτ
    exact composite_prox_criterion_pow hLow hκ hX hη hc hs hL.le hx hq hrun hτ

/-- **The points of a run and a minimizer of a nearby function.** In the situation of
`prox_near_minimizer_aux`, with `η L ≤ 1`, every point of a run of the composite method for the
proximal problem satisfies `d(y s, xs) ≤ 2 d(x, xs) + 3 η δ`. -/
theorem composite_prox_near {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hLow : CosineLower M κmax) (hκ : κmax ≤ 0) (hX : GConvexSet X) {hs : M → ℝ}
    {gs : ∀ x, T x} {δ : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hηL : η * L ≤ 1)
    (hhc : GConvexOn X h gh) (hhs : GSmoothOn X h gh L) (hc : GConvexOn X hs gs) {xs : M}
    (hx : x ∈ X) (hxs : xs ∈ X) (hmin : ∀ z ∈ X, hs xs ≤ hs z)
    (hq : IsProximalPoint X h η x q) (hδ : ‖gh q - gs q‖ ≤ δ)
    (hrun : IsCompositeProxRun X gh L η x y) (s : ℕ) :
    dist (y s) xs ≤ 2 * dist x xs + 3 * (η * δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have k := prox_near_minimizer_aux hU hLow hκ hX hη hhs hc hxs hmin hq hδ
  obtain ⟨q1, q2⟩ := sq_add_sq_le_real (D := dist q xs) (d := dist q x) (a := dist x xs)
    (e := η * δ) dist_nonneg (by positivity) (by linarith)
  have q3 : dist q x ≤ dist x xs + η * δ := by
    have h0 : 0 ≤ dist x xs + η * δ := by positivity
    by_contra hcon
    rw [not_le] at hcon
    have h1 := pow_lt_pow_left₀ hcon h0 two_ne_zero
    nlinarith [mul_nonneg (dist_nonneg (x := x) (y := xs)) (mul_nonneg hη.le hδ0)]
  have d1 := composite_prox_dist_le hLow hκ hX hη hhc hhs hL hx hq hrun s
  have d2 : dist (y s) q ≤ dist x q := by
    have h1 : (L * η) ^ s ≤ 1 := pow_le_one₀ (by positivity) (by linarith [mul_comm η L])
    have h2 : dist (y s) q ^ 2 ≤ dist x q ^ 2 :=
      d1.trans (mul_le_of_le_one_left (sq_nonneg _) h1)
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h2
  have t := dist_triangle (y s) q xs
  rw [dist_comm x q] at d2
  linarith

end Run

/-! ### RIOD -/

/-- **The composite method implements a step of RIOD.** -/
theorem riod_step_composite_aux {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0) {X : Set M}
    (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x} {L η ε : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hℓc : GConvexOn X ℓ g) (hℓs : GSmoothOn X ℓ g L) (hhc : GConvexOn X h gh)
    (hhs : GSmoothOn X h gh L) {x q p : M} (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hp : IsProximalPoint X ℓ η x p) {y y' : ℕ → M} (hy : IsCompositeProxRun X gh L η x y)
    (hy' : IsCompositeProxRun X g L η x y') {τ τ' : ℕ}
    (hτ : L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ τ) ((L * η) ^ τ) ≤ ε)
    (hτ' : L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ τ') ((L * η) ^ τ') ≤ ε) :
    IsRIODStep X ℓ h η ε x q p (y (τ + 1)) (y' (τ' + 1)) := by
  obtain ⟨a1, a2⟩ := composite_prox_criterion hLow hκ hX hη hhc hhs hL hx hq hy hτ
  obtain ⟨b1, b2⟩ := composite_prox_criterion hLow hκ hX hη hℓc hℓs hL hx hp hy' hτ'
  exact ⟨hq, hp, a1, b1, a2, b2⟩

/-- `B (1 - θ)^τ ≤ ε` as soon as `log (B / ε) ≤ θ τ`, for `θ ≤ 1`. -/
theorem mul_one_sub_pow_le {θ B ε : ℝ} (hθ1 : θ ≤ 1) (hB : 0 < B) (hε : 0 < ε) {τ : ℕ}
    (hτ : Real.log (B / ε) ≤ θ * τ) : B * (1 - θ) ^ τ ≤ ε := by
  have h1 : (1 - θ) ^ τ ≤ Real.exp (-(θ * τ)) := by
    have h2 : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    have h3 := pow_le_pow_left₀ (by linarith) h2 τ
    rw [← Real.exp_nat_mul] at h3
    have e : (τ : ℝ) * -θ = -(θ * τ) := by ring
    rwa [e] at h3
  have h4 : B / ε ≤ Real.exp (θ * τ) := by
    calc B / ε = Real.exp (Real.log (B / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hτ
  have h5 : Real.exp (-(θ * τ)) * (B / ε) ≤ 1 := by
    calc Real.exp (-(θ * τ)) * (B / ε) ≤ Real.exp (-(θ * τ)) * Real.exp (θ * τ) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h6 : (1 - θ) ^ τ * (B / ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h5
  have h7 : B * (1 - θ) ^ τ = (1 - θ) ^ τ * (B / ε) * ε := by
    field_simp
  rw [h7]
  exact mul_le_of_le_one_left hε.le h6

/-- **Corollary 2, the composite method.** For `ε > 0`, the points after `τ + 1` and `τ' + 1`
steps of the composite method for the two proximal problems are a step of RIOD with the
precision `ε`, as soon as `min {1/(4 L η), 1/2} · τ ≥ log (L / (2 ε))` and the same for `τ'`. -/
theorem riod_implement_aux {κ : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0) {X : Set M}
    (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ x, T x} {L η ε : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hℓc : GConvexOn X ℓ g) (hℓs : GSmoothOn X ℓ g L) (hhc : GConvexOn X h gh)
    (hhs : GSmoothOn X h gh L) {x q p : M} (hx : x ∈ X) (hq : IsProximalPoint X h η x q)
    (hp : IsProximalPoint X ℓ η x p) {y y' : ℕ → M} (hy : IsCompositeProxRun X gh L η x y)
    (hy' : IsCompositeProxRun X g L η x y') (hε : 0 < ε) {τ τ' : ℕ}
    (hτ : Real.log (L / (2 * ε)) ≤ min (1 / (4 * L * η)) (1 / 2) * τ)
    (hτ' : Real.log (L / (2 * ε)) ≤ min (1 / (4 * L * η)) (1 / 2) * τ') :
    IsRIODStep X ℓ h η ε x q p (y (τ + 1)) (y' (τ' + 1)) := by
  have key : ∀ n : ℕ, Real.log (L / (2 * ε)) ≤ min (1 / (4 * L * η)) (1 / 2) * n →
      L / 2 * min ((1 - min (1 / (4 * L * η)) (1 / 2)) ^ n) ((L * η) ^ n) ≤ ε := by
    intro n hn
    have e : L / (2 * ε) = L / 2 / ε := by
      field_simp
    rw [e] at hn
    have h1 := mul_one_sub_pow_le ((min_le_right (1 / (4 * L * η)) (1 / 2 : ℝ)).trans
      (by norm_num)) (by positivity : (0 : ℝ) < L / 2) hε hn
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans h1
  exact riod_step_composite_aux hLow hκ hX hL hη hℓc hℓs hhc hhs hx hq hp hy hy' (key τ hτ)
    (key τ' hτ')

/-! ### RIODA -/

/-- **The composite method implements a step of RIODA.** With `η = 1 / (4 L)`, `τ + 1` steps
of the composite method reach the precision `ε` as soon as `(L/2) 4⁻ᵗ ≤ ε`. -/
theorem rioda_step_composite_aux {κ : ℝ} (hLM : CosineLower M κ) (hLN : CosineLower N κ)
    (hκ : κ ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L ε : ℝ} (hL : 0 < L)
    (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x : M} {y : N} {qx px : M} {qy py : N} (hx : x ∈ X)
    (hy : y ∈ Y) {ya yx : ℕ → M} {yb yy : ℕ → N} {τ : ℕ}
    (hround : IsCompositeRIODARound X Y f gx gy L τ x y qx px qy py ya yx yb yy)
    (hτ : L / 2 * (1 / 4) ^ τ ≤ ε) :
    IsRIODAStep X Y f (1 / (4 * L)) ε x y qx px qy py (ya (τ + 1)) (yb (τ + 1)) (yx (τ + 1))
      (yy (τ + 1)) := by
  obtain ⟨hqx, hqy, hya, hyb, hpx, hpy, hyx, hyy⟩ := hround
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have e : L * (1 / (4 * L)) = 1 / 4 := by
    field_simp
  have ha : ya (τ + 1) ∈ X := hya.mem hx _
  have hb : yb (τ + 1) ∈ Y := hyb.mem hy _
  obtain ⟨a1, a2⟩ := composite_prox_criterion_pow hLM hκ hX hη ((hf.1 y hy).gConvexOn hμ)
    ((hlip.1 y hy).gSmoothOn (hf.1 y hy) hX) hL.le hx hqx hya (ε := ε) (τ := τ)
    (by rw [e]; exact hτ)
  obtain ⟨x1, x2⟩ := composite_prox_criterion_pow hLM hκ hX hη ((hf.1 _ hb).gConvexOn hμ)
    ((hlip.1 _ hb).gSmoothOn (hf.1 _ hb) hX) hL.le hx hpx hyx (ε := ε) (τ := τ)
    (by rw [e]; exact hτ)
  obtain ⟨b1, b2⟩ := composite_prox_criterion_pow hLN hκ hY hη ((hf.2 x hx).gConvexOn hμ)
    ((lipschitzGrad_neg (hlip.2.1 x hx)).gSmoothOn (hf.2 x hx) hY) hL.le hy hqy hyb (ε := ε)
    (τ := τ) (by rw [e]; exact hτ)
  obtain ⟨y1, y2⟩ := composite_prox_criterion_pow hLN hκ hY hη ((hf.2 _ ha).gConvexOn hμ)
    ((lipschitzGrad_neg (hlip.2.1 _ ha)).gSmoothOn (hf.2 _ ha) hY) hL.le hy hpy hyy (ε := ε)
    (τ := τ) (by rw [e]; exact hτ)
  exact ⟨⟨hqx, hpx, a1, x1, a2, x2⟩, ⟨hqy, hpy, b1, y1, b2, y2⟩⟩

/-- **The number of steps for the precision of RIODA on constrained problems.** -/
theorem rioda_precision_steps_aux {L κ G E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) {τ : ℕ}
    (hτ : Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)) / 2 ≤ 4 ^ τ) :
    L / 2 * (1 / 4) ^ τ ≤ riodaPrecision L κ G E Δ := by
  have hm := forty_le_precision (G := G) hL hκ hE hΔ hΔ1
  rw [riodaPrecision]
  obtain ⟨m, hmdef⟩ : ∃ m, m = Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)) := ⟨_, rfl⟩
  rw [← hmdef] at hm hτ ⊢
  have hmin : min (1 / 8) m⁻¹ = m⁻¹ := by
    apply min_eq_right
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have h4 : (0 : ℝ) < 4 ^ τ := by positivity
  rw [hmin, one_div_pow, one_div, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ h4 (by linarith)]
  nlinarith

/-- **The number of steps for the precision of RIODA on problems without constraints.** -/
theorem rioda_unconstrained_precision_steps_aux {L κ R c : ℝ} (hL : 0 < L) (hκ : κ ≤ 0)
    (hc : 1 ≤ c) {τ : ℕ} (hτ : 4 * (c * (37 + 2385 * R ^ 2 * -κ)) ≤ 4 ^ τ) :
    L / 2 * (1 / 4) ^ τ ≤ riodaPrecisionUnconstrained L κ R c := by
  have hm := one_le_unconstrained (R := R) hκ hc
  rw [riodaPrecisionUnconstrained, min_eq_right (inv_le_one_of_one_le₀ hm)]
  obtain ⟨m, hmdef⟩ : ∃ m, m = c * (37 + 2385 * R ^ 2 * -κ) := ⟨_, rfl⟩
  rw [← hmdef] at hm hτ ⊢
  have h4 : (0 : ℝ) < 4 ^ τ := by positivity
  rw [one_div_pow, one_div, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ h4 (by linarith)]
  nlinarith

/-- **The points of the four runs of a round.** With `η = 1 / (4 L)` and
`d(x, xs)² + d(y, ys)² ≤ 2 R²` for a saddle point `(xs, ys)`, all points of the runs of the
composite method for the hints are within `4 R` of the saddle point, and all points of the runs
for the losses within `5 R`. -/
theorem rioda_composite_iterates_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L R : ℝ} (hL : 0 < L)
    (hμ : 0 ≤ μ) (hR : 0 ≤ R) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {x : M} {y : N} {qx px : M} {qy py : N} (hx : x ∈ X)
    (hy : y ∈ Y) {ya yx : ℕ → M} {yb yy : ℕ → N} {τ : ℕ}
    (hround : IsCompositeRIODARound X Y f gx gy L τ x y qx px qy py ya yx yb yy)
    (hA : dist x xs ^ 2 + dist y ys ^ 2 ≤ 2 * R ^ 2) (s : ℕ) :
    dist (ya s) xs ≤ 4 * R ∧ dist (yb s) ys ≤ 4 * R ∧ dist (yx s) xs ≤ 5 * R ∧
      dist (yy s) ys ≤ 5 * R := by
  obtain ⟨hqx, hqy, hya, hyb, hpx, hpy, hyx, hyy⟩ := hround
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hηL : 1 / (4 * L) * L ≤ 1 := by
    have : 1 / (4 * L) * L = 1 / 4 := by field_simp
    rw [this]
    norm_num
  have eη : ∀ r : ℝ, 1 / (4 * L) * (L * r) = r / 4 := fun r => by
    field_simp
  have hdx : 0 ≤ dist x xs := dist_nonneg
  have hdy : 0 ≤ dist y ys := dist_nonneg
  have hsum : dist x xs + dist y ys ≤ 2 * R := by
    have h1 : (dist x xs + dist y ys) ^ 2 ≤ (2 * R) ^ 2 := by
      nlinarith [sq_nonneg (dist x xs - dist y ys)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hx32 : dist x xs ≤ 3 / 2 * R := by
    have h1 : dist x xs ^ 2 ≤ (3 / 2 * R) ^ 2 := by nlinarith [sq_nonneg (dist y ys)]
    exact (pow_le_pow_iff_left₀ hdx (by positivity) two_ne_zero).mp h1
  have hy32 : dist y ys ≤ 3 / 2 * R := by
    have h1 : dist y ys ^ 2 ≤ (3 / 2 * R) ^ 2 := by nlinarith [sq_nonneg (dist x xs)]
    exact (pow_le_pow_iff_left₀ hdy (by positivity) two_ne_zero).mp h1
  -- the convexity and smoothness of the hints and losses
  have cx : ∀ v ∈ Y, GConvexOn X (fun z => f z v) (fun z => gx z v) := fun v hv =>
    (hf.1 v hv).gConvexOn hμ
  have sx : ∀ v ∈ Y, GSmoothOn X (fun z => f z v) (fun z => gx z v) L := fun v hv =>
    (hlip.1 v hv).gSmoothOn (hf.1 v hv) hX
  have cy : ∀ u ∈ X, GConvexOn Y (fun w => -f u w) (fun w => -gy u w) := fun u hu =>
    (hf.2 u hu).gConvexOn hμ
  have sy : ∀ u ∈ X, GSmoothOn Y (fun w => -f u w) (fun w => -gy u w) L := fun u hu =>
    (lipschitzGrad_neg (hlip.2.1 u hu)).gSmoothOn (hf.2 u hu) hY
  have hminy : ∀ w ∈ Y, -f xs ys ≤ -f xs w := fun w hw => neg_le_neg (hs.2.2.2 w hw)
  have δy : ∀ u ∈ X, ∀ w ∈ Y, ‖-gy u w - -gy xs w‖ ≤ L * dist u xs := fun u hu w hw => by
    rw [neg_sub_neg, norm_sub_rev]
    exact hlip.2.2.2 w hw u hu xs hs.1
  -- the runs for the hints
  have a1 : ∀ s, dist (ya s) xs ≤ 2 * dist x xs + 3 / 4 * dist y ys := fun s => by
    have h1 := composite_prox_near hUM hLM hκ hX hη hL.le hηL (cx y hy) (sx y hy)
      (cx ys hs.2.1) hx hs.1 hs.2.2.1 hqx (hlip.2.2.1 qx hqx.1 y hy ys hs.2.1) hya s
    rw [eη] at h1
    linarith
  have b1 : ∀ s, dist (yb s) ys ≤ 2 * dist y ys + 3 / 4 * dist x xs := fun s => by
    have h1 := composite_prox_near hUN hLN hκ hY hη hL.le hηL (cy x hx) (sy x hx)
      (cy xs hs.1) hy hs.2.1 hminy hqy (δy x hx qy hqy.1) hyb s
    rw [eη] at h1
    linarith
  have ha : ya (τ + 1) ∈ X := hya.mem hx (τ + 1)
  have hb : yb (τ + 1) ∈ Y := hyb.mem hy (τ + 1)
  -- the runs for the losses
  have x1 : dist (yx s) xs ≤ 2 * dist x xs + 3 / 4 * dist (yb (τ + 1)) ys := by
    have h1 := composite_prox_near hUM hLM hκ hX hη hL.le hηL (cx _ hb) (sx _ hb)
      (cx ys hs.2.1) hx hs.1 hs.2.2.1 hpx (hlip.2.2.1 px hpx.1 _ hb ys hs.2.1) hyx s
    rw [eη] at h1
    linarith
  have y1 : dist (yy s) ys ≤ 2 * dist y ys + 3 / 4 * dist (ya (τ + 1)) xs := by
    have h1 := composite_prox_near hUN hLN hκ hY hη hL.le hηL (cy _ ha) (sy _ ha)
      (cy xs hs.1) hy hs.2.1 hminy hpy (δy _ ha py hpy.1) hyy s
    rw [eη] at h1
    linarith
  have a2 := a1 (τ + 1)
  have b2 := b1 (τ + 1)
  have a3 := a1 s
  have b3 := b1 s
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The methods with the composite method for all updates -/

theorem riodPrecision_pos {η L κ D G : ℝ} (hη : 0 < η) (t : ℕ) :
    0 < riodPrecision η L κ D G t := by
  rw [riodPrecision]
  have : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  positivity

/-- **Corollary 2 with Theorem 1: RIOD with the composite method.** In every round the two
updates are computed by `τ_t + 1` steps of the composite method, where
`min {1/(4 L η), 1/2} · τ_t ≥ log (4 L η m_t)` and `m_t` is the maximum in the precision of
round `t`, with the norm of the gradient of the hint at the played point in the place of the
bound `G`. Then the regret bound of Theorem 1 holds. No bound on the gradients is needed. -/
theorem riod_composite_aux {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    (hX : GConvexSet X) {D : ℝ} (hD0 : 0 < D) (hD : ∀ y ∈ X, ∀ z ∈ X, dist y z ≤ D)
    {ℓ h : ℕ → M → ℝ} {g gh : ℕ → ∀ x, T x} {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hℓ : ∀ t, GConvexOn X (ℓ t) (g t)) (hℓs : ∀ t, GSmoothOn X (ℓ t) (g t) L)
    (hh : ∀ t, GConvexOn X (h t) (gh t)) (hlip : ∀ t, GLipschitzGradOn X (gh t) L)
    {x q p : ℕ → M} {y y' : ℕ → ℕ → M} {τ : ℕ → ℕ} (hx0 : x 0 ∈ X)
    (hq : ∀ t, IsProximalPoint X (h t) η (x t) (q t))
    (hp : ∀ t, IsProximalPoint X (ℓ t) η (x t) (p t))
    (hy : ∀ t, IsCompositeProxRun X (gh t) L η (x t) (y t))
    (hy' : ∀ t, IsCompositeProxRun X (g t) L η (x t) (y' t))
    (hnext : ∀ t, x (t + 1) = y' t (τ t + 1))
    (hτ : ∀ t, riodCompositeThreshold η L κmin D ‖gh t (y t (τ t + 1))‖ t ≤
      min (1 / (4 * L * η)) (1 / 2) * τ t)
    {u : M} (hu : u ∈ X) (n : ℕ) :
    ∑ t ∈ Finset.range n, (ℓ t (y t (τ t + 1)) - ℓ t u) ≤
      3 * D ^ 2 / (2 * η) + η * ∑ t ∈ Finset.range n,
        ‖g t (y t (τ t + 1)) - gh t (y t (τ t + 1))‖ ^ 2 := by
  have hmem : ∀ t, x t ∈ X := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      rw [hnext t]
      exact (hy' t).mem ih _
  have hrun : IsRIODRun X ℓ h η
      (fun t => riodPrecision η L κmin D ‖gh t (y t (τ t + 1))‖ t) x q p
      (fun t => y t (τ t + 1)) := by
    refine ⟨hx0, fun t => ?_⟩
    rw [hnext t]
    have hτ' : Real.log (L / (2 * riodPrecision η L κmin D ‖gh t (y t (τ t + 1))‖ t)) ≤
        min (1 / (4 * L * η)) (1 / 2) * τ t := by
      have e : L / (2 * riodPrecision η L κmin D ‖gh t (y t (τ t + 1))‖ t) =
          4 * L * η * max 4 (((t : ℝ) + 2) ^ 2 * (15 + 8 * η ^ 2 * L ^ 2 +
            2 * η ^ 2 * ‖gh t (y t (τ t + 1))‖ ^ 2 * ((D ^ 2)⁻¹ + 48 * -κmin))) := by
        have : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 * (15 + 8 * η ^ 2 * L ^ 2 +
            2 * η ^ 2 * ‖gh t (y t (τ t + 1))‖ ^ 2 * ((D ^ 2)⁻¹ + 48 * -κmin))) :=
          lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        rw [riodPrecision]
        field_simp
        ring
      rw [e]
      exact hτ t
    exact riod_implement_aux hLow hκ hX hL hη (hℓ t) (hℓs t) (hh t)
      ((hlip t).gSmoothOn (gConvexOn_iff.mp (hh t)) hX) (hmem t) (hq t) (hp t) (hy t) (hy' t)
      (riodPrecision_pos hη t) hτ' hτ'
  have h := riod_regret_aux hU hLow hH hκmin hκ hX hD0 hD hη le_rfl (by simp)
    (fun t => gConvexOn_iff.mp (hℓ t)) hh hlip hrun (fun _ => le_rfl) (u := fun _ => u)
    (fun _ => hu) n
  simp only [zero_div, zero_mul, add_zero, dist_self, Finset.sum_const_zero, mul_zero,
    zero_add] at h
  exact h

/-- Convert composite rounds to a run of RIODA once the inner step counts give the required
precisions. This is independent of the choice of the precision schedule. -/
private theorem rioda_run_of_composite {κ : ℝ} (hLM : CosineLower M κ) (hLN : CosineLower N κ)
    (hκ : κ ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {x qx px : ℕ → M} {y qy py : ℕ → N}
    {za zx : ℕ → ℕ → M} {zb zy : ℕ → ℕ → N} {τ : ℕ → ℕ} (hx0 : x 0 ∈ X) (hy0 : y 0 ∈ Y)
    (hround : ∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t)
      (py t) (za t) (zx t) (zb t) (zy t))
    (hnext : ∀ t, x (t + 1) = zx t (τ t + 1) ∧ y (t + 1) = zy t (τ t + 1))
    {ε : ℕ → ℝ} (hprec : ∀ t, L / 2 * (1 / 4) ^ τ t ≤ ε t) :
    IsRIODARun X Y f (1 / (4 * L)) ε x y qx px qy py (fun t => za t (τ t + 1))
      (fun t => zb t (τ t + 1)) := by
  have hmem : ∀ t, x t ∈ X ∧ y t ∈ Y := by
    intro t
    induction t with
    | zero => exact ⟨hx0, hy0⟩
    | succ t ih =>
      rw [(hnext t).1, (hnext t).2]
      obtain ⟨_, _, _, _, _, _, hx, hy⟩ := hround t
      exact ⟨hx.mem ih.1 _, hy.mem ih.2 _⟩
  refine ⟨hx0, hy0, fun t => ?_⟩
  rw [(hnext t).1, (hnext t).2]
  exact rioda_step_composite_aux hLM hLN hκ hX hY hL hμ hf hlip (hmem t).1 (hmem t).2
    (hround t) (hprec t)

/-- **Corollary 4 with Theorem 3: RIODA with the composite method.** In round `t` the four
updates are computed by `τ_t + 1` steps of the composite method, where
`4^{τ_t} ≥ (t + 2)² (40 + (G_t²/L) (6/ε₀ + 12 |κmin| / L)) / 2` and `G_t` is the larger of the
norms of the two partial gradients of the hints at the played points. Then the rate of
Theorem 3 for convex-concave functions holds. No bound on the gradients is needed. -/
theorem rioda_composite_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin)
    (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {L ε₀ : ℝ} (hL : 0 < L)
    (hε₀ : 0 < ε₀) (hf : StronglyConvexConcaveOn X Y f gx gy 0)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M}
    {qy py : ℕ → N} {ya yx : ℕ → ℕ → M} {yb yy : ℕ → ℕ → N} {τ : ℕ → ℕ} (hx0 : x 0 ∈ X)
    (hy0 : y 0 ∈ Y)
    (hround : ∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t)
      (py t) (ya t) (yx t) (yb t) (yy t))
    (hnext : ∀ t, x (t + 1) = yx t (τ t + 1) ∧ y (t + 1) = yy t (τ t + 1))
    (hτ : ∀ t : ℕ, riodaCompositeThreshold L κmin
      (max ‖gx (ya t (τ t + 1)) (y t)‖ ‖gy (x t) (yb t (τ t + 1))‖)
      (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹) ≤ 4 ^ τ t)
    (t : ℕ) :
    ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) (fun t => ya t (τ t + 1)) t) ys -
        f xs (geodesicAverage (fun _ => 1) (fun t => yb t (τ t + 1)) t)) ≤
      4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4 := by
  have hrun := rioda_run_of_composite hLM hLN hκ hX hY hL le_rfl hf hlip hx0 hy0 hround hnext
    (fun t => by
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact rioda_precision_steps_aux hL hκmin (by positivity) (by positivity)
        (inv_le_one_of_one_le₀ (by nlinarith)) (hτ t))
  exact (rioda_convex_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hε₀ hf hlip hs hrun
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)).2 t

/-- **Corollary 6 with Theorem 5: RIODA without constraints, with the composite method.** In
round `t` the four updates are computed by `τ_t + 1` steps of the composite method, where
`4^{τ_t} ≥ 8 (t + 2)² (37 + 2385 ρ_t² |κmin|)` and `ρ_t` is the larger of the distances from
the two secondary points to the played points. Then all points of the composite method stay
within `5 R` of the saddle point, and the rate of Theorem 5 holds. The number `R` does not
occur in the method. -/
theorem rioda_unconstrained_composite_aux [HasExpMap M T] [HasExpMap N S] {κmin κmax : ℝ}
    (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax)
    (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax)
    (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X)
    (hY : GConvexSet Y) {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hf : StronglyConvexConcaveOn X Y f gx gy 0)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) (hBX : Metric.closedBall xs (3 * R) ⊆ X)
    (hBY : Metric.closedBall ys (3 * R) ⊆ Y) {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M}
    {qy py : ℕ → N} {ya yx : ℕ → ℕ → M} {yb yy : ℕ → ℕ → N} {τ : ℕ → ℕ} (hx0 : x 0 ∈ X)
    (hy0 : y 0 ∈ Y)
    (hround : ∀ t, IsCompositeRIODARound X Y f gx gy L (τ t) (x t) (y t) (qx t) (px t) (qy t)
      (py t) (ya t) (yx t) (yb t) (yy t))
    (hnext : ∀ t, x (t + 1) = yx t (τ t + 1) ∧ y (t + 1) = yy t (τ t + 1))
    (hτ : ∀ t : ℕ, riodaUnconstrainedCompositeThreshold κmin
      (max (dist (x t) (ya t (τ t + 1))) (dist (y t) (yb t (τ t + 1))))
      (2 * ((t : ℝ) + 2) ^ 2) ≤ 4 ^ τ t)
    (h0 : dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2 ≤ R ^ 2) :
    (∀ t s, dist (ya t s) xs ≤ 4 * R ∧ dist (yb t s) ys ≤ 4 * R ∧ dist (yx t s) xs ≤ 5 * R ∧
        dist (yy t s) ys ≤ 5 * R) ∧
      ∀ t : ℕ, ((t : ℝ) + 1) *
          (f (geodesicAverage (fun _ => 1) (fun t => ya t (τ t + 1)) t) ys -
            f xs (geodesicAverage (fun _ => 1) (fun t => yb t (τ t + 1)) t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) := by
  have hc1 : ∀ t : ℕ, (1 : ℝ) ≤ 2 * ((t : ℝ) + 2) ^ 2 := fun t => by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hrun := rioda_run_of_composite hLM hLN hκ hX hY hL le_rfl hf hlip hx0 hy0 hround hnext
    (fun t => rioda_unconstrained_precision_steps_aux hL hκmin (hc1 t) (hτ t))
  have h := rioda_unconstrained_convex_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR hf hlip
    hs hBX hBY hrun
    (fun t _ => unconstrained_dq_le_of_played hUM hLM hUN hLN hκmin hκ hX hY hL le_rfl hf
      (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t) (hc1 t) (le_max_left _ _) (le_max_right _ _)) h0
  refine ⟨fun t s => ?_, h.2.2⟩
  have hA : dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤ 2 * R ^ 2 := by
    have h1 := h.1 t
    linarith
  exact rioda_composite_iterates_aux hUM hLM hUN hLN hκ hX hY hL le_rfl hR.le hf hlip hs
    (hrun.mem t).1 (hrun.mem t).2.1 (hround t) hA s

/-- For strongly convex-concave problems, the constrained test uses the parameters of
Theorem 3 for the strongly convex-concave case. -/
theorem rioda_composite_stronglyConvex_aux : RIODACompositeStronglyConvex := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L
    ε₀ xs ys x y qx px qy py za zx zb zy τ hX hY hμ hμL hε₀ hf hlip hs hx0 hy0 hround hnext hτ
  have hL : 0 < L := hμ.trans_le hμL
  have hrun := rioda_run_of_composite hLM hLN hκ hX hY hL hμ.le hf hlip hx0 hy0 hround hnext
    (fun t => by
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact rioda_precision_steps_aux hL hκmin (by positivity) (lt_min (by positivity)
        (by positivity)) ((min_le_left _ _).trans (inv_le_one_of_one_le₀ (by nlinarith))) (hτ t))
  exact rioda_stronglyConvex_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hμ hμL hε₀ hf hlip hs
    hrun (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)

/-- The strongly convex-concave unconstrained rate with observable displacement in the
precision, together with the radius bound for every inner iterate. -/
theorem rioda_unconstrained_composite_stronglyConvex_aux :
    RIODAUnconstrainedCompositeStronglyConvex := by
  intro M _ T _ _ _ _ N _ S _ _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy
    μ L R xs ys x y qx px qy py za zx zb zy τ hX hY hμ hμL hR hf hlip hs hBX hBY hx0 hy0 hround
    hnext hτ
  dsimp only
  intro h0
  have hL : 0 < L := hμ.trans_le hμL
  have hc : 1 ≤ 8 * L / μ := by
    rw [le_div_iff₀ hμ]
    linarith
  have hrun := rioda_run_of_composite hLM hLN hκ hX hY hL hμ.le hf hlip hx0 hy0 hround hnext
    (fun t => rioda_unconstrained_precision_steps_aux hL hκmin hc (hτ t))
  have h := rioda_unconstrained_stronglyConvex_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hμ
    hμL hR hf hlip hs hBX hBY hrun
    (fun t _ => unconstrained_dq_le_of_played hUM hLM hUN hLN hκmin hκ hX hY hL hμ.le hf
      (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t) hc (le_max_left _ _) (le_max_right _ _)) h0
  refine ⟨fun t s => ?_, h.1, h.2.2⟩
  have hr0 : (0 : ℝ) ≤ (1 + μ / (16 * L))⁻¹ := by positivity
  have hμL0 : 0 ≤ μ / (16 * L) := by positivity
  have hr1 : (1 + μ / (16 * L))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hA := (h.1 t).trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr0 hr1))
  exact rioda_composite_iterates_aux hUM hLM hUN hLN hκ hX hY hL hμ.le hR.le hf hlip hs
    (hrun.mem t).1 (hrun.mem t).2.1 (hround t) (by nlinarith [sq_nonneg R]) s

/-! ### A gradient step -/

/-- **Proposition 11.** Let `f` be `L`-smooth with an `L`-Lipschitz gradient on the closed ball
of radius `2 d(xb, xs)` around a minimizer `xs` with `grad xs = 0`. The gradient step `xp` from
`xb` with step size `1 / L` lies in the ball, and
`‖grad xb‖² / (2 L) ≤ f(xb) - f(xp) ≤ f(xb) - f(xs)`. -/
theorem gradient_gap_aux {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ} (hL : 0 < L) {xs xb xp : M}
    (hs : GSmoothOn (Metric.closedBall xs (2 * dist xb xs)) f grad L)
    (hlip : GLipschitzGradOn (Metric.closedBall xs (2 * dist xb xs)) grad L) (hg : grad xs = 0)
    (hmin : ∀ y ∈ Metric.closedBall xs (2 * dist xb xs), f xs ≤ f y)
    (hstep : logMap xb xp = -((1 / L) • grad xb)) :
    xp ∈ Metric.closedBall xs (2 * dist xb xs) ∧
      1 / (2 * L) * ‖grad xb‖ ^ 2 ≤ f xb - f xp ∧ f xb - f xp ≤ f xb - f xs := by
  have hd0 : 0 ≤ dist xb xs := dist_nonneg
  have hxb : xb ∈ Metric.closedBall xs (2 * dist xb xs) :=
    Metric.mem_closedBall.mpr (by linarith)
  have hxs : xs ∈ Metric.closedBall xs (2 * dist xb xs) :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; linarith)
  have h1 := hlip xb hxb xs hxs
  rw [hg, map_zero, sub_zero] at h1
  have h2 : dist xb xp = 1 / L * ‖grad xb‖ := by
    rw [← norm_logMap, hstep, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have h3 : dist xb xp ≤ dist xb xs := by
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / L)
    have e : 1 / L * (L * dist xb xs) = dist xb xs := by
      field_simp
    linarith
  have hxp : xp ∈ Metric.closedBall xs (2 * dist xb xs) := by
    rw [Metric.mem_closedBall]
    have h4 := dist_triangle xp xb xs
    rw [dist_comm xp xb] at h4
    linarith
  have h4 := hs.gradient_step hxb hxp hstep
  have e2 : 1 / L * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
    field_simp
    ring
  rw [e2] at h4
  exact ⟨hxp, by linarith, by linarith [hmin xp hxp]⟩

end Lemmata.RiemannianOptimism
