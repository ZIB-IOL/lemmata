module

public import Lemmata.Riemannian.Defs.Functions
public import Lemmata.Riemannian.Proof.Comparison

@[expose] public section

/-!
# Functions on a geodesic space

Geodesically convex sets, the relation between the first-order inequalities and convexity along
geodesics, the squared distance as a smooth and strongly convex function, sums, minimizers, the
first-order optimality condition, the inequality behind linear rates, the descent of a gradient
step, and Jensen's inequality for geodesic averages.
-/

namespace Lemmata.Riemannian

open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-! ### Geodesically convex sets -/

theorem gConvexSet_univ : GConvexSet (Set.univ : Set M) := fun _ _ _ _ _ _ => Set.mem_univ _

theorem GConvexSet.inter {X Y : Set M} (hX : GConvexSet X) (hY : GConvexSet Y) :
    GConvexSet (X ∩ Y) := fun x hx y hy t ht =>
  ⟨hX x hx.1 y hy.1 t ht, hY x hx.2 y hy.2 t ht⟩

/-- For an upper curvature bound `κ ≤ 0`, closed balls are geodesically convex. -/
theorem CosineLower.gConvexSet_closedBall {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0) (p : M)
    (r : ℝ) : GConvexSet (Metric.closedBall p r) := fun x hx y hy t ht => by
  rw [Metric.mem_closedBall] at hx hy ⊢
  rw [dist_comm]
  refine (hL.dist_geodesic_le_max hκ x y p ht).trans (max_le ?_ ?_)
  · rwa [dist_comm]
  · rwa [dist_comm]

/-! ### The definitions -/

theorem gConvexOn_iff {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} :
    GConvexOn X f grad ↔ StronglyGConvexOn X f grad 0 := by
  simp [GConvexOn, StronglyGConvexOn]

theorem gConvexOn_iff_isSubgradientOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} :
    GConvexOn X f grad ↔ ∀ x ∈ X, IsSubgradientOn X f 0 x (grad x) := by
  simp [GConvexOn, IsSubgradientOn]

theorem stronglyGConvexOn_iff_isSubgradientOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    {μ : ℝ} : StronglyGConvexOn X f grad μ ↔ ∀ x ∈ X, IsSubgradientOn X f μ x (grad x) :=
  Iff.rfl

theorem geodesicallyConvexOn_iff {X : Set M} {f : M → ℝ} :
    GeodesicallyConvexOn X f ↔ StronglyGeodesicallyConvexOn X f 0 := by
  simp [GeodesicallyConvexOn, StronglyGeodesicallyConvexOn]

/-- A strongly convex function with a nonnegative modulus is convex. -/
theorem StronglyGConvexOn.gConvexOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {μ : ℝ}
    (hf : StronglyGConvexOn X f grad μ) (hμ : 0 ≤ μ) : GConvexOn X f grad := fun x hx y hy => by
  have h := hf x hx y hy
  nlinarith [mul_nonneg hμ (sq_nonneg (dist x y))]

theorem StronglyGeodesicallyConvexOn.geodesicallyConvexOn {X : Set M} {f : M → ℝ} {μ : ℝ}
    (hf : StronglyGeodesicallyConvexOn X f μ) (hμ : 0 ≤ μ) : GeodesicallyConvexOn X f :=
  fun x hx y hy t ht => by
    have h := hf x hx y hy t ht
    have h1 : 0 ≤ μ / 2 * (t * (1 - t)) * dist x y ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
        (sq_nonneg _)
    linarith

theorem IsSubgradientOn.mono {X Y : Set M} {f : M → ℝ} {μ : ℝ} {x : M} {v : T x}
    (h : IsSubgradientOn X f μ x v) (hYX : Y ⊆ X) : IsSubgradientOn Y f μ x v :=
  fun y hy => h y (hYX hy)

theorem GConvexOn.mono {X Y : Set M} {f : M → ℝ} {grad : ∀ x, T x} (h : GConvexOn X f grad)
    (hYX : Y ⊆ X) : GConvexOn Y f grad := fun x hx y hy => h x (hYX hx) y (hYX hy)

theorem StronglyGConvexOn.mono {X Y : Set M} {f : M → ℝ} {grad : ∀ x, T x} {μ : ℝ}
    (h : StronglyGConvexOn X f grad μ) (hYX : Y ⊆ X) : StronglyGConvexOn Y f grad μ :=
  fun x hx y hy => h x (hYX hx) y (hYX hy)

theorem GSmoothOn.mono {X Y : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (h : GSmoothOn X f grad L) (hYX : Y ⊆ X) : GSmoothOn Y f grad L :=
  fun x hx y hy => h x (hYX hx) y (hYX hy)

/-- A smooth function is smooth with every larger constant. -/
theorem GSmoothOn.of_le {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L L' : ℝ}
    (h : GSmoothOn X f grad L) (hL : L ≤ L') : GSmoothOn X f grad L' := fun x hx y hy => by
  have h1 := h x hx y hy
  nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (dist x y))]

/-! ### From the first-order inequality to convexity along geodesics -/

/-- **The first-order inequality gives convexity along geodesics.** On a geodesically convex
set, a function with subgradients of modulus `μ` at all points is strongly geodesically convex
with modulus `μ`. -/
theorem StronglyGConvexOn.stronglyGeodesicallyConvexOn {X : Set M} {f : M → ℝ}
    {grad : ∀ x, T x} {μ : ℝ} (hf : StronglyGConvexOn X f grad μ) (hX : GConvexSet X) :
    StronglyGeodesicallyConvexOn X f μ := fun x hx y hy t ht => by
  have hz := hX x hx y hy t ht
  have h1 := hf _ hz x hx
  have h2 := hf _ hz y hy
  have h3 := congrArg (fun w => ⟪grad (geodesic x y t), w⟫) (smul_logMap_geodesic_add x y ht)
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h3
  have d1 : dist (geodesic x y t) x = t * dist x y := by
    rw [dist_comm, dist_left_geodesic x y ht]
  have d2 : dist (geodesic x y t) y = (1 - t) * dist x y := dist_geodesic_right x y ht
  rw [d1] at h1
  rw [d2] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h2 ht.1]

theorem GConvexOn.geodesicallyConvexOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    (hf : GConvexOn X f grad) (hX : GConvexSet X) : GeodesicallyConvexOn X f :=
  geodesicallyConvexOn_iff.mpr ((gConvexOn_iff.mp hf).stronglyGeodesicallyConvexOn hX)

/-! ### The squared distance -/

/-- **The squared distance is smooth.** Under the upper cosine inequality, `y ↦ d(y, p)² / 2`
with the gradient `-logMap y p` is `ζ_D`-smooth on the ball of radius `D` around `p`. -/
theorem CosineUpper.gSmoothOn_sqDist {κ : ℝ} (hU : CosineUpper M κ) (p : M) (D : ℝ) :
    GSmoothOn (Metric.closedBall p D) (fun y => dist y p ^ 2 / 2) (fun y => -logMap y p)
      (zeta κ D) := fun x hx y _ => by
  have h := hU.le_of_le x y p (Metric.mem_closedBall.mp hx)
  have hc := real_inner_comm (logMap x y) (logMap x p)
  rw [inner_neg_left]
  linarith

/-- **The squared distance is strongly convex.** Under the lower cosine inequality,
`y ↦ d(y, p)² / 2` with the gradient `-logMap y p` is strongly convex with modulus `δ_D` on a
set whose geodesics stay within distance `D` of `p`. -/
theorem CosineLower.stronglyGConvexOn_sqDist {κ : ℝ} (hL : CosineLower M κ) (p : M)
    {X : Set M} {D : ℝ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (geodesic x y t) ≤ D)
    (hπ : 0 < κ → D * √κ < Real.pi) :
    StronglyGConvexOn X (fun y => dist y p ^ 2 / 2) (fun y => -logMap y p) (delta κ D) :=
  fun x hx y hy => by
    have h := hL x y p D (hD x hx y hy) hπ
    have hc := real_inner_comm (logMap x y) (logMap x p)
    rw [inner_neg_left]
    linarith

/-- For an upper curvature bound `κ ≤ 0`, the squared distance is `1`-strongly convex. -/
theorem CosineLower.stronglyGConvexOn_sqDist_of_nonpos {κ : ℝ} (hL : CosineLower M κ)
    (hκ : κ ≤ 0) (p : M) (X : Set M) :
    StronglyGConvexOn X (fun y => dist y p ^ 2 / 2) (fun y => -logMap y p) 1 :=
  fun x _ y _ => by
    have h := hL.of_nonpos hκ x y p
    have hc := real_inner_comm (logMap x y) (logMap x p)
    rw [inner_neg_left]
    linarith

/-! ### Sums and multiples -/

theorem StronglyGConvexOn.add {X : Set M} {f g : M → ℝ} {gf gg : ∀ x, T x} {μ ν : ℝ}
    (hf : StronglyGConvexOn X f gf μ) (hg : StronglyGConvexOn X g gg ν) :
    StronglyGConvexOn X (fun x => f x + g x) (fun x => gf x + gg x) (μ + ν) :=
  fun x hx y hy => by
    have h1 := hf x hx y hy
    have h2 := hg x hx y hy
    rw [inner_add_left]
    linarith

theorem GSmoothOn.add {X : Set M} {f g : M → ℝ} {gf gg : ∀ x, T x} {L K : ℝ}
    (hf : GSmoothOn X f gf L) (hg : GSmoothOn X g gg K) :
    GSmoothOn X (fun x => f x + g x) (fun x => gf x + gg x) (L + K) := fun x hx y hy => by
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  rw [inner_add_left]
  linarith

theorem StronglyGConvexOn.smul {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {μ c : ℝ}
    (hf : StronglyGConvexOn X f grad μ) (hc : 0 ≤ c) :
    StronglyGConvexOn X (fun x => c * f x) (fun x => c • grad x) (c * μ) := fun x hx y hy => by
  have h := mul_le_mul_of_nonneg_left (hf x hx y hy) hc
  rw [real_inner_smul_left]
  linarith

theorem GSmoothOn.smul {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L c : ℝ}
    (hf : GSmoothOn X f grad L) (hc : 0 ≤ c) :
    GSmoothOn X (fun x => c * f x) (fun x => c • grad x) (c * L) := fun x hx y hy => by
  have h := mul_le_mul_of_nonneg_left (hf x hx y hy) hc
  rw [real_inner_smul_left]
  linarith

/-! ### Minimizers -/

/-- A point with a zero gradient minimizes a convex function, with quadratic growth if the
function is strongly convex. -/
theorem StronglyGConvexOn.add_le_of_grad_eq_zero {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    {μ : ℝ} (hf : StronglyGConvexOn X f grad μ) {xs : M} (hxs : xs ∈ X) (hg : grad xs = 0)
    {y : M} (hy : y ∈ X) : f xs + μ / 2 * dist xs y ^ 2 ≤ f y := by
  have h := hf xs hxs y hy
  rw [hg, inner_zero_left] at h
  linarith

theorem GConvexOn.le_of_grad_eq_zero {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    (hf : GConvexOn X f grad) {xs : M} (hxs : xs ∈ X) (hg : grad xs = 0) {y : M}
    (hy : y ∈ X) : f xs ≤ f y := by
  have h := hf xs hxs y hy
  rw [hg, inner_zero_left] at h
  linarith

/-- At a point with a zero gradient, a smooth function grows at most quadratically. -/
theorem GSmoothOn.le_of_grad_eq_zero {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (hf : GSmoothOn X f grad L) {xs : M} (hxs : xs ∈ X) (hg : grad xs = 0) {y : M}
    (hy : y ∈ X) : f y ≤ f xs + L / 2 * dist xs y ^ 2 := by
  have h := hf xs hxs y hy
  rw [hg, inner_zero_left] at h
  linarith

/-- **Gradient domination.** For a strongly convex function with modulus `μ > 0`,
`f(x) - f(y) ≤ ‖grad x‖² / (2μ)`. -/
theorem StronglyGConvexOn.sub_le_norm_sq {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {μ : ℝ}
    (hf : StronglyGConvexOn X f grad μ) (hμ : 0 < μ) {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    f x - f y ≤ ‖grad x‖ ^ 2 / (2 * μ) := by
  have h := hf x hx y hy
  have h1 := neg_abs_le ⟪grad x, logMap x y⟫
  have h2 := abs_real_inner_le_norm (grad x) (logMap x y)
  rw [norm_logMap] at h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (μ * dist x y - ‖grad x‖), norm_nonneg (grad x),
    dist_nonneg (x := x) (y := y)]

/-- An auxiliary limit: if `0 ≤ a + t K` for all `t ∈ (0, 1]`, then `0 ≤ a`. -/
theorem nonneg_of_forall_add_mul_nonneg {a K : ℝ}
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ a + t * K) : 0 ≤ a := by
  by_contra ha
  rw [not_le] at ha
  rcases le_or_gt K 0 with hK | hK
  · have h1 := h 1 ⟨zero_lt_one, le_rfl⟩
    linarith
  · have ht : 0 < min 1 (-a / (2 * K)) :=
      lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
    have h1 := h _ ⟨ht, min_le_left _ _⟩
    have h2 : min 1 (-a / (2 * K)) * K ≤ -a / (2 * K) * K :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
    have h3 : -a / (2 * K) * K = -a / 2 := by
      field_simp
    linarith

/-- **First-order optimality.** At a minimizer of a smooth function over a geodesically convex
set, the gradient makes a nonnegative inner product with the direction of every point of the
set. -/
theorem GSmoothOn.inner_nonneg_of_isMinOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (hf : GSmoothOn X f grad L) (hX : GConvexSet X) {xs : M} (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs ≤ f y) {y : M} (hy : y ∈ X) : 0 ≤ ⟪grad xs, logMap xs y⟫ := by
  refine nonneg_of_forall_add_mul_nonneg (K := L / 2 * dist xs y ^ 2) fun t ht => ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hz := hX xs hxs y hy t ht'
  have h1 := hf xs hxs _ hz
  have h2 := hmin _ hz
  rw [logMap_geodesic xs y ht', real_inner_smul_right, dist_left_geodesic xs y ht'] at h1
  have h3 : 0 ≤ t * (⟪grad xs, logMap xs y⟫ + t * (L / 2 * dist xs y ^ 2)) := by
    nlinarith
  exact nonneg_of_mul_nonneg_right h3 ht.1

/-- With the first-order optimality condition, a strongly convex function grows quadratically
around the point. -/
theorem StronglyGConvexOn.add_le_of_inner_nonneg {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    {μ : ℝ} (hf : StronglyGConvexOn X f grad μ) {xs y : M} (hxs : xs ∈ X) (hy : y ∈ X)
    (hopt : 0 ≤ ⟪grad xs, logMap xs y⟫) : f xs + μ / 2 * dist xs y ^ 2 ≤ f y := by
  have h := hf xs hxs y hy
  linarith

/-- **Quadratic growth at a minimizer**, for a function that is strongly convex along
geodesics. -/
theorem StronglyGeodesicallyConvexOn.add_le_of_isMinOn {X : Set M} {f : M → ℝ} {μ : ℝ}
    (hf : StronglyGeodesicallyConvexOn X f μ) (hX : GConvexSet X) {xs : M} (hxs : xs ∈ X)
    (hmin : ∀ y ∈ X, f xs ≤ f y) {y : M} (hy : y ∈ X) :
    f xs + μ / 2 * dist xs y ^ 2 ≤ f y := by
  have key : 0 ≤ f y - f xs - μ / 2 * dist xs y ^ 2 :=
    nonneg_of_forall_add_mul_nonneg (K := μ / 2 * dist xs y ^ 2) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1 := hf xs hxs y hy t ht'
      have h2 := hmin _ (hX xs hxs y hy t ht')
      have h3 : 0 ≤ t * (f y - f xs - μ / 2 * dist xs y ^ 2 +
          t * (μ / 2 * dist xs y ^ 2)) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right h3 ht.1
  linarith

/-! ### Gradients -/

/-- **Strong monotonicity of the gradient.** For a strongly convex function with modulus `μ`,
`μ d(x, y)² ≤ ⟪transport y x (grad y) - grad x, logMap x y⟫`. -/
theorem StronglyGConvexOn.mul_sq_dist_le_inner {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    {μ : ℝ} (hf : StronglyGConvexOn X f grad μ) {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    μ * dist x y ^ 2 ≤ ⟪transport y x (grad y) - grad x, logMap x y⟫ := by
  have h1 := hf x hx y hy
  have h2 := hf y hy x hx
  have h3 : ⟪transport y x (grad y), logMap x y⟫ = -⟪grad y, logMap y x⟫ := by
    rw [inner_transport, transport_logMap, inner_neg_right]
  rw [dist_comm y x] at h2
  rw [inner_sub_left, h3]
  linarith

/-- For a strongly convex function with modulus `μ ≥ 0`,
`μ d(x, y) ≤ ‖transport y x (grad y) - grad x‖`. -/
theorem StronglyGConvexOn.mul_dist_le_norm {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {μ : ℝ}
    (hf : StronglyGConvexOn X f grad μ) {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    μ * dist x y ≤ ‖transport y x (grad y) - grad x‖ := by
  have h1 := hf.mul_sq_dist_le_inner hx hy
  have h2 := real_inner_le_norm (transport y x (grad y) - grad x) (logMap x y)
  rw [norm_logMap] at h2
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have h3 : μ * dist x y * dist x y ≤
        ‖transport y x (grad y) - grad x‖ * dist x y := by
      nlinarith
    exact le_of_mul_le_mul_right h3 h0

/-- With a zero gradient at `xs`, a strongly convex function has `μ d(xs, y) ≤ ‖grad y‖`. -/
theorem StronglyGConvexOn.mul_dist_le_norm_grad {X : Set M} {f : M → ℝ} {grad : ∀ x, T x}
    {μ : ℝ} (hf : StronglyGConvexOn X f grad μ) {xs y : M} (hxs : xs ∈ X) (hy : y ∈ X)
    (hg : grad xs = 0) : μ * dist xs y ≤ ‖grad y‖ := by
  have h := hf.mul_dist_le_norm hxs hy
  rwa [hg, sub_zero, norm_transport] at h

/-- **The gradient is determined in the interior.** Let `f` be convex on `X` with the field `g`
and smooth with the field `g'`. If `X` contains points in the direction `g x - g' x` at
arbitrarily small distances from `x`, then `g x = g' x`. -/
theorem grad_eq_of_gConvexOn_of_gSmoothOn {X : Set M} {f : M → ℝ} {g g' : ∀ x, T x} {L : ℝ}
    (hc : GConvexOn X f g) (hs : GSmoothOn X f g' L) {x : M} (hx : x ∈ X)
    (hdir : ∀ ε > 0, ∃ t ∈ Set.Ioc (0 : ℝ) ε, ∃ y ∈ X, logMap x y = t • (g x - g' x)) :
    g x = g' x := by
  by_contra hne
  have hv : 0 < ‖g x - g' x‖ ^ 2 := by
    have : g x - g' x ≠ 0 := sub_ne_zero.mpr hne
    positivity
  obtain ⟨t, ht, y, hy, hlog⟩ := hdir (1 / (|L| + 1)) (by positivity)
  have h1 := hc x hx y hy
  have h2 := hs x hx y hy
  have hd : dist x y ^ 2 = t ^ 2 * ‖g x - g' x‖ ^ 2 := by
    rw [← norm_logMap, hlog, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hlog, real_inner_smul_right] at h1 h2
  rw [hd] at h2
  have h3 : t * ‖g x - g' x‖ ^ 2 ≤ L / 2 * (t ^ 2 * ‖g x - g' x‖ ^ 2) := by
    have h8 : ⟪g x - g' x, g x - g' x⟫ = ‖g x - g' x‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [inner_sub_left] at h8
    have h9 : t * ⟪g x, g x - g' x⟫ - t * ⟪g' x, g x - g' x⟫ = t * ‖g x - g' x‖ ^ 2 := by
      rw [← mul_sub, h8]
    linarith
  -- so `1 ≤ (L / 2) t`, but `t ≤ 1 / (|L| + 1)`
  have h4 : 1 ≤ L / 2 * t := by
    have h5 : t * ‖g x - g' x‖ ^ 2 * 1 ≤ t * ‖g x - g' x‖ ^ 2 * (L / 2 * t) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 (mul_pos ht.1 hv)
  have h6 : t * (|L| + 1) ≤ 1 := by
    have := ht.2
    rwa [le_div_iff₀ (by positivity)] at this
  have h7 := le_abs_self L
  nlinarith [abs_nonneg L, ht.1]

/-- The points `γ(k/n)` of the geodesic from `x` to `y` and the logarithm of the previous point:
`logMap (γ((k+1)/n)) (γ(k/n)) = -(1/n) • transport x (γ((k+1)/n)) (logMap x y)`. -/
theorem logMap_geodesic_prev (x y : M) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    logMap (geodesic x y (((k : ℝ) + 1) / n)) (geodesic x y ((k : ℝ) / n)) =
      -((1 / (n : ℝ)) • transport x (geodesic x y (((k : ℝ) + 1) / n)) (logMap x y)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have ht : ((k : ℝ) + 1) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr hk1⟩
  have hs : (k : ℝ) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have e : (k : ℝ) / n = (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / n) := by
    field_simp
  rw [e, ← geodesic_geodesic x y hs ht,
    logMap_geodesic_right x (geodesic x y (((k : ℝ) + 1) / n)) hs,
    logMap_geodesic_start x y ht, smul_neg, smul_smul]
  congr 2
  field_simp
  ring

/-- **A Lipschitz gradient gives smoothness.** On a geodesically convex set, a function that
satisfies the first-order inequality with some modulus `μ`, which may be negative, and whose
gradient is `L`-Lipschitz is `L`-smooth. -/
theorem GLipschitzGradOn.gSmoothOn {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L μ : ℝ}
    (hg : GLipschitzGradOn X grad L) (hf : StronglyGConvexOn X f grad μ) (hX : GConvexSet X) :
    GSmoothOn X f grad L := by
  intro x hx y hy
  -- for every `n ≥ 1`, with an error of order `1 / n`
  have key : ∀ n : ℕ, 0 < n →
      f y - f x - ⟪grad x, logMap x y⟫ - L / 2 * dist x y ^ 2 ≤
        (L / 2 * dist x y ^ 2 + |μ| / 2 * dist x y ^ 2) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    -- one piece of the geodesic
    have piece : ∀ k : ℕ, k < n →
        f (geodesic x y (((k : ℝ) + 1) / n)) - f (geodesic x y ((k : ℝ) / n)) ≤
          1 / n * ⟪grad x, logMap x y⟫ + L * (((k : ℝ) + 1) / n ^ 2) * dist x y ^ 2 +
            |μ| / 2 * (1 / (n : ℝ) ^ 2) * dist x y ^ 2 := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have ht : ((k : ℝ) + 1) / n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn').mpr hk1⟩
      have ht0 : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn').mpr (by linarith)⟩
      obtain ⟨z, hz⟩ : ∃ z, z = geodesic x y (((k : ℝ) + 1) / n) := ⟨_, rfl⟩
      obtain ⟨z', hz'⟩ : ∃ z', z' = geodesic x y ((k : ℝ) / n) := ⟨_, rfl⟩
      have hzX : z ∈ X := hz ▸ hX x hx y hy _ ht
      have hz'X : z' ∈ X := hz' ▸ hX x hx y hy _ ht0
      have h1 := hf z hzX z' hz'X
      have hlog := logMap_geodesic_prev x y hn hk
      rw [← hz, ← hz'] at hlog ⊢
      have hd : dist z z' = 1 / n * dist x y := by
        rw [hz, hz', dist_geodesic_geodesic x y ht ht0]
        have : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by field_simp; ring
        rw [this, abs_of_pos (by positivity)]
      have hdx : dist x z = ((k : ℝ) + 1) / n * dist x y := by
        rw [hz, dist_left_geodesic x y ht]
      rw [hlog, inner_neg_right, real_inner_smul_right, ← inner_transport, hd] at h1
      -- the Lipschitz bound between `x` and `z`
      have h2 := hg x hx z hzX
      have h3 : ⟪transport z x (grad z) - grad x, logMap x y⟫ ≤
          ‖grad x - transport z x (grad z)‖ * dist x y := by
        have := real_inner_le_norm (transport z x (grad z) - grad x) (logMap x y)
        rwa [norm_logMap, norm_sub_rev] at this
      have h4 : ⟪transport z x (grad z), logMap x y⟫ ≤
          ⟪grad x, logMap x y⟫ + L * (((k : ℝ) + 1) / n * dist x y) * dist x y := by
        rw [inner_sub_left] at h3
        rw [hdx] at h2
        nlinarith [dist_nonneg (x := x) (y := y)]
      have h5 : -(|μ|) ≤ μ := neg_abs_le μ
      have h6 : 0 ≤ (1 / (n : ℝ) * dist x y) ^ 2 := sq_nonneg _
      have h7 : 1 / (n : ℝ) * ⟪transport z x (grad z), logMap x y⟫ ≤
          1 / n * (⟪grad x, logMap x y⟫ + L * (((k : ℝ) + 1) / n * dist x y) * dist x y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have e1 : 1 / (n : ℝ) * (⟪grad x, logMap x y⟫ +
            L * (((k : ℝ) + 1) / n * dist x y) * dist x y) =
          1 / n * ⟪grad x, logMap x y⟫ + L * (((k : ℝ) + 1) / n ^ 2) * dist x y ^ 2 := by
        field_simp
      have e2 : |μ| / 2 * (1 / (n : ℝ) ^ 2) * dist x y ^ 2 =
          |μ| / 2 * (1 / (n : ℝ) * dist x y) ^ 2 := by ring
      rw [e1] at h7
      rw [e2]
      nlinarith
    -- sum over the pieces
    have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range n) =>
      piece k (Finset.mem_range.mp hk)
    have htel : ∑ k ∈ Finset.range n,
        (f (geodesic x y (((k : ℝ) + 1) / n)) - f (geodesic x y ((k : ℝ) / n))) =
        f y - f x := by
      have := Finset.sum_range_sub (fun k : ℕ => f (geodesic x y ((k : ℝ) / n))) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, geodesic_zero] at this
      rw [this, div_self hn'.ne', geodesic_one]
    rw [htel, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_range, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at hsum
    have hgauss : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have := Finset.sum_range_id_mul_two n
      have h2 : (∑ k ∈ Finset.range n, (k : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have h3 : ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast this
        rw [Nat.cast_sum] at h3
        rw [h3, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      linarith
    rw [hgauss] at hsum
    simp only [nsmul_eq_mul, mul_one] at hsum
    rw [le_div_iff₀ hn']
    have e3 : (n : ℝ) * (1 / n * ⟪grad x, logMap x y⟫) = ⟪grad x, logMap x y⟫ := by
      field_simp
    have e4 : L * (((n : ℝ) * ((n : ℝ) - 1) / 2 + n) / (n : ℝ) ^ 2) * dist x y ^ 2 =
        L / 2 * dist x y ^ 2 + L / 2 * dist x y ^ 2 / n := by
      field_simp
      ring
    have e5 : (n : ℝ) * (|μ| / 2 * (1 / (n : ℝ) ^ 2) * dist x y ^ 2) =
        |μ| / 2 * dist x y ^ 2 / n := by
      field_simp
    rw [e3, e4, e5] at hsum
    have e6 : (f y - f x - ⟪grad x, logMap x y⟫ - L / 2 * dist x y ^ 2) * n =
        n * (f y - f x - ⟪grad x, logMap x y⟫ - L / 2 * dist x y ^ 2) := by ring
    have e7 : (L / 2 * dist x y ^ 2 / (n : ℝ)) * n = L / 2 * dist x y ^ 2 := by
      field_simp
    have e8 : (|μ| / 2 * dist x y ^ 2 / (n : ℝ)) * n = |μ| / 2 * dist x y ^ 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsum hn'.le]
  -- let `n` tend to infinity
  have hlim : f y - f x - ⟪grad x, logMap x y⟫ - L / 2 * dist x y ^ 2 ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((L / 2 * dist x y ^ 2 + |μ| / 2 * dist x y ^ 2) /
        (f y - f x - ⟪grad x, logMap x y⟫ - L / 2 * dist x y ^ 2))
    have hn0 : 0 < n + 1 := Nat.succ_pos n
    have h1 := key (n + 1) hn0
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn0
    rw [le_div_iff₀ hn1] at h1
    rw [div_lt_iff₀ hpos] at hn
    push_cast at h1
    nlinarith
  linarith

/-! ### A gradient step -/

/-- **Descent of a gradient step.** If `logMap x x' = -η • grad x` and `f` is `L`-smooth
between `x` and `x'`, then `f(x') ≤ f(x) - η (1 - L η / 2) ‖grad x‖²`. -/
theorem GSmoothOn.gradient_step {X : Set M} {f : M → ℝ} {grad : ∀ x, T x} {L : ℝ}
    (hf : GSmoothOn X f grad L) {x x' : M} (hx : x ∈ X) (hx' : x' ∈ X) {η : ℝ}
    (hstep : logMap x x' = -(η • grad x)) :
    f x' ≤ f x - η * (1 - L * η / 2) * ‖grad x‖ ^ 2 := by
  have h := hf x hx x' hx'
  have hd : dist x x' ^ 2 = η ^ 2 * ‖grad x‖ ^ 2 := by
    rw [← norm_logMap, hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hd, hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  nlinarith

/-! ### Geodesic averages -/

theorem geodesicAverage_zero (w : ℕ → ℝ) (x : ℕ → M) : geodesicAverage w x 0 = x 0 := rfl

theorem geodesicAverage_succ (w : ℕ → ℝ) (x : ℕ → M) (t : ℕ) :
    geodesicAverage w x (t + 1) = geodesic (geodesicAverage w x t) (x (t + 1))
      (w (t + 1) / ∑ i ∈ Finset.range (t + 2), w i) := rfl

/-- The parameter of the next average lies in `[0, 1]`. -/
theorem weight_div_sum_mem {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (t : ℕ) :
    w (t + 1) / ∑ i ∈ Finset.range (t + 2), w i ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < ∑ i ∈ Finset.range (t + 2), w i :=
    Finset.sum_pos (fun i _ => hw i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨div_nonneg (hw _).le hpos.le, (div_le_one hpos).mpr ?_⟩
  rw [Finset.sum_range_succ]
  have h0 : 0 ≤ ∑ i ∈ Finset.range (t + 1), w i := Finset.sum_nonneg fun i _ => (hw i).le
  linarith

/-- The geodesic average of points `x 0, …, x t` of a geodesically convex set lies in the
set. -/
theorem geodesicAverage_mem {X : Set M} (hX : GConvexSet X) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    {x : ℕ → M} : ∀ t, (∀ i ≤ t, x i ∈ X) → geodesicAverage w x t ∈ X
  | 0, hx => hx 0 le_rfl
  | t + 1, hx => hX _ (geodesicAverage_mem hX hw t fun i hi => hx i (Nat.le_succ_of_le hi)) _
      (hx (t + 1) le_rfl) _ (weight_div_sum_mem hw t)

/-- The geodesic average at `t` depends only on the first `t + 1` points and weights. -/
theorem geodesicAverage_congr {w w' : ℕ → ℝ} {x x' : ℕ → M} :
    ∀ t, (∀ i ≤ t, w i = w' i) → (∀ i ≤ t, x i = x' i) →
      geodesicAverage w x t = geodesicAverage w' x' t
  | 0, _, hx => hx 0 le_rfl
  | t + 1, hw, hx => by
    rw [geodesicAverage_succ, geodesicAverage_succ,
      geodesicAverage_congr t (fun i hi => hw i (Nat.le_succ_of_le hi))
        (fun i hi => hx i (Nat.le_succ_of_le hi)),
      hx (t + 1) le_rfl, hw (t + 1) le_rfl,
      Finset.sum_congr rfl fun i hi => hw i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- **Jensen's inequality for geodesic averages.** For a geodesically convex function on a
geodesically convex set and positive weights,
`(w 0 + … + w t) f(x̄_t) ≤ w 0 f(x 0) + … + w t f(x t)`. -/
theorem GeodesicallyConvexOn.sum_mul_geodesicAverage_le {X : Set M} {f : M → ℝ}
    (hf : GeodesicallyConvexOn X f) (hX : GConvexSet X) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    {x : ℕ → M} (t : ℕ) (hx : ∀ i ≤ t, x i ∈ X) :
    (∑ i ∈ Finset.range (t + 1), w i) * f (geodesicAverage w x t) ≤
      ∑ i ∈ Finset.range (t + 1), w i * f (x i) := by
  induction t with
  | zero => simp [geodesicAverage_zero]
  | succ t ih =>
    have hx' : ∀ i ≤ t, x i ∈ X := fun i hi => hx i (Nat.le_succ_of_le hi)
    have ih := ih hx'
    have hs := weight_div_sum_mem hw t
    have hpos : 0 < ∑ i ∈ Finset.range (t + 2), w i :=
      Finset.sum_pos (fun i _ => hw i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have h1 := hf _ (geodesicAverage_mem hX hw t hx') _ (hx (t + 1) le_rfl) _ hs
    rw [← geodesicAverage_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have h3 : (∑ i ∈ Finset.range (t + 2), w i) *
        ((1 - w (t + 1) / ∑ i ∈ Finset.range (t + 2), w i) * f (geodesicAverage w x t) +
          w (t + 1) / (∑ i ∈ Finset.range (t + 2), w i) * f (x (t + 1))) =
        (∑ i ∈ Finset.range (t + 1), w i) * f (geodesicAverage w x t) +
          w (t + 1) * f (x (t + 1)) := by
      have e : ∑ i ∈ Finset.range (t + 2), w i = ∑ i ∈ Finset.range (t + 1), w i + w (t + 1) :=
        Finset.sum_range_succ _ _
      field_simp
      rw [e]
      ring
    rw [h3] at h2
    rw [Finset.sum_range_succ (fun i => w i * f (x i)) (t + 1)]
    linarith

/-- **Uniform geodesic averages.** With all weights `1`,
`(t + 1) f(x̄_t) ≤ f(x 0) + … + f(x t)`. -/
theorem GeodesicallyConvexOn.geodesicAverage_uniform_le {X : Set M} {f : M → ℝ}
    (hf : GeodesicallyConvexOn X f) (hX : GConvexSet X) {x : ℕ → M} (t : ℕ)
    (hx : ∀ i ≤ t, x i ∈ X) :
    ((t : ℝ) + 1) * f (geodesicAverage (fun _ => 1) x t) ≤
      ∑ i ∈ Finset.range (t + 1), f (x i) := by
  have h := hf.sum_mul_geodesicAverage_le hX (w := fun _ => (1 : ℝ)) (fun _ => zero_lt_one) t hx
  simpa using h

end Lemmata.Riemannian
