module

public import Lemmata.RiemannianOptimism.Proof.MinMax

@[expose] public section

/-!
# The min-max method RIODA on a constrained problem

For `η ≤ 1 / (4 L)` and constants of the error terms at most `1/4`, the inequality of Lemma 8
loses its error terms. What remains is a recursion for the squared distance
`A_t = d(x_t, xs)² + d(y_t, ys)²` to a saddle point, together with a bound for the gap
`f(a_t, ys) - f(xs, b_t)` of the played points. The recursion is solved for convex-concave and
for strongly convex-concave functions.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace
open Finset

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

/-- **One step of RIODA.** For `4 η L ≤ 1` and constants `Cx, Cy ≤ 1/4` of the two steps,
`f(a, ys) - f(xs, b) ≤ (A + (Δ - 1 - μη/2) A') / (2η) + (Ex + Ey) Δ / 2` with
`A = d(x, xs)² + d(y, ys)²` and `A' = d(x', xs)² + d(y', ys)²`. -/
theorem rioda_step_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax)
    (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) {f : M → N → ℝ}
    {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L η ε Δ Ex Ey : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μ) (hμη : μ * η ≤ 1) (hL0 : 0 ≤ L) (hηL : 4 * η * L ≤ 1)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {x : M} {y : N} {qx px : M} {qy py : N} {a : M} {b : N} {x' : M} {y' : N} (hx : x ∈ X)
    (hy : y ∈ Y) (hstep : IsRIODAStep X Y f η ε x y qx px qy py a b x' y') (hε : 0 ≤ ε)
    (hε4 : 2 * η * ε < 1 / 4) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hEx : 0 < Ex) (hEy : 0 < Ey)
    {xs : M} {ys : N} (hxs : xs ∈ X) (hys : ys ∈ Y)
    (hCx : riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ ≤ 1 / 4)
    (hCy : riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ ≤ 1 / 4) :
    f a ys - f xs b ≤
      1 / (2 * η) * (dist x xs ^ 2 + dist y ys ^ 2 +
        (Δ - 1 - μ * η / 2) * (dist x' xs ^ 2 + dist y' ys ^ 2)) + (Ex + Ey) * Δ / 2 := by
  have h := reduction_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hη hμ hμη hL0 hf hlip hx hy
    hstep hε hε4 hΔ hΔ1 hEx hEy hxs hys
  have hc0 : 0 < 1 / (2 * η) := by positivity
  have hLc : L ≤ 1 / (2 * η) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have he0 : 0 ≤ 2 * η * ε := by positivity
  have k1 : (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 3 / 4)) *
      dist qx x' ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have k2 : (L + 1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 3 / 4)) *
      dist qy y' ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have hL2 : L * (1 + 2 * (2 * η * ε)) ≤ 1 / (2 * η) / 2 * (1 + 2 * (2 * η * ε)) :=
    mul_le_mul_of_nonneg_right hLc (by positivity)
  have k3 : (L * (1 + 2 * (2 * η * ε)) +
      1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ex ‖gx a y‖ - 1)) * dist qx x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have k4 : (L * (1 + 2 * (2 * η * ε)) +
      1 / (2 * η) * (riodConstant η L κmin (2 * η * ε) Δ Ey ‖gy x b‖ - 1)) * dist qy y ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  linarith

/-! ### Two recursions -/

/-- The partial sums of `((t + 2) (t + 3))⁻¹` are at most `1/2`. -/
theorem sum_inv_mul_le (N : ℕ) :
    ∑ t ∈ range N, (((t : ℝ) + 2) * ((t : ℝ) + 3))⁻¹ ≤ 1 / 2 - 1 / ((N : ℝ) + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (((N : ℝ) + 2) * ((N : ℝ) + 3))⁻¹ = 1 / ((N : ℝ) + 2) - 1 / ((N : ℝ) + 3) := by
      field_simp
      ring
    push_cast
    have e : (N : ℝ) + 1 + 2 = (N : ℝ) + 3 := by ring
    rw [e]
    linarith

/-- **The recursion of the convex case.** Let `0 ≤ g_t ≤ c (A_t + (Δ_t - 1) A_{t+1}) + e Δ_t`
with `Δ_t = (t + 2)⁻²`. Then `A_t ≤ 2 A_0 + e / c` for all `t`, and
`∑_{t < N} g_t ≤ 2 c A_0 + 3 e / 2`. -/
theorem convex_recursion {A g : ℕ → ℝ} {c e : ℝ} (hc : 0 < c) (he : 0 ≤ e)
    (hA : ∀ t, 0 ≤ A t) (hg : ∀ t, 0 ≤ g t)
    (hstep : ∀ t, g t ≤ c * (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1)) +
      e * (((t : ℝ) + 2) ^ 2)⁻¹) :
    (∀ t, A t ≤ 2 * A 0 + e / c) ∧ ∀ N, ∑ t ∈ range N, g t ≤ 2 * c * A 0 + 3 * e / 2 := by
  -- the recursion without division
  have hrec : ∀ t : ℕ, ((t : ℝ) + 1) * ((t : ℝ) + 3) * A (t + 1) ≤
      ((t : ℝ) + 2) ^ 2 * A t + e / c := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := (hg t).trans (hstep t)
    have h2 : 0 < ((t : ℝ) + 2) ^ 2 := by positivity
    have h3 : (((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 2) ^ 2 = 1 := inv_mul_cancel₀ h2.ne'
    have h4 : 0 ≤ A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1) +
        e / c * (((t : ℝ) + 2) ^ 2)⁻¹ := by
      have : c * (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1) +
          e / c * (((t : ℝ) + 2) ^ 2)⁻¹) = c * (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1)) +
            e * (((t : ℝ) + 2) ^ 2)⁻¹ := by
        field_simp
      exact nonneg_of_mul_nonneg_right (by linarith) hc
    have h5 := mul_nonneg h4 h2.le
    have h6 : (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1) +
        e / c * (((t : ℝ) + 2) ^ 2)⁻¹) * ((t : ℝ) + 2) ^ 2 =
        ((t : ℝ) + 2) ^ 2 * A t + e / c -
          (((t : ℝ) + 2) ^ 2 - 1) * A (t + 1) := by
      calc (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1) +
            e / c * (((t : ℝ) + 2) ^ 2)⁻¹) * ((t : ℝ) + 2) ^ 2
          = ((t : ℝ) + 2) ^ 2 * A t +
            ((((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 2) ^ 2 - ((t : ℝ) + 2) ^ 2) * A (t + 1) +
              e / c * ((((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 2) ^ 2) := by ring
        _ = _ := by rw [h3]; ring
    nlinarith
  -- the invariant
  have hinv : ∀ t : ℕ, A t * ((t : ℝ) + 2) ≤ 2 * A 0 * ((t : ℝ) + 1) + e / c * t := by
    intro t
    induction t with
    | zero => simp; linarith
    | succ t ih =>
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h1 := hrec t
      have h2 : ((t : ℝ) + 2) ^ 2 * A t ≤
          ((t : ℝ) + 2) * (2 * A 0 * ((t : ℝ) + 1) + e / c * t) := by
        have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (t : ℝ) + 2)
        nlinarith
      have h3 : ((t : ℝ) + 1) * (((t : ℝ) + 3) * A (t + 1)) ≤
          ((t : ℝ) + 1) * (2 * A 0 * ((t : ℝ) + 2) + e / c * ((t : ℝ) + 1)) := by
        nlinarith
      have h4 := le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      push_cast
      nlinarith
  have hec : 0 ≤ e / c := div_nonneg he hc.le
  have hbound : ∀ t, A t ≤ 2 * A 0 + e / c := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := hinv t
    have h2 : 2 * A 0 * ((t : ℝ) + 1) + e / c * t ≤ (2 * A 0 + e / c) * ((t : ℝ) + 2) := by
      nlinarith [hA 0]
    exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
  refine ⟨hbound, fun N => ?_⟩
  -- the weighted terms
  have hw : ∀ t : ℕ, (((t : ℝ) + 2) ^ 2)⁻¹ * A (t + 1) ≤
      (2 * A 0 + e / c) * (((t : ℝ) + 2) * ((t : ℝ) + 3))⁻¹ := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := hinv (t + 1)
    push_cast at h1
    have h2 : A (t + 1) * ((t : ℝ) + 3) ≤ (2 * A 0 + e / c) * ((t : ℝ) + 2) := by
      nlinarith [hA 0]
    calc (((t : ℝ) + 2) ^ 2)⁻¹ * A (t + 1)
        = A (t + 1) * ((t : ℝ) + 3) * ((((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 3)⁻¹) := by
          field_simp
      _ ≤ (2 * A 0 + e / c) * ((t : ℝ) + 2) * ((((t : ℝ) + 2) ^ 2)⁻¹ * ((t : ℝ) + 3)⁻¹) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * A 0 + e / c) * (((t : ℝ) + 2) * ((t : ℝ) + 3))⁻¹ := by
          field_simp
  -- the sum
  have key : ∀ N : ℕ, ∑ t ∈ range N, g t ≤ c * (A 0 - A N) +
      c * ((2 * A 0 + e / c) * ∑ t ∈ range N, (((t : ℝ) + 2) * ((t : ℝ) + 3))⁻¹) +
        e * ∑ t ∈ range N, (((t : ℝ) + 2) ^ 2)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h1 := hstep N
      have h2 := mul_le_mul_of_nonneg_left (hw N) hc.le
      nlinarith
  have h1 := key N
  have h2 := sum_inv_mul_le N
  have h3 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 2) := by positivity
  have h4 := sum_inv_add_two_sq_le_one N
  have h5 : c * ((2 * A 0 + e / c) * ∑ t ∈ range N, (((t : ℝ) + 2) * ((t : ℝ) + 3))⁻¹) ≤
      c * ((2 * A 0 + e / c) * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (by linarith [hA 0])) hc.le
  have h6 : c * ((2 * A 0 + e / c) * (1 / 2)) = c * A 0 + e / 2 := by
    field_simp
  have h7 : e * ∑ t ∈ range N, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ e := mul_le_of_le_one_right he h4
  nlinarith [hA N, mul_nonneg hc.le (hA N)]

/-- **The recursion of the strongly convex case.** Let
`0 ≤ g_t ≤ c (A_t + (Δ_t - 1 - 2 r) A_{t+1}) + e Δ_t` with `Δ_t = min {(t + 2)⁻², r}` and
`r > 0`. Then `A_t ≤ (1 + r)⁻ᵗ A_0 + e / c` and `g_t ≤ c (1 + r)⁻ᵗ A_0 + 5 e / 4`. -/
theorem strong_recursion {A g : ℕ → ℝ} {c e r : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hr : 0 < r)
    (hA : ∀ t, 0 ≤ A t) (hg : ∀ t, 0 ≤ g t)
    (hstep : ∀ t, g t ≤ c * (A t + (min ((((t : ℝ) + 2) ^ 2)⁻¹) r - 1 - 2 * r) *
      A (t + 1)) + e * min ((((t : ℝ) + 2) ^ 2)⁻¹) r) :
    (∀ t, A t ≤ ((1 + r)⁻¹) ^ t * A 0 + e / c) ∧
      ∀ t, g t ≤ c * (((1 + r)⁻¹) ^ t * A 0) + 5 * e / 4 := by
  have hq0 : 0 < (1 + r)⁻¹ := by positivity
  have hq1 : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hec : 0 ≤ e / c := div_nonneg he hc.le
  -- one step of the recursion
  have hrec : ∀ t : ℕ, A (t + 1) ≤ (1 + r)⁻¹ * A t + e / c * (((t : ℝ) + 2) ^ 2)⁻¹ := by
    intro t
    have hΔ0 : 0 < (((t : ℝ) + 2) ^ 2)⁻¹ := by positivity
    have hmin1 : min ((((t : ℝ) + 2) ^ 2)⁻¹) r ≤ (((t : ℝ) + 2) ^ 2)⁻¹ := min_le_left _ _
    have hmin2 : min ((((t : ℝ) + 2) ^ 2)⁻¹) r ≤ r := min_le_right _ _
    have h1 := (hg t).trans (hstep t)
    have h2 : 0 ≤ A t + (min ((((t : ℝ) + 2) ^ 2)⁻¹) r - 1 - 2 * r) * A (t + 1) +
        e / c * min ((((t : ℝ) + 2) ^ 2)⁻¹) r := by
      have : c * (A t + (min ((((t : ℝ) + 2) ^ 2)⁻¹) r - 1 - 2 * r) * A (t + 1) +
          e / c * min ((((t : ℝ) + 2) ^ 2)⁻¹) r) =
          c * (A t + (min ((((t : ℝ) + 2) ^ 2)⁻¹) r - 1 - 2 * r) * A (t + 1)) +
            e * min ((((t : ℝ) + 2) ^ 2)⁻¹) r := by
        field_simp
      exact nonneg_of_mul_nonneg_right (by linarith) hc
    have h3 : (1 + r) * A (t + 1) ≤ A t + e / c * (((t : ℝ) + 2) ^ 2)⁻¹ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin2) (hA (t + 1)),
        mul_le_mul_of_nonneg_left hmin1 hec]
    have h4 : A (t + 1) ≤ (1 + r)⁻¹ * (A t + e / c * (((t : ℝ) + 2) ^ 2)⁻¹) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact h3
    have h5 : (1 + r)⁻¹ * (e / c * (((t : ℝ) + 2) ^ 2)⁻¹) ≤
        e / c * (((t : ℝ) + 2) ^ 2)⁻¹ :=
      mul_le_of_le_one_left (by positivity) hq1
    linarith [mul_add (1 + r)⁻¹ (A t) (e / c * (((t : ℝ) + 2) ^ 2)⁻¹)]
  -- unrolled
  have hsum : ∀ t : ℕ, A t ≤ ((1 + r)⁻¹) ^ t * A 0 +
      e / c * ∑ i ∈ range t, (((i : ℝ) + 2) ^ 2)⁻¹ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, pow_succ]
      have h1 := hrec t
      have h2 := mul_le_mul_of_nonneg_left ih hq0.le
      have h3 : (1 + r)⁻¹ * (e / c * ∑ i ∈ range t, (((i : ℝ) + 2) ^ 2)⁻¹) ≤
          e / c * ∑ i ∈ range t, (((i : ℝ) + 2) ^ 2)⁻¹ :=
        mul_le_of_le_one_left (mul_nonneg hec (sum_nonneg fun i _ => by positivity)) hq1
      nlinarith
  have hbound : ∀ t, A t ≤ ((1 + r)⁻¹) ^ t * A 0 + e / c := by
    intro t
    have h1 := hsum t
    have h2 : e / c * ∑ i ∈ range t, (((i : ℝ) + 2) ^ 2)⁻¹ ≤ e / c :=
      mul_le_of_le_one_right hec (sum_inv_add_two_sq_le_one t)
    linarith
  refine ⟨hbound, fun t => ?_⟩
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hΔ0 : 0 < (((t : ℝ) + 2) ^ 2)⁻¹ := by positivity
  have hΔ4 : (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hmin1 : min ((((t : ℝ) + 2) ^ 2)⁻¹) r ≤ 1 / 4 := (min_le_left _ _).trans hΔ4
  have hmin2 : min ((((t : ℝ) + 2) ^ 2)⁻¹) r ≤ r := min_le_right _ _
  have h1 := hstep t
  have h2 : (min ((((t : ℝ) + 2) ^ 2)⁻¹) r - 1 - 2 * r) * A (t + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA (t + 1))
  have h3 := mul_le_mul_of_nonneg_left (hbound t) hc.le
  have h4 : c * (((1 + r)⁻¹) ^ t * A 0 + e / c) = c * (((1 + r)⁻¹) ^ t * A 0) + e := by
    field_simp
  have h5 : e * min ((((t : ℝ) + 2) ^ 2)⁻¹) r ≤ e * (1 / 4) :=
    mul_le_mul_of_nonneg_left hmin1 he
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

/-- **The linear rate in exponential form.** For `0 < μ ≤ L` and `n μ ≥ 17 L log (B / ε)`,
`(1 + μ / (16 L))⁻ⁿ B ≤ ε`. -/
theorem rate_pow_le_of_log {μ L B ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 ≤ B) (hε : 0 < ε)
    (n : ℕ) (hn : 17 * L * Real.log (B / ε) ≤ (n : ℝ) * μ) :
    ((1 + μ / (16 * L))⁻¹) ^ n * B ≤ ε := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hμ17 : -(μ / (17 * L)) + 1 = 1 - 16 * (μ / (16 * L)) / 17 := by
    field_simp
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = μ / (16 * L) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 16 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← hr] at hμ17 ⊢
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, mul_zero]
    exact hε.le
  have hq : (1 + r)⁻¹ ≤ Real.exp (-(μ / (17 * L))) := by
    have h1 : (1 + r)⁻¹ ≤ 1 - 16 * r / 17 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 1 + r)
      rw [inv_mul_cancel₀ (by positivity)]
      nlinarith [mul_nonneg hr0.le (by linarith : (0 : ℝ) ≤ 1 - 16 * r)]
    rw [← hμ17] at h1
    exact h1.trans (Real.add_one_le_exp _)
  have hpow : ((1 + r)⁻¹) ^ n ≤ Real.exp (-((n : ℝ) * μ / (17 * L))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hq n
    rw [← Real.exp_nat_mul] at h1
    have h2 : (n : ℝ) * -(μ / (17 * L)) = -((n : ℝ) * μ / (17 * L)) := by ring
    rwa [h2] at h1
  have hlog : B / ε ≤ Real.exp ((n : ℝ) * μ / (17 * L)) := by
    have h1 : Real.log (B / ε) ≤ (n : ℝ) * μ / (17 * L) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc B / ε = Real.exp (Real.log (B / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  have h4 : Real.exp (-((n : ℝ) * μ / (17 * L))) * (B / ε) ≤ 1 := by
    calc Real.exp (-((n : ℝ) * μ / (17 * L))) * (B / ε)
        ≤ Real.exp (-((n : ℝ) * μ / (17 * L))) * Real.exp ((n : ℝ) * μ / (17 * L)) :=
          mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : ((1 + r)⁻¹) ^ n * (B / ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpow (by positivity)).trans h4
  have h6 : ((1 + r)⁻¹) ^ n * B = ((1 + r)⁻¹) ^ n * (B / ε) * ε := by
    field_simp
  rw [h6]
  exact mul_le_of_le_one_left hε.le h5

/-- **The linear rate with one round less.** For `0 < μ ≤ L`, `log (B / ε) ≥ 2 μ / L` and
`(n + 1) μ ≥ 17 L log (B / ε)`, `(1 + μ / (16 L))⁻ⁿ B ≤ ε`. The proof uses
`(1 + r)⁻¹ ≤ exp (-32 r / 33)` for `0 ≤ r ≤ 1/16`. -/
theorem rate_pow_le_of_log_succ {μ L B ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 ≤ B)
    (hε : 0 < ε) (hBε : 2 * μ / L ≤ Real.log (B / ε)) (n : ℕ)
    (hn : 17 * L * Real.log (B / ε) ≤ ((n : ℝ) + 1) * μ) :
    ((1 + μ / (16 * L))⁻¹) ^ n * B ≤ ε := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, mul_zero]
    exact hε.le
  obtain ⟨r, hr⟩ : ∃ r, r = μ / (16 * L) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 16 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hkey : Real.log (B / ε) ≤ (n : ℝ) * (32 * r / 33) := by
    have e : (n : ℝ) * (32 * r / 33) = (n : ℝ) * μ * 2 / (33 * L) := by
      rw [hr]
      field_simp
      ring
    have h4 : 2 * μ ≤ Real.log (B / ε) * L := by rwa [div_le_iff₀ hL] at hBε
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  rw [← hr]
  have hlog1 : 32 * r / 33 ≤ Real.log (1 + r) := by
    have h1 := Real.le_log_one_add_of_nonneg hr0.le
    have h2 : 32 * r / 33 ≤ 2 * r / (r + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hq : (1 + r)⁻¹ ≤ Real.exp (-(32 * r / 33)) := by
    have h3 : (1 + r)⁻¹ = Real.exp (-Real.log (1 + r)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    rw [h3]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : ((1 + r)⁻¹) ^ n ≤ Real.exp (-((n : ℝ) * (32 * r / 33))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hq n
    rw [← Real.exp_nat_mul] at h1
    have h2 : (n : ℝ) * -(32 * r / 33) = -((n : ℝ) * (32 * r / 33)) := by ring
    rwa [h2] at h1
  have hlog : B / ε ≤ Real.exp ((n : ℝ) * (32 * r / 33)) := by
    calc B / ε = Real.exp (Real.log (B / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hkey
  have h4 : Real.exp (-((n : ℝ) * (32 * r / 33))) * (B / ε) ≤ 1 := by
    calc Real.exp (-((n : ℝ) * (32 * r / 33))) * (B / ε)
        ≤ Real.exp (-((n : ℝ) * (32 * r / 33))) * Real.exp ((n : ℝ) * (32 * r / 33)) :=
          mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : ((1 + r)⁻¹) ^ n * (B / ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpow (by positivity)).trans h4
  have h6 : ((1 + r)⁻¹) ^ n * B = ((1 + r)⁻¹) ^ n * (B / ε) * ε := by
    field_simp
  rw [h6]
  exact mul_le_of_le_one_left hε.le h5

/-- For `(t + 1) μ ≥ 17 L log (B / ε)`, `(1 + μ / (16 L))⁻ᵗ B ≤ 17 ε / 16`. -/
theorem rate_pow_le {μ L B ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 ≤ B) (hε : 0 < ε) (t : ℕ)
    (ht : 17 * L * Real.log (B / ε) ≤ ((t : ℝ) + 1) * μ) :
    ((1 + μ / (16 * L))⁻¹) ^ t * B ≤ 17 / 16 * ε := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have h3 := rate_pow_le_of_log hμ hμL hB hε (t + 1) (by push_cast; exact ht)
  obtain ⟨r, hr⟩ : ∃ r, r = μ / (16 * L) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 16 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← hr] at h3 ⊢
  have h7 : ((1 + r)⁻¹) ^ t = ((1 + r)⁻¹) ^ (t + 1) * (1 + r) := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  rw [h7]
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 + r),
    mul_le_mul_of_nonneg_left (by linarith : 1 + r ≤ 17 / 16) hε.le]

/-- **A sum for arbitrary comparators.** Let
`g_t ≤ c (A_t + (Δ_t - 1) A_{t+1}) + e Δ_t` with `Δ_t = (t + 2)⁻²` and `0 ≤ A_t ≤ D`. Then
`∑_{t < N} g_t ≤ 2 c D + e`. -/
theorem bounded_recursion {A g : ℕ → ℝ} {c e D : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hA : ∀ t, 0 ≤ A t) (hAD : ∀ t, A t ≤ D)
    (hstep : ∀ t, g t ≤ c * (A t + ((((t : ℝ) + 2) ^ 2)⁻¹ - 1) * A (t + 1)) +
      e * (((t : ℝ) + 2) ^ 2)⁻¹) (N : ℕ) :
    ∑ t ∈ range N, g t ≤ 2 * c * D + e := by
  have hD : 0 ≤ D := (hA 0).trans (hAD 0)
  have key : ∀ N : ℕ, ∑ t ∈ range N, g t ≤ c * (A 0 - A N) +
      (c * D + e) * ∑ t ∈ range N, (((t : ℝ) + 2) ^ 2)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      have h1 := hstep N
      have hΔ : (0 : ℝ) ≤ (((N : ℝ) + 2) ^ 2)⁻¹ := by positivity
      have h2 : c * ((((N : ℝ) + 2) ^ 2)⁻¹ * A (N + 1)) ≤ c * ((((N : ℝ) + 2) ^ 2)⁻¹ * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAD (N + 1)) hΔ) hc
      nlinarith
  have h1 := key N
  have h2 : (c * D + e) * ∑ t ∈ range N, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ c * D + e :=
    mul_le_of_le_one_right (by positivity) (sum_inv_add_two_sq_le_one N)
  nlinarith [mul_nonneg hc (hA N), mul_le_mul_of_nonneg_left (hAD 0) hc]

/-! ### The precision of the algorithm -/

/-- The arithmetic of the precision: with `e = 1 / (2 m)` and `2 S + 2 ≤ m`,
`e / (1 - 4 e) · S ≤ 1/4`. -/
theorem rioda_precision_real {m S : ℝ} (hm : 40 ≤ m) (hS : 2 * S + 2 ≤ m) :
    1 / (2 * m) / (1 - 4 * (1 / (2 * m))) * S ≤ 1 / 4 := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have h0 : 1 - 4 * (1 / (2 * m)) = (m - 2) / m := by
    field_simp
    ring
  have h1 : 1 / (2 * m) / (1 - 4 * (1 / (2 * m))) = 1 / (2 * (m - 2)) := by
    rw [h0, div_div_eq_mul_div, div_eq_div_iff hm2.ne' (by positivity)]
    field_simp
  rw [h1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The number whose inverse occurs in the precision is at least `40`. -/
theorem forty_le_precision {L κ G E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) : 40 ≤ Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)) := by
  have h1 : 1 ≤ Δ⁻¹ := (one_le_inv₀ hΔ).mpr hΔ1
  have hk : 0 ≤ -κ := by linarith
  have h2 : 0 ≤ G ^ 2 / L * (E⁻¹ + 12 * -κ / L) := by positivity
  nlinarith

/-- The relative precision of RIODA is `1 / (2 m)` with `m = Δ⁻¹ (40 + …)`. -/
theorem two_mul_riodaPrecision {L κ G E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ =
      1 / (2 * (Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)))) := by
  have hm := forty_le_precision (G := G) hL hκ hE hΔ hΔ1
  rw [riodaPrecision]
  obtain ⟨m, hmdef⟩ : ∃ m, m = Δ⁻¹ * (40 + G ^ 2 / L * (E⁻¹ + 12 * -κ / L)) := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hmin : min (1 / 8) m⁻¹ = m⁻¹ := by
    apply min_eq_right
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  rw [hmin]
  field_simp
  ring

theorem riodaPrecision_nonneg {L κ G E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : 0 ≤ riodaPrecision L κ G E Δ := by
  have hm := forty_le_precision (G := G) hL hκ hE hΔ hΔ1
  rw [riodaPrecision]
  exact mul_nonneg hL.le (le_min (by norm_num) (inv_nonneg.mpr (by linarith)))

theorem two_mul_riodaPrecision_lt {L κ G E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : 2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ < 1 / 4 := by
  have hm := forty_le_precision (G := G) hL hκ hE hΔ hΔ1
  rw [two_mul_riodaPrecision hL hκ hE hΔ hΔ1, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **The precision of RIODA covers the errors**: with `η = 1 / (4 L)` and the precision of the
algorithm, the constant of the error terms is at most `1/4` whenever the partial gradient of
the hint at the played point has norm at most `G`. -/
theorem riodaConstant_le {L κ G E Δ γ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ G) :
    riodConstant (1 / (4 * L)) L κ (2 * (1 / (4 * L)) * riodaPrecision L κ G E Δ) Δ E γ ≤
      1 / 4 := by
  have hk : 0 ≤ -κ := by linarith
  have hi : 1 ≤ Δ⁻¹ := (one_le_inv₀ hΔ).mpr hΔ1
  rw [two_mul_riodaPrecision hL hκ hE hΔ hΔ1, riodConstant]
  refine rioda_precision_real (forty_le_precision hL hκ hE hΔ hΔ1) ?_
  have h1 : 8 * (1 / (4 * L)) ^ 2 * L ^ 2 = 1 / 2 := by
    field_simp
    norm_num
  have h2 : 2 * (1 / (4 * L)) * γ ^ 2 * (E⁻¹ + 48 * -κ * (1 / (4 * L))) =
      γ ^ 2 / L * (E⁻¹ + 12 * -κ / L) / 2 := by
    field_simp
    ring
  have h3 : γ ^ 2 / L * (E⁻¹ + 12 * -κ / L) ≤ G ^ 2 / L * (E⁻¹ + 12 * -κ / L) := by
    have h4 : γ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hγ0 hγ 2
    have h5 : 0 ≤ E⁻¹ + 12 * -κ / L := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 hL.le) h5
  have h6 : 0 ≤ γ ^ 2 / L * (E⁻¹ + 12 * -κ / L) := by positivity
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ Δ⁻¹)]

/-! ### Runs with the precision of the algorithm -/

/-- The secondary points and the played points of a run lie in the sets. -/
theorem IsRIODARun.mem {X : Set M} {Y : Set N} {f : M → N → ℝ} {η : ℝ} {ε : ℕ → ℝ}
    {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M} {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f η ε x y qx px qy py a b) (t : ℕ) :
    x t ∈ X ∧ y t ∈ Y ∧ a t ∈ X ∧ b t ∈ Y := by
  refine ⟨?_, ?_, (hrun.2.2 t).1.2.2.1, (hrun.2.2 t).2.2.2.1⟩
  · cases t with
    | zero => exact hrun.1
    | succ t => exact (hrun.2.2 t).1.2.2.2.1
  · cases t with
    | zero => exact hrun.2.1
    | succ t => exact (hrun.2.2 t).2.2.2.2.1

/-- **The step inequality of a run** with `η = 1 / (4 L)` and the precision of the algorithm
for parameters `Δ_t ∈ (0, 1]` and `E_t > 0`: for all `(u, v) ∈ X × Y`,
`f(a_t, v) - f(u, b_t) ≤ 2 L (A_t + (Δ_t - 1 - μ / (8 L)) A_{t+1}) + E_t Δ_t` with
`A_t = d(x_t, u)² + d(y_t, v)²`. -/
theorem rioda_run_step {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax)
    (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) {f : M → N → ℝ}
    {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L : ℝ} {G : ℕ → ℝ} (hL : 0 < L)
    (hμ : 0 ≤ μ) (hμL : μ ≤ 4 * L) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hlip : SaddleLipschitzOn X Y gx gy L) {E Δ : ℕ → ℝ} (hE : ∀ t, 0 < E t)
    (hΔ : ∀ t, 0 < Δ t) (hΔ1 : ∀ t, Δ t ≤ 1) {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M}
    {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L)) (fun t => riodaPrecision L κmin (G t) (E t) (Δ t))
      x y qx px qy py a b)
    (hGx : ∀ t, ‖gx (a t) (y t)‖ ≤ G t) (hGy : ∀ t, ‖gy (x t) (b t)‖ ≤ G t) {u : M} {v : N}
    (hu : u ∈ X) (hv : v ∈ Y) (t : ℕ) :
    f (a t) v - f u (b t) ≤
      2 * L * (dist (x t) u ^ 2 + dist (y t) v ^ 2 +
        (Δ t - 1 - μ / (8 * L)) * (dist (x (t + 1)) u ^ 2 + dist (y (t + 1)) v ^ 2)) +
      E t * Δ t := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hμη : μ * (1 / (4 * L)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact hμL
  have hηL : 4 * (1 / (4 * L)) * L ≤ 1 := by
    have : 4 * (1 / (4 * L)) * L = 1 := by field_simp
    exact this.le
  have h := rioda_step_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hη hμ hμη hL.le hηL hf hlip
    (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t)
    (riodaPrecision_nonneg hL hκmin (hE t) (hΔ t) (hΔ1 t))
    (two_mul_riodaPrecision_lt hL hκmin (hE t) (hΔ t) (hΔ1 t)) (hΔ t) (hΔ1 t) (hE t) (hE t) hu
    hv (riodaConstant_le hL hκmin (hE t) (hΔ t) (hΔ1 t) (norm_nonneg _) (hGx t))
    (riodaConstant_le hL hκmin (hE t) (hΔ t) (hΔ1 t) (norm_nonneg _) (hGy t))
  have e1 : 1 / (2 * (1 / (4 * L))) = 2 * L := by
    field_simp
    norm_num
  have e2 : μ * (1 / (4 * L)) / 2 = μ / (8 * L) := by
    field_simp
    ring
  rw [e1, e2] at h
  linarith

/-- Jensen's inequality for the averages of the played points. -/
theorem average_gap_le {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y}
    (hf : StronglyConvexConcaveOn X Y f gx gy 0) {a : ℕ → M} {b : ℕ → N} (ha : ∀ t, a t ∈ X)
    (hb : ∀ t, b t ∈ Y) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y) (t : ℕ) :
    ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) v -
        f u (geodesicAverage (fun _ => 1) b t)) ≤
      ∑ i ∈ range (t + 1), (f (a i) v - f u (b i)) := by
  have h1 := (((hf.1 v hv).gConvexOn le_rfl).geodesicallyConvexOn hX).geodesicAverage_uniform_le
    hX (x := a) t fun i _ => ha i
  have h2 := (((hf.2 u hu).gConvexOn le_rfl).geodesicallyConvexOn hY).geodesicAverage_uniform_le
    hY (x := b) t fun i _ => hb i
  rw [sum_sub_distrib]
  simp only [sum_neg_distrib] at h2
  nlinarith

omit [MetricSpace M] [MetricSpace N] in
/-- The gap of a point of `X × Y` against a saddle point is nonnegative. -/
theorem saddle_gap_nonneg {X : Set M} {Y : Set N} {f : M → N → ℝ} {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {a : M} {b : N} (ha : a ∈ X) (hb : b ∈ Y) :
    0 ≤ f a ys - f xs b := by
  have h1 := hs.2.2.1 a ha
  have h2 := hs.2.2.2 b hb
  linarith

/-- **Theorem 3 for convex-concave functions.** -/
theorem rioda_convex_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hLM : CosineLower M κmax)
    (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin) (hLN : CosineLower N κmax)
    (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0) (hκ : κmax ≤ 0) {X : Set M}
    {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y) {f : M → N → ℝ}
    {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {L ε₀ : ℝ} {G : ℕ → ℝ} (hL : 0 < L)
    (hε₀ : 0 < ε₀) (hf : StronglyConvexConcaveOn X Y f gx gy 0)
    (hlip : SaddleLipschitzOn X Y gx gy L) {xs : M} {ys : N}
    (hs : IsSaddlePointOn X Y f xs ys) {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M}
    {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L))
      (fun t => riodaPrecision L κmin (G t) (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
      b)
    (hGx : ∀ t, ‖gx (a t) (y t)‖ ≤ G t) (hGy : ∀ t, ‖gy (x t) (b t)‖ ≤ G t) :
    (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
        2 * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / (12 * L)) ∧
      ∀ t : ℕ, ((t : ℝ) + 1) * (f (geodesicAverage (fun _ => 1) a t) ys -
          f xs (geodesicAverage (fun _ => 1) b t)) ≤
        4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / 4 := by
  have hΔ : ∀ t : ℕ, (0 : ℝ) < (((t : ℝ) + 2) ^ 2)⁻¹ := fun t => by positivity
  have hΔ1 : ∀ t : ℕ, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := fun t => by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hstep := fun t => rioda_run_step hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL le_rfl
    (by linarith) hf hlip (E := fun _ => ε₀ / 6) (fun _ => by positivity) hΔ hΔ1 hrun hGx hGy
    hs.1 hs.2.1 t
  have hrec := convex_recursion (A := fun t => dist (x t) xs ^ 2 + dist (y t) ys ^ 2)
    (g := fun t => f (a t) ys - f xs (b t)) (c := 2 * L) (e := ε₀ / 6) (by positivity)
    (by positivity) (fun t => by positivity)
    (fun t => saddle_gap_nonneg hs (hrun.mem t).2.2.1 (hrun.mem t).2.2.2) fun t => by
      have h := hstep t
      simp only [zero_div, sub_zero] at h
      exact h
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h := hrec.1 t
    have e : ε₀ / 6 / (2 * L) = ε₀ / (12 * L) := by
      field_simp
      norm_num
    rw [e] at h
    exact h
  · have h1 := average_gap_le hX hY hf (fun t => (hrun.mem t).2.2.1)
      (fun t => (hrun.mem t).2.2.2) hs.1 hs.2.1 t
    have h2 := hrec.2 (t + 1)
    linarith

/-- **An approximate saddle point on bounded sets.** -/
theorem rioda_duality_gap_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin)
    (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {DX DY : ℝ} (hDX : ∀ u ∈ X, ∀ u' ∈ X, dist u u' ≤ DX)
    (hDY : ∀ v ∈ Y, ∀ v' ∈ Y, dist v v' ≤ DY) {f : M → N → ℝ} {gx : ∀ x : M, N → T x}
    {gy : M → ∀ y : N, S y} {L ε₀ : ℝ} {G : ℕ → ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hf : StronglyConvexConcaveOn X Y f gx gy 0) (hlip : SaddleLipschitzOn X Y gx gy L)
    {x : ℕ → M} {y : ℕ → N} {qx px : ℕ → M} {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L))
      (fun t => riodaPrecision L κmin (G t) (ε₀ / 6) ((((t : ℝ) + 2) ^ 2)⁻¹)) x y qx px qy py a
      b)
    (hGx : ∀ t, ‖gx (a t) (y t)‖ ≤ G t) (hGy : ∀ t, ‖gy (x t) (b t)‖ ≤ G t) (t : ℕ) :
    IsApproxSaddlePointOn X Y f ((4 * L * (DX ^ 2 + DY ^ 2) + ε₀ / 6) / ((t : ℝ) + 1))
      (geodesicAverage (fun _ => 1) a t) (geodesicAverage (fun _ => 1) b t) := by
  have hΔ : ∀ t : ℕ, (0 : ℝ) < (((t : ℝ) + 2) ^ 2)⁻¹ := fun t => by positivity
  have hΔ1 : ∀ t : ℕ, (((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := fun t => by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have ha : ∀ t, a t ∈ X := fun t => (hrun.mem t).2.2.1
  have hb : ∀ t, b t ∈ Y := fun t => (hrun.mem t).2.2.2
  refine ⟨geodesicAverage_mem hX (fun _ => zero_lt_one) t fun i _ => ha i,
    geodesicAverage_mem hY (fun _ => zero_lt_one) t fun i _ => hb i, fun u hu v hv => ?_⟩
  have hstep := fun t => rioda_run_step hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL le_rfl
    (by linarith) hf hlip (E := fun _ => ε₀ / 6) (fun _ => by positivity) hΔ hΔ1 hrun hGx hGy
    hu hv t
  have hsum := bounded_recursion (A := fun t => dist (x t) u ^ 2 + dist (y t) v ^ 2)
    (g := fun t => f (a t) v - f u (b t)) (c := 2 * L) (e := ε₀ / 6) (D := DX ^ 2 + DY ^ 2)
    (by positivity) (by positivity) (fun t => by positivity)
    (fun t => add_le_add
      (pow_le_pow_left₀ dist_nonneg (hDX _ (hrun.mem t).1 _ hu) 2)
      (pow_le_pow_left₀ dist_nonneg (hDY _ (hrun.mem t).2.1 _ hv) 2))
    (fun t => by
      have h := hstep t
      simp only [zero_div, sub_zero] at h
      exact h) (t + 1)
  have h1 := average_gap_le hX hY hf ha hb hu hv t
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [le_div_iff₀ ht]
  linarith

/-- **Theorem 3 for strongly convex-concave functions.** -/
theorem rioda_stronglyConvex_aux {κmin κmax : ℝ} (hUM : CosineUpper M κmin)
    (hLM : CosineLower M κmax) (hHM : HessianBound M κmin κmax) (hUN : CosineUpper N κmin)
    (hLN : CosineLower N κmax) (hHN : HessianBound N κmin κmax) (hκmin : κmin ≤ 0)
    (hκ : κmax ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x : M, N → T x} {gy : M → ∀ y : N, S y} {μ L ε₀ : ℝ}
    {G : ℕ → ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hε₀ : 0 < ε₀)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {xs : M} {ys : N} (hs : IsSaddlePointOn X Y f xs ys) {x : ℕ → M} {y : ℕ → N}
    {qx px : ℕ → M} {qy py : ℕ → N} {a : ℕ → M} {b : ℕ → N}
    (hrun : IsRIODARun X Y f (1 / (4 * L))
      (fun t => riodaPrecision L κmin (G t) (ε₀ / 4)
        (min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L)))) x y qx px qy py a b)
    (hGx : ∀ t, ‖gx (a t) (y t)‖ ≤ G t) (hGy : ∀ t, ‖gy (x t) (b t)‖ ≤ G t) :
    (∀ t, dist (x t) xs ^ 2 + dist (y t) ys ^ 2 ≤
        ((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) + ε₀ / (8 * L)) ∧
      (∀ t, f (a t) ys - f xs (b t) ≤
        2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) +
          5 * ε₀ / 16) ∧
      ∀ t : ℕ, 17 * L * Real.log (4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2) / ε₀) ≤
        ((t : ℝ) + 1) * μ → f (a t) ys - f xs (b t) ≤ ε₀ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hr : 0 < μ / (16 * L) := by positivity
  have hΔ : ∀ t : ℕ, (0 : ℝ) < min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L)) := fun t =>
    lt_min (by positivity) hr
  have hΔ1 : ∀ t : ℕ, min ((((t : ℝ) + 2) ^ 2)⁻¹) (μ / (16 * L)) ≤ 1 := fun t => by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by nlinarith))
  have hstep := fun t => rioda_run_step hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hμ.le
    (by linarith) hf hlip (E := fun _ => ε₀ / 4) (fun _ => by positivity) hΔ hΔ1 hrun hGx hGy
    hs.1 hs.2.1 t
  have hrec := strong_recursion (A := fun t => dist (x t) xs ^ 2 + dist (y t) ys ^ 2)
    (g := fun t => f (a t) ys - f xs (b t)) (c := 2 * L) (e := ε₀ / 4) (r := μ / (16 * L))
    (by positivity) (by positivity) hr (fun t => by positivity)
    (fun t => saddle_gap_nonneg hs (hrun.mem t).2.2.1 (hrun.mem t).2.2.2) fun t => by
      have h := hstep t
      have e : μ / (8 * L) = 2 * (μ / (16 * L)) := by
        field_simp
        norm_num
      rw [e] at h
      exact h
  have e1 : ε₀ / 4 / (2 * L) = ε₀ / (8 * L) := by
    field_simp
    norm_num
  have e2 : 5 * (ε₀ / 4) / 4 = 5 * ε₀ / 16 := by ring
  have hgap : ∀ t, f (a t) ys - f xs (b t) ≤
      2 * L * (((1 + μ / (16 * L))⁻¹) ^ t * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) +
        5 * ε₀ / 16 := fun t => by
    have h := hrec.2 t
    rw [e2] at h
    exact h
  refine ⟨fun t => ?_, hgap, fun t ht => ?_⟩
  · have h := hrec.1 t
    rw [e1] at h
    exact h
  · have h1 := hgap t
    have h2 := rate_pow_le hμ hμL (B := 4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))
      (by positivity) hε₀ t ht
    have h3 : ((1 + μ / (16 * L))⁻¹) ^ t *
        (4 * L * (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2)) =
        2 * (2 * L * (((1 + μ / (16 * L))⁻¹) ^ t *
          (dist (x 0) xs ^ 2 + dist (y 0) ys ^ 2))) := by ring
    rw [h3] at h2
    linarith

end Lemmata.RiemannianOptimism
