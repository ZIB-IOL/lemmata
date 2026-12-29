module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Projection bounds

Manuscript: Lemma `lem:projection`.

In a real inner product space, let `K` have diameter at most `D`, let `F` be `L`-Lipschitz with
`‖F‖ ≤ B` on `K`, and let `p` be the projection of `x + F(x)` onto `K`, given by its
variational characterization `⟨y − p, x + F(x) − p⟩ ≤ 0` for all `y ∈ K`
(`exists_projection` provides it for nonempty complete convex `K`). With `r = ‖p − x‖` and
`g(x) = sup_{y∈K} ⟨y − x, F(x)⟩`:
`r² ≤ g(x) ≤ (D + B) r`, `g(p) ≤ D(1 + L) r`, `|g(x) − g(x')| ≤ (B + DL)‖x − x'‖`.
The gap is expressed through feasible comparisons (`∀ y ∈ K, ⟨y − x, F x⟩ ≤ …`).
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_le_norm_mul_norm' (a b : E) : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ :=
  real_inner_le_norm a b

/-- `lem:projection`. -/
theorem projection_bounds {K : Set E} {F : E → E} {D B L : ℝ}
    (hD : ∀ y ∈ K, ∀ y' ∈ K, ‖y - y'‖ ≤ D) (hB : ∀ y ∈ K, ‖F y‖ ≤ B)
    (hL : ∀ y ∈ K, ∀ y' ∈ K, ‖F y - F y'‖ ≤ L * ‖y - y'‖)
    {x p : E} (hx : x ∈ K) (hp : p ∈ K) (hproj : ∀ y ∈ K, ⟪y - p, x + F x - p⟫ ≤ 0) :
    ‖p - x‖ ^ 2 ≤ ⟪p - x, F x⟫ ∧
    (∀ y ∈ K, ⟪y - x, F x⟫ ≤ (D + B) * ‖p - x‖) ∧
    (∀ y ∈ K, ⟪y - p, F p⟫ ≤ D * (1 + L) * ‖p - x‖) := by
  have key : ∀ y ∈ K, ⟪y - p, F x⟫ ≤ ⟪y - p, p - x⟫ := by
    intro y hy
    have h := hproj y hy
    have e : x + F x - p = F x - (p - x) := by abel
    rw [e, inner_sub_right] at h
    linarith
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h := key x hx
    have e : ⟪x - p, p - x⟫ = -‖p - x‖ ^ 2 := by
      rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have e2 : ⟪x - p, F x⟫ = -⟪p - x, F x⟫ := by rw [← neg_sub, inner_neg_left]
    linarith
  · have e : y - x = (y - p) + (p - x) := by abel
    rw [e, inner_add_left]
    have h1 := (key y hy).trans (inner_le_norm_mul_norm' _ _)
    have h2 := inner_le_norm_mul_norm' (p - x) (F x)
    have h3 := mul_le_mul_of_nonneg_right (hD y hy p hp) (norm_nonneg (p - x))
    have h4 := mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg (p - x))
    nlinarith
  · have e : F p = F x + (F p - F x) := by abel
    rw [e, inner_add_right]
    have h1 := (key y hy).trans (inner_le_norm_mul_norm' _ _)
    have h2 := inner_le_norm_mul_norm' (y - p) (F p - F x)
    have h3 := mul_le_mul_of_nonneg_right (hD y hy p hp) (norm_nonneg (p - x))
    have hL' : ‖F p - F x‖ ≤ L * ‖p - x‖ := hL p hp x hx
    have h5 : ‖y - p‖ * ‖F p - F x‖ ≤ D * (L * ‖p - x‖) :=
      mul_le_mul (hD y hy p hp) hL' (norm_nonneg _) ((norm_nonneg _).trans (hD y hy p hp))
    nlinarith

/-- `lem:projection`, last estimate: the gap is `(B + DL)`-Lipschitz. -/
theorem gap_lipschitz {K : Set E} {F : E → E} {D B L : ℝ}
    (hD : ∀ y ∈ K, ∀ y' ∈ K, ‖y - y'‖ ≤ D) (hB : ∀ y ∈ K, ‖F y‖ ≤ B)
    (hL : ∀ y ∈ K, ∀ y' ∈ K, ‖F y - F y'‖ ≤ L * ‖y - y'‖)
    {x x' y : E} (hx : x ∈ K) (hx' : x' ∈ K) (hy : y ∈ K) :
    ⟪y - x, F x⟫ ≤ ⟪y - x', F x'⟫ + (B + D * L) * ‖x - x'‖ := by
  have e : ⟪y - x, F x⟫ - ⟪y - x', F x'⟫ = ⟪y - x, F x - F x'⟫ + ⟪x' - x, F x'⟫ := by
    have : y - x' = (y - x) + (x - x') := by abel
    rw [this, inner_add_left, inner_sub_right, ← neg_sub x x', inner_neg_left]; ring
  have h1 := inner_le_norm_mul_norm' (y - x) (F x - F x')
  have h2 := inner_le_norm_mul_norm' (x' - x) (F x')
  have h3 : ‖y - x‖ * ‖F x - F x'‖ ≤ D * (L * ‖x - x'‖) :=
    mul_le_mul (hD y hy x hx) (hL x hx x' hx') (norm_nonneg _) ((norm_nonneg _).trans (hD y hy x hx))
  have h4 : ‖x' - x‖ * ‖F x'‖ ≤ ‖x - x'‖ * B := by
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hB x' hx') (norm_nonneg _)
  nlinarith

/-- The nearest point of a nonempty complete convex set satisfies the variational
characterization used in `projection_bounds`. -/
theorem exists_projection {K : Set E} (hne : K.Nonempty) (hc : IsComplete K) (hcv : Convex ℝ K)
    (u : E) : ∃ p ∈ K, ∀ y ∈ K, ⟪y - p, u - p⟫ ≤ 0 := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hcv u
  refine ⟨p, hp, fun y hy => ?_⟩
  have := (norm_eq_iInf_iff_real_inner_le_zero hcv hp).mp hmin y hy
  rw [real_inner_comm]
  simpa [inner_sub_left, inner_sub_right, real_inner_comm] using this

end Lemmata.PolyhedralPPAD
