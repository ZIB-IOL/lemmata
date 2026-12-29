module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.MonotoneVI

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The cutting-plane steps of `lem:nonexp` and `lem:monotone`

Manuscript: Appendix `app:algorithms`, proofs of `lem:nonexp` and `lem:monotone`.

These are the geometric estimates for the ellipsoid steps. See `Ellipsoid.lean`
and `OracleInstance.lean` for the algorithm and its bit complexity.

`lem:nonexp`, with `U = S ∘ Π` nonexpansive and `z = U(z)`, `v = q − U(q)`:

* `cut_ineq`: `⟨v, q − z⟩ ≥ ‖v‖²/2`;
* `cut_ball`: if `‖v‖ > ν`, the half-space `{y : ⟨v, y − q⟩ ≤ 0}` strictly contains the ball of
  radius `ν/4` about `z` (every such `y` has `⟨v, y − q⟩ < 0`);
* `stop_good`: if `‖v‖ ≤ ν`, the point `Π(q)` has residual `‖S(Πq) − Πq‖ ≤ ν`;
* `inexact_cut`: with `‖ṽ − v‖ ≤ ν²/(128(ν + ‖q − c‖ + D₂))` and `‖ṽ‖ > 3ν/4`, `‖v‖ ≥ ν/2`
  and `⟨ṽ, q − y⟩ > 0` for `‖y − z‖ ≤ ν/16`;
* `inexact_stop`: with the same accuracy and `‖ṽ‖ ≤ 3ν/4`, `‖v‖ ≤ ν`.

`lem:monotone`:

* `step_factor`: with `λ = μ/K²`, `1 − 2λμ + λ²K² = 1 − μ²/K²`
  (the manuscript's `λ = μ/(K_F+μ)²`, `K = K_F + μ`);
* `gap_of_step`: for `p = Π(x − λG(x))`, `⟨G(x), x − u⟩ ≤ (H + D₂/λ)‖x − p‖` whenever
  `‖G(x)‖ ≤ H` and `‖u − p‖ ≤ D₂`;
* `step_err`: evaluation errors in `G` are multiplied by at most `λ` in `Π(x − λG(x))`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The projection fixes points of `X`. -/
lemma proj_fix {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {a : W} (ha : a ∈ X) : P a = a := by
  have := (hP a).2 a ha
  rw [real_inner_self_eq_norm_sq] at this
  have h0 : ‖a - P a‖ = 0 := by nlinarith [norm_nonneg (a - P a)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- `⟨v, q − z⟩ ≥ ‖v‖²/2` for `v = q − U(q)`, `U` nonexpansive and `U(z) = z`. -/
lemma cut_ineq {U : W → W} (hU : ∀ a b, ‖U a - U b‖ ≤ ‖a - b‖) {z : W} (hz : U z = z)
    (q : W) : ‖q - U q‖ ^ 2 / 2 ≤ ⟪q - U q, q - z⟫ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (hU q z) 2
  rw [hz] at h
  have e : U q - z = (q - z) - (q - U q) := by abel
  rw [e, norm_sub_sq_real, real_inner_comm] at h
  linarith

/-- If `‖v‖ > ν`, the cut half-space contains the ball of radius `ν/4` about `z`, strictly. -/
lemma cut_ball {U : W → W} (hU : ∀ a b, ‖U a - U b‖ ≤ ‖a - b‖) {z : W} (hz : U z = z)
    {q y : W} {ν : ℝ} (hν : 0 ≤ ν) (hv : ν < ‖q - U q‖) (hy : ‖y - z‖ ≤ ν / 4) :
    ⟪q - U q, y - q⟫ < 0 := by
  have hc := cut_ineq hU hz q
  have e : y - q = (y - z) - (q - z) := by abel
  rw [e, inner_sub_right]
  have hi := real_inner_le_norm (q - U q) (y - z)
  have := mul_le_mul_of_nonneg_left hy (norm_nonneg (q - U q))
  nlinarith

/-- Stopping rule: if `‖q − U(q)‖ ≤ ν` with `U = S ∘ Π`, `S : X → X` nonexpansive and `Π` the
projection, then `Π(q)` has residual at most `ν`. -/
lemma stop_good {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {S : W → W} (hS : MapsTo S X X)
    {q : W} {ν : ℝ} (hv : ‖q - S (P q)‖ ≤ ν) : ‖S (P q) - P q‖ ≤ ν := by
  have hm : S (P q) ∈ X := hS (hP q).1
  have := proj_nonexp_cvx hP (S (P q)) q
  rw [proj_fix hP hm, norm_sub_rev (S (P q)) q] at this
  exact this.trans hv

/-- Inexact cuts: accuracy `ν²/(128(ν + ‖q − c‖ + D₂))` suffices, with a retained ball of
radius `ν/16` about `z`. -/
lemma inexact_cut {U : W → W} (hU : ∀ a b, ‖U a - U b‖ ≤ ‖a - b‖) {z c q y vt : W}
    (hz : U z = z) {ν D₂ : ℝ} (hν : 0 < ν) (hzc : ‖z - c‖ ≤ D₂)
    (hacc : ‖vt - (q - U q)‖ ≤ ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂)))
    (hbig : 3 * ν / 4 < ‖vt‖) (hy : ‖y - z‖ ≤ ν / 16) :
    ν / 2 ≤ ‖q - U q‖ ∧ 0 < ⟪vt, q - y⟫ := by
  set v := q - U q
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans hzc
  set B := ν + ‖q - c‖ + D₂
  have hB : 0 < B := by positivity
  have hBν : ν ≤ B := by simp only [B]; linarith [norm_nonneg (q - c)]
  have hδ : ν ^ 2 / (128 * B) ≤ ν / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hv : ν / 2 ≤ ‖v‖ := by
    have := norm_sub_norm_le vt v
    linarith
  refine ⟨hv, ?_⟩
  have hc := cut_ineq hU hz q
  -- `‖q − y‖ ≤ B`
  have hqy : ‖q - y‖ ≤ B := by
    have e : q - y = (q - c) + (c - z) + (z - y) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (q - c) (c - z)
    rw [norm_sub_rev c z] at this
    rw [norm_sub_rev z y]
    simp only [B]; linarith
  have herr : |⟪vt - v, q - y⟫| ≤ ν ^ 2 / 128 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖vt - v‖ * ‖q - y‖ ≤ ν ^ 2 / (128 * B) * B :=
          mul_le_mul hacc hqy (norm_nonneg _) (by positivity)
      _ = ν ^ 2 / 128 := by field_simp
  have hyz : ⟪v, y - z⟫ ≤ ‖v‖ * (ν / 16) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have e1 : ⟪vt, q - y⟫ = ⟪v, q - y⟫ + ⟪vt - v, q - y⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have e2 : ⟪v, q - y⟫ = ⟪v, q - z⟫ - ⟪v, y - z⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  change ‖v‖ ^ 2 / 2 ≤ ⟪v, q - z⟫ at hc
  rw [e1, e2]
  have := (abs_le.1 herr).1
  nlinarith

omit [InnerProductSpace ℝ W] in
/-- Inexact stopping: with the same accuracy, `‖ṽ‖ ≤ 3ν/4` gives `‖v‖ ≤ ν`. -/
lemma inexact_stop {q c vt : W} {v : W} {ν D₂ : ℝ} (hν : 0 < ν) (hD₂ : 0 ≤ D₂)
    (hacc : ‖vt - v‖ ≤ ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂))) (hsmall : ‖vt‖ ≤ 3 * ν / 4) :
    ‖v‖ ≤ ν := by
  have hB : 0 < ν + ‖q - c‖ + D₂ := by positivity
  have hδ : ν ^ 2 / (128 * (ν + ‖q - c‖ + D₂)) ≤ ν / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg (q - c)]
  have := norm_sub_norm_le v vt
  rw [norm_sub_rev] at this
  linarith

/-- The step factor of `lem:monotone`: `λ = μ/K²` gives `1 − 2λμ + λ²K² = 1 − μ²/K² ≤ 1`. -/
lemma step_factor {μ K : ℝ} (hK : 0 < K) :
    1 - 2 * (μ / K ^ 2) * μ + (μ / K ^ 2) ^ 2 * K ^ 2 = 1 - μ ^ 2 / K ^ 2 ∧
      1 - μ ^ 2 / K ^ 2 ≤ 1 := by
  refine ⟨by field_simp; ring, ?_⟩
  have : 0 ≤ μ ^ 2 / K ^ 2 := by positivity
  linarith

/-- Gap from residual: for `p = Π(x − λG(x))`, `⟨G(x), x − u⟩ ≤ (H + D₂/λ)‖x − p‖`. -/
lemma gap_of_step {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {G : W → W} {x u : W} {l H D₂ : ℝ}
    (hl : 0 < l) (hu : u ∈ X) (hH : ‖G x‖ ≤ H) (hD : ‖u - P (x - l • G x)‖ ≤ D₂) :
    ⟪G x, x - u⟫ ≤ (H + D₂ / l) * ‖x - P (x - l • G x)‖ := by
  set p := P (x - l • G x)
  have h := (hP (x - l • G x)).2 u hu
  change ⟪x - l • G x - p, u - p⟫ ≤ 0 at h
  rw [show x - l • G x - p = (x - p) - l • G x by abel, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real] at h
  have h1 : ⟪G x, x - p⟫ ≤ H * ‖x - p‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have h2 : ⟪x - p, u - p⟫ ≥ -(‖x - p‖ * D₂) := by
    have := neg_abs_le ⟪x - p, u - p⟫
    have := (abs_real_inner_le_norm (x - p) (u - p)).trans
      (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
    linarith
  have e : ⟪G x, x - u⟫ = ⟪G x, x - p⟫ - ⟪G x, u - p⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [e, add_mul, div_mul_eq_mul_div]
  have h3 : -⟪G x, u - p⟫ ≤ D₂ * ‖x - p‖ / l := by
    rw [le_div_iff₀ hl]; nlinarith
  linarith

/-- Evaluation errors in `G` are multiplied by at most `λ` in the projected step. -/
lemma step_err {X : Set W} {P : W → W}
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0) {x g g' : W} {l : ℝ} (hl : 0 ≤ l) :
    ‖P (x - l • g) - P (x - l • g')‖ ≤ l * ‖g - g'‖ := by
  refine (proj_nonexp_cvx hP _ _).trans (le_of_eq ?_)
  rw [show x - l • g - (x - l • g') = -(l • (g - g')) by rw [smul_sub]; abel, norm_neg,
    norm_smul, Real.norm_of_nonneg hl]

end Lemmata.PolyhedralPPAD.Performative
