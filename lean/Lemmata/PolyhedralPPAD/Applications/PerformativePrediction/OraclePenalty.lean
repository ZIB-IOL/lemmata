module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# An exact penalty for rational Euclidean projection

Minimize squared distance plus twice a multiplier bound times the total positive
violation. The objective gap dominates squared distance to the true projection.
A small full-dimensional ball around it has low objective even for a thin polytope.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Finset Metric
open scoped RealInnerProductSpace
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {m : ℕ}

def slack (a : Fin m → W) (r : Fin m → ℝ) (x : W) (j : Fin m) :=
  ⟪a j, x⟫ - r j

def cost (a : Fin m → W) (r : Fin m → ℝ) (q : W) (B : ℝ) (x : W) :=
  ‖x - q‖ ^ 2 + 2 * B * ∑ j, max (slack a r x j) 0

def slope (a : Fin m → W) (r : Fin m → ℝ) (x : W) (j : Fin m) :=
  if 0 < slack a r x j then a j else 0

def direction (a : Fin m → W) (r : Fin m → ℝ) (q : W) (B : ℝ) (x : W) :=
  x - q + B • ∑ j, slope a r x j

variable {a : Fin m → W} {r : Fin m → ℝ} {q p : W} {B : ℝ}

lemma strong_cut (hB : 0 ≤ B) (a : Fin m → W) (r : Fin m → ℝ) (q x y : W) :
    2 * ⟪direction a r q B x, y - x⟫ + ‖y - x‖ ^ 2 ≤ cost a r q B y - cost a r q B x := by
  have he : ‖y - q‖ ^ 2 = ‖x - q‖ ^ 2 + 2 * ⟪x - q, y - x⟫ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [show y - q = x - q + (y - x) by abel, norm_add_sq_real]
  have hs : ∑ j, ⟪slope a r x j, y - x⟫ ≤
      (∑ j, max (slack a r y j) 0) - ∑ j, max (slack a r x j) 0 := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold slope
    split
    · rename_i h
      rw [max_eq_left h.le, inner_sub_right]
      have := le_max_left (slack a r y j) 0
      unfold slack at *
      linarith
    · rename_i h
      rw [max_eq_right (not_lt.mp h), inner_zero_left, sub_zero]
      exact le_max_right _ _
  simp only [direction, inner_add_left, real_inner_smul_left, sum_inner, cost]
  linarith [mul_le_mul_of_nonneg_left hs hB]

/-- Estimates needed for a rational query. All size conditions use the same power of two. -/
structure Bounds (a : Fin m → W) (r : Fin m → ℝ) (q p : W) (B : ℝ) : Prop where
  large : 16 ≤ B
  count : (m : ℝ) ≤ B
  query : ‖q‖ ≤ B
  point : ‖p‖ ≤ B
  rows : ∀ j, ‖a j‖ ≤ B
  feasible : ∀ j, slack a r p j ≤ 0
  gap : ∀ j, slack a r p j ≠ 0 → 1 / B ≤ |slack a r p j|
  normal : ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j ∧ c j ≤ B) ∧
    q - p = ∑ j, c j • (if slack a r p j = 0 then a j else 0)

lemma Bounds.pos (h : Bounds a r q p B) : 0 < B := by linarith [h.large]

lemma Bounds.lower (h : Bounds a r q p B) (x : W) :
    ‖x - p‖ ^ 2 + ‖p - q‖ ^ 2 ≤ cost a r q B x := by
  obtain ⟨c, hc, he⟩ := h.normal
  have hs : ⟪q - p, x - p⟫ ≤ B * ∑ j, max (slack a r x j) 0 := by
    rw [he, sum_inner, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left]
    split
    · rename_i hj
      rw [inner_sub_right, show ⟪a j, p⟫ = r j from sub_eq_zero.mp hj]
      exact mul_le_mul_of_nonneg_left (le_max_left _ 0) (hc j).1 |>.trans
        (mul_le_mul_of_nonneg_right (hc j).2 (le_max_right _ _))
    · rw [inner_zero_left, mul_zero]; exact mul_nonneg h.pos.le (le_max_right _ _)
  have heq : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪q - p, x - p⟫ + ‖p - q‖ ^ 2 := by
    conv_lhs => rw [show x - q = x - p - (q - p) by abel, norm_sub_sq_real,
      real_inner_comm, norm_sub_rev q p]
  unfold cost
  linarith

lemma Bounds.small_ball (h : Bounds a r q p B) {y : W} (hy : y ∈ closedBall p (1 / B ^ 12)) :
    cost a r q B y ≤ ‖p - q‖ ^ 2 + 1 / B ^ 6 := by
  have hb := h.pos
  have hb1 : 1 ≤ B := by linarith [h.large]
  have hrad : 1 / B ^ 12 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hb1)
    |>.trans (by norm_num)
  rw [mem_closedBall, dist_eq_norm] at hy
  have hpq := (norm_sub_le p q).trans (add_le_add h.point h.query)
  have he : ‖y - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 + (4 * B + 1) * (1 / B ^ 12) := by
    have hh := (norm_sub_le_norm_sub_add_norm_sub y p q).trans (add_le_add hy le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have he := mul_le_mul_of_nonneg_right hpq (by positivity : 0 ≤ 1 / B ^ 12)
    nlinarith [mul_le_mul_of_nonneg_right hrad (by positivity : 0 ≤ 1 / B ^ 12)]
  have hs : ∑ j, max (slack a r y j) 0 ≤ B * (B * (1 / B ^ 12)) := by
    calc _ ≤ ∑ _j : Fin m, B * (1 / B ^ 12) := by
           refine sum_le_sum fun j _ => max_le ?_ (by positivity)
           have ht := (real_inner_le_norm (a j) (y - p)).trans
             (mul_le_mul (h.rows j) hy (norm_nonneg _) hb.le)
           rw [inner_sub_right] at ht
           have hp := h.feasible j
           unfold slack at hp ⊢
           linarith
      _ = (m : ℝ) * (B * (1 / B ^ 12)) := by simp
      _ ≤ _ := by gcongr; exact h.count
  refine (add_le_add he (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * B))).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h1 : B ≤ B ^ 3 := le_self_pow₀ hb1 (by decide)
  have h2 : 7 * B ^ 3 ≤ B ^ 6 := by
    rw [show B ^ 6 = B ^ 3 * B ^ 3 by ring]
    gcongr
    linarith [h.large]
  field_simp
  nlinarith

lemma Bounds.cut (h : Bounds a r q p B) (x : W)
    (hx : ¬ cost a r q B x ≤ ‖p - q‖ ^ 2 + 1 / B ^ 6) :
    direction a r q B x ≠ 0 ∧
    ∀ y ∈ closedBall p (1 / B ^ 12), ⟪direction a r q B x, y - x⟫ ≤ 0 := by
  have key (y : W) (hy : y ∈ closedBall p (1 / B ^ 12)) :
      ⟪direction a r q B x, y - x⟫ < 0 := by
    linarith [strong_cut h.pos.le a r q x y, h.small_ball hy, sq_nonneg ‖y - x‖]
  refine ⟨fun hz => ?_, fun y hy => (key y hy).le⟩
  have := key p (mem_closedBall_self (by positivity))
  rw [hz, inner_zero_left] at this
  exact lt_irrefl _ this

lemma Bounds.identify (h : Bounds a r q p B) {x : W}
    (hx : cost a r q B x ≤ ‖p - q‖ ^ 2 + 1 / B ^ 6) (j : Fin m) :
    |slack a r x j| ≤ 1 / B ^ 2 ↔ slack a r p j = 0 := by
  have hb := h.pos
  have hdist : ‖x - p‖ ≤ 1 / B ^ 3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, one_pow, ← pow_mul]
    linarith [h.lower x]
  have he : |slack a r x j - slack a r p j| ≤ 1 / B ^ 2 := by
    unfold slack
    rw [sub_sub_sub_cancel_right, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (h.rows j) hdist (norm_nonneg _) hb.le).trans (le_of_eq ?_)
    field_simp
  constructor
  · intro hs
    by_contra hn
    have hgap := h.gap j hn
    have ht : 1 / B ^ 2 + 1 / B ^ 2 < 1 / B := by field_simp; linarith [h.large]
    rw [abs_le] at he hs
    rw [abs_of_nonpos (h.feasible j)] at hgap
    linarith
  · intro hz
    simpa [hz] using he

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
