module

public import Lemmata.FrankWolfe.Proof.Scaling
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace Lemmata.FWNonstationary

open Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- DOCS_BEGIN_MAIN
/-- The quadratic cost of a Frank–Wolfe step can be measured from a comparator
to the atom if the extrapolated point lies in the smooth convex domain. -/
theorem anchored_descent {U : Set E} {f : E → ℝ} {L γ : ℝ} {x a s : E}
    (hconv : ConvexOn ℝ U f) (hsm : IsSmoothOn U f L)
    (hx : x ∈ U) (ha : a ∈ U) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hz : x + (γ / (1 - γ)) • (s - a) ∈ U) :
    f (x + γ • (s - x)) - f a ≤ (1 - γ) * (f x - f a)
      - γ * fderiv ℝ f x (a - s) + L * γ ^ 2 / (2 * (1 - γ)) * ‖s - a‖ ^ 2 := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hratio : 0 ≤ γ / (1 - γ) := div_nonneg hγ hpos.le
  have hmul : (1 - γ) * (γ / (1 - γ)) = γ := by field_simp
  have hpoint : (1 - γ) • (x + (γ / (1 - γ)) • (s - a)) + γ • a =
      x + γ • (s - x) := by
    rw [smul_add, smul_smul, hmul, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  have hj := hconv.2 hz ha hpos.le hγ (show 1 - γ + γ = 1 by ring)
  rw [hpoint] at hj
  have hu := hsm x hx _ hz
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hratio] at hu
  calc
    f (x + γ • (s - x)) - f a ≤
        (1 - γ) * (f x + (γ / (1 - γ)) * fderiv ℝ f x (s - a) +
          L / 2 * ((γ / (1 - γ)) * ‖s - a‖) ^ 2) + γ * f a - f a := by
      simp only [smul_eq_mul] at hj
      linarith [mul_le_mul_of_nonneg_left hu hpos.le]
    _ = _ := by
      rw [map_sub, map_sub]
      field_simp [hpos.ne']
      ring

/-- An additive linear-oracle error costs at most twice that error in the
comparison of an atom with an endpoint of an inscribed midpoint ball. -/
theorem midpoint_slack {C : Set E} {g : StrongDual ℝ E} {s a v : E} {r δ : ℝ}
    (hr : 0 ≤ r) (hb : Metric.closedBall ((1 / 2 : ℝ) • (a + s)) r ⊆ C)
    (hv : ∀ y ∈ C, g v ≤ g y) (hs : g s ≤ g v + δ) :
    2 * r * ‖g‖ - 2 * δ ≤ g (a - s) := by
  have h := ball_scaling hr hb hv
  simp only [map_sub, map_smul, map_add, smul_eq_mul] at h ⊢
  linarith
-- DOCS_END_MAIN

end Lemmata.FWNonstationary
