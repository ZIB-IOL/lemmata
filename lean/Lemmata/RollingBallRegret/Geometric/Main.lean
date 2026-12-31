module

public import Lemmata.RollingBallRegret.Geometric.Analysis
public import Lemmata.RollingBallRegret.GeometricStatement
public import Mathlib.Tactic

/-!
# Theorem 1: the inner-radius oracle–regret bound with constant 72

`tex/addenda/inner_radius_geometric.tex`, the tuning (11), the paragraph
"Choosing the tolerance", bound (15), and the proof of Theorem 1.
-/

@[expose] public section
namespace Lemmata.RollingBallRegret.Geometric

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The tolerance `h = max{D/√T, min{s₀, s₀²/r}}`, `s₀ = D (mT)^{-1/4}`, of (11). -/
noncomputable def tolerance (D r : ℝ) (T m : ℕ) : ℝ :=
  let s₀ := D / ((m : ℝ) * T) ^ (1 / 4 : ℝ)
  max (D / Real.sqrt T) (min s₀ (s₀ ^ 2 / r))

/-- The step size `η = D² / (4 L T h)` of (11). -/
noncomputable def stepSizeη (D L r : ℝ) (T m : ℕ) : ℝ :=
  D ^ 2 / (4 * L * T * tolerance D r T m)

/-- Algorithm 1 with the public parameters of (11). -/
noncomputable def algorithm (hn : 0 < n) (D L r : ℝ) (T m : ℕ) : Strategy (Space n) m :=
  strategy D r (stepSizeη D L r T m) (firstDirection hn)

/-- The comparison in the proof of Theorem 1, with `S = √T`, `X = T/ρ` and
`Y = T/ρ²`, `ρ = (mT)^{1/4}`. -/
theorem final_comparison {D r S X Y : ℝ} (hr : 0 < r) (hrD : 2 * r ≤ D) (hS : 0 ≤ S)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYS : Y ≤ S) :
    max (D * S) (min (D * X) (D ^ 2 * Y / r)) ≤
      9 * (D * S + min ((D - 2 * r) * X) ((D - 2 * r) ^ 2 * Y / r)) := by
  have hD : 0 < D := by linarith
  have hΔ : 0 ≤ D - 2 * r := by linarith
  have hmin0 : 0 ≤ min ((D - 2 * r) * X) ((D - 2 * r) ^ 2 * Y / r) :=
    le_min (by positivity) (by positivity)
  have hDS : 0 ≤ D * S := by positivity
  rcases le_or_gt r (D - 2 * r) with hc | hc
  · -- `Δ ≥ r`: `D ≤ 3Δ`.
    have h1 : D * X ≤ 9 * ((D - 2 * r) * X) := by nlinarith
    have h2 : D ^ 2 * Y / r ≤ 9 * ((D - 2 * r) ^ 2 * Y / r) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hr]
      have : D ^ 2 ≤ 9 * (D - 2 * r) ^ 2 := by nlinarith
      nlinarith
    have hm : min (D * X) (D ^ 2 * Y / r) ≤ 9 * min ((D - 2 * r) * X) ((D - 2 * r) ^ 2 * Y / r) := by
      rcases le_total ((D - 2 * r) * X) ((D - 2 * r) ^ 2 * Y / r) with hc | hc
      · rw [min_eq_left hc]; exact (min_le_left _ _).trans h1
      · rw [min_eq_right hc]; exact (min_le_right _ _).trans h2
    refine max_le ?_ ?_ <;> nlinarith
  · -- `Δ < r`: `D < 3r`, so `D²Y/r ≤ 3 D √T`.
    have h2 : D ^ 2 * Y / r ≤ 3 * (D * S) := by
      rw [div_le_iff₀ hr]
      have : D * Y ≤ D * S := mul_le_mul_of_nonneg_left hYS hD.le
      nlinarith
    have hm : min (D * X) (D ^ 2 * Y / r) ≤ 3 * (D * S) := (min_le_right _ _).trans h2
    refine max_le ?_ ?_ <;> nlinarith

/-- The linearized form of Theorem 1: for every comparator, the linearized regret of
Algorithm 1 is at most `72 L [D√T + min{Δ T^{3/4} m^{-1/4}, (Δ²/r)√(T/m)}]`. -/
theorem linear_bound (hn : 0 < n) (a : Space n) {D L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hrD : 2 * r ≤ D) {T m : ℕ} (hT : 0 < T) (hm : 0 < m) :
    (algorithm hn D L r T m).LinearBound a D L r T (72 * rate D L r T m) := by
  have he : ‖firstDirection hn‖ = 1 := norm_firstDirection hn
  have hD : 0 < D := by linarith
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- `ρ = (mT)^{1/4}` and its powers.
  set ρ := ((m : ℝ) * T) ^ (1 / 4 : ℝ) with hρ
  have hmT : (1 : ℝ) ≤ m * T := by nlinarith
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hmT (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have hρ4 : ρ ^ 4 = m * T := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set S := Real.sqrt T with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hSS : S ^ 2 = T := Real.sq_sqrt (by linarith)
  have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr hTr
  have hρ2 : S ≤ ρ ^ 2 := by
    have : S ^ 2 ≤ (ρ ^ 2) ^ 2 := by rw [hSS, ← pow_mul, hρ4]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  set s₀ := D / ρ with hs₀
  set h := tolerance D r T m with hh
  have hhdef : h = max (D / S) (min s₀ (s₀ ^ 2 / r)) := rfl
  have hs₀0 : 0 < s₀ := by positivity
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDS : D / S ≤ h := le_max_left _ _
  have hhD : h ≤ D := max_le (div_le_self hD.le hS1)
    ((min_le_left _ _).trans (div_le_self hD.le hρ1))
  have hTh : D ≤ T * h := by
    have : T * (D / S) = D * S := by rw [← hSS]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hDS (by linarith : (0 : ℝ) ≤ T)]
  have hTh2 : D ^ 2 ≤ T * h ^ 2 := by
    have h2 : (D / S) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) hDS 2
    have : T * (D / S) ^ 2 = D ^ 2 := by rw [div_pow, hSS]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ T)]
  -- Balance (12): `h (r + h) ≥ s₀²`, from either branch of the minimum.
  have hbal1 : s₀ ^ 2 ≤ h * (r + h) := by
    have hmin : min s₀ (s₀ ^ 2 / r) ≤ h := le_max_right _ _
    rcases le_total s₀ (s₀ ^ 2 / r) with hc | hc
    · rw [min_eq_left hc] at hmin; nlinarith
    · rw [min_eq_right hc] at hmin
      have : s₀ ^ 2 ≤ r * h := by rwa [div_le_iff₀' hr] at hmin
      nlinarith
  have hbal : D ^ 4 ≤ m * T * h ^ 2 * (r + h) ^ 2 := by
    have h4 : s₀ ^ 4 * (m * T) = D ^ 4 := by rw [hs₀, ← hρ4]; field_simp
    have h5 : s₀ ^ 4 ≤ (h * (r + h)) ^ 2 := by
      rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hbal1 2
    nlinarith [mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ m * T)]
  have hlin := regret_at_tolerance (x₀ := a) (e := firstDirection hn) hL hr hrD he hm hT hh0
    hTh hTh2 hhD hbal rfl
  -- Bound (15) and the comparison with `Δ`.
  have hX : (T : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ)) = T / ρ := by
    rw [hρ, Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
    have hTT : (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) = T := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hT4 : 0 < (T : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hm4 : 0 < (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc (T : ℝ) ^ (3 / 4 : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ))⁻¹
        = ((T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ)) /
            ((m : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by field_simp
      _ = _ := by rw [hTT]
  have hY : Real.sqrt ((T : ℝ) / m) = T / ρ ^ 2 := by
    have hρsq : ρ ^ 2 = Real.sqrt m * S := by
      rw [hSdef, ← Real.sqrt_mul (by positivity), ← hρ4,
        show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hρsq, Real.sqrt_div' _ (by positivity), ← hSS, Real.sqrt_sq hS0.le]
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
    field_simp
  have hTh_eq : T * h = max (D * S) (min (D * (T / ρ)) (D ^ 2 * (T / ρ ^ 2) / r)) := by
    have hTpos : (0 : ℝ) ≤ T := by linarith
    rw [hhdef, mul_max_of_nonneg _ _ hTpos, mul_min_of_nonneg _ _ hTpos]
    congr 1
    · rw [← hSS]; field_simp
    · congr 1
      · rw [hs₀]; ring
      · rw [hs₀]; ring
  have hYS : T / ρ ^ 2 ≤ S := by
    rw [div_le_iff₀ (by positivity), ← hSS]; nlinarith
  have hcmp := final_comparison (S := S) (X := T / ρ) (Y := T / ρ ^ 2) hr hrD hS0.le
    (by positivity) (by positivity) hYS
  have hrate : 72 * rate D L r T m =
      8 * L * (9 * (D * S + min ((D - 2 * r) * (T / ρ)) ((D - 2 * r) ^ 2 * (T / ρ ^ 2) / r))) := by
    simp only [rate]
    rw [mul_assoc (D - 2 * r), hX, hY, ← hSdef,
      show (D - 2 * r) ^ 2 / r * (T / ρ ^ 2) = (D - 2 * r) ^ 2 * (T / ρ ^ 2) / r by ring]
    ring
  have hfin : 8 * L * T * h ≤ 72 * rate D L r T m := by
    rw [hrate, mul_assoc (8 * L), hTh_eq]
    exact mul_le_mul_of_nonneg_left hcmp (by positivity)
  intro C O ω hc hgL u hu
  exact (hlin C O ω hc hgL u hu).trans hfin

/-- Theorem 1 for the explicit Algorithm 1: certified, with regret at most
`72 L [D√T + min{Δ T^{3/4} m^{-1/4}, (Δ²/r)√(T/m)}]` on every admissible body,
fixed oracle and adaptive loss sequence. -/
theorem algorithm_spec (hn : 0 < n) (a : Space n) {D L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hrD : 2 * r ≤ D) {T m : ℕ} (hT : 0 < T) (hm : 0 < m) :
    (algorithm hn D L r T m).Certified a D r ∧
      (algorithm hn D L r T m).Guarantees a D L r T (72 * rate D L r T m) :=
  ⟨strategy_certified hr.le (norm_firstDirection hn) hm,
    Strategy.guarantees_of_linear (linear_bound hn a hL hr hrD hT hm)⟩

end Lemmata.RollingBallRegret.Geometric

namespace Lemmata.RollingBallRegret

/-- Theorem 1 of `tex/addenda/inner_radius_geometric.tex`. -/
theorem geometric_bound : GeometricBound :=
  fun _ hn a _ _ _ hL hr hrD _ _ hT hm =>
    ⟨_, Geometric.algorithm_spec hn a hL hr hrD hT hm⟩

end Lemmata.RollingBallRegret
