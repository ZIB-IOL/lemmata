module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: the saturation `h` of Theorem `thm:bounded`

Manuscript: proof of Theorem `thm:bounded`. For real `t` put
`h(t) = t − ½ [t−1]₊² + ½ [t−2]₊²` and `h'(t) = clamp(2 − t, 0, 1)`.
On `t ≥ 0` this is the paper's `h`; the formula is used on all of `ℝ` (where `h(t) = t`
for `t ≤ 1`). We prove: `h = id` and `h' = 1` on `(−∞,1]`, `0 ≤ h ≤ 3/2` on `[0,∞)`,
`0 ≤ h' ≤ 1`, `h'` is `1`-Lipschitz, `h` is `1`-Lipschitz, and the two-sided tangent bound
`h(t) + h'(t)(s−t) − (s−t)²/2 ≤ h(s) ≤ h(t) + h'(t)(s−t)`, which gives both that `h'` is the
derivative of `h` and that `h` is concave.
-/

namespace Lemmata.PolyhedralPPAD.MinMax

/-- The saturation `h(t) = t − ½ [t−1]₊² + ½ [t−2]₊²`. -/
noncomputable def sat (t : ℝ) : ℝ := t - max (t - 1) 0 ^ 2 / 2 + max (t - 2) 0 ^ 2 / 2

/-- Its clipped derivative `h'(t) = max 0 (min 1 (2 − t))`. -/
noncomputable def dsat (t : ℝ) : ℝ := max 0 (min 1 (2 - t))

lemma sat_of_le_one {t : ℝ} (ht : t ≤ 1) : sat t = t := by
  simp only [sat, max_def]; split_ifs <;> nlinarith

lemma dsat_of_le_one {t : ℝ} (ht : t ≤ 1) : dsat t = 1 := by
  simp only [dsat, max_def, min_def]; split_ifs <;> linarith

lemma sat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sat t := by
  simp only [sat, max_def]; split_ifs <;> nlinarith

lemma sat_le (t : ℝ) : sat t ≤ 3 / 2 := by
  simp only [sat, max_def]; split_ifs <;> nlinarith

lemma abs_sat_le {t : ℝ} (ht : 0 ≤ t) : |sat t| ≤ 3 / 2 :=
  abs_le.mpr ⟨by linarith [sat_nonneg ht], sat_le t⟩

lemma dsat_nonneg (t : ℝ) : 0 ≤ dsat t := le_max_left _ _

lemma dsat_le_one (t : ℝ) : dsat t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma abs_dsat_le (t : ℝ) : |dsat t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [dsat_nonneg t], dsat_le_one t⟩

lemma dsat_lip (s t : ℝ) : |dsat s - dsat t| ≤ |s - t| := by
  rw [abs_le]
  rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    simp only [dsat, max_def, min_def] <;> split_ifs <;> constructor <;> linarith

/-- The three pieces of `h` and `h'`. -/
lemma sat_cases (t : ℝ) :
    (t ≤ 1 ∧ sat t = t ∧ dsat t = 1) ∨
    (1 ≤ t ∧ t ≤ 2 ∧ sat t = t - (t - 1) ^ 2 / 2 ∧ dsat t = 2 - t) ∨
    (2 ≤ t ∧ sat t = 3 / 2 ∧ dsat t = 0) := by
  rcases le_total t 1 with h1 | h1
  · exact Or.inl ⟨h1, sat_of_le_one h1, dsat_of_le_one h1⟩
  rcases le_total t 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_, ?_⟩)
    · simp only [sat, max_eq_left (by linarith : 0 ≤ t - 1), max_eq_right (by linarith : t - 2 ≤ 0)]
      ring
    · simp only [dsat, min_eq_right (by linarith : 2 - t ≤ 1), max_eq_right (by linarith : 0 ≤ 2 - t)]
  · refine Or.inr (Or.inr ⟨h2, ?_, ?_⟩)
    · simp only [sat, max_eq_left (by linarith : 0 ≤ t - 1), max_eq_left (by linarith : 0 ≤ t - 2)]
      ring
    · simp only [dsat, min_eq_right (by linarith : 2 - t ≤ 1), max_eq_left (by linarith : 2 - t ≤ 0)]

/-- The tangent bounds: `h(s) ≤ h(t) + h'(t)(s−t) ≤ h(s) + (s−t)²/2`. -/
lemma sat_tangent (s t : ℝ) :
    sat s ≤ sat t + dsat t * (s - t) ∧ sat t + dsat t * (s - t) - (s - t) ^ 2 / 2 ≤ sat s := by
  rcases sat_cases s with ⟨hs, es, -⟩ | ⟨hs, hs', es, -⟩ | ⟨hs, es, -⟩ <;>
  rcases sat_cases t with ⟨ht, et, dt⟩ | ⟨ht, ht', et, dt⟩ | ⟨ht, et, dt⟩ <;>
  rw [es, et, dt] <;> constructor <;>
  nlinarith [sq_nonneg (s - t), sq_nonneg (s - 1), sq_nonneg (s - 2), sq_nonneg (t - 1),
    sq_nonneg (t - 2)]

lemma sat_lip (s t : ℝ) : |sat s - sat t| ≤ |s - t| := by
  obtain ⟨h1, h2⟩ := sat_tangent s t
  obtain ⟨h3, h4⟩ := sat_tangent t s
  have a1 := dsat_nonneg t; have a2 := dsat_le_one t
  have a3 := dsat_nonneg s; have a4 := dsat_le_one s
  rw [abs_le]
  rcases le_total s t with hst | hst
  · rw [abs_of_nonpos (by linarith)]; constructor <;> nlinarith
  · rw [abs_of_nonneg (by linarith)]; constructor <;> nlinarith

/-- `h` is concave on `ℝ`. -/
lemma sat_concave : ConcaveOn ℝ Set.univ sat := by
  refine ⟨convex_univ, fun s _ t _ θ φ hθ hφ hsum => ?_⟩
  set m := θ • s + φ • t
  have h1 := (sat_tangent s m).1
  have h2 := (sat_tangent t m).1
  have hm : θ * (s - m) + φ * (t - m) = 0 := by
    simp only [m, smul_eq_mul]; rw [← sub_eq_zero]; have : φ = 1 - θ := by linarith
    subst this; ring
  have e1 : θ * (dsat m * (s - m)) + φ * (dsat m * (t - m)) = 0 := by
    linear_combination dsat m * hm
  have e2 : θ * sat m + φ * sat m = sat m := by linear_combination sat m * hsum
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left h2 hφ]

/-- `h'` is the derivative of `h` everywhere. -/
lemma hasDerivAt_sat (t : ℝ) : HasDerivAt sat (dsat t) t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  have hev : ∀ᶠ s in nhds t, |s - t| ≤ 2 * c := by
    have := Metric.ball_mem_nhds t (by positivity : (0:ℝ) < 2 * c)
    filter_upwards [this] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs; exact hs.le
  filter_upwards [hev] with s hs
  obtain ⟨h1, h2⟩ := sat_tangent s t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, smul_eq_mul]
  have hsq : (s - t) ^ 2 / 2 ≤ c * |s - t| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (s - t)]
  constructor <;> nlinarith

end Lemmata.PolyhedralPPAD.MinMax
