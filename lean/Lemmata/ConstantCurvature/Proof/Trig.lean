module

public import Lemmata.Riemannian.Main
public import Lemmata.ConstantCurvature.Proof.Sinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Hyperbolic trigonometry along a line

Let `γ` be a line of hyperbolic space, parametrized by arc length, and `p` a point. The
hyperbolic cosine of the distance from `p` to `γ t` is `C t = α cosh t - β sinh t` with real
numbers `α ≥ 1` and `β`, and `m² = α² - β² - 1 ≥ 0` is the square of the hyperbolic sine of the
distance from `p` to the line. This file studies the functions `ρ = arcosh C`, the distance,
`ψ = ρ / sinh ρ` and `j = ψ C'`, half the derivative of `ρ²`. Their derivatives are

* `ψ' = -F(ρ) C'` and
* `j' = 1 + F(ρ) m²`,

with `F(r) = (r cosh r - sinh r) / sinh³ r`. The function `F` is nonnegative and decreasing, and
`F(r) sinh² r = r coth r - 1`. This gives `1 ≤ j' ≤ ρ(0) coth ρ(0)`, and by integration the two
comparison inequalities for the squared distance.
-/

namespace Lemmata.ConstantCurvature

open Lemmata.Riemannian

/-- A function with nonnegative derivative on `[0, ∞)` does not decrease there. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → 0 ≤ f' t) {a : ℝ} (ha : 0 ≤ a) : f 0 ≤ f a := by
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t).deriv]; exact h t (interior_subset ht))
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha

/-- A function with nonpositive derivative on `[0, ∞)` does not increase there. -/
theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → f' t ≤ 0) {a : ℝ} (ha : 0 ≤ a) : f a ≤ f 0 := by
  have hanti : AntitoneOn f (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t).deriv]; exact h t (interior_subset ht))
  exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha

/-- The inequality `3 sinh r cosh r ≤ r (1 + 2 cosh² r)` for `r ≥ 0`, a hyperbolic form of the
Cusa–Huygens inequality. -/
theorem three_sinh_mul_cosh_le {r : ℝ} (hr : 0 ≤ r) :
    3 * (Real.sinh r * Real.cosh r) ≤ r * (1 + 2 * Real.cosh r ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun x => x * (1 + 2 * Real.cosh x ^ 2) - 3 * (Real.sinh x * Real.cosh x))
      (4 * Real.sinh x * (x * Real.cosh x - Real.sinh x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).mul
      ((((Real.hasDerivAt_cosh x).pow 2).const_mul 2).const_add 1)).sub
      (((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).const_mul 3)
    convert h using 1
    simp only [Pi.pow_apply]
    linear_combination Real.cosh_sq x
  have h := le_of_hasDerivAt_nonneg hd (fun t ht => mul_nonneg
    (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr ht))
    (sub_nonneg.mpr (sinh_le_mul_cosh ht))) hr
  simp only [zero_mul, Real.sinh_zero, mul_zero, sub_zero] at h
  linarith

/-- The function `F(r) = (r cosh r - sinh r) / sinh³ r`. -/
noncomputable def hessF (r : ℝ) : ℝ := (r * Real.cosh r - Real.sinh r) / Real.sinh r ^ 3

theorem hessF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hessF r :=
  div_nonneg (sub_nonneg.mpr (sinh_le_mul_cosh hr)) (pow_nonneg (Real.sinh_nonneg_iff.mpr hr) 3)

/-- `F(r) sinh² r = r coth r - 1`. -/
theorem hessF_mul_sinh_sq {r : ℝ} (hr : 0 < r) : hessF r * Real.sinh r ^ 2 = xcoth r - 1 := by
  have hs : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  rw [hessF, xcoth_of_ne hr.ne']
  field_simp

/-- `F` is decreasing on the positive reals. -/
theorem hessF_anti {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) : hessF s ≤ hessF r := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt hessF
      ((x * Real.sinh x * Real.sinh x ^ 3 -
        (x * Real.cosh x - Real.sinh x) * (3 * Real.sinh x ^ 2 * Real.cosh x)) /
          (Real.sinh x ^ 3) ^ 2) x := by
    intro x hx
    have hs : Real.sinh x ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sinh_pos_iff.mpr hx).ne'
    have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).div ((Real.hasDerivAt_sinh x).pow 3) hs
    change HasDerivAt (fun r => (r * Real.cosh r - Real.sinh r) / Real.sinh r ^ 3) _ x
    convert h using 2
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hanti : AntitoneOn hessF (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := interior_subset hx
    rw [(hd x hx0).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := three_sinh_mul_cosh_le hx0.le
    have h2 := Real.cosh_sq x
    have h3 : x * Real.sinh x * Real.sinh x ^ 3 -
        (x * Real.cosh x - Real.sinh x) * (3 * Real.sinh x ^ 2 * Real.cosh x) =
        -(Real.sinh x ^ 2 *
          (x * (1 + 2 * Real.cosh x ^ 2) - 3 * (Real.sinh x * Real.cosh x))) := by
      linear_combination (-(x * Real.sinh x ^ 2)) * h2
    rw [h3]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1))
  exact hanti (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (lt_of_lt_of_le hr hrs)) hrs

/-! ### The distance to the points of a line -/

/-- `C t = α cosh t - β sinh t`, the hyperbolic cosine of the distance to the point `γ t`. -/
noncomputable def lineCosh (α β t : ℝ) : ℝ := α * Real.cosh t - β * Real.sinh t

/-- `C' t = α sinh t - β cosh t`, the derivative of `lineCosh`. -/
noncomputable def lineSinh (α β t : ℝ) : ℝ := α * Real.sinh t - β * Real.cosh t

theorem hasDerivAt_lineCosh (α β t : ℝ) : HasDerivAt (lineCosh α β) (lineSinh α β t) t :=
  ((Real.hasDerivAt_cosh t).const_mul α).sub ((Real.hasDerivAt_sinh t).const_mul β)

theorem hasDerivAt_lineSinh (α β t : ℝ) : HasDerivAt (lineSinh α β) (lineCosh α β t) t :=
  ((Real.hasDerivAt_sinh t).const_mul α).sub ((Real.hasDerivAt_cosh t).const_mul β)

theorem lineCosh_sq (α β t : ℝ) : lineCosh α β t ^ 2 - lineSinh α β t ^ 2 = α ^ 2 - β ^ 2 := by
  simp only [lineCosh, lineSinh]
  linear_combination (α ^ 2 - β ^ 2) * Real.cosh_sq t

theorem lineCosh_zero (α β : ℝ) : lineCosh α β 0 = α := by
  simp [lineCosh]

theorem lineSinh_zero (α β : ℝ) : lineSinh α β 0 = -β := by
  simp [lineSinh]

/-- The distance to the point `γ t`. -/
noncomputable def lineDist (α β t : ℝ) : ℝ := Real.arcosh (lineCosh α β t)

/-- `ψ = ρ / sinh ρ` for the distance `ρ`. -/
noncomputable def linePsi (α β t : ℝ) : ℝ := lineDist α β t / Real.sinh (lineDist α β t)

/-- `j = ψ C'`, half the derivative of the squared distance. -/
noncomputable def lineJ (α β t : ℝ) : ℝ := linePsi α β t * lineSinh α β t

section Line

variable {α β : ℝ} (h1 : 1 ≤ α) (h2 : 1 + β ^ 2 ≤ α ^ 2)

include h1 h2

theorem lineCosh_pos (t : ℝ) : 0 < lineCosh α β t := by
  have hc := Real.cosh_sq t
  have hc0 := Real.cosh_pos t
  have h3 : (β * Real.sinh t) ^ 2 < (α * Real.cosh t) ^ 2 := by
    have : (α * Real.cosh t) ^ 2 - (β * Real.sinh t) ^ 2 =
        (α ^ 2 - β ^ 2) * Real.sinh t ^ 2 + α ^ 2 := by
      linear_combination α ^ 2 * hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (Real.sinh t)), sq_nonneg β,
      sq_nonneg (Real.sinh t)]
  have h4 : 0 < α * Real.cosh t := by positivity
  rw [lineCosh, sub_pos]
  by_contra h
  rw [not_lt] at h
  nlinarith

theorem one_le_lineCosh (t : ℝ) : 1 ≤ lineCosh α β t := by
  have h3 := lineCosh_sq α β t
  have h4 := lineCosh_pos h1 h2 t
  nlinarith [sq_nonneg (lineSinh α β t)]

theorem cosh_lineDist (t : ℝ) : Real.cosh (lineDist α β t) = lineCosh α β t :=
  Real.cosh_arcosh (one_le_lineCosh h1 h2 t)

theorem lineDist_nonneg (t : ℝ) : 0 ≤ lineDist α β t :=
  Real.arcosh_nonneg (one_le_lineCosh h1 h2 t)

theorem sinh_lineDist_sq (t : ℝ) :
    Real.sinh (lineDist α β t) ^ 2 = lineCosh α β t ^ 2 - 1 := by
  rw [Real.sinh_sq, cosh_lineDist h1 h2]

/-- `m² ≤ sinh² ρ`. -/
theorem sub_le_sinh_lineDist_sq (t : ℝ) :
    α ^ 2 - β ^ 2 - 1 ≤ Real.sinh (lineDist α β t) ^ 2 := by
  rw [sinh_lineDist_sq h1 h2]
  nlinarith [lineCosh_sq α β t, sq_nonneg (lineSinh α β t)]

end Line

/-! ### A point off the line -/

section Regular

variable {α β : ℝ} (h1 : 1 ≤ α) (h3 : 1 + β ^ 2 < α ^ 2)

include h1 h3

theorem one_lt_lineCosh (t : ℝ) : 1 < lineCosh α β t := by
  have h4 := lineCosh_sq α β t
  have h5 := lineCosh_pos h1 h3.le t
  nlinarith [sq_nonneg (lineSinh α β t)]

theorem lineDist_pos (t : ℝ) : 0 < lineDist α β t :=
  Real.arcosh_pos (one_lt_lineCosh h1 h3 t)

theorem sinh_lineDist_pos (t : ℝ) : 0 < Real.sinh (lineDist α β t) :=
  Real.sinh_pos_iff.mpr (lineDist_pos h1 h3 t)

theorem hasDerivAt_lineDist (t : ℝ) :
    HasDerivAt (lineDist α β) (lineSinh α β t / Real.sinh (lineDist α β t)) t := by
  have h := (Real.hasDerivAt_arcosh (one_lt_lineCosh h1 h3 t)).comp t (hasDerivAt_lineCosh α β t)
  have hs : Real.sinh (lineDist α β t) = √(lineCosh α β t ^ 2 - 1) :=
    Real.sinh_arcosh (one_le_lineCosh h1 h3.le t)
  rw [hs, div_eq_inv_mul]
  exact h

/-- The derivative of the squared distance is `2 j`. -/
theorem hasDerivAt_lineDist_sq (t : ℝ) :
    HasDerivAt (fun t => lineDist α β t ^ 2) (2 * lineJ α β t) t := by
  have h := (hasDerivAt_lineDist h1 h3 t).pow 2
  convert h using 1
  rw [lineJ, linePsi]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- `ψ' = -F(ρ) C'`. -/
theorem hasDerivAt_linePsi (t : ℝ) :
    HasDerivAt (linePsi α β) (-(hessF (lineDist α β t) * lineSinh α β t)) t := by
  have hρ := hasDerivAt_lineDist h1 h3 t
  have hs := (sinh_lineDist_pos h1 h3 t).ne'
  have h := hρ.div hρ.sinh hs
  change HasDerivAt (fun t => lineDist α β t / Real.sinh (lineDist α β t)) _ t
  convert h using 1
  rw [hessF]
  field_simp
  ring

/-- `j' = 1 + F(ρ) m²`. -/
theorem hasDerivAt_lineJ (t : ℝ) :
    HasDerivAt (lineJ α β) (1 + hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1)) t := by
  have h := (hasDerivAt_linePsi h1 h3 t).mul (hasDerivAt_lineSinh α β t)
  change HasDerivAt (fun t => linePsi α β t * lineSinh α β t) _ t
  convert h using 1
  have hs := (sinh_lineDist_pos h1 h3 t).ne'
  have hc := cosh_lineDist h1 h3.le t
  have hs2 := sinh_lineDist_sq h1 h3.le t
  have hC := lineCosh_sq α β t
  rw [hessF, linePsi, hc]
  field_simp
  linear_combination (-(lineDist α β t * lineCosh α β t - Real.sinh (lineDist α β t))) * hC -
    (lineDist α β t * lineCosh α β t - Real.sinh (lineDist α β t)) * hs2

theorem one_le_lineJ_deriv (t : ℝ) :
    1 ≤ 1 + hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1) := by
  have hF := hessF_nonneg (lineDist_pos h1 h3 t).le
  nlinarith

/-- `j' ≤ ρ(0) coth ρ(0)`: the bound behind the trigonometric distance bound of Zhang and
Sra. -/
theorem lineJ_deriv_le (t : ℝ) :
    1 + hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1) ≤ xcoth (lineDist α β 0) := by
  have hρ := lineDist_pos h1 h3 t
  have hb := lineDist_pos h1 h3 0
  have hm : 0 ≤ α ^ 2 - β ^ 2 - 1 := by linarith
  have hF := hessF_nonneg hρ.le
  rcases le_total (lineDist α β t) (lineDist α β 0) with h | h
  · have h4 := hessF_mul_sinh_sq hρ
    have h5 := sub_le_sinh_lineDist_sq h1 h3.le t
    have h6 := xcoth_mono hρ.le h
    nlinarith [mul_le_mul_of_nonneg_left h5 hF]
  · have h4 := hessF_mul_sinh_sq hb
    have h5 := hessF_anti hb h
    have h6 := sub_le_sinh_lineDist_sq h1 h3.le 0
    have hFb := hessF_nonneg hb.le
    nlinarith [mul_le_mul_of_nonneg_right h5 hm, mul_le_mul_of_nonneg_left h6 hFb]

/-- The pointwise form of the Hessian bound. -/
theorem hessian_pointwise {t D : ℝ} (hD : lineDist α β t ≤ D) :
    (hessF (lineDist α β t) * lineSinh α β t) ^ 2 * (α ^ 2 - β ^ 2 - 1) +
      ((xcoth D + 1) / 2 - (1 + hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1))) ^ 2 ≤
      ((xcoth D - 1) / 2) ^ 2 := by
  have hρ := lineDist_pos h1 h3 t
  have hm : 0 ≤ α ^ 2 - β ^ 2 - 1 := by linarith
  have hF := hessF_nonneg hρ.le
  have h4 := hessF_mul_sinh_sq hρ
  have h5 := xcoth_mono hρ.le hD
  have hs2 := sinh_lineDist_sq h1 h3.le t
  have hC := lineCosh_sq α β t
  have hq : lineSinh α β t ^ 2 = Real.sinh (lineDist α β t) ^ 2 - (α ^ 2 - β ^ 2 - 1) := by
    rw [hs2]
    linarith
  have key : (hessF (lineDist α β t) * lineSinh α β t) ^ 2 * (α ^ 2 - β ^ 2 - 1) +
      ((xcoth D + 1) / 2 - (1 + hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1))) ^ 2 =
      ((xcoth D - 1) / 2) ^ 2 - hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1) *
        (xcoth D - xcoth (lineDist α β t)) := by
    linear_combination (hessF (lineDist α β t) ^ 2 * (α ^ 2 - β ^ 2 - 1)) * hq +
      (hessF (lineDist α β t) * (α ^ 2 - β ^ 2 - 1)) * h4
  rw [key]
  nlinarith [mul_nonneg (mul_nonneg hF hm) (sub_nonneg.mpr h5)]

theorem lineDist_sq_lower_of_lt {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 ≤ lineDist α β a ^ 2 - lineDist α β 0 ^ 2 - 2 * lineJ α β 0 * a := by
  have hK : ∀ t, 0 ≤ t → lineJ α β 0 ≤ lineJ α β t - t := by
    intro t ht
    have hd : ∀ s, HasDerivAt (fun s => lineJ α β s - s)
        (1 + hessF (lineDist α β s) * (α ^ 2 - β ^ 2 - 1) - 1) s := fun s =>
      (hasDerivAt_lineJ h1 h3 s).sub (hasDerivAt_id' s)
    have h := le_of_hasDerivAt_nonneg hd
      (fun s _ => by linarith [one_le_lineJ_deriv h1 h3 s]) ht
    simpa using h
  have hd : ∀ t, HasDerivAt (fun t => lineDist α β t ^ 2 - 2 * lineJ α β 0 * t - t ^ 2)
      (2 * lineJ α β t - 2 * lineJ α β 0 * 1 - 2 * t) t := by
    intro t
    have h := ((hasDerivAt_lineDist_sq h1 h3 t).sub
      ((hasDerivAt_id' t).const_mul (2 * lineJ α β 0))).sub ((hasDerivAt_id' t).pow 2)
    convert h using 1
    simp
  have h := le_of_hasDerivAt_nonneg hd (fun t ht => by linarith [hK t ht]) ha
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  linarith

theorem lineDist_sq_upper_of_lt {a : ℝ} (ha : 0 ≤ a) :
    lineDist α β a ^ 2 - lineDist α β 0 ^ 2 - 2 * lineJ α β 0 * a ≤
      xcoth (lineDist α β 0) * a ^ 2 := by
  have hK : ∀ t, 0 ≤ t → lineJ α β t - xcoth (lineDist α β 0) * t ≤ lineJ α β 0 := by
    intro t ht
    have hd : ∀ s, HasDerivAt (fun s => lineJ α β s - xcoth (lineDist α β 0) * s)
        (1 + hessF (lineDist α β s) * (α ^ 2 - β ^ 2 - 1) - xcoth (lineDist α β 0) * 1) s :=
      fun s => (hasDerivAt_lineJ h1 h3 s).sub ((hasDerivAt_id' s).const_mul _)
    have h := le_of_hasDerivAt_nonpos hd
      (fun s _ => by linarith [lineJ_deriv_le h1 h3 s]) ht
    simpa using h
  have hd : ∀ t, HasDerivAt
      (fun t => lineDist α β t ^ 2 - 2 * lineJ α β 0 * t - xcoth (lineDist α β 0) * t ^ 2)
      (2 * lineJ α β t - 2 * lineJ α β 0 * 1 - xcoth (lineDist α β 0) * (2 * t)) t := by
    intro t
    have h := ((hasDerivAt_lineDist_sq h1 h3 t).sub
      ((hasDerivAt_id' t).const_mul (2 * lineJ α β 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (xcoth (lineDist α β 0)))
    convert h using 1
    simp
  have h := le_of_hasDerivAt_nonpos hd (fun t ht => by linarith [hK t ht]) ha
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  linarith

end Regular

/-! ### A point on the line -/

theorem exists_shift {α β : ℝ} (h1 : 1 ≤ α) (h4 : α ^ 2 = 1 + β ^ 2) :
    ∃ s : ℝ, α = Real.cosh s ∧ β = Real.sinh s := by
  refine ⟨Real.arsinh β, ?_, (Real.sinh_arsinh β).symm⟩
  rw [Real.cosh_arsinh, ← h4, Real.sqrt_sq (by linarith)]

theorem lineCosh_cosh_sinh (s t : ℝ) :
    lineCosh (Real.cosh s) (Real.sinh s) t = Real.cosh (t - s) := by
  rw [lineCosh, Real.cosh_sub]
  ring

theorem lineSinh_cosh_sinh (s t : ℝ) :
    lineSinh (Real.cosh s) (Real.sinh s) t = Real.sinh (t - s) := by
  rw [lineSinh, Real.sinh_sub]
  ring

theorem lineDist_cosh_sinh (s t : ℝ) : lineDist (Real.cosh s) (Real.sinh s) t = |t - s| := by
  rw [lineDist, lineCosh_cosh_sinh, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

theorem lineJ_cosh_sinh (s t : ℝ) : lineJ (Real.cosh s) (Real.sinh s) t = t - s := by
  rw [lineJ, linePsi, lineDist_cosh_sinh, lineSinh_cosh_sinh, abs_div_sinh_abs_mul_sinh]

/-! ### The two comparison inequalities along a line -/

/-- **The lower comparison inequality along a line**: the squared distance grows at least as in
the Euclidean plane. -/
theorem lineDist_sq_lower {α β a : ℝ} (h1 : 1 ≤ α) (h2 : 1 + β ^ 2 ≤ α ^ 2) (ha : 0 ≤ a) :
    a ^ 2 ≤ lineDist α β a ^ 2 - lineDist α β 0 ^ 2 - 2 * lineJ α β 0 * a := by
  rcases h2.lt_or_eq with h3 | h4
  · exact lineDist_sq_lower_of_lt h1 h3 ha
  · obtain ⟨s, rfl, rfl⟩ := exists_shift h1 h4.symm
    rw [lineDist_cosh_sinh, lineDist_cosh_sinh, lineJ_cosh_sinh, sq_abs, sq_abs]
    apply le_of_eq
    ring

/-- **The upper comparison inequality along a line**, with the constant `ρ(0) coth ρ(0)` at the
distance of the starting point. -/
theorem lineDist_sq_upper {α β a : ℝ} (h1 : 1 ≤ α) (h2 : 1 + β ^ 2 ≤ α ^ 2) (ha : 0 ≤ a) :
    lineDist α β a ^ 2 - lineDist α β 0 ^ 2 - 2 * lineJ α β 0 * a ≤
      xcoth (lineDist α β 0) * a ^ 2 := by
  rcases h2.lt_or_eq with h3 | h4
  · exact lineDist_sq_upper_of_lt h1 h3 ha
  · obtain ⟨s, rfl, rfl⟩ := exists_shift h1 h4.symm
    have h5 := one_le_xcoth (abs_nonneg (0 - s))
    rw [lineDist_cosh_sinh, lineDist_cosh_sinh, lineJ_cosh_sinh, sq_abs, sq_abs]
    nlinarith [sq_nonneg a]

/-! ### The trigonometric distance bound -/

/-- **The two comparison inequalities for a triangle of the hyperbolic plane of curvature `-1`**,
with the sides `a`, `b`, the cosine `k` of the angle between them and the third side given by
the law of cosines. The upper bound is the trigonometric distance bound of Zhang and Sra. -/
theorem trig_bound_neg_one {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk1 : -1 ≤ k) (hk2 : k ≤ 1) :
    a ^ 2 + b ^ 2 - 2 * a * b * k ≤
        Real.arcosh (Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * k) ^ 2 ∧
      Real.arcosh (Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * k) ^ 2 ≤
        xcoth b * a ^ 2 + b ^ 2 - 2 * a * b * k := by
  have h1 : 1 ≤ Real.cosh b := Real.one_le_cosh b
  have h2 : 1 + (Real.sinh b * k) ^ 2 ≤ Real.cosh b ^ 2 := by
    rw [Real.cosh_sq b]
    nlinarith [sq_nonneg (Real.sinh b), mul_nonneg (sq_nonneg (Real.sinh b))
      (mul_nonneg (sub_nonneg.mpr hk2) (by linarith : (0 : ℝ) ≤ 1 + k))]
  have h0 : lineDist (Real.cosh b) (Real.sinh b * k) 0 = b := by
    rw [lineDist, lineCosh_zero, Real.arcosh_cosh hb]
  have hj : lineJ (Real.cosh b) (Real.sinh b * k) 0 = -(b * k) := by
    rw [lineJ, linePsi, h0, lineSinh_zero]
    have := div_sinh_mul_sinh b
    calc b / Real.sinh b * -(Real.sinh b * k) = -(b / Real.sinh b * Real.sinh b * k) := by ring
      _ = -(b * k) := by rw [this]
  have ha' : lineDist (Real.cosh b) (Real.sinh b * k) a =
      Real.arcosh (Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * k) := by
    rw [lineDist, lineCosh]
    congr 1
    ring
  have hl := lineDist_sq_lower h1 h2 ha
  have hu := lineDist_sq_upper h1 h2 ha
  rw [h0, hj, ha'] at hl hu
  constructor <;> linarith

/-- **The two comparison inequalities for a triangle of the hyperbolic plane of curvature
`κ < 0`**: sides `a`, `b`, `c` and the cosine `k` of the angle between `a` and `b`, related by
the law of cosines. -/
theorem trig_bound {κ a b c k : ℝ} (hκ : κ < 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hk1 : -1 ≤ k) (hk2 : k ≤ 1)
    (h : Real.cosh (√(-κ) * c) = Real.cosh (√(-κ) * a) * Real.cosh (√(-κ) * b) -
      Real.sinh (√(-κ) * a) * Real.sinh (√(-κ) * b) * k) :
    a ^ 2 + b ^ 2 - 2 * a * b * k ≤ c ^ 2 ∧
      c ^ 2 ≤ zeta κ b * a ^ 2 + b ^ 2 - 2 * a * b * k := by
  have hs : 0 < √(-κ) := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  have hs2 : (0 : ℝ) < √(-κ) ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := trig_bound_neg_one (mul_nonneg hs.le ha) (mul_nonneg hs.le hb) hk1 hk2
  rw [← h, Real.arcosh_cosh (mul_nonneg hs.le hc)] at h1 h2
  have hz : zeta κ b = xcoth (√(-κ) * b) := by
    rw [zeta_eq, ite_eq_left hκ, mul_comm]
  rw [hz]
  constructor
  · have : √(-κ) ^ 2 * (a ^ 2 + b ^ 2 - 2 * a * b * k) ≤ √(-κ) ^ 2 * c ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hs2
  · have : √(-κ) ^ 2 * c ^ 2 ≤
        √(-κ) ^ 2 * (xcoth (√(-κ) * b) * a ^ 2 + b ^ 2 - 2 * a * b * k) := by nlinarith
    exact le_of_mul_le_mul_left this hs2

end Lemmata.ConstantCurvature
