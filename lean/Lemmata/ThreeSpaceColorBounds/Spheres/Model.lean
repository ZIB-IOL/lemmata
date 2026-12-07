module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! Dimension-free models for round unit-distance graphs. The sphere in `E n`
uses the ambient Euclidean chord metric. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0 : E n) 1

/-- Radius squared of the common unit neighbors of `j` vertices of a regular unit simplex. -/
noncomputable def radiusSq (j : ℕ) : ℝ := ((j : ℝ) + 1) / (2 * j)
noncomputable def radius (j : ℕ) : ℝ := Real.sqrt (radiusSq j)

/-- Normalized height of the next common-neighbor section. -/
noncomputable def height (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

@[simp] theorem radius_one : radius 1 = 1 := by norm_num [radius, radiusSq]

theorem radius_pos {j : ℕ} (hj : 0 < j) : 0 < radius j := by
  unfold radius radiusSq
  positivity

theorem radius_sq {j : ℕ} (hj : 0 < j) : radius j ^ 2 = radiusSq j := by
  unfold radius radiusSq
  rw [Real.sq_sqrt (by positivity)]

theorem height_range {j : ℕ} (hj : 0 < j) : 0 < height j ∧ height j < 1 := by
  unfold height
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (show 1 < j + 1 by omega)

theorem radius_mul_step {j : ℕ} (hj : 0 < j) :
    radius j * Real.sqrt (1 - (height j)^2) = radius (j+1) := by
  have h := height_range hj
  apply (sq_eq_sq₀ (mul_nonneg (radius_pos hj).le (Real.sqrt_nonneg _)) (radius_pos (by omega)).le).mp
  rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg (1 - height j), mul_pos h.1 (sub_pos.mpr h.2)]),
    radius_sq hj, radius_sq (by omega)]
  unfold radiusSq height
  push_cast
  have hj' : (j : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem unit_step_sq {j : ℕ} (hj : 0 < j) : radius j ^ 2 * (2 - 2 * height j) = 1 := by
  rw [radius_sq hj]
  unfold radiusSq height
  have hj' : (j : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem chord_threshold {j : ℕ} (hj : 0 < j) : 1 / radius j < Real.sqrt 2 := by
  have hR := radius_pos hj
  rw [div_lt_iff₀ hR]
  have h : (1 : ℝ) < (Real.sqrt 2 * radius j)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), radius_sq hj]
    unfold radiusSq
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    field_simp
    linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hR.le]

/-- Total number of labels forced by the cube, the successive spheres, and the final circle. -/
def triangular (d : ℕ) : ℕ := (d+1)*(d+2)/2

theorem triangular_succ (d : ℕ) : triangular (d+1) = triangular d + (d+2) := by
  unfold triangular
  have h : (d+1+1)*(d+1+2) = (d+1)*(d+2) + (d+2)*2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

end Lemmata.ThreeSpaceColorBounds.Spheres
