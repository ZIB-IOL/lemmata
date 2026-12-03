module

public import Lemmata.ThreeSpaceColoring.NeighborCircle
public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # The angular parameter on a circle of unit neighbors -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Real Metric

/-- North pole in the standard orthonormal coordinates. -/
@[expose] noncomputable def northPole : UnitSphere :=
  ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩

/-- Coordinates at height $z$ on the unit sphere, parameterized by longitude. -/
@[expose] noncomputable def latitude (z : ℝ) (t : AngularCircle) : Space :=
  WithLp.toLp 2 ![sqrt (1-z^2) * Angle.cos t, sqrt (1-z^2) * Angle.sin t, z]

theorem latitude_mem {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (t : AngularCircle) :
    latitude z t ∈ sphere (0 : Space) 1 := by
  rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq]
  have hs : (sqrt (1-z^2))^2 = 1-z^2 := Real.sq_sqrt (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ z+1 by linarith [hz.1])])
  rw [Fin.sum_univ_three]
  change (sqrt (1-z^2) * Angle.cos t)^2 + (sqrt (1-z^2)* Angle.sin t)^2 + z^2 = 1^2
  simp only [mul_pow, hs, one_pow]
  nlinarith [Angle.cos_sq_add_sin_sq t, congrArg (fun q : ℝ => (1-z^2)*q) (Angle.cos_sq_add_sin_sq t)]

/-- The latitude at height one half is the circle of unit neighbors of the north pole. -/
@[expose] noncomputable def neighborCircle (t : AngularCircle) : UnitSphere :=
  ⟨latitude (1/2) t, latitude_mem (by norm_num) t⟩

theorem dist_north_neighbor (t : AngularCircle) : dist northPole (neighborCircle t) = 1 := by
  change dist (northPole : Space) (latitude (1/2) t) = 1
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  have hs : (sqrt (1-(1/2 : ℝ)^2))^2 = 1-(1/2:ℝ)^2 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three]
  change (0 - sqrt (1-(1/2:ℝ)^2)*Angle.cos t)^2 +
    (0 - sqrt (1-(1/2:ℝ)^2)*Angle.sin t)^2 + (1-1/2)^2 = 1^2
  simp only [zero_sub, even_two.neg_pow, mul_pow, hs]
  linarith [Angle.cos_sq_add_sin_sq t]

/-- The angular step computed for radius one is exactly a unit chord. -/
theorem dist_neighbor_step (t : AngularCircle) :
    dist (neighborCircle t) (neighborCircle (t+(neighborAngle : AngularCircle))) = 1 := by
  change dist (latitude (1/2) t) (latitude (1/2) (t+(neighborAngle : AngularCircle))) = 1
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  let w : Angle := t
  let a : Angle := neighborAngle
  have hc : Angle.cos a = 1/3 := cos_neighborAngle
  have ht := Angle.cos_sq_add_sin_sq t
  have ha := Angle.cos_sq_add_sin_sq a
  change Angle.cos a = _ at hc
  change (∑ i : Fin 3, (latitude (1/2) t i - latitude (1/2) (t+(neighborAngle : AngularCircle)) i)^2) = 1^2
  rw [Fin.sum_univ_three]
  change ((sqrt (1-(1/2:ℝ)^2) * Angle.cos t - sqrt (1-(1/2:ℝ)^2) * Angle.cos (w+a))^2 +
    (sqrt (1-(1/2:ℝ)^2) * Angle.sin t - sqrt (1-(1/2:ℝ)^2) * Angle.sin (w+a))^2 + (1/2-1/2)^2) = 1^2
  rw [Angle.cos_add, Angle.sin_add]
  let R := sqrt (1-(1/2:ℝ)^2)
  have hrad : R^2 = 3/4 := by dsimp [R]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have H (c s u v : ℝ) (hcs : c^2+s^2=1) (huv : u^2+v^2=1) :
      (R*c - R*(c*u-s*v))^2 + (R*s - R*(s*u+c*v))^2 = R^2*(2-2*u) := by
    linear_combination R^2*(1-2*u+u^2+v^2)*hcs + R^2*huv
  change (R*Angle.cos t - R*(Angle.cos t*Angle.cos a - Angle.sin t*Angle.sin a))^2 +
    (R*Angle.sin t - R*(Angle.sin t*Angle.cos a+Angle.cos t*Angle.sin a))^2 + _ = _
  rw [H _ _ _ _ ht ha, hrad, hc]
  norm_num

theorem continuous_latitude : Continuous (Function.uncurry latitude) := by
  have hcos : Continuous (fun p : ℝ × AngularCircle => Angle.cos p.2) := Angle.continuous_cos.comp continuous_snd
  have hsin : Continuous (fun p : ℝ × AngularCircle => Angle.sin p.2) := Angle.continuous_sin.comp continuous_snd
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val] <;> fun_prop (disch := assumption)

end Lemmata.ThreeSpaceColoring
