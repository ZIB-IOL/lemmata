module

public import Lemmata.ThreeSpaceColoring.SphericalWalk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal RealInnerProductSpace

/-- Radius of the horizontal circle at height $s$ on the unit sphere. -/
@[expose] noncomputable def latitudeRadius (s : ℝ) : ℝ := sqrt (1-s^2)

/-- The dot product of latitude points depends only on the height pair and
the difference of the two longitudes. -/
theorem inner_latitudes (s t : ℝ) (a b : AngularCircle) :
    ⟪latitude s a,latitude t b⟫ =
      s*t + latitudeRadius s * latitudeRadius t * Angle.cos (a-b) := by
  have hc (a b : Angle) : Angle.cos (a-b) = Angle.cos a * Angle.cos b + Angle.sin a * Angle.sin b := by
    rw [sub_eq_add_neg, Angle.cos_add,Angle.cos_neg,Angle.sin_neg]
    ring
  have hc' : Angle.cos (a-b) = Angle.cos a * Angle.cos b + Angle.sin a * Angle.sin b := hc a b
  rw [hc', PiLp.inner_apply, Fin.sum_univ_three]
  change ((latitudeRadius t * Angle.cos b) * (latitudeRadius s * Angle.cos a)) +
    ((latitudeRadius t * Angle.sin b) * (latitudeRadius s * Angle.sin a)) + t*s = _
  ring

/-- The unit-chord equation for spheres whose centers differ by $d$ times
the north pole, expressed at fixed endpoint heights. -/
theorem shifted_chord_iff (d : ℝ) {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (a b : AngularCircle) :
    dist (latitude s a) (d • (northPole : Space) + latitude t b) = 1 ↔
      latitudeRadius s * latitudeRadius t * Angle.cos (a-b) =
        (1+d^2)/2 + d*(t-s) - s*t := by
  have hnorm (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (c : AngularCircle) : ‖latitude z c‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (latitude_mem hz c)
  have he := norm_sub_sq_real (latitude s a) (d • (northPole : Space) + latitude t b)
  rw [← dist_eq_norm, hnorm s hs a, norm_add_sq_real, norm_smul, show ‖(northPole : Space)‖ = 1 by simp,
    hnorm t ht b, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_comm (northPole : Space) (latitude s a), inner_north, inner_north, inner_latitudes] at he
  change _ = 1^2 - 2 * (d*s + _) + ((‖d‖ * 1)^2 + 2*(d*t) + 1^2) at he
  rw [Real.norm_eq_abs] at he
  have hd := sq_abs d
  constructor <;> intro H
  · rw [H] at he
    nlinarith
  · nlinarith [show 0 ≤ dist (latitude s a) (d • (northPole : Space) + latitude t b) from dist_nonneg]

/-- A global continuous angular shift. On a region where the product of the
latitude radii exceeds ε it is the actual branch of the unit-chord equation. -/
@[expose] noncomputable def chordShift (ε d s t : ℝ) : AngularCircle :=
  (arccos (((1+d^2)/2 + d*(t-s) - s*t) /
    max ε (latitudeRadius s * latitudeRadius t)) : ℝ)

theorem chordShift_spec {ε d s t : ℝ} (hε : 0 < ε)
    (hr : ε ≤ latitudeRadius s * latitudeRadius t) (hs : s ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (-1:ℝ) 1)
    (h : |(1+d^2)/2 + d*(t-s) - s*t| ≤ latitudeRadius s * latitudeRadius t)
    (a : AngularCircle) :
    dist (latitude s (a+chordShift ε d s t)) (d • (northPole : Space) + latitude t a) = 1 ∧
    dist (latitude s (a-chordShift ε d s t)) (d • (northPole : Space) + latitude t a) = 1 := by
  have hp := hε.trans_le hr
  have hq := abs_le.mp h
  have hc : Angle.cos (chordShift ε d s t) = ((1+d^2)/2 + d*(t-s) - s*t) /
      (latitudeRadius s * latitudeRadius t) := by
    change cos (arccos _) = _
    rw [max_eq_right hr, cos_arccos]
    · exact (le_div_iff₀ hp).mpr (by linarith [hq.1])
    · exact (div_le_iff₀ hp).mpr (by linarith [hq.2])
  have hn : Angle.cos (-chordShift ε d s t) = Angle.cos (chordShift ε d s t) := Angle.cos_neg _
  constructor <;> rw [shifted_chord_iff d hs ht] <;> simp [hn, hc, mul_div_cancel₀ _ hp.ne']

end Lemmata.ThreeSpaceNine
