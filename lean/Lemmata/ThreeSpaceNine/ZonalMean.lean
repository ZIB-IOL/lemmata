module

public import Lemmata.ThreeSpaceColoring.GoodLatitudes
public import Lemmata.ThreeSpaceNine.ChordCharts
public import Lemmata.ThreeSpaceNine.ZonalPolynomial

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Metric Real
open scoped ENNReal RealInnerProductSpace

private theorem angular_cos_mean (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t : AngularCircle, f (Angle.cos t) ∂angleLaw) = (∫ t in 0..π, f (cos t)) / π := by
  let g (t : AngularCircle) := f (Angle.cos t)
  have he := AddCircle.intervalIntegral_preimage (2*π) (-π) g
  change (∫ t in -π.. -π+2*π, f (cos t)) = ∫ t, g t at he
  rw [show -π+2*π = π by ring, ← intervalIntegral.integral_add_adjacent_intervals
    (f := fun t => f (cos t)) ((hf.comp continuous_cos).intervalIntegrable (μ := volume) (-π) 0)
    ((hf.comp continuous_cos).intervalIntegrable (μ := volume) 0 π)] at he
  have H := intervalIntegral.integral_comp_neg (fun t => f (cos t)) (a := -π) (b := 0)
  simp only [cos_neg,neg_zero,neg_neg] at H
  rw [H] at he
  change _ = ∫ t, g t ∂(ENNReal.ofReal (2*π) • angleLaw) at he
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at he
  apply (eq_div_iff pi_ne_zero).mpr
  change (∫ t, g t ∂angleLaw) * π = _
  linarith

/-- The polar-height polynomial is the actual latitude average of a power
of any directional coordinate. -/
theorem zonalMean_eq_eval (q : UnitSphere) (U : FrameGroup) {b : ℝ}
    (hb : b ∈ Icc (-1:ℝ) 1) (l : ℕ) :
    (∫ t, ⟪(q:Space),(rotate U (sphereLatitude (b,t)) : Space)⟫^l ∂angleLaw) =
      (zonalPolynomial b l).eval ⟪(q:Space),(rotate U northPole:Space)⟫ := by
  let v := rotate U⁻¹ q
  let z := (v : Space) 2
  let a := longitude v
  have hv : rotate U v = q := by
    change rotate U (rotate U⁻¹ q) = q
    rw [← rotate_mul,mul_inv_cancel]; rfl
  have hinner (w : UnitSphere) : ⟪(q : Space), (rotate U w : Space)⟫ = ⟪(v : Space),(w : Space)⟫ := by
    rw [← hv]
    exact Unitary.inner_map_map U _ _
  have hn : ⟪(q : Space),(rotate U northPole : Space)⟫ = z := by
    rw [hinner,real_inner_comm,inner_north]
  let R := sqrt (1-b^2) * sqrt (1-z^2)
  have hform (t : AngularCircle) : ⟪(q : Space),(rotate U (sphereLatitude (b,t)) : Space)⟫ =
      b*z + R*Angle.cos (t-a) := by
    rw [hinner,← latitude_height_longitude v,PiLp.inner_apply,Fin.sum_univ_three]
    change sqrt (1-(max (-1) (min 1 b))^2)*Angle.cos t*(sqrt (1-z^2)*Angle.cos a) +
      sqrt (1-(max (-1) (min 1 b))^2)*Angle.sin t*(sqrt (1-z^2)*Angle.sin a) +
      max (-1) (min 1 b)*z = _
    have ht (u w : Angle) : Angle.cos (u-w) = Angle.cos u*Angle.cos w + Angle.sin u*Angle.sin w := by
      rw [sub_eq_add_neg, Angle.cos_add,Angle.cos_neg,Angle.sin_neg]; ring
    rw [min_eq_right hb.2,max_eq_right hb.1]
    let u : Angle := t
    let w : Angle := a
    change sqrt (1-b^2)*Angle.cos u*(sqrt (1-z^2)*Angle.cos w) +
      sqrt (1-b^2)*Angle.sin u*(sqrt (1-z^2)*Angle.sin w) + b*z = b*z+R*Angle.cos (u-w)
    rw [ht]
    dsimp [R]; ring
  have hz : z ∈ Icc (-1:ℝ) 1 := abs_le.mp (height_le_one v)
  simp_rw [hform]
  rw [hn,zonalPolynomial_eval b z hz]
  let f (s : ℝ) := (b*z+R*s)^l
  have hs := integral_add_right_eq_self (μ := angleLaw) (fun t : AngularCircle => f (Angle.cos t)) (-a)
  calc
    _ = ∫ t : AngularCircle, f (Angle.cos t) ∂angleLaw := by simpa only [sub_eq_add_neg] using hs
    _ = _ := angular_cos_mean f (by dsimp [f]; fun_prop)

end Lemmata.ThreeSpaceNine
