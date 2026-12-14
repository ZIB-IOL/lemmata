module

public import Lemmata.RiemannianAcceleration.Defs

@[expose] public section

/-! # The mirror displacement in one tangent space -/

namespace Lemmata.RiemannianAcceleration

open scoped RealInnerProductSpace

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mirror step pays for the coupled linear terms in the proof of Proposition 3.
This calculation is in one tangent space; transporting the potential is a separate step. -/
theorem riemacon_mirror_assembly {ξ γ A a : ℝ} (hξ : 0 < ξ)
    (hW : a ^ 2 ≤ 8 * γ / 9 * (ξ * A + a)) {v w z p : V}
    (hcouple : A • w + a • z = 0) :
    -A * ⟪v, w⟫ - (a / ξ) * ⟪v, p⟫ - 4 * γ / 9 * (A + a / ξ) * ‖v‖ ^ 2 ≤
      dualEnergy ξ z p - dualEnergy ξ (z - (a / ξ) • v) p := by
  let η := a / ξ
  change -A * ⟪v, w⟫ - η * ⟪v, p⟫ - 4 * γ / 9 * (A + η) * ‖v‖ ^ 2 ≤
    dualEnergy ξ z p - dualEnergy ξ (z - η • v) p
  have hη : ξ * η = a := by dsimp [η]; field_simp
  have hc : A * ⟪v, w⟫ + a * ⟪v, z⟫ = 0 := by
    simpa only [inner_add_right, real_inner_smul_right, inner_zero_right] using
      congrArg (fun b => ⟪v, b⟫) hcouple
  have hsub : z - η • v - p = z - p - η • v := by abel
  have hnorm1 := norm_sub_sq_real (z - p) (η • v)
  have hnorm2 := norm_sub_sq_real z (η • v)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_comm v (z - p), inner_sub_right] at hnorm1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_comm v z] at hnorm2
  have he : dualEnergy ξ z p - dualEnergy ξ (z - η • v) p =
      a * ⟪v, z⟫ - η * ⟪v, p⟫ - a * η / 2 * ‖v‖ ^ 2 := by
    rw [dualEnergy, dualEnergy, hsub, hnorm1, hnorm2]
    rw [← hη]
    ring
  have hW' : a * η / 2 ≤ 4 * γ / 9 * (A + η) := by
    apply le_of_mul_le_mul_left _ hξ
    have e1 : ξ * (a * η / 2) = a ^ 2 / 2 := by rw [← hη]; ring
    have e2 : ξ * (4 * γ / 9 * (A + η)) = 4 * γ / 9 * (ξ * A + a) := by rw [← hη]; ring
    rw [e1, e2]
    linarith only [hW]
  rw [he]
  linarith only [hc, mul_le_mul_of_nonneg_right hW' (sq_nonneg ‖v‖)]


omit [InnerProductSpace ℝ V] in
/-- The nonnegative dual energy is the quadratic used to absorb the affine-model error. -/
theorem dualEnergy_nonneg {ξ : ℝ} (hξ : 1 ≤ ξ) (z p : V) : 0 ≤ dualEnergy ξ z p := by
  have h : 0 ≤ ξ - 1 := sub_nonneg.mpr hξ
  unfold dualEnergy
  positivity

private theorem coupled_norm_sq_le {ξ : ℝ} (hξ : 1 ≤ ξ) (p z : V) :
    ‖p - ξ • z‖ ^ 2 ≤ ξ * (‖z - p‖ ^ 2 + (ξ - 1) * ‖z‖ ^ 2) := by
  rw [norm_sub_sq_real p (ξ • z), norm_sub_rev z p, norm_sub_sq_real p z,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hξ) (sq_nonneg ‖p‖)]

/-- Young's inequality for the weighted model error, with the old dual energy. -/
theorem riemacon_weighted_young {a γ ξ Δ e : ℝ} (hγ : 0 < γ) (hξ : 1 ≤ ξ) (hΔ : 0 < Δ)
    {u p z : V} (hu : ‖u‖ ^ 2 ≤ 2 * γ * e) :
    -(a / (γ * ξ)) * ⟪u, p - ξ • z⟫ ≤ a ^ 2 / (Δ * γ * ξ) * e + Δ * dualEnergy ξ z p := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ
  let c := a / (γ * ξ)
  let d := Δ / ξ
  let w := p - ξ • z
  have hd : 0 < d := div_pos hΔ hξ0
  have hn := sq_nonneg ‖c • u + d • w‖
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hn
  have hY : -c * ⟪u, w⟫ ≤ c ^ 2 / (2 * d) * ‖u‖ ^ 2 + d / 2 * ‖w‖ ^ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * d by positivity)
    have he : (c ^ 2 / (2 * d) * ‖u‖ ^ 2 + d / 2 * ‖w‖ ^ 2) * (2 * d) =
        c ^ 2 * ‖u‖ ^ 2 + d ^ 2 * ‖w‖ ^ 2 := by field_simp
    rw [he]
    nlinarith only [hn]
  have hsmall : c ^ 2 / (2 * d) * (2 * γ * e) = a ^ 2 / (Δ * γ * ξ) * e := by
    dsimp [c, d]
    field_simp
  have hbig : d / 2 * (ξ * (‖z - p‖ ^ 2 + (ξ - 1) * ‖z‖ ^ 2)) = Δ * dualEnergy ξ z p := by
    dsimp [d, dualEnergy]
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ c ^ 2 / (2 * d) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (coupled_norm_sq_le hξ p z) (show 0 ≤ d / 2 by positivity)
  rw [hsmall] at h1
  rw [hbig] at h2
  exact hY.trans (add_le_add h1 h2)

end Lemmata.RiemannianAcceleration
