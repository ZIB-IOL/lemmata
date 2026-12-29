module

public import Lemmata.PolyhedralPPAD.Basic.ProjectionScore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/Corner.lean` (namespace `SparseCCE` renamed to `Lemmata.PolyhedralPPAD.Geometry`).
The statements are unchanged. -/
/-! Projection and gain for the field on two perpendicular segments.
The tangent interpolation is checked in an arbitrary real inner product.
The sup-norm box bounds are separate geometric estimates in core/field.tex. -/
open scoped RealInnerProductSpace
namespace Lemmata.PolyhedralPPAD.Geometry
open Lemmata.PolyhedralPPAD.Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ray_orthogonal (p u v : E) (w : ℝ)
    (hu : ⟪u,u⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    ⟪p - ⟪p,u+w • v⟫ • u, u+w • v⟫ = 0 := by
  rw [inner_sub_left, real_inner_smul_left]
  have h : ⟪u,u+w • v⟫ = 1 := by
    rw [inner_add_right, real_inner_smul_right, hu, huv]
    ring
  rw [h]
  ring

lemma slide (p u v : E) (w : ℝ) :
    (1-w) • (⟪p,u⟫ • u) + w • (⟪p,u+v⟫ • u)
      = ⟪p,u+w • v⟫ • u := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right]
  module

lemma bisector (p a b : E) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hab : ⟪a,b⟫ = 0) :
    ⟪p - (min ⟪p,a+b⟫ 0 • a + max ⟪p,a+b⟫ 0 • b), a+b⟫ = 0 := by
  have hba : ⟪b,a⟫ = 0 := (real_inner_comm a b).trans hab
  have ea : ⟪a,a+b⟫ = 1 := by rw [inner_add_right, ha, hab, add_zero]
  have eb : ⟪b,a+b⟫ = 1 := by rw [inner_add_right, hba, hb, zero_add]
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, ea, eb,
      mul_one, mul_one, min_add_max, add_zero, sub_self]

/-- At intermediate weight the two projections lie on the same ray.
Use the direction pointing into the current segment. -/
lemma unique_ray {p q r h τ : ℝ} (hh : h = 100*τ) (ht : 0 < τ)
    (hp : 0 ≤ p) (hr : h^2 ≤ p^2+r^2) (hd : r^2 ≤ (4*τ)^2) (hq : q^2 ≤ r^2) :
    0 < p+q := by
  have h : q^2 < p^2 := by rw [hh] at hr; nlinarith
  by_contra! h₁
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp h₁]

lemma compare_eq (z b : E) (w : ℝ) (orth : ⟪z,b⟫ = 0) :
    ⟪z + (1/10:ℝ) • b,b+w • z⟫ = ‖b‖^2/10 + w*‖z‖^2 := by
  have rev : ⟪b,z⟫ = 0 := (real_inner_comm z b).trans orth
  rw [inner_add_left, real_inner_smul_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, orth, rev,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

lemma compare_lower (z b : E) (w : ℝ) (hw : 0 ≤ w) (cross : w*⟪z,b⟫ = 0) :
    ‖b‖^2/10 - ‖z‖*‖b‖ ≤ ⟪z + (1/10:ℝ) • b,b+w • z⟫ := by
  have h := inner_bound (-z) b
  rw [inner_neg_left, norm_neg] at h
  have rev : ⟪b,z⟫ = ⟪z,b⟫ := real_inner_comm z b
  rw [inner_add_left, real_inner_smul_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, rev, cross,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [mul_nonneg hw (sq_nonneg ‖z‖)]

lemma third_norm (T e : E) {l : ℝ} (h₀ : 0 ≤ l) (h₁ : l ≤ 1) (ht : 1 ≤ ‖T‖)
    (he : ‖e‖ = 1) (down : ⟪T,e⟫ ≤ 0) :
    1/2 ≤ ‖(-l) • T + (1-l) • e‖ ^ 2 := by
  have hx : 0 ≤ ⟪(-l) • T,(1-l) • e⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h₀)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) down)
  have heq : ‖(1-l) • e‖ = 1-l := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁), he, mul_one]
  have hte : l ≤ ‖(-l) • T‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h₀]
    exact le_mul_of_one_le_right h₀ ht
  rw [norm_add_sq_real, heq]
  nlinarith [(sq_le_sq₀ h₀ (norm_nonneg _)).mpr hte, sq_nonneg (2*l-1)]


lemma near_gain {τ r b w : ℝ} (ht : 0 < τ) (small : τ ≤ 1/100)
    (hw : 0 ≤ w) (split : 1/2 ≤ b ∨ (τ/2 ≤ r ∧ 1/2 ≤ w*r)) :
    τ^2/4 ≤ b^2/10 + w*r^2 := by
  rcases split with hb | ⟨hr, h⟩
  · nlinarith [mul_nonneg hw (sq_nonneg r), mul_le_mul_of_nonneg_left small ht.le]
  · have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ r by linarith)
    nlinarith [mul_le_mul_of_nonneg_left small ht.le]

lemma outer_gain {τ r b : ℝ} (ht : 0 < τ) (small : τ ≤ 1/100)
    (hn : 0 ≤ b) (hb : 1/2 ≤ b^2) (hr : r ≤ 3*τ) :
    τ^2/4 ≤ b^2/10 - r*b := by
  have cost : r*b ≤ b^2/20 + 45*τ^2 := by
    nlinarith [sq_nonneg (b - 30*τ), mul_le_mul_of_nonneg_right hr hn]
  nlinarith [mul_le_mul_of_nonneg_left small ht.le]

lemma cap_gain {τ r a : ℝ} (ht : 0 < τ) (hr : τ/2 ≤ r) (ha : 1 ≤ a) :
    τ^2/4 ≤ a*r^2 := by
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg r)]

end Lemmata.PolyhedralPPAD.Geometry
