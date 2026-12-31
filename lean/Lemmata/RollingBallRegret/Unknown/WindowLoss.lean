module

public import Lemmata.RollingBallRegret.Unknown.LowerStatement
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic

/-! The oblivious hinge and tag penalty from the unknown-radius lower
bound. The subgradient is zero for each term at its kink. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Finset
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem convex_of_support {f : Space n → ℝ} {g : Space n → Space n}
    (h : ∀ x u, f x - f u ≤ ⟪g x, x - u⟫) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (h z x) ha
  have hy := mul_le_mul_of_nonneg_left (h z y) hb
  rw [inner_sub_right] at hx hy
  rw [smul_eq_mul, smul_eq_mul]
  have he : ⟪g z, z⟫ = a * ⟪g z, x⟫ + b * ⟪g z, y⟫ := by
    simp only [z, inner_add_right, real_inner_smul_right]
  change f z ≤ _
  linarith only [hx, hy, he, congrArg (· * f z) hab, congrArg (· * ⟪g z, z⟫) hab]

/-- Fixed data at one active endpoint. No dependence on query directions,
births, the learned play, or weights used later in the proof. -/
structure WindowLoss (n : ℕ) (ι : Type) where
  e : Space n
  tag : Submodule ℝ (Space n)
  S : ι → Space n
  σ : ℝ
  α : ℝ
  d : ℝ
  alpha_nonneg : 0 ≤ α
  d_nonneg : 0 ≤ d

namespace WindowLoss
variable (F : WindowLoss n ι)

noncomputable def hinge (i : ι) (x : Space n) := max (F.σ - ⟪F.S i, x⟫) 0

noncomputable def slope (i : ι) (x : Space n) : Space n :=
  if ⟪F.S i, x⟫ < F.σ then -(F.S i) else 0

noncomputable def value (x : Space n) :=
  -⟪F.e, x⟫ + F.α * ((∑ i, F.hinge i x) + 2 * F.d * ‖F.tag.starProjection x‖)

noncomputable def gradient (x : Space n) : Space n :=
  -F.e + F.α • ((∑ i, F.slope i x) + (2 * F.d) • unitDirection (F.tag.starProjection x))

theorem measurable_gradient : Measurable F.gradient := by
  have h (i : ι) : Measurable (F.slope i) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have hs : Measurable (fun x => ∑ i, F.slope i x) :=
    Finset.measurable_fun_sum _ fun i _ => h i
  unfold gradient unitDirection
  fun_prop

omit [Fintype ι] in
theorem hinge_support (i : ι) (x u : Space n) :
    F.hinge i x - F.hinge i u ≤ ⟪F.slope i x, x - u⟫ := by
  unfold hinge slope
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h.le), inner_neg_left, inner_sub_right]
    linarith [le_max_left (F.σ - ⟪F.S i, u⟫) 0]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), inner_zero_left]
    exact sub_nonpos.mpr (le_max_right ..)

omit [Fintype ι] in
theorem project_inner {w : Space n} (hw : w ∈ F.tag) (u : Space n) :
    ⟪w, u⟫ = ⟪w, F.tag.starProjection u⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]

omit [Fintype ι] in
theorem tag_support (x u : Space n) :
    ‖F.tag.starProjection x‖ - ‖F.tag.starProjection u‖ ≤
      ⟪unitDirection (F.tag.starProjection x), x - u⟫ := by
  have hm : unitDirection (F.tag.starProjection x) ∈ F.tag :=
    F.tag.smul_mem _ (F.tag.orthogonalProjectionOnto x).property
  rw [inner_sub_right, F.project_inner hm x, F.project_inner hm u]
  by_cases hz : F.tag.starProjection x = 0
  · simp [hz, unitDirection]
  rw [inner_unitDirection hz]
  apply sub_le_sub_left
  exact (real_inner_le_norm ..).trans (by rw [norm_unitDirection hz, one_mul])

theorem support (x u : Space n) : F.value x - F.value u ≤ ⟪F.gradient x, x - u⟫ := by
  have hh := sum_le_sum (s := univ) fun i _ => F.hinge_support i x u
  rw [sum_sub_distrib, ← sum_inner] at hh
  have ht := mul_le_mul_of_nonneg_left (F.tag_support x u)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) F.d_nonneg)
  simp only [value, gradient, inner_add_left, inner_neg_left, real_inner_smul_left]
  rw [inner_sub_right F.e]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hh ht) F.alpha_nonneg]

noncomputable def loss : Loss n where
  value := F.value
  gradient := F.gradient
  measurable := F.measurable_gradient
  convex := convex_of_support F.support
  support := F.support

theorem norm_gradient (he : ‖F.e‖ = 1) (hs : ∑ i, ‖F.S i‖ ≤ F.d) (x : Space n) :
    ‖F.gradient x‖ ≤ 1 + F.α * (3 * F.d) := by
  have hh : ‖∑ i, F.slope i x‖ ≤ F.d := by
    apply (norm_sum_le ..).trans
    apply le_trans _ hs
    apply sum_le_sum
    intro i _
    unfold slope
    split_ifs <;> simp
  have ht : ‖(2 * F.d) • unitDirection (F.tag.starProjection x)‖ ≤ 2 * F.d := by
    have hd := F.d_nonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    by_cases hz : F.tag.starProjection x = 0
    · simp [hz, unitDirection]
    exact (norm_unitDirection hz).le
  apply (norm_add_le ..).trans
  rw [norm_neg, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg F.alpha_nonneg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans ((add_le_add hh ht).trans_eq (by ring))) F.alpha_nonneg)

end WindowLoss
end Lemmata.RollingBallRegret.Unknown
