module

public import Lemmata.RollingBallRegret.Unknown.WindowLoss
public import Mathlib.Tactic

/-! A single affine lower bound on the loss controls arbitrary mixtures
of replies. The weights and tag vector can depend on the entire record. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.WindowLoss
open Finset
open scoped RealInnerProductSpace
variable {n : ℕ} {ι κ : Type} [Fintype ι] (F : WindowLoss n ι)

/-- Data used in the analysis after the interaction. -/
structure Prices (F : WindowLoss n ι) where
  ω : ι → ℝ
  W : Space n
  weight : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1
  mem : W ∈ F.tag
  norm : ‖W‖ ≤ 2 * F.d

namespace Prices
variable {F} (p : F.Prices)

noncomputable def mass := ∑ i, p.ω i
noncomputable def R := (∑ i, p.ω i • F.S i) + p.W
noncomputable def normal := F.e + F.α • p.R
noncomputable def slack := F.α * (F.σ / 8) * p.mass

theorem mass_nonneg : 0 ≤ p.mass := sum_nonneg fun i _ => (p.weight i).1

theorem norm_R (hs : ∑ i, ‖F.S i‖ ≤ F.d) : ‖p.R‖ ≤ 3 * F.d := by
  have hh : ‖∑ i, p.ω i • F.S i‖ ≤ F.d := by
    refine (norm_sum_le ..).trans (le_trans ?_ hs)
    apply sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.weight i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.weight i).2
  exact (norm_add_le ..).trans ((add_le_add hh p.norm).trans_eq (by ring))

theorem affine (x : Space n) :
    F.α * F.σ * p.mass - ⟪p.normal, x⟫ ≤ F.value x := by
  have hh : ∑ i, p.ω i * (F.σ - ⟪F.S i, x⟫) ≤ ∑ i, F.hinge i x := by
    apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (p.weight i).1).trans
      (mul_le_of_le_one_left (le_max_right ..) (p.weight i).2)
  simp_rw [mul_sub] at hh
  rw [sum_sub_distrib, ← sum_mul] at hh
  have ht : -⟪p.W, x⟫ ≤ 2 * F.d * ‖F.tag.starProjection x‖ := by
    rw [F.project_inner p.mem]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right p.norm (norm_nonneg _)))
  simp only [normal, mass, R, value, inner_add_left, real_inner_smul_left, sum_inner]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hh ht) F.alpha_nonneg]

/-- At each play, all replies so far and the anchor must pass the same
linear test. The play may be any point of their convex hull. -/
theorem on_hull {y : κ → Space n} {a x : Space n} {b : ℝ}
    (ha : ⟪p.normal, a⟫ ≤ b + p.slack) (hy : ∀ i, ⟪p.normal, y i⟫ ≤ b + p.slack)
    (hx : x ∈ hull a y) :
    7 / 8 * F.α * F.σ * p.mass - b ≤ F.value x := by
  have hc : Convex ℝ {z | ⟪p.normal, z⟫ ≤ b + p.slack} :=
    convex_halfSpace_le (f := fun z => ⟪p.normal, z⟫)
      (.mk (inner_add_right _) (fun u x => real_inner_smul_right _ x u)) _
  have sub : insert a (Set.range y) ⊆ {z | ⟪p.normal, z⟫ ≤ b + p.slack} := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact ha
    exact hy i
  have h : ⟪p.normal, x⟫ ≤ b + p.slack := convexHull_min sub hc hx
  unfold slack at h
  linarith only [h, p.affine x]

end Prices

theorem comparator {b δ : ℝ} {u : Space n}
    (hs : ∀ i, F.σ ≤ ⟪F.S i, u⟫) (he : b - δ ≤ ⟪F.e, u⟫)
    (ht : ‖F.tag.starProjection u‖ ≤ 2 * F.σ) :
    F.value u ≤ -b + δ + 4 * F.α * F.d * F.σ := by
  have hz (i : ι) : F.hinge i u = 0 := max_eq_right (sub_nonpos.mpr (hs i))
  simp only [value, hz, sum_const_zero, zero_add]
  linarith only [he, mul_le_mul_of_nonneg_left ht (mul_nonneg F.alpha_nonneg F.d_nonneg)]

theorem hull_gap (p : F.Prices) {b δ : ℝ} {u x a : Space n} {y : κ → Space n}
    (hs : ∀ i, F.σ ≤ ⟪F.S i, u⟫) (he : b - δ ≤ ⟪F.e, u⟫)
    (ht : ‖F.tag.starProjection u‖ ≤ 2 * F.σ)
    (ha : ⟪p.normal, a⟫ ≤ b + p.slack) (hy : ∀ i, ⟪p.normal, y i⟫ ≤ b + p.slack)
    (hx : x ∈ hull a y) :
    7 / 8 * F.α * F.σ * p.mass - (δ + 4 * F.α * F.d * F.σ) ≤ F.value x - F.value u := by
  linarith only [F.comparator hs he ht, p.on_hull ha hy hx]

end Lemmata.RollingBallRegret.Unknown.WindowLoss
