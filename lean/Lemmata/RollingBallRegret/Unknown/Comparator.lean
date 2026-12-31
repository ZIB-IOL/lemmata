module

public import Lemmata.RollingBallRegret.Unknown.GridStep
public import Mathlib.Tactic

/-! A single feasible comparator matching every signal. Average all
first copies, then take the vertical displacement in the rounding ball. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame
open Finset Classical Real LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} (F : Frame U n η) (g : Guess (slots T m))

def mass (T m : ℕ) := 1 / (((slots T m) : ℝ) + 1)

theorem mass_sum (T m : ℕ) : ∑ _ : Copy (slots T m), mass T m = 1 := by
  simp [mass]
  field_simp

def benchmark (g : Guess (slots T m)) :=
  (∑ c : Copy (slots T m), mass T m • F.point (first g c)) + U.a • F.e

theorem feasible : F.benchmark g ∈ (F.game g).body.carrier := by
  refine ⟨_, F.disk.convex.sum_mem (fun _ _ => show 0 ≤ mass T m by unfold mass; positivity)
    (mass_sum T m) (fun c _ => hull_mem _ _ _ (F.point_mem (first_legal U g c))),
    U.a • F.e, ?_, rfl⟩
  simp [Metric.mem_closedBall, norm_smul, F.unit, abs_of_pos U.pos]

theorem first_point (c : Copy (slots T m)) :
    F.point (first g c) = (12 - (σ T m + τ T m ^ 2) / U.A) • F.e + F.prediction g -
      (first g c).coeff U • F.tag (first g c) := by
  rw [point, first_height, path_eq]
  simp [Node.first, correction, penalty, trail]

def residue (g : Guess (slots T m)) :=
  ∑ c : Copy (slots T m), (mass T m * (first g c).coeff U) • F.tag (first g c)

theorem decompose :
    F.benchmark g = (12 - (σ T m + τ T m ^ 2) / U.A) • F.e + F.prediction g -
      F.residue g + U.a • F.e := by
  simp only [benchmark, F.first_point, smul_sub, sum_sub_distrib, ← sum_smul, mass_sum,
    one_smul, residue, mul_smul]

theorem residue_mem : F.residue g ∈ F.space :=
  F.space.sum_mem (fun _ _ => F.space.smul_mem _ (F.mem _))

theorem residue_bound : ‖F.residue g‖ ≤ 2 * σ T m := by
  have hn := slots_pos U.ht U.hm
  have hp := σ_pos U.ht U.hm
  have hm : 0 ≤ mass T m := by unfold mass; positivity
  have hc : (univ : Finset (Copy (slots T m))).card ≤ 4096 * (slots T m) := by
    rw [card_univ, Fintype.card_fin]; omega
  have he := norm_bound (w := fun c => mass T m * (first g c).coeff U)
    (u := fun c => F.tag (first g c)) (s := univ)
    (fun c _ => mul_nonneg hm (sqrt_nonneg _)) F.accuracy.nonneg
    (fun c _ => F.norm _ (first_legal U g c))
    (fun c _ d _ h => F.coherent _ (first_legal U g c) _ (first_legal U g d)
      (fun he => h (congrArg copy he))) (F.accuracy.support hc)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  apply he.trans
  calc
    _ ≤ 2 * ∑ _ : Copy (slots T m), mass T m ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro c _
      exact pow_le_pow_left₀ (mul_nonneg hm (sqrt_nonneg _))
        (mul_le_of_le_one_right hm (first_legal U g c).coeff_le) _
    _ ≤ _ := by
      rw [mul_pow, sigma_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mass]
      push_cast
      field_simp
      linarith

theorem projection_zero {x : Space n} (hx : ∀ w ∈ F.space, ⟪x, w⟫ = 0) :
    F.space.starProjection x = 0 := by
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    ((Submodule.mem_orthogonal' _ _).mpr hx), Submodule.coe_zero]

theorem comparator : (F.game g).Comparator (F.benchmark g) := by
  refine ⟨F.feasible g, ?_, ?_, ?_⟩
  · change _ ≤ ⟪F.e, F.benchmark g⟫
    rw [F.decompose]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      F.space_flat _ (F.residue_mem g), prediction, inner_sum, F.signal_flat,
      real_inner_self_eq_norm_sq, F.unit, one_pow, mul_one, mul_zero, sum_const_zero]
    have hs := σ_pos U.ht U.hm
    have hu : σ T m ≤ 1 := by
      have hh := (small_step U).1
      nlinarith [U.d_pos, show U.d ≤ 1 from min_le_right .., sq_nonneg (τ T m)]
    have he : σ T m + τ T m ^ 2 ≤ 3 * σ T m := by unfold τ; nlinarith
    linarith only [div_le_div_of_nonneg_right he U.A_pos.le]
  · change ‖F.space.starProjection (F.benchmark g)‖ ≤ _
    rw [F.decompose]
    simp only [prediction, map_add, map_sub, map_sum, map_smul,
      F.projection_zero F.space_flat, F.projection_zero (F.transverse _),
      Submodule.starProjection_eq_self_iff.mpr (F.residue_mem g), smul_zero, sum_const_zero,
      add_zero, zero_sub, norm_neg]
    exact F.residue_bound g
  · intro t ht i hi
    apply (F.signals g).match_average ht hi
    intro j _
    let a : Axis (slots T m) := (row U j, g (row U j))
    have he : ⟪F.signal a, F.prediction g⟫ = σ T m := by
      simpa [p, axis, a] using F.read_prediction (.inl a) g
    change _ ≤ ⟪F.signal a, F.benchmark g⟫
    rw [F.decompose, inner_add_right, inner_sub_right, inner_add_right, he,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm F.e,
      F.signal_flat, F.transverse _ _ (F.residue_mem g)]
    simp

end Lemmata.RollingBallRegret.Unknown.Tree.Frame
