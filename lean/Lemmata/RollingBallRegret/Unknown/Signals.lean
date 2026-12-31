module

public import Lemmata.RollingBallRegret.Unknown.Experiment
public import Lemmata.RollingBallRegret.Unknown.ReplayPrefix
public import Mathlib.Tactic

/-! Signal windows in the actual game. Orthogonal rows give the gradient
budget. Changing an unseen row preserves every preceding query, even with
nonlinear feedback at the earlier plays. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Finset LowerUnits Minimax
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {e : Space n}

structure Signals (U : LowerUnits T m C) (e : Space n) where
  ξ : ℕ → Space n
  tag : Submodule ℝ (Space n)
  tag_perp : ∀ w ∈ tag, ⟪e, w⟫ = 0
  flat : ∀ j ∈ Icc 1 (slots T m), ⟪e, ξ j⟫ = 0
  orth : ∀ j ∈ Icc 1 (slots T m), ∀ k ∈ Icc 1 (slots T m),
    ⟪ξ j, ξ k⟫ = if j = k then 1 else 0

namespace Signals
variable (F : Signals U e) {t i j : ℕ}

def window (m t i : ℕ) := Ioc (2 * m * t - 2 ^ i) (2 * m * t)

theorem inside (ht : t ∈ endpoints T m) (hj : j ∈ window m t i) :
    j ∈ Icc 1 (slots T m) := by
  obtain ⟨hl, hh⟩ := mem_Ioc.mp hj
  exact mem_Icc.mpr ⟨by omega, hh.trans (Nat.mul_le_mul_left _ (mem_Icc.mp (mem_filter.mp ht).1).2)⟩

theorem size (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) : (window m t i).card = 2 ^ i := by
  rw [window, Nat.card_Ioc]
  exact Nat.sub_sub_self (U.window_fits hi ht)

noncomputable def average (t i : ℕ) :=
  (1 / (2 : ℝ) ^ i) • ∑ j ∈ window m t i, F.ξ j

theorem norm_average (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) :
    ‖F.average t i‖ = 1 / √((2 : ℝ) ^ i) := by
  have he : ‖∑ j ∈ window m t i, F.ξ j‖ ^ 2 = (2 : ℝ) ^ i := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    calc
      _ = ∑ _j ∈ window m t i, (1 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        rw [inner_sum]
        apply (sum_congr rfl (fun k hk =>
          F.orth j (inside ht hj) k (inside ht hk))).trans
        simp [hj]
      _ = _ := by simp [size ht hi]
  have hn := congrArg Real.sqrt he
  rw [sqrt_sq (norm_nonneg _)] at hn
  rw [average, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem match_average (ht : t ∈ endpoints T m) (hi : i ∈ U.levels) {u : Space n}
    (hu : ∀ j ∈ Icc 1 (slots T m), σ T m ≤ ⟪F.ξ j, u⟫) :
    σ T m ≤ ⟪F.average t i, u⟫ := by
  rw [average, real_inner_smul_left, sum_inner]
  have h := sum_le_sum (s := window m t i) fun j hj => hu j (inside ht hj)
  rw [sum_const, size ht hi, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left h (by positivity))

variable (K : DiskCore n)

noncomputable def experiment (F : Signals U K.e) : Experiment U n where
  body := K.body U.pos.le
  oracle := K.oracle U.pos.le
  measurable := K.measurable U.pos.le
  diameter := K.diameter U.pos.le
  maximum := K.maximum U.pos.le
  e := K.e
  tag := F.tag
  S := F.average
  unit := K.vertical
  tag_perp := F.tag_perp
  signal_perp t ht i _ := by
    rw [average, real_inner_smul_right, inner_sum,
      sum_eq_zero (fun j hj => F.flat j (inside ht hj)), mul_zero]
  signal_norm t ht i hi := (F.norm_average ht hi).le

theorem before_signal (F G : Signals U K.e) (P : Strategy (Space n) m) (j : Fin m)
    (tags : F.tag = G.tag)
    (past : ∀ k ∈ Icc 1 (2 * m * t), F.ξ k = G.ξ k) :
    (experiment K F).env.query P t j = (experiment K G).env.query P t j := by
  apply Oblivious.replay_query
  · intro u hu
    have he : (experiment K F).test (u + 1) = (experiment K G).test (u + 1) := by
      have ha : F.average (u + 1) = G.average (u + 1) := by
        funext i
        unfold average
        congr 1
        apply sum_congr rfl
        intro k hk
        obtain ⟨hl, hh⟩ := mem_Ioc.mp hk
        exact past k (mem_Icc.mpr ⟨by omega, hh.trans (Nat.mul_le_mul_left _ hu)⟩)
      simp only [Experiment.test, experiment, tags, ha]
    simp only [Experiment.env, he]
  · intro _ _ _
    rfl

end Signals
end Lemmata.RollingBallRegret.Unknown
