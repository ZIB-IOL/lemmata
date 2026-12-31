module

public import Lemmata.RollingBallRegret.Unknown.Levels
public import Lemmata.RollingBallRegret.Unknown.PathPrice
public import Mathlib.Tactic

/-! Instances in normalized units. The anchor is translated to zero.
Only the analysis of a realized trace uses the birth record and prices. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Finset LowerUnits Windows
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C}

namespace LowerUnits
variable (U : LowerUnits T m C)

noncomputable def α := 1 / 1024 / U.A
theorem alpha_pos : 0 < U.α := by have := U.A_pos; unfold α; positivity
theorem alpha_mul : U.A * U.α = 1 / 1024 := by unfold α; have := U.A_pos; field_simp
theorem alpha_d : U.α * U.d ≤ 1 / 1024 := by
  rw [← U.alpha_mul, mul_comm U.A]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) U.alpha_pos.le

theorem σ_pos (ht : 0 < T) (hm : 0 < m) : 0 < σ T m := by unfold σ slots; positivity

end LowerUnits

/-- Fixed data of the hard instance. Signals are indexed by one-based
endpoints and by exponents of the window lengths. -/
structure Experiment (U : LowerUnits T m C) (n : ℕ) where
  body : Body (0 : Space n) (48 + 2 * U.a) U.a
  oracle : Oracle body
  measurable : Measurable oracle.answer
  diameter : Metric.diam body.carrier = 48 + 2 * U.a
  maximum : MaximumRadius body
  e : Space n
  tag : Submodule ℝ (Space n)
  S : ℕ → ℕ → Space n
  unit : ‖e‖ = 1
  tag_perp : ∀ w ∈ tag, ⟪e, w⟫ = 0
  signal_perp : ∀ t ∈ endpoints T m, ∀ i ∈ U.levels, ⟪e, S t i⟫ = 0
  signal_norm : ∀ t ∈ endpoints T m, ∀ i ∈ U.levels, ‖S t i‖ ≤ 1 / √((2 : ℝ) ^ i)

namespace Experiment
variable (X : Experiment U n)

noncomputable def test (t : ℕ) : WindowLoss n U.levels :=
  ⟨X.e, X.tag, fun i => X.S t i, σ T m, U.α, U.d, U.alpha_pos.le, U.d_pos.le⟩

theorem signal_sum {t : ℕ} (ht : t ∈ endpoints T m) :
    ∑ i, ‖(X.test t).S i‖ ≤ U.d := by
  change ∑ i : U.levels, ‖X.S t i‖ ≤ _
  rw [sum_coe_sort U.levels (fun i => ‖X.S t i‖)]
  exact (sum_le_sum (X.signal_norm t ht)).trans U.norm_sum

/-- No query or play enters the choice of these losses. The shift by
one converts the protocol's round number to an endpoint number. -/
noncomputable def env : Oblivious n T (48 + 2 * U.a) 2 U.a where
  body := X.body
  oracle := X.oracle
  measurable_oracle := X.measurable
  loss j := if j + 1 ∈ endpoints T m then (X.test (j + 1)).loss else Loss.linear 0
  bounded j _ x := by
    split_ifs with h
    · apply ((X.test _).norm_gradient X.unit (X.signal_sum h) x).trans
      change 1 + U.α * (3 * U.d) ≤ 2
      linarith only [U.alpha_d]
    simp [Loss.linear]

theorem exact_env : X.env.Exact := ⟨X.diameter, X.maximum⟩

/-- One comparator for the entire sequence. -/
structure Comparator (u : Space n) : Prop where
  mem : u ∈ X.body.carrier
  height : 12 + U.a - 3 * σ T m / U.A ≤ ⟪X.e, u⟫
  tags : ‖X.tag.starProjection u‖ ≤ 2 * σ T m
  matches_signal : ∀ t ∈ endpoints T m, ∀ i ∈ U.levels, σ T m ≤ ⟪X.S t i, u⟫

/-- A record of births and the scaled tag parts of the individual
window functionals. It may depend on the trace. -/
structure Record where
  B : Finset ℕ
  H : ℕ → ℝ
  W : ℕ → ℕ → Space n
  calls : ∀ b ∈ B, CallSlot m b
  pos : ∀ b ∈ B, 0 < H b
  count : B.card ≤ m * T
  mem : ∀ t ∈ endpoints T m, ∀ i ∈ U.levels, W t i ∈ X.tag
  norm : ∀ t ∈ endpoints T m, ∀ i ∈ U.levels, ‖W t i‖ ≤ 2 / √((2 : ℝ) ^ i)

namespace Record
variable {X} (R : X.Record)

noncomputable def ω (t i : ℕ) := weight (cost m U.J R.B R.H t i)

theorem weight_bounds (t i : ℕ) : R.ω t i ∈ Set.Icc (0 : ℝ) 1 :=
  weight_mem (cost_nonneg m (by linarith [U.one_le_J]) R.pos t i)

noncomputable def prices {t : ℕ} (ht : t ∈ endpoints T m) : (X.test t).Prices where
  ω i := R.ω t i
  W := ∑ i : U.levels, R.ω t i • R.W t i
  weight i := R.weight_bounds t i
  mem := X.tag.sum_mem fun i _ => X.tag.smul_mem _ (R.mem t ht i i.property)
  norm := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i : U.levels, 2 * (1 / √((2 : ℝ) ^ i.val)) := by
        apply sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (R.weight_bounds t i).1, ← mul_div_assoc, mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (R.weight_bounds t i).2).trans
          (R.norm t ht i i.property)
      _ ≤ 2 * U.d := by
        rw [← mul_sum, sum_coe_sort U.levels (fun i => 1 / √((2 : ℝ) ^ i))]
        exact mul_le_mul_of_nonneg_left U.norm_sum (by norm_num)

theorem perp {t : ℕ} (ht : t ∈ endpoints T m) : ⟪X.e, (R.prices ht).R⟫ = 0 := by
  rw [WindowLoss.Prices.R, inner_add_right, X.tag_perp _ (R.prices ht).mem, add_zero, inner_sum]
  apply sum_eq_zero
  intro i _
  rw [real_inner_smul_right]
  exact mul_eq_zero_of_right _ (X.signal_perp t ht i i.property)

theorem mass {t : ℕ} (ht : t ∈ endpoints T m) :
    (R.prices ht).mass = ∑ i ∈ U.levels, R.ω t i := sum_coe_sort _ (R.ω t)

end Record
end Experiment
end Lemmata.RollingBallRegret.Unknown
