module

public import Lemmata.RollingBallRegret.Unknown.Experiment
public import Mathlib.Tactic

/-! From one-window motion to a per-play lower bound. The input estimates
in this file concern individual replies, never mixtures or regret. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Experiment
open Real Finset LowerUnits Windows
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {X : Experiment U n}

namespace Record
variable (R : X.Record) {t : ℕ}

/-- After restricting a returned path to the recent coordinates, Δ sums
to the height increase on the suffix. The subtracted sum is its tag payment. -/
def Motion (t : ℕ) (h : ℝ) (y : Space n) : Prop :=
  ∀ i ∈ U.levels, ∃ (s : Finset ℕ) (H Δ : ℕ → ℝ),
    (∀ j ∈ s, 0 < H j ∧ H j ≤ h) ∧ (∀ j ∈ s, 0 ≤ Δ j) ∧ (∑ j ∈ s, Δ j) ≤ h ∧
    ⟪X.S t i + R.W t i, y⟫ ≤ 4 * √(2 * (∑ j ∈ s, Δ j) / 2 ^ i) -
      (∑ j ∈ s, tagProduct (R.ω t i) U.J (2 ^ i) (H j) (Δ j)) + σ T m / 8

/-- The base may have axial radius one. Reserve a quarter of the node
height for private shifts. Zero padding takes x = v = 0. -/
def Reply (t : ℕ) (y : Space n) : Prop :=
  ∃ x v : Space n, y = x + U.a • v ∧ ‖v‖ ≤ 1 ∧
    ((‖x‖ ≤ 24 ∧ ⟪X.e, x⟫ ≤ 1) ∨
      ∃ h : ℝ, 0 < h ∧ ⟪X.e, x⟫ ≤ 12 - 3 / 4 * (h / U.A) ∧ R.Motion t h x ∧
        (h ≤ U.d ^ 2 / 4 → R.Motion t h y))

theorem zero (t : ℕ) : R.Reply t 0 :=
  ⟨0, 0, by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩

theorem transverse_bound (ht : t ∈ endpoints T m) {h : ℝ} (hh : 0 < h)
    {y : Space n} (motion : R.Motion t h y) :
    ⟪(R.prices ht).R, y⟫ ≤ 352 * h + σ T m / 8 * (R.prices ht).mass := by
  apply transverse (R.prices ht) Subtype.val Subtype.val_injective
    (fun i => R.W t i) rfl y hh
  intro i
  obtain ⟨s, H, Δ, hp, hd, hs, hq⟩ := motion i i.property
  exact paid_motion s H Δ (R.weight_bounds t i) (by linarith [U.one_le_J])
    (by positivity) hh hp hd hs hq

theorem score (ht : t ∈ endpoints T m) {y : Space n} (hy : R.Reply t y) :
    ⟪(R.prices ht).normal, y⟫ ≤ 12 + U.a + (R.prices ht).slack := by
  have hn := (R.prices ht).norm_R (X.signal_sum ht)
  obtain ⟨x, v, rfl, hv, disk | ⟨h, hh, hx, core, low⟩⟩ := hy
  · have ha : U.a * (U.α * U.d) ≤ 1 / 8 := by
      calc
        _ ≤ U.A * (U.α * 1) := by
          have := U.d_pos
          have := U.alpha_pos
          have := U.pos
          exact mul_le_mul (le_max_left ..) (mul_le_mul_of_nonneg_left (min_le_right ..)
            U.alpha_pos.le) (by positivity) U.A_pos.le
        _ ≤ _ := by rw [mul_one, U.alpha_mul]; norm_num
    exact (R.prices ht).disk U.pos.le (σ_pos U.ht U.hm).le X.unit hn
      (U.alpha_d.trans (by norm_num)) ha disk.1 disk.2 hv
  · have hα : U.A * (U.α * 352) ≤ 1 / 2 := by rw [← mul_assoc, U.alpha_mul]; norm_num
    exact (R.prices ht).node U.pos.le U.A_pos (le_max_left ..) X.unit hn
      (R.perp ht) (U.alpha_mul.le.trans (by norm_num)) hα hh.le hx hv
      (R.transverse_bound ht hh core) (fun h => R.transverse_bound ht hh (low h))

/-- This predicate survives averaging winning generators. All generators
and calls in the prefix are tested against the same prices. -/
def Priced (ht : t ∈ endpoints T m) (y : Space n) : Prop :=
  ⟪(R.prices ht).normal, y⟫ ≤ 12 + U.a + (R.prices ht).slack

theorem endpoint_gap (ht : t ∈ endpoints T m) {u x : Space n} (hu : X.Comparator u)
    {κ : Type} {y : κ → Space n} (hy : ∀ i, R.Priced ht (y i)) (hx : x ∈ hull 0 y) :
    7 / 8 * U.α * σ T m * (∑ i ∈ U.levels, R.ω t i) - 4 * σ T m / U.A ≤
      (X.test t).value x - (X.test t).value u := by
  have h := (X.test t).hull_gap (R.prices ht)
    (fun i => hu.matches_signal t ht i i.property) hu.height hu.tags
    ((R.prices ht).anchor U.pos.le (σ_pos U.ht U.hm).le) hy hx
  rw [R.mass ht] at h
  apply le_trans _ h
  change _ ≤ 7 / 8 * U.α * σ T m * _ -
    (3 * σ T m / U.A + 4 * U.α * U.d * σ T m)
  have he : U.α = 1 / 1024 / U.A := rfl
  have hs := σ_pos U.ht U.hm
  have hp := U.A_pos
  apply sub_le_sub_left
  rw [he]
  field_simp
  linarith [show U.d ≤ 1 from min_le_right ..]

end Record

/-- Fixing the learner seed leaves a deterministic trace. The witnesses
below are proof data and need only exist for the good instances. -/
def Good (X : Experiment U n) (P : Strategy (Space n) m) : Prop :=
  ∃ u, X.Comparator u ∧ ∃ R : X.Record, ∀ t, ∀ ht : t ∈ endpoints T m, ∀ j,
    R.Priced ht (prefixReply ((X.env.game m).trace P) t j)

end Lemmata.RollingBallRegret.Unknown.Experiment
