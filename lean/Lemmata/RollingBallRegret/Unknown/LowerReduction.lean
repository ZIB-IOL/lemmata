module

public import Lemmata.RollingBallRegret.Unknown.LowerUnits
public import Lemmata.RollingBallRegret.Unknown.ChangeUnits
public import Mathlib.Tactic

/-! Reduction to the normalized tagged construction. The choice of the
stronger finite law depends only on the problem parameters. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real
variable {T m K N₀ : ℕ} {D L r C c : ℝ}

/-- Remaining lower-bound problem. Absolute constants may be chosen
before the horizon. Only the normalized, large-slot case is required. -/
def TaggedLower : Prop :=
  ∃ C : ℝ, 3 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ K : ℕ, ∀ T m : ℕ, m < T →
    N₀ ≤ 2 * m * T → ∀ U : LowerUnits T m C,
      LowerAt T m (48 + 2 * U.a) 2 U.a (K * (2 * m * T) ^ 5) (c * U.payoff)

theorem LowerUnits.rate_le (U : LowerUnits T m C) (hL : 0 < L) (hr : 0 < r)
    (hd : 2 * r < D) (ha : U.a = 48 * r / (D - 2 * r))
    (h : 2 * baseline D L T ≤ rate D L T m r) :
    rate D L T m r ≤ 18432 * C * ((D - 2 * r) / 48 * (L / 2) * U.payoff) := by
  have hΔ : 0 < D - 2 * r := by linarith
  have hc : 0 < C := by linarith [U.floor]
  have hj : 0 < U.J := zero_lt_one.trans_le U.one_le_J
  have ha' := U.A_pos
  have hlog := U.logarithm
  rw [ha, show 48 * r / (D - 2 * r) / 48 = r / (D - 2 * r) by ring] at hlog
  have hp := mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ 48 * (D - 2 * r) * √((T : ℝ) / m))
  have hs := mul_le_mul_of_nonneg_left (time_units U.ht U.hm)
    (by positivity : 0 ≤ 48 * (D - 2 * r) * (C * U.J / U.A))
  have he : (D - 2 * r) ^ 2 / r * √((T : ℝ) / m) *
      log (1 + r / (D - 2 * r) * fourthRoot T m) ≤ 96 * (D - 2 * r) * C * U.payoff := by
    refine le_trans (le_of_eq ?_) (hp.trans ?_)
    · field_simp
    · unfold payoff
      convert hs using 1 <;> ring
  rw [rate_eq U.ht U.hm hr hd.le, ← fourthRoot] at h ⊢
  unfold baseline at h
  linarith only [h, mul_le_mul_of_nonneg_left he hL.le]

/-- The arithmetic reduction uses only a planar floor, monotonicity of
the claimed bound and positive changes of units. Both promise classes
supply these properties with their own certification quantifiers. -/
structure LowerFamily (law : ℕ → ℕ → ℝ → ℝ → ℝ → ℕ → ℝ → Prop) : Prop where
  planar : ∀ {T m D L r}, 0 < T → 0 ≤ L → 0 < r → 2 * r ≤ D →
    law T m D L r 2 (baseline D L T / (2 * √3))
  mono : ∀ {T m D L r K b K' b'}, law T m D L r K b → K ≤ K' → b' ≤ b → law T m D L r K' b'
  scale : ∀ {T m D L r K b d l}, law T m D L r K b → 0 < d → 0 < l →
    law T m (d * D) (l * L) (d * r) K (d * l * b)

namespace LowerFamily
variable {law : ℕ → ℕ → ℝ → ℝ → ℝ → ℕ → ℝ → Prop} (H : LowerFamily law)
include H

theorem physical (U : LowerUnits T m C) (hc : 0 < c) (hL : 0 < L)
    (hr : 0 < r) (hd : 2 * r < D) (ha : U.a = 48 * r / (D - 2 * r))
    (h : 2 * baseline D L T ≤ rate D L T m r)
    (hard : law T m (48 + 2 * U.a) 2 U.a K (c * U.payoff)) :
    law T m D L r K (c / (18432 * C) * rate D L T m r) := by
  have hΔ : 0 < D - 2 * r := by linarith
  have hs : (D - 2 * r) / 48 * U.a = r := by rw [ha]; field_simp
  have hw : (D - 2 * r) / 48 * (48 + 2 * U.a) = D := by linarith
  have hh := H.scale hard (by positivity : 0 < (D - 2 * r) / 48) (by positivity : 0 < L / 2)
  rw [hw, show L / 2 * 2 = L by ring, hs] at hh
  apply H.mono hh le_rfl
  have hC : 0 < C := by linarith [U.floor]
  apply (mul_le_mul_of_nonneg_left (U.rate_le hL hr hd ha h)
    (by positivity : 0 ≤ c / (18432 * C))).trans_eq
  field_simp

theorem reduce (hC : 3 ≤ C) (hc : 0 < c)
    (tag : ∀ T m : ℕ, m < T → N₀ ≤ 2 * m * T → ∀ U : LowerUnits T m C,
      law T m (48 + 2 * U.a) 2 U.a (K * (2 * m * T) ^ 5) (c * U.payoff)) :
    ∃ k : ℝ, 0 < k ∧ ∃ K : ℕ, ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L r : ℝ, 0 < L → 0 < r → 2 * r ≤ D →
        law T m D L r (K * (m * T) ^ 5) (k * rate D L T m r) := by
  let B := (N₀ : ℝ) + C + 14
  have hB : 14 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  let k := min (1 / (4 * (1 + B))) (c / (18432 * C))
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨k, hk, 32 * K + 2, ?_⟩
  intro T m ht hm D L r hL hr hd
  have hD : 0 < D := by linarith
  have hbase : 0 < baseline D L T := by unfold baseline; positivity
  have hp := hbase.le.trans (baseline_le hL ht hm hr.le hd)
  have hdim : 2 ≤ (32 * K + 2) * (m * T) ^ 5 :=
    (by omega : 2 ≤ 32 * K + 2).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have planar (h : rate D L T m r ≤ (1 + B) * baseline D L T) :
      law T m D L r ((32 * K + 2) * (m * T) ^ 5) (k * rate D L T m r) := by
    apply H.mono (H.planar ht hL.le hr hd) hdim
    calc
      _ ≤ 1 / (4 * (1 + B)) * ((1 + B) * baseline D L T) :=
        mul_le_mul (min_le_left ..) h hp (by positivity)
      _ = baseline D L T / 4 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hbase.le (by positivity)
        (by linarith [show √3 ≤ 2 from sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩])
  rcases le_or_gt T m with h | hmt
  · apply planar
    apply rate_of_root_le ht hm hL.le hr hd
    exact (by simpa [fourthRoot, mul_comm] using (root_bounds ht h).2.2 :
      fourthRoot T m ≤ √m).trans (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith))
  rcases le_or_gt (rate D L T m r) (2 * baseline D L T) with h | h
  · exact planar (h.trans (mul_le_mul_of_nonneg_right (by linarith) hbase.le))
  have hd' : 2 * r < D := hd.lt_of_ne (by
    intro he
    have hr' : r = D / 2 := by linarith
    rw [hr', rate_ball] at h
    linarith)
  rcases le_or_gt (log (2 * ((2 * m * T : ℕ) : ℝ))) (48 * r / (D - 2 * r)) with ha | ha
  · exact planar ((rate_large_radius ht hm hL.le hr hd' ha).trans
      (mul_le_mul_of_nonneg_right (by linarith) hbase.le))
  rcases le_or_gt (fourthRoot T (2 * m)) B with hz | hz
  · have hs : 1 ≤ √m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    exact planar (rate_of_root_le ht hm hL.le hr hd
      ((root_mono T (show m ≤ 2 * m by omega)).trans
        (hz.trans (le_mul_of_one_le_right hB'.le hs))))
  have hN : N₀ ≤ 2 * m * T := by
    have h1 : 1 ≤ fourthRoot T (2 * m) := by linarith
    have hs := le_self_pow₀ h1 (show (4 : ℕ) ≠ 0 by decide)
    rw [root_fourth] at hs
    have hh : (N₀ : ℝ) ≤ (2 * m : ℕ) * (T : ℝ) := by unfold B at hz; linarith
    exact_mod_cast hh
  let U : LowerUnits T m C :=
    ⟨ht, hm, hC, by unfold B at hz; linarith [Nat.cast_nonneg (α := ℝ) N₀],
      48 * r / (D - 2 * r), by positivity [sub_pos.mpr hd'], ha.le⟩
  have scaled := H.physical U hc hL hr hd' rfl h.le (tag T m hmt hN U)
  apply H.mono scaled _ (mul_le_mul_of_nonneg_right (min_le_right ..) hp)
  rw [Nat.mul_assoc 2 m T, mul_pow]
  nlinarith [Nat.zero_le ((m * T) ^ 5)]

end LowerFamily

theorem lower_of_tagged (hard : TaggedLower) : DistributionalLower := by
  obtain ⟨C, hC, c, hc, N₀, K, tag⟩ := hard
  have H : LowerFamily LowerAt := ⟨fun ht => baseline_lower _ ht, LowerAt.mono, LowerAt.scale⟩
  exact H.reduce hC hc tag

end Lemmata.RollingBallRegret.Unknown
