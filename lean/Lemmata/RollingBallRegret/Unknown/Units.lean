module

public import Lemmata.RollingBallRegret.Unknown.Rate
public import Mathlib.Tactic

/-! Public scale parameters from the actual budget test. The floor is
applied to the virtual radius only. In particular this covers guess zero. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real
variable {T m : ℕ} {D L b : ℝ}

theorem root_sq (T m : ℕ) : fourthRoot T m ^ 2 = √m * √T := by
  rw [fourthRoot, ← Real.rpow_mul_natCast (by positivity), ← Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow]
  norm_num

theorem root_bounds (hm : 0 < m) (hcap : m ≤ T) :
    1 ≤ √m ∧ √m ≤ fourthRoot T m ∧ fourthRoot T m ≤ √T := by
  have ht := hm.trans_le hcap
  have hs : √m ≤ √T := Real.sqrt_le_sqrt (by exact_mod_cast hcap)
  have := fourthRoot_pos ht hm
  have := Real.sqrt_nonneg (m : ℝ)
  refine ⟨Real.one_le_sqrt.mpr (by exact_mod_cast hm), ?_, ?_⟩
  · nlinarith [root_sq T m]
  · nlinarith [root_sq T m]

noncomputable def logSize (x : ℝ) := 1 + Real.log (1 + x)

theorem logSize_bounds {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logSize x ∧ logSize x ≤ 2 * x := by
  unfold logSize
  constructor
  · linarith [Real.log_nonneg (show 1 ≤ 1 + x by linarith)]
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

/-- A normalized instance. The two budget inequalities are used separately
for the total lag and the maximum lag. -/
structure Units (T m : ℕ) where
  hm : 0 < m
  cap : m ≤ T
  a : ℝ
  pos : 0 < a
  floor_le : 1 ≤ a * fourthRoot T m
  upper : a ≤ fourthRoot T m
  linear : a * √m ≤ logSize (a * fourthRoot T m)
  quadratic : a ^ 2 * √m ≤ logSize (a * fourthRoot T m)

namespace Units
variable (U : Units T m)

noncomputable def J := logSize (U.a * fourthRoot T m)
noncomputable def goal := U.J / U.a * √((T : ℝ) / m)

include U in
theorem ht : 0 < T := U.hm.trans_le U.cap
theorem one_le_J : 1 ≤ U.J := (logSize_bounds U.floor_le).1
theorem J_pos : 0 < U.J := zero_lt_one.trans_le U.one_le_J

theorem a_sq : U.a ^ 2 ≤ U.J :=
  (le_mul_of_one_le_right (sq_nonneg _) (root_bounds U.hm U.cap).1).trans U.quadratic

theorem goal_ge : √T ≤ U.goal ∧ U.a * √T ≤ U.goal := by
  have hm : 0 < √m := Real.sqrt_pos.mpr (by exact_mod_cast U.hm)
  have ha := U.pos
  rw [goal, Real.sqrt_div (by positivity)]
  constructor
  · calc
      _ = U.a * √m / U.a * (√T / √m) := by field_simp
      _ ≤ _ := by gcongr; exact U.linear
  · calc
      _ = U.a ^ 2 * √m / U.a * (√T / √m) := by field_simp
      _ ≤ _ := by gcongr; exact U.quadratic

end Units

/-- Cancel the physical units in the positive-guess eligibility test. -/
theorem positive_budget (hm : 0 < m) (ht : 0 < T) (hL : 0 < L)
    (hb : Eligible D L T m b) (hp : 0 < b) :
    let a := b / (D - 2 * b)
    a * (1 + 2 * a) * √m ≤ Real.log (1 + a * fourthRoot T m) := by
  have h := hb.2.2.resolve_left hp.ne'
  rw [baseline, rate_eq ht hm hp hb.2.1.le, ← fourthRoot,
    Real.sqrt_div (by positivity)] at h
  have hd : 0 < D - 2 * b := by linarith [hb.2.1]
  have hs : 0 < √m := by positivity
  have ht' : 0 < √T := by positivity
  have he : D * √T ≤ (D - 2 * b) ^ 2 / b * (√T / √m) *
      Real.log (1 + b / (D - 2 * b) * fourthRoot T m) := by
    apply le_of_mul_le_mul_left _ hL
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < (D - 2 * b) ^ 2 / b * (√T / √m) by positivity)
  refine le_trans (le_of_eq ?_) he
  field_simp
  ring

/-- Existence with the specified virtual radius, plus both conversions
needed to return from virtual regret to the original rate. -/
theorem units_of_guess (hm : 0 < m) (hc : m ≤ T) (hL : 0 < L)
    (hb : Eligible D L T m b) :
    ∃ U : Units T m, U.a = max (b / (D - 2 * b)) (1 / fourthRoot T m) ∧
      (D - 2 * b) * (U.J / U.a) ≤ 3 * penalty D (fourthRoot T m) b ∧
      T * (U.a - b / (D - 2 * b)) ≤ U.goal := by
  let z := fourthRoot T m
  let c := b / (D - 2 * b)
  have ht := hm.trans_le hc
  have hz : 0 < z := fourthRoot_pos ht hm
  obtain ⟨hs,hmz,_⟩ := root_bounds hm hc
  have hz1 : 1 ≤ z := hs.trans hmz
  have hd : 0 < D - 2 * b := by linarith [hb.2.1]
  have h0 := hb.1
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hm' : 0 < √m := by positivity
  rcases le_total c (1 / z) with h | h
  · have hf : 1 / z * z = 1 := div_mul_cancel₀ _ hz.ne'
    have h1 : 1 / z ≤ 1 := (div_le_one hz).mpr hz1
    have hu : 1 / z * √m ≤ 1 := by exact (mul_le_mul_of_nonneg_left hmz (by positivity)).trans hf.le
    have hj : 1 ≤ logSize (1 / z * z) := (logSize_bounds hf.ge).1
    let U : Units T m := ⟨hm,hc,1 / z,by positivity,hf.ge,h1.trans hz1,hu.trans hj,
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) h1 (by decide : 2 ≠ 0))
        (Real.sqrt_nonneg _)).trans (hu.trans hj)⟩
    refine ⟨U, (max_eq_right h).symm, ?_, ?_⟩
    · have hcz : c * z ≤ 1 := (le_div_iff₀ hz).mp h
      have hl := (logRatio_bounds (show 0 ≤ c * z by positivity)).1
      have hlow : 2 / 3 ≤ logRatio (c * z) :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)).trans hl
      have hj' : U.J ≤ 2 := (logSize_bounds hf.ge).2.trans (by rw [hf, mul_one])
      change (D - 2 * b) * (U.J / (1 / z)) ≤ 3 * ((D - 2 * b) * z * logRatio (c * z))
      rw [one_div, div_inv_eq_mul]
      calc
        _ ≤ (D - 2 * b) * (2 * z) := by gcongr
        _ = 3 * ((D - 2 * b) * z * (2 / 3)) := by ring
        _ ≤ _ := by gcongr
    · change T * (1 / z - c) ≤ U.J / (1 / z) * √((T : ℝ) / m)
      rw [one_div, div_inv_eq_mul, Real.sqrt_div (by positivity)]
      calc
        _ ≤ T * (1 / z) := by rw [one_div]; gcongr; linarith
        _ = 1 * z * (√T / √m) := by
          have he : z ^ 2 = √m * √T := root_sq T m
          field_simp
          rw [he]
          nlinarith [congrArg (fun x : ℝ => x * √m) (Real.sq_sqrt (Nat.cast_nonneg T))]
        _ ≤ _ := by gcongr; exact U.one_le_J
  · have hp : 0 < c := lt_of_lt_of_le (by positivity) h
    have hb' : 0 < b := h0.lt_of_ne (by intro he; simp [c, ← he] at hp)
    have hcz : 1 ≤ c * z := (div_le_iff₀ hz).mp h
    have hbud : c * (1 + 2 * c) * √m ≤ Real.log (1 + c * z) :=
      positive_budget hm ht hL hb hb'
    have hlog : Real.log (1 + c * z) ≤ c * z := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + c * z by positivity)]
    have hup : c ≤ z := by
      apply le_of_mul_le_mul_left _ hp
      refine le_trans ?_ (hbud.trans hlog)
      exact (show c * c ≤ c * (1 + 2 * c) by gcongr; linarith).trans
        (le_mul_of_one_le_right (by positivity) hs)
    have h₁ : c * √m ≤ logSize (c * z) := by
      unfold logSize
      nlinarith [mul_nonneg (sq_nonneg c) hm'.le]
    have h₂ : c ^ 2 * √m ≤ logSize (c * z) := by
      unfold logSize
      nlinarith [mul_nonneg (sq_nonneg c) hm'.le, mul_pos hp hm']
    let U : Units T m := ⟨hm,hc,c,hp,hcz,hup,h₁,h₂⟩
    refine ⟨U, (max_eq_left h).symm, ?_, ?_⟩
    · have hl := Real.le_log_one_add_of_nonneg (show 0 ≤ c * z by positivity)
      have hl' : 1 / 2 ≤ Real.log (1 + c * z) := by
        apply le_trans _ hl
        rw [le_div_iff₀ (by positivity)]
        linarith
      change (D - 2 * b) * (logSize (c * z) / c) ≤ 3 * ((D - 2 * b) * z * logRatio (c * z))
      rw [logSize, logRatio, ite_eq_right (by positivity : c * z ≠ 0)]
      field_simp
      linarith
    · change T * (c - c) ≤ _
      rw [sub_self, mul_zero]
      exact (Real.sqrt_nonneg _).trans U.goal_ge.1

end Lemmata.RollingBallRegret.Unknown
