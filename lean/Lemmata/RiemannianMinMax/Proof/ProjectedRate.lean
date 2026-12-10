module

public import Lemmata.RiemannianMinMax.Proof.Projected

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian

theorem prgd_run_rate : PRGDRate := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g η L μ R hX hη hηL hμ hs hc p hp x z N hrun hR₀ hR q
  have hq : 0 ≤ q := sub_nonneg.mpr (prgdFraction_mem (κ := κmin) hη.le hμ hR₀).2
  have hstep (k : ℕ) (hk : k < N) : f (x (k + 1)) - f p ≤ q * (f (x k) - f p) :=
    projected_step_contract hU hL hκ hX hη hηL hμ hs hc (hrun.mem hk.le) hp (hrun.2 k hk) (hR k hk)
  constructor
  · intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn' := Nat.lt_of_succ_le hn
      have h := (hstep n hn').trans (mul_le_mul_of_nonneg_left (ih hn'.le) hq)
      simpa only [pow_succ', mul_assoc] using h
  · intro n
    induction n with
    | zero =>
      intro hn
      simpa only [pow_zero, one_mul] using
        projected_step_gap hU hL hκ hX hη hηL hμ hs hc hrun.1 hp (hrun.2 0 hn) (hR 0 hn)
    | succ n ih =>
      intro hn
      have h := (hstep (n + 1) hn).trans (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hn)) hq)
      simpa only [pow_succ', mul_assoc] using h

private theorem prgd_factor_pow_le_exp {κ η μ R : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (n : ℕ) : (1 - prgdFraction κ R η μ) ^ n ≤ Real.exp (-(η * μ / zeta κ R) * n) := by
  let c := η * μ / zeta κ R
  have hq : 1 - prgdFraction κ R η μ ≤ Real.exp (-c) := by
    change 1 - min 1 c ≤ Real.exp (-c)
    by_cases h : c ≤ 1
    · rw [min_eq_right h, sub_eq_neg_add]
      exact Real.add_one_le_exp _
    · rw [min_eq_left (le_of_not_ge h), sub_self]
      exact (Real.exp_pos _).le
  have he := pow_le_pow_left₀ (sub_nonneg.mpr (prgdFraction_mem (κ := κ) hη hμ hR).2) hq n
  rwa [← Real.exp_nat_mul, mul_comm] at he

private theorem mul_exp_neg_le_of_log_le {A ε t : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (ht : Real.log (A / ε) ≤ t) : A * Real.exp (-t) ≤ ε := by
  rcases hA.eq_or_lt with hA | hA
  · simp [← hA, hε.le]
  · have h := (Real.log_le_iff_le_exp (div_pos hA hε)).mp ht
    rw [div_le_iff₀ hε] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using h

theorem prgd_run_accuracy : PRGDAccuracy := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X f g η L μ R hX hη hηL hμ hs hc p hp x z N hrun hR₀ hR
    hmin ε hε hbudget
  let q := 1 - prgdFraction κmin R η μ
  let c := η * μ / zeta κmin R
  have hq (n : ℕ) : q ^ n ≤ Real.exp (-c * n) := prgd_factor_pow_le_exp hη.le hμ hR₀ n
  have h := prgd_run_rate hU hL hκ hX hη hηL hμ hs hc hp hrun hR₀ hR
  rcases hbudget with hbudget | ⟨hN, hbudget⟩
  · have hA := sub_nonneg.mpr hmin
    calc
      f (x N) - f p ≤ q ^ N * (f (x 0) - f p) := h.1 N le_rfl
      _ ≤ Real.exp (-c * N) * (f (x 0) - f p) := mul_le_mul_of_nonneg_right (hq N) hA
      _ ≤ ε := by
        rw [show -c * (N : ℝ) = -(c * N) by ring, mul_comm]
        exact mul_exp_neg_le_of_log_le hA hε hbudget
  · have hn := Nat.sub_lt hN Nat.zero_lt_one
    have he := Nat.sub_add_cancel hN
    let A := zeta κmin R / (2 * η) * dist (x 0) p ^ 2
    have hA : 0 ≤ A := mul_nonneg (div_nonneg (zeta_pos _ hR₀).le (by positivity)) (sq_nonneg _)
    calc
      f (x N) - f p ≤ q ^ (N - 1) * A := by simpa only [he] using h.2 (N - 1) hn
      _ ≤ Real.exp (-c * (N - 1 : ℕ)) * A := mul_le_mul_of_nonneg_right (hq _) hA
      _ ≤ ε := by
        rw [show -c * (N - 1 : ℕ) = -(c * (N - 1 : ℕ)) by ring, mul_comm]
        exact mul_exp_neg_le_of_log_le hA hε hbudget

end Lemmata.RiemannianMinMax.Proof
