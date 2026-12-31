module

public import Lemmata.RollingBallRegret.Unknown.Edits
public import Mathlib.Tactic

/-! Estimates for replacing formal axes by almost orthogonal vectors.
Only the axes actually occurring in the sum need to be controlled. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical Real LowerUnits
open scoped RealInnerProductSpace
variable {ι : Type} {n N T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

theorem l1_sq (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i) ^ 2 ≤ s.card * ∑ i ∈ s, w i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w

theorem read_error {s : Finset ι} {w : ι → ℝ} {u : ι → Space n} {v : Space n}
    (r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, |⟪v, u i⟫ - r i| ≤ η) :
    |⟪v, ∑ i ∈ s, w i • u i⟫ - ∑ i ∈ s, w i * r i| ≤ η * ∑ i ∈ s, w i := by
  rw [inner_sum, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [real_inner_smul_right, ← mul_sub, abs_mul, abs_of_nonneg (hw i hi), mul_comm]
  exact mul_le_mul_of_nonneg_right (h i hi) (hw i hi)

theorem norm_sq_bound {s : Finset ι} {w : ι → ℝ} {u : ι → Space n}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hη : 0 ≤ η)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪u i, u j⟫| ≤ η) :
    ‖∑ i ∈ s, w i • u i‖ ^ 2 ≤ (∑ i ∈ s, w i ^ 2) + η * (∑ i ∈ s, w i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, sq (∑ i ∈ s, w i), ← mul_assoc, mul_comm _ (∑ i ∈ s, w i),
    sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have he := read_error (s := s) (w := w) (u := u) (v := u i) (η := η)
    (fun j => if j = i then 1 else 0) hw (by
      intro j hj
      by_cases hj' : j = i
      · subst j; simpa [hu i hi] using hη
      simpa [hj'] using h i hi j hj (Ne.symm hj'))
  simp [hi] at he
  rw [real_inner_smul_left, sq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp he).2]) (hw i hi)

theorem norm_bound {s : Finset ι} {w : ι → ℝ} {u : ι → Space n}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hη : 0 ≤ η)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪u i, u j⟫| ≤ η)
    (hs : η * s.card ≤ 1) :
    ‖∑ i ∈ s, w i • u i‖ ^ 2 ≤ 2 * ∑ i ∈ s, w i ^ 2 := by
  apply (norm_sq_bound hw hη hu h).trans
  have hh := mul_le_mul_of_nonneg_right hs (sum_nonneg (s := s) fun i _ => sq_nonneg (w i))
  linarith only [hh, mul_le_mul_of_nonneg_left (l1_sq s w) hη]

structure Accuracy (U : LowerUnits T m C) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η * (8192 * (slots T m : ℝ)) ≤ 1
  strict : 6 * U.A * η < τ T m ^ 2

namespace Accuracy
variable (hη : Accuracy U η)
include hη

theorem support (hk : N ≤ 4096 * slots T m) : η * N ≤ 1 := by
  apply le_trans _ hη.small
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show N ≤ 8192 * slots T m by omega)) hη.nonneg

theorem error {s : Finset ι} {w : ι → ℝ} (hc : s.card ≤ 4096 * slots T m)
    (hw : ∑ i ∈ s, w i ^ 2 ≤ 1) : η * (∑ i ∈ s, w i) ≤ τ T m / 2 := by
  have hn := slots_pos U.ht U.hm
  have he : (∑ i ∈ s, w i) ^ 2 ≤ 4096 * (slots T m : ℝ) :=
    (l1_sq s w).trans ((mul_le_of_le_one_right (by positivity) hw).trans (by exact_mod_cast hc))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by have := step_pos U; positivity)
  rw [div_pow, step_sq, mul_pow]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg η)).trans
  have h := pow_le_pow_left₀ (mul_nonneg hη.nonneg (by positivity)) hη.small 2
  field_simp
  linarith

end Accuracy
end Lemmata.RollingBallRegret.Unknown.Tree
