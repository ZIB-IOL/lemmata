module

public import Lemmata.RollingBallRegret.Unknown.Balance
public import Mathlib.Tactic

/-! Initial, inherited and newly created charges along a concrete path. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Refresh Finset
variable {n m T : ℕ} {U : Units T m} {G : Grid U} (A : ListRule G n)

noncomputable def previous (G : Grid U) : ℕ → ℝ
  | 0 => G.coeff 0 / 2
  | i+1 => G.coeff i

theorem coeff_pos (G : Grid U) (i : ℕ) : 0 < G.coeff i := by
  have := G.calls_pos i
  have := U.pos
  unfold Grid.coeff
  positivity

theorem previous_bounds (G : Grid U) (i : ℕ) :
    G.coeff i / 2 ≤ previous G i ∧ previous G i ≤ G.coeff i := by
  cases i with
  | zero => rw [previous]; exact ⟨le_rfl,by linarith [coeff_pos G 0]⟩
  | succ i => exact G.coeff_bounds i

noncomputable def old (G : Grid U) (i : ℕ) (r : Row n) (j : ℕ) :=
  charge (G.weight i) (previous G i) (r.2.1.2.2 j)

noncomputable def fresh (i : ℕ) (r : Row n) (k : ℕ) :=
  charge (G.weight i) (G.coeff i) (A.core r.1 (A.result i r k).1)

noncomputable def charges (i : ℕ) (r : Row n) (k : ℕ) :=
  (∑ j ∈ range (G.calls i), old G i r j) - (∑ j ∈ range (2*k), old G i r j) +
    ∑ j ∈ range k, A.fresh i r j

noncomputable def energy (X : Inputs G n) (i k : ℕ) :=
  let r := A.row X i
  ‖ListRule.target G i r k - A.progress i r k‖ + A.charges i r k

theorem charges_step (i : ℕ) (r : Row n) (k : ℕ) :
    A.charges i r (k+1) =
      A.charges i r k - old G i r (2*k) - old G i r (2*k+1) + A.fresh i r k := by
  unfold charges
  rw [Nat.mul_succ, sum_range_succ _ (2*k+1), sum_range_succ _ (2*k), sum_range_succ _ k]
  ring

theorem charges_bound (i : ℕ) (r : Row n) (k : ℕ) (hk : k ≤ G.pairs i) :
    A.charges i r k ≤ mass i * G.coeff i := by
  let c := G.weight i * G.coeff i
  have hpos := G.weight_pos i
  have hl := coeff_pos G i
  have hc : 0 ≤ c := mul_nonneg hpos.le hl.le
  have ho (j : ℕ) : old G i r j ≤ c := by
    obtain ⟨ha,hb⟩ := previous_bounds G i
    have hp : 0 ≤ previous G i := by linarith
    unfold old charge c
    exact (mul_le_of_le_one_right (mul_nonneg hpos.le hp)
      (sub_le_self _ (sq_nonneg _))).trans (mul_le_mul_of_nonneg_left hb hpos.le)
  have hn (j : ℕ) : A.fresh i r j ≤ c :=
    mul_le_of_le_one_right hc (sub_le_self _ (sq_nonneg _))
  have hle : 2*k ≤ G.calls i := by unfold Grid.calls; omega
  rw [charges, ← sum_Ico_eq_sub _ hle]
  apply (add_le_add (sum_le_sum (fun j _ => ho j)) (sum_le_sum (fun j _ => hn j))).trans
  rw [sum_const, sum_const, Nat.card_Ico, card_range, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hle, Grid.calls]
  push_cast
  have he : (2 * G.pairs i : ℝ) * c = mass i * G.coeff i := by
    unfold c
    linarith only [congrArg (· * G.coeff i) (G.pair_mass i)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]

theorem charges_end (i : ℕ) (r : Row n) :
    A.charges i r (G.pairs i) = ∑ j ∈ range (G.pairs i), A.fresh i r j := by
  simp [charges, Grid.calls]

theorem charges_next (X : Inputs G n) (i : ℕ) :
    A.charges (i+1) (A.row X (i+1)) 0 = A.charges i (A.row X i) (G.pairs i) := by
  rw [A.charges_end]
  let f := fun j => G.coeff i * (1 - ‖A.core X.1 (A.result i (A.row X i) j).1‖ ^ 2)
  have h := split_sum G i f
  simp only [smul_eq_mul, mul_sum, f, ← mul_assoc] at h
  simp only [charges, mul_zero, range_zero, sum_empty, sub_zero, add_zero, old, fresh, charge]
  exact h

theorem energy_next (X : Inputs G n) (i : ℕ) :
    A.energy X (i+1) 0 = A.energy X i (G.pairs i) := by
  simp only [energy, A.charges_next, target_end]
  rw [ListRule.target, Nat.cast_zero, zero_smul, add_zero, progress]
  rfl

theorem initial (X : Inputs G n) (h : ‖X.2.1‖ ≤ U.a / 2) :
    A.energy X 0 0 ≤ U.a / 2 + G.coeff 0 / 2 := by
  have hw : (G.calls 0 : ℝ) * G.weight 0 = 1 := by
    have hn : (G.calls 0 : ℝ) ≠ 0 := by exact_mod_cast (G.calls_pos 0).ne'
    rw [weight, mul_div_cancel₀ _ hn]
    simp [mass]
  simp only [energy, ListRule.target, progress, charges, old, row, source, charge, previous,
    Nat.cast_zero, zero_smul, add_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_one, sum_const, card_range, nsmul_eq_mul, mul_zero, range_zero, sum_empty, card_empty]
  rw [← mul_assoc, hw, one_mul]
  exact add_le_add_left h _

end Lemmata.RollingBallRegret.Unknown.ListRule
