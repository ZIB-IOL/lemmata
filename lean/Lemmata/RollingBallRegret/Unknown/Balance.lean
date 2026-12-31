module

public import Lemmata.RollingBallRegret.Unknown.ListPlay
public import Mathlib.Tactic

/-! Conservation through list splitting. The aggregate maintained by the
pair recurrence is exactly the weighted list before the bottom freeze.
These identities do not require a valid guess or even consistency. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Finset
variable {n m T : ℕ} {U : Units T m} {G : Grid U}
  {E : Type*} [AddCommGroup E]

theorem sum_pairs (f : ℕ → E) (k : ℕ) :
    ∑ j ∈ range (2*k), f j = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- Works for the core aggregate and for the sum of any inherited charge. -/
theorem split_sum [Module ℝ E] (G : Grid U) (i : ℕ) (f : ℕ → E) :
    G.weight (i+1) • ∑ j ∈ range (G.calls (i+1)), f (parentIndex G i j) =
      G.weight i • ∑ j ∈ range (G.pairs i), f j := by
  have hm : mass i = 2 * mass (i + 1) := (endpoint_mass i).symm
  by_cases h : G.calls i = G.calls (i+1)
  · have hw : G.weight i = G.weight (i+1) + G.weight (i+1) := by
      unfold weight
      rw [h,hm]
      ring
    simp only [parentIndex, ite_eq_left h]
    rw [hw, ← h, Grid.calls, sum_pairs (fun j => f (j/2))]
    simp only [show ∀ j : ℕ, 2*j/2 = j by intro j; omega,
      show ∀ j : ℕ, (2*j+1)/2 = j by intro j; omega, sum_add_distrib, smul_add, add_smul]
  · have he := (G.split i).resolve_left h
    have hw : G.weight i = G.weight (i+1) := by
      unfold weight
      rw [he,hm]
      push_cast
      ring
    have hk : G.calls (i+1) = G.pairs i := by unfold Grid.calls at *; omega
    simp only [parentIndex, ite_eq_right h]
    rw [hw,hk]

variable (A : ListRule G n)

variable (G) in
noncomputable def inbound (i : ℕ) (r : Row n) :=
  G.weight i • ∑ j ∈ range (G.calls i), r.2.1.2.2 j

noncomputable def retained (i : ℕ) (r : Row n) :=
  G.weight i • ∑ k ∈ range (G.pairs i), A.core r.1 (A.result i r k).1

noncomputable def frozen (i : ℕ) (r : Row n) :=
  G.weight i • ∑ k ∈ range (G.pairs i), (A.full r.1 (A.result i r k).2).2

theorem row_balance (i : ℕ) (r : Row n) :
    A.progress i r (G.pairs i) + inbound G i r =
      r.2.1.1 + A.retained i r + A.frozen i r := by
  have he (k : ℕ) : A.progress i r (k+1) - A.progress i r k =
      G.weight i • (A.core r.1 (A.result i r k).1 +
        (A.full r.1 (A.result i r k).2).2 - (r.2.1.2.2 (2*k) + r.2.1.2.2 (2*k+1))) := by
    rw [progress, move]
    unfold result full
    dsimp only
    rw [add_sub_cancel_left]
    congr 1
    abel
  have h := sum_range_sub (A.progress i r) (G.pairs i)
  simp_rw [he] at h
  rw [← smul_sum, sum_sub_distrib, sum_add_distrib, smul_sub, smul_add, progress] at h
  unfold inbound retained frozen
  rw [Grid.calls, sum_pairs]
  linear_combination (norm := abel) -h

theorem inherit (X : Inputs G n) (i : ℕ) :
    inbound G (i+1) (A.row X (i+1)) = A.retained i (A.row X i) := by
  change inbound G (i+1) (_, A.child i (A.row X i), _, _) = _
  exact split_sum G i (fun k => A.core X.1 (A.result i (A.row X i) k).1)

theorem accumulated (X : Inputs G n) (i : ℕ) :
    A.progress i (A.row X i) (G.pairs i) =
      A.retained i (A.row X i) + ∑ j ∈ range (i+1), A.frozen j (A.row X j) := by
  induction i with
  | zero =>
    have h := A.row_balance 0 (A.row X 0)
    have hz : inbound G 0 (A.row X 0) = 0 := by simp [inbound,row,source]
    rw [hz, add_zero, show (A.row X 0).2.1.1 = 0 from rfl, zero_add] at h
    simpa only [zero_add, sum_range_one] using h
  | succ i ih =>
    have h := A.row_balance (i+1) (A.row X (i+1))
    rw [A.inherit, show (A.row X (i+1)).2.1.1 = A.progress i (A.row X i) (G.pairs i) from rfl,
      ih] at h
    rw [sum_range_succ _ (i+1)]
    linear_combination (norm := abel) h

theorem final_balance (X : Inputs G n) :
    A.progress G.d (A.row X G.d) (G.pairs G.d) = A.unsealed X := by
  rw [A.accumulated, add_comm, unsealed, readout, Fintype.sum_sum_type, Fintype.sum_sigma]
  apply congrArg₂ (· + ·)
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    unfold frozen
    rw [← Fin.sum_univ_eq_sum_range, smul_sum]
    rfl
  · unfold retained
    rw [← Fin.sum_univ_eq_sum_range, smul_sum]
    rfl

theorem freeze_progress (X : Inputs G n) :
    ‖A.progress G.d (A.row X G.d) (G.pairs G.d) - (A.output X).2‖ ≤ U.a * mass G.d / 2 := by
  rw [A.final_balance]
  exact A.last_freeze X

end Lemmata.RollingBallRegret.Unknown.ListRule
