module

public import Lemmata.ExtendedFormulations.Defs.SelfScaled
public import Lemmata.ExtendedFormulations.Proof.Cover
public import Lemmata.ExtendedFormulations.Proof.Sandwich
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

/-!
# The self-scaled bound

A dominated decomposition bounds the self-scaled bound from above, and a lower bound on the
weights of all dominated decompositions bounds it from below. A nonnegative factorization is a
dominated decomposition with unit weights, so the self-scaled bound is at most the nonnegative
rank. A term of a dominated decomposition is supported on a rectangle on which the matrix is
positive, and at a positive entry the terms that do not vanish carry total weight at least one;
this gives the weighted bound. With the lower bound from a slack matrix, the self-scaled bound
and the rectangle covering number of a slack matrix are at most the extension complexity.
-/

namespace Lemmata.ExtendedFormulations

open scoped ENNReal

variable {I J : Type*}

namespace Proof

theorem selfScaledBound_le {κ : Type*} [Fintype κ] (M : Matrix I J ℝ) (w : κ → ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (h : IsDominatedDecomposition M w T U) :
    selfScaledBound M ≤ ENNReal.ofReal (∑ k, w k) := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hd : IsDominatedDecomposition M (fun k => w (e k))
      (fun i k => T i (e k)) (fun k j => U (e k) j) := by
    refine ⟨fun k => h.1 _, fun i k => h.2.1 i _, fun k j => h.2.2.1 _ j,
      fun i j k => h.2.2.2.1 i j _, ?_⟩
    intro i j
    rw [e.sum_comp (fun k => w k * (T i k * U k j))]
    exact h.2.2.2.2 i j
  calc
    selfScaledBound M ≤ ENNReal.ofReal (∑ k, w (e k)) := by
      unfold selfScaledBound
      exact iInf_le_of_le (Fintype.card κ) <|
        iInf_le_of_le (fun k => w (e k)) <|
        iInf_le_of_le (fun i k => T i (e k)) <|
        iInf_le_of_le (fun k j => U (e k) j) <| iInf_le _ hd
    _ = ENNReal.ofReal (∑ k, w k) := by rw [e.sum_comp w]

theorem le_selfScaledBound (M : Matrix I J ℝ) (b : ℝ)
    (h : ∀ (r : ℕ) (w : Fin r → ℝ) (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ),
      IsDominatedDecomposition M w T U → b ≤ ∑ k, w k) :
    ENNReal.ofReal b ≤ selfScaledBound M := by
  unfold selfScaledBound
  refine le_iInf fun r => le_iInf fun w => le_iInf fun T => le_iInf fun U => le_iInf fun hd => ?_
  exact ENNReal.ofReal_le_ofReal (h r w T U hd)

theorem selfScaledBound_le_nonnegRank (M : Matrix I J ℝ) :
    selfScaledBound M ≤ (nonnegRank M : ℝ≥0∞) := by
  classical
  induction hr : nonnegRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨T, U, hT, hU, hM⟩ := nonnegRank_le_iff.mp hr.le
    have hd : IsDominatedDecomposition M (fun _ : Fin r => 1) T U := by
      refine ⟨fun _ => zero_le_one, hT, hU, ?_, ?_⟩
      · intro i j k
        rw [hM i j]
        exact Finset.single_le_sum (fun k' _ => mul_nonneg (hT i k') (hU k' j))
          (Finset.mem_univ k)
      · intro i j
        simpa only [one_mul] using hM i j
    simpa using selfScaledBound_le M (fun _ : Fin r => 1) T U hd

end Proof

/-- At a positive entry, the weights of the rank-one terms covering it sum to at least one. -/
theorem IsDominatedDecomposition.one_le_sum_indicator {κ : Type*} [Fintype κ]
    {M : Matrix I J ℝ} {w : κ → ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ}
    (h : IsDominatedDecomposition M w T U) {i : I} {j : J} (hij : 0 < M i j) :
    1 ≤ ∑ k, {k | 0 < T i k ∧ 0 < U k j}.indicator w k := by
  classical
  have hle : M i j ≤ (∑ k, {k | 0 < T i k ∧ 0 < U k j}.indicator w k) * M i j := by
    calc
      M i j = ∑ k, w k * (T i k * U k j) := h.2.2.2.2 i j
      _ ≤ ∑ k, {k | 0 < T i k ∧ 0 < U k j}.indicator w k * M i j := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k ∈ {k | 0 < T i k ∧ 0 < U k j}
        · rw [Set.indicator_of_mem hk]
          exact mul_le_mul_of_nonneg_left (h.2.2.2.1 i j k) (h.1 k)
        · have hz : T i k * U k j = 0 := by
            by_contra hz
            exact hk ⟨lt_of_le_of_ne (h.2.1 i k) (Ne.symm (left_ne_zero_of_mul hz)),
              lt_of_le_of_ne (h.2.2.1 k j) (Ne.symm (right_ne_zero_of_mul hz))⟩
          rw [Set.indicator_of_notMem hk, hz, mul_zero, zero_mul]
      _ = (∑ k, {k | 0 < T i k ∧ 0 < U k j}.indicator w k) * M i j :=
        (Finset.sum_mul _ _ _).symm
  exact (mul_le_mul_iff_left₀ hij).mp (by simpa only [one_mul] using hle)

/-- Light positive rectangles bound the total weight against any dominated decomposition. -/
theorem IsDominatedDecomposition.weighted_sum_le {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (M : Matrix I J ℝ) (row : Ω → I) (col : Ω → J) (w : Ω → ℝ) (c : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hpos : ∀ x, 0 < M (row x) (col x))
    (hrect : ∀ (A : Set I) (B : Set J), (∀ i ∈ A, ∀ j ∈ B, 0 < M i j) →
      ∑ x, {x | row x ∈ A ∧ col x ∈ B}.indicator w x ≤ c)
    {a : κ → ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ}
    (hd : IsDominatedDecomposition M a T U) :
    ∑ x, w x ≤ c * ∑ k, a k := by
  classical
  have hb : ∀ k, ∑ x, {x | 0 < T (row x) k ∧ 0 < U k (col x)}.indicator w x ≤ c := by
    intro k
    exact hrect {i | 0 < T i k} {j | 0 < U k j}
      (fun i hi j hj => (mul_pos hi hj).trans_le (hd.2.2.2.1 i j k))
  calc
    ∑ x, w x ≤ ∑ x, w x * ∑ k,
        {k | 0 < T (row x) k ∧ 0 < U k (col x)}.indicator a k := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hd.one_le_sum_indicator (hpos x)) (hw x)
    _ = ∑ x, ∑ k, a k * {x | 0 < T (row x) k ∧ 0 < U k (col x)}.indicator w x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : 0 < T (row x) k ∧ 0 < U k (col x) <;>
        simp [Set.indicator, hp, mul_comm]
    _ = ∑ k, ∑ x, a k * {x | 0 < T (row x) k ∧ 0 < U k (col x)}.indicator w x :=
      Finset.sum_comm
    _ = ∑ k, a k * ∑ x, {x | 0 < T (row x) k ∧ 0 < U k (col x)}.indicator w x := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ k, a k * c :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (hd.1 k)
    _ = c * ∑ k, a k := by rw [← Finset.sum_mul, mul_comm]

namespace Proof

theorem weighted_le_selfScaledBound {Ω : Type*} [Fintype Ω] (M : Matrix I J ℝ) (row : Ω → I)
    (col : Ω → J) (w : Ω → ℝ) (c : ℝ) (hw : ∀ x, 0 ≤ w x) (hpos : ∀ x, 0 < M (row x) (col x))
    (hrect : ∀ (A : Set I) (B : Set J), (∀ i ∈ A, ∀ j ∈ B, 0 < M i j) →
      ∑ x, {x | row x ∈ A ∧ col x ∈ B}.indicator w x ≤ c) :
    ENNReal.ofReal (∑ x, w x) ≤ ENNReal.ofReal c * selfScaledBound M := by
  classical
  by_cases hc : c ≤ 0
  · have hw0 : ∀ x, w x = 0 := by
      intro x
      have hr := hrect {row x} {col x} (by
        simpa only [Set.mem_singleton_iff, forall_eq] using hpos x)
      have hx : w x ≤ ∑ y,
          {y | row y ∈ ({row x} : Set I) ∧ col y ∈ ({col x} : Set J)}.indicator w y := by
        calc
          w x = {y | row y ∈ ({row x} : Set I) ∧ col y ∈ ({col x} : Set J)}.indicator w x := by
            simp
          _ ≤ ∑ y,
              {y | row y ∈ ({row x} : Set I) ∧ col y ∈ ({col x} : Set J)}.indicator w y :=
            Finset.single_le_sum (fun y _ => Set.indicator_nonneg (fun z _ => hw z) y)
              (Finset.mem_univ x)
      exact le_antisymm (hx.trans (hr.trans hc)) (hw x)
    simp [hw0]
  · have hcpos : 0 < c := lt_of_not_ge hc
    have hl : ENNReal.ofReal ((∑ x, w x) / c) ≤ selfScaledBound M := by
      apply le_selfScaledBound
      intro r a T U hd
      apply (div_le_iff₀ hcpos).2
      simpa only [mul_comm] using hd.weighted_sum_le M row col w c hw hpos hrect
    calc
      ENNReal.ofReal (∑ x, w x) =
          ENNReal.ofReal c * ENNReal.ofReal ((∑ x, w x) / c) := by
        rw [← ENNReal.ofReal_mul hcpos.le, mul_div_cancel₀ _ hcpos.ne']
      _ ≤ ENNReal.ofReal c * selfScaledBound M := mul_le_mul_of_nonneg_left hl zero_le

theorem selfScaledBound_slack_le_xc {E ι K : Type*} [AddCommGroup E] [Module ℝ E] [Finite K]
    (h : ι → E →ᵃ[ℝ] ℝ) (v : K → E) (hh : ∀ i j, 0 ≤ h i (v j)) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    selfScaledBound (slackMatrix h v) ≤ (xc (convexHull ℝ (Set.range v)) : ℝ≥0∞) := by
  exact (selfScaledBound_le_nonnegRank (slackMatrix h v)).trans
    (ENat.toENNReal_le.mpr (Proof.nonnegRank_slackMatrix_le_xc h v hh hne))

theorem rectangleCover_slack_le_xc {E ι K : Type*} [AddCommGroup E] [Module ℝ E] [Finite K]
    (h : ι → E →ᵃ[ℝ] ℝ) (v : K → E) (hh : ∀ i j, 0 ≤ h i (v j)) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    rectangleCoverNumber (support (slackMatrix h v)) ≤ xc (convexHull ℝ (Set.range v)) := by
  exact (Proof.rectangleCoverNumber_le_nonnegRank (slackMatrix h v)).trans (Proof.nonnegRank_slackMatrix_le_xc h v hh hne)

end Proof

end Lemmata.ExtendedFormulations
