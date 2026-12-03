module

public import Lemmata.CommonInfoUDISJ.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# The mass of families of sets under the condition of unique disjointness

Under the condition of unique disjointness, a disjoint pair of a row set `a` and a column set `b`
has the probability `2^(-(n + |a| + |b|))`. The row set `a` has the probability
`3^(n - |a|) / 4^n`, and so has the column set. The mass of two families is at least one minus
the probabilities of the row sets outside the first family and of the column sets outside the
second.
-/

namespace Lemmata.CommonInfoUDISJ

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probability of a row set, or of a column set, under the condition of unique
disjointness: `3^(n - |a|) / 4^n`. -/
noncomputable def setWeight (a : Finset α) : ℝ :=
  (1 / 2 : ℝ) ^ (Fintype.card α + a.card) * (3 / 2) ^ (Fintype.card α - a.card)

omit [DecidableEq α] in
theorem setWeight_nonneg (a : Finset α) : 0 ≤ setWeight a := by
  unfold setWeight
  positivity

/-- The sum of `x^|b|` over the sets `b` that are disjoint from `a`. -/
theorem sum_disjoint_pow (a : Finset α) (x : ℝ) :
    ∑ b : Finset α, (if Disjoint a b then x ^ b.card else 0) =
      (x + 1) ^ (Fintype.card α - a.card) := by
  have e : (Finset.univ.filter fun b : Finset α => Disjoint a b) = aᶜ.powerset := by
    ext b
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_compl_iff_disjoint_left]
    simp
  rw [← Finset.sum_filter, e, ← Finset.card_compl, ← Finset.sum_pow_mul_eq_add_pow]
  exact Finset.sum_congr rfl fun b _ => by rw [one_pow, mul_one]

/-- The probabilities of the pairs with a given row set add up to the probability of the row
set. -/
theorem sum_pair_weight_right (a : Finset α) :
    ∑ b : Finset α, (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card)
      else 0) = setWeight a := by
  have e : ∀ b : Finset α, (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card)
      else 0) = (1 / 2 : ℝ) ^ (Fintype.card α + a.card) *
        (if Disjoint a b then (1 / 2 : ℝ) ^ b.card else 0) := fun b => by
    split_ifs
    · rw [pow_add]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, sum_disjoint_pow, setWeight]
  norm_num

/-- The probabilities of the pairs with a given column set add up to the probability of the
column set. -/
theorem sum_pair_weight_left (b : Finset α) :
    ∑ a : Finset α, (if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card)
      else 0) = setWeight b := by
  rw [← sum_pair_weight_right b]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Disjoint a b
  · rw [ite_eq_left h, ite_eq_left h.symm]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- The probabilities of all sets add up to one. -/
theorem sum_setWeight : ∑ a : Finset α, setWeight a = 1 := by
  have h := sum_disjoint_pow (∅ : Finset α) (1 / 3 : ℝ)
  simp only [Finset.disjoint_empty_left, ite_true, Finset.card_empty, Nat.sub_zero] at h
  have e : ∀ a : Finset α, setWeight a = (3 / 4 : ℝ) ^ Fintype.card α * (1 / 3) ^ a.card := by
    intro a
    have hle : a.card ≤ Fintype.card α := Finset.card_le_univ a
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = a.card + m := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    unfold setWeight
    rw [hm, Nat.add_sub_cancel_left, pow_add, pow_add, pow_add]
    have h2 : (3 / 4 : ℝ) ^ m = (1 / 2) ^ m * (3 / 2) ^ m := by
      rw [← mul_pow]
      norm_num
    have h3 : (3 / 4 : ℝ) ^ a.card * (1 / 3) ^ a.card = (1 / 2) ^ a.card * (1 / 2) ^ a.card := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ a.card * (1 / 2) ^ m * (1 / 2) ^ a.card * (3 / 2) ^ m =
          (1 / 2 : ℝ) ^ a.card * (1 / 2) ^ a.card * ((1 / 2) ^ m * (3 / 2) ^ m) := by ring
      _ = (3 / 4 : ℝ) ^ a.card * (3 / 4) ^ m * (1 / 3) ^ a.card := by rw [← h3, ← h2]; ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, h, ← mul_pow]
  norm_num

/-- The mass of all row sets and all column sets is one. -/
theorem udisjMass_univ : udisjMass (Finset.univ : Finset (Finset α)) Finset.univ = 1 := by
  rw [udisjMass, Finset.sum_congr rfl fun a _ => sum_pair_weight_right a, sum_setWeight]

end Lemmata.CommonInfoUDISJ
