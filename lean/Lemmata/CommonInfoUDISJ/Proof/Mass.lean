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

/-- The mass of two families, plus the probabilities of the row sets outside the first and of
the column sets outside the second, is at least one. -/
theorem one_le_udisjMass_add (𝒜 ℬ : Finset (Finset α)) :
    1 ≤ udisjMass 𝒜 ℬ + ∑ a ∈ 𝒜ᶜ, setWeight a + ∑ b ∈ ℬᶜ, setWeight b := by
  obtain ⟨w, hw⟩ : ∃ w : Finset α → Finset α → ℝ, w = fun a b =>
      if Disjoint a b then (1 / 2 : ℝ) ^ (Fintype.card α + a.card + b.card) else 0 := ⟨_, rfl⟩
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => by
    rw [hw]
    simp only
    split_ifs
    · positivity
    · exact le_rfl
  have h1 : (1 : ℝ) = ∑ a, ∑ b, w a b := by
    rw [← udisjMass_univ (α := α), hw, udisjMass]
  have h2 : ∑ a, ∑ b, w a b = ∑ a ∈ 𝒜, ∑ b, w a b + ∑ a ∈ 𝒜ᶜ, ∑ b, w a b :=
    (Finset.sum_add_sum_compl 𝒜 _).symm
  have h3 : ∑ a ∈ 𝒜ᶜ, ∑ b, w a b = ∑ a ∈ 𝒜ᶜ, setWeight a :=
    Finset.sum_congr rfl fun a _ => by
      rw [hw]
      exact sum_pair_weight_right a
  have h4 : ∑ a ∈ 𝒜, ∑ b, w a b = udisjMass 𝒜 ℬ + ∑ a ∈ 𝒜, ∑ b ∈ ℬᶜ, w a b := by
    rw [udisjMass, ← Finset.sum_add_distrib, hw]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl ℬ _).symm
  have h5 : ∑ a ∈ 𝒜, ∑ b ∈ ℬᶜ, w a b ≤ ∑ b ∈ ℬᶜ, setWeight b := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have h6 : ∑ a ∈ 𝒜, w a b ≤ ∑ a, w a b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hw0 a b
    have h7 : ∑ a, w a b = setWeight b := by
      rw [hw]
      exact sum_pair_weight_left b
    rw [← h7]
    exact h6
  linarith

/-- The probabilities of the sets outside a family, when at most a `δ`-fraction of the sets of
every size is missing. -/
theorem sum_setWeight_compl_le (𝒜 : Finset (Finset α)) (δ : ℝ)
    (h : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δ * (Fintype.card α).choose k) :
    ∑ a ∈ 𝒜ᶜ, setWeight a ≤ δ := by
  obtain ⟨sw, hsw⟩ : ∃ sw : ℕ → ℝ, sw = fun k =>
      (1 / 2 : ℝ) ^ (Fintype.card α + k) * (3 / 2) ^ (Fintype.card α - k) := ⟨_, rfl⟩
  have hsw0 : ∀ k, 0 ≤ sw k := fun k => by
    rw [hsw]
    positivity
  have e1 : ∀ 𝒮 : Finset (Finset α), ∑ a ∈ 𝒮, setWeight a =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        ((𝒮.filter fun s => s.card = k).card : ℝ) * sw k := by
    intro 𝒮
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (Fintype.card α + 1))
      (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ a)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ a ∈ 𝒮.filter (fun s => s.card = k), setWeight a = sw k := fun a ha => by
      rw [setWeight, (Finset.mem_filter.mp ha).2, hsw]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  have h2 := e1 Finset.univ
  rw [sum_setWeight] at h2
  have hc : ∀ k, (((Finset.univ : Finset (Finset α)).filter fun s => s.card = k).card : ℝ) =
      (Fintype.card α).choose k := by
    intro k
    rw [Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ]
  have hf : ∀ k, (𝒜ᶜ.filter fun s => s.card = k) =
      Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k := by
    intro k
    ext s
    simp
  rw [e1 𝒜ᶜ]
  calc ∑ k ∈ Finset.range (Fintype.card α + 1),
        ((𝒜ᶜ.filter fun s => s.card = k).card : ℝ) * sw k ≤
        ∑ k ∈ Finset.range (Fintype.card α + 1),
          δ * ((Fintype.card α).choose k * sw k) :=
        Finset.sum_le_sum fun k _ => by
          rw [hf k, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h k) (hsw0 k)
    _ = δ * 1 := by
        rw [← Finset.mul_sum, h2]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [hc k]
    _ = δ := mul_one δ

/-- **The mass after a homogeneous removal.** If at most a `δr`-fraction of the row sets of
every size and at most a `δc`-fraction of the column sets of every size are missing, the mass is
at least `1 - δr - δc`. -/
theorem udisjMass_ge_of_homogeneous (𝒜 ℬ : Finset (Finset α)) (δr δc : ℝ)
    (hr : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ 𝒜 ∧ s.card = k).card : ℝ) ≤
      δr * (Fintype.card α).choose k)
    (hc : ∀ k, ((Finset.univ.filter fun s : Finset α => s ∉ ℬ ∧ s.card = k).card : ℝ) ≤
      δc * (Fintype.card α).choose k) :
    1 - δr - δc ≤ udisjMass 𝒜 ℬ := by
  have h1 := one_le_udisjMass_add 𝒜 ℬ
  have h2 := sum_setWeight_compl_le 𝒜 δr hr
  have h3 := sum_setWeight_compl_le ℬ δc hc
  linarith

end Lemmata.CommonInfoUDISJ
