module

public import Lemmata.AverageCaseSTAB.Proof.Upper

@[expose] public section

/-!
# Counting graphs with a large stable set

There are `2 ^ C(m, 2)` graphs on `m` vertices, and at most `C(m, r) 2 ^ (C(m, 2) - C(r, 2))` of
them have a stable set with `r` vertices. For `n³ ≤ 2 ^ r` this is at most a fraction `1/n` of
the graphs on `n` vertices (Lemma 3.2), and for `4 n² ≤ 2 ^ s` at most a tenth of the graphs on
at most `n` vertices have stability number larger than `s`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {α : Type*}

/-- Independent sets of Mathlib and of the core. -/
theorem isIndepSet_coe_iff (G : SimpleGraph α) (I : Finset α) :
    G.IsIndepSet (I : Set α) ↔ IsIndependentSet G I := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h a ha b hb hab
    exact h ha hb (G.ne_of_adj hab) hab
  · intro h a ha b hb _ hab
    exact h a ha b hb hab

/-- The stability number is at least `r` if there is a stable set with at least `r` vertices. -/
theorem le_indepNum_iff [Finite α] (G : SimpleGraph α) (r : ℕ) :
    r ≤ G.indepNum ↔ ∃ I : Finset α, IsIndependentSet G I ∧ r ≤ I.card := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := G.exists_isNIndepSet_indepNum
    exact ⟨t, (isIndepSet_coe_iff G t).mp ht.isIndepSet, by
      rw [ht.card_eq]
      exact h⟩
  · rintro ⟨I, hI, hr⟩
    exact hr.trans ((isIndepSet_coe_iff G I).mpr hI).card_le_indepNum

variable [Fintype α] [DecidableEq α]

/-- For the edge probability `1/2` all graphs have the same weight. -/
theorem graphWeight_half (G : SimpleGraph α) :
    graphWeight (1 / 2 : ℝ) G = (1 / 2 : ℝ) ^ (Fintype.card α).choose 2 := by
  unfold graphWeight
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_cancel' (ncard_edgeSet_le G)]

/-- The number of graphs on `m` vertices. -/
theorem card_simpleGraph :
    Fintype.card (SimpleGraph α) = 2 ^ (Fintype.card α).choose 2 := by
  have h := sum_graphWeight (V := α) (1 / 2 : ℝ)
  simp only [graphWeight_half, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have h2 : (Fintype.card (SimpleGraph α) : ℝ) = 2 ^ (Fintype.card α).choose 2 := by
    rw [one_div, inv_pow] at h
    have hpos : (0 : ℝ) < 2 ^ (Fintype.card α).choose 2 := by positivity
    field_simp at h
    linarith
  exact_mod_cast h2

open Classical in
/-- **Graphs with a large stable set.** The number of graphs on `m` vertices with a stable set
with at least `r` vertices, times `2 ^ C(r, 2)`, is at most `C(m, r) 2 ^ C(m, 2)`. -/
theorem card_indepNum_ge_mul_le (r : ℕ) :
    (univ.filter fun G : SimpleGraph α => r ≤ G.indepNum).card * 2 ^ r.choose 2 ≤
      (Fintype.card α).choose r * 2 ^ (Fintype.card α).choose 2 := by
  have h := sum_exists_independent_le (V := α) (p := 1 / 2) (by norm_num) (by norm_num) r
  have hfil : (univ.filter fun G : SimpleGraph α =>
      ∃ I : Finset α, IsIndependentSet G I ∧ r ≤ I.card) =
      univ.filter fun G : SimpleGraph α => r ≤ G.indepNum :=
    Finset.filter_congr fun G _ => (le_indepNum_iff G r).symm
  rw [hfil] at h
  simp only [graphWeight_half, Finset.sum_const, nsmul_eq_mul] at h
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, inv_pow, inv_pow] at h
  have hpos1 : (0 : ℝ) < 2 ^ (Fintype.card α).choose 2 := by positivity
  have hpos2 : (0 : ℝ) < 2 ^ r.choose 2 := by positivity
  have h2 : ((univ.filter fun G : SimpleGraph α => r ≤ G.indepNum).card : ℝ) * 2 ^ r.choose 2 ≤
      ((Fintype.card α).choose r : ℝ) * 2 ^ (Fintype.card α).choose 2 := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2] at h
    exact h
  exact_mod_cast h2

/-- For `n ≥ 4` and `n³ ≤ 2 ^ r`: `n ^ (r + 1) ≤ 2 ^ C(r, 2)`. -/
theorem pow_succ_le_two_pow_choose {n r : ℕ} (hn : 4 ≤ n) (hr : n ^ 3 ≤ 2 ^ r) :
    n ^ (r + 1) ≤ 2 ^ r.choose 2 := by
  have hr6 : 6 ≤ r := by
    have h1 : 2 ^ 6 ≤ 2 ^ r := le_trans (by nlinarith [Nat.pow_le_pow_left hn 3]) hr
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have h2 : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  have h3 : r * (r + 1) ≤ 3 * r.choose 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    nlinarith
  refine (Nat.pow_le_pow_iff_left (n := 3) (by norm_num)).mp ?_
  calc (n ^ (r + 1)) ^ 3 = (n ^ 3) ^ (r + 1) := by ring
    _ ≤ (2 ^ r) ^ (r + 1) := Nat.pow_le_pow_left hr _
    _ = 2 ^ (r * (r + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ (3 * r.choose 2) := Nat.pow_le_pow_right (by norm_num) h3
    _ = (2 ^ r.choose 2) ^ 3 := by
        rw [← pow_mul]
        congr 1
        ring

/-- For `n ≥ 2` and `4 n² ≤ 2 ^ s`: `10 n ^ (s + 1) ≤ 2 ^ C(s + 1, 2)`. -/
theorem ten_mul_pow_le {n s : ℕ} (hn : 2 ≤ n) (hs : 4 * n ^ 2 ≤ 2 ^ s) :
    10 * n ^ (s + 1) ≤ 2 ^ (s + 1).choose 2 := by
  have hs4 : 4 ≤ s := by
    have h1 : 2 ^ 4 ≤ 2 ^ s := le_trans (by nlinarith) hs
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have h2 : 2 * (s + 1).choose 2 = (s + 1) * s := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_div_cancel' (by
        have := (Nat.even_mul_pred_self (s + 1)).two_dvd
        rwa [Nat.add_sub_cancel] at this)]
  have h3 : (2 * n) ^ (s + 1) ≤ 2 ^ (s + 1).choose 2 := by
    refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp ?_
    calc ((2 * n) ^ (s + 1)) ^ 2 = (4 * n ^ 2) ^ (s + 1) := by
          rw [← pow_mul, mul_comm (s + 1) 2, pow_mul]
          congr 1
          ring
      _ ≤ (2 ^ s) ^ (s + 1) := Nat.pow_le_pow_left hs _
      _ = 2 ^ (2 * (s + 1).choose 2) := by
          rw [← pow_mul, h2]
          congr 1
          ring
      _ = (2 ^ (s + 1).choose 2) ^ 2 := by
          rw [← pow_mul]
          congr 1
          ring
  have h4 : 10 ≤ 2 ^ (s + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ s + 1))
  calc 10 * n ^ (s + 1) ≤ 2 ^ (s + 1) * n ^ (s + 1) := Nat.mul_le_mul_right _ h4
    _ = (2 * n) ^ (s + 1) := by rw [mul_pow]
    _ ≤ 2 ^ (s + 1).choose 2 := h3

open Classical in
/-- **Most graphs have a small stability number.** For `4 n² ≤ 2 ^ s`, at least nine tenths of
the graphs on a set of at most `n` vertices have stability number at most `s`. -/
theorem card_indepNum_le_ge {n s : ℕ} (hn : 2 ≤ n) (hs : 4 * n ^ 2 ≤ 2 ^ s)
    (hα : Fintype.card α ≤ n) :
    9 * 2 ^ (Fintype.card α).choose 2 ≤
      10 * (univ.filter fun G : SimpleGraph α => G.indepNum ≤ s).card := by
  have h1 := card_indepNum_ge_mul_le (α := α) (s + 1)
  have h2 := ten_mul_pow_le hn hs
  have h3 : (Fintype.card α).choose (s + 1) ≤ n ^ (s + 1) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hα _)
  -- ten times the number of bad graphs is at most the number of graphs
  have h4 : 10 * (univ.filter fun G : SimpleGraph α => s + 1 ≤ G.indepNum).card ≤
      2 ^ (Fintype.card α).choose 2 := by
    have hpos : 0 < 2 ^ (s + 1).choose 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc 10 * (univ.filter fun G : SimpleGraph α => s + 1 ≤ G.indepNum).card *
          2 ^ (s + 1).choose 2
        = 10 * ((univ.filter fun G : SimpleGraph α => s + 1 ≤ G.indepNum).card *
            2 ^ (s + 1).choose 2) := by ring
      _ ≤ 10 * ((Fintype.card α).choose (s + 1) * 2 ^ (Fintype.card α).choose 2) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ 10 * (n ^ (s + 1) * 2 ^ (Fintype.card α).choose 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = 10 * n ^ (s + 1) * 2 ^ (Fintype.card α).choose 2 := by ring
      _ ≤ 2 ^ (s + 1).choose 2 * 2 ^ (Fintype.card α).choose 2 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (Fintype.card α).choose 2 * 2 ^ (s + 1).choose 2 := by ring
  have h5 : (univ.filter fun G : SimpleGraph α => G.indepNum ≤ s).card +
      (univ.filter fun G : SimpleGraph α => s + 1 ≤ G.indepNum).card =
      2 ^ (Fintype.card α).choose 2 := by
    rw [← card_simpleGraph, ← Finset.card_univ]
    have h6 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (SimpleGraph α)))
      (fun G : SimpleGraph α => G.indepNum ≤ s)
    rw [← h6]
    congr 2
    refine Finset.filter_congr fun G _ => ?_
    omega
  omega

namespace Proof

/-- **Lemma 3.2.** For `n ≥ 4` and `n³ ≤ 2 ^ r`, the uniformly random graph on `n` vertices has
a stable set with at least `r` vertices with probability at most `1/n`. -/
theorem stability_half (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (r : ℕ)
    (hn : 4 ≤ Fintype.card α) (hr : Fintype.card α ^ 3 ≤ 2 ^ r) :
    (SimpleGraph.binomialRandom α p).real
        {G | ∃ I : Finset α, IsIndependentSet G I ∧ r ≤ I.card} ≤
      1 / (Fintype.card α : ℝ) := by
  classical
  refine (binomialRandom_real_le p _).trans ?_
  have h := sum_exists_independent_le (V := α) (p := (p : ℝ)) p.2.1 p.2.2 r
  refine le_of_eq_of_le (Finset.sum_congr (Finset.ext fun G => ?_) fun _ _ => rfl) (h.trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  · have hn0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have h1 := pow_succ_le_two_pow_choose hn hr
    have h2 : (Fintype.card α).choose r * Fintype.card α ≤ 2 ^ r.choose 2 := by
      calc (Fintype.card α).choose r * Fintype.card α
          ≤ Fintype.card α ^ r * Fintype.card α :=
            Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
        _ = Fintype.card α ^ (r + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ r.choose 2 := h1
    have h3 : ((Fintype.card α).choose r : ℝ) * Fintype.card α ≤ 2 ^ r.choose 2 := by
      exact_mod_cast h2
    rw [hp, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, inv_pow, ← div_eq_mul_inv,
      one_div, ← one_div, div_le_div_iff₀ (by positivity) hn0]
    linarith

end Proof

end Lemmata.AverageCaseSTAB
