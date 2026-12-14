module

public import Lemmata.SpanningTreeXcLowerBound.Sharp.Matrices
public import Lemmata.SpanningTreeXcLowerBound.SelfScaled
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound.Sharp

open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit Finset
open scoped Classical
noncomputable section

/-- The mass of masks avoiding a prescribed set. -/
private lemma bias_avoid {V : Type*} [Fintype V] [DecidableEq V] (q : ℝ) (S : Finset V) :
    (∑ D : Finset V, if Disjoint S D then Cap.bias q D else 0) =
      (1 - q) ^ S.card := by
  classical
  calc
    _ = ∑ D ∈ Sᶜ.powerset, Cap.bias q D := by
      calc
        _ = ∑ D : Finset V, if D ∈ Sᶜ.powerset then Cap.bias q D else 0 := by
          simp only [mem_powerset, subset_compl_iff_disjoint_left]
        _ = _ := sum_ite_mem_eq _ _
    _ = (1 - q) ^ S.card *
        ∑ D ∈ Sᶜ.powerset, q ^ D.card * (1 - q) ^ (Sᶜ.card - D.card) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D hD
      have hDcard := card_le_card (mem_powerset.mp hD)
      have hcard := card_compl_add_card S
      unfold Cap.bias
      rw [show Fintype.card V - D.card = S.card + (Sᶜ.card - D.card) by omega,
        pow_add]
      ring
    _ = (1 - q) ^ S.card := by
      rw [sum_pow_mul_eq_add_pow]
      simp

/-- The mass of masks avoiding the row and containing a fixed vertex outside it. -/
private lemma bias_avoid_hit {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (S : Finset V) (p : V) :
    (∑ D : Finset V, if Disjoint S D ∧ p ∈ D then Cap.bias q D else 0) =
      if p ∈ S then 0 else q * (1 - q) ^ S.card := by
  classical
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp]
    apply sum_eq_zero
    intro D _
    have hfalse : ¬ (Disjoint S D ∧ p ∈ D) :=
      fun h => disjoint_left.mp h.1 hp h.2
    simp [hfalse]
  · rw [ite_eq_right hp]
    have hsplit :
        (∑ D : Finset V, if Disjoint S D ∧ p ∈ D then Cap.bias q D else 0) =
          (∑ D : Finset V, if Disjoint S D then Cap.bias q D else 0) -
          ∑ D : Finset V, if Disjoint (insert p S) D then Cap.bias q D else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro D _
      by_cases hd : Disjoint S D <;> by_cases hpd : p ∈ D <;>
        simp [hd, hpd, disjoint_insert_left]
    rw [hsplit, bias_avoid, bias_avoid, card_insert_of_notMem hp, pow_succ]
    ring

/-- We discard masks containing either endpoint, as well as diagonal pairs. -/
private def layerAtomWeight (n s : ℕ) (q : ℝ) (k : TauUpper.Atom n) : ℝ :=
  if k.1 ≠ k.2.1 ∧ k.1 ∉ k.2.2 ∧ k.2.1 ∉ k.2.2 then
    Cap.bias q k.2.2 / ((s : ℝ) * q * (1 - q) ^ s) else 0

private lemma layer_mask_sum {n s : ℕ} (hs : 0 < s) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (S : Finset (Fin n)) (hS : S.card = s) (p : Fin n) :
    (∑ D : Finset (Fin n), if Disjoint S D ∧ p ∈ D then
      Cap.bias q D / ((s : ℝ) * q * (1 - q) ^ s) else 0) =
      (if p ∈ S then (0 : ℝ) else 1) / (s : ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hq10 : (1 - q) ^ s ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hq1))
  calc
    _ = (∑ D : Finset (Fin n), if Disjoint S D ∧ p ∈ D then Cap.bias q D else 0) /
        ((s : ℝ) * q * (1 - q) ^ s) := by
      rw [sum_div]
      apply sum_congr rfl
      intro D _
      split_ifs <;> simp
    _ = _ := by
      rw [bias_avoid_hit q S p, hS]
      by_cases hp : p ∈ S
      · simp [hp]
      · simp only [hp, ite_false]
        field_simp

private lemma layer_atom_entry {n s : ℕ} (q : ℝ) (S : Subtour n) (T : Tree n)
    (o j : Fin n) (D : Finset (Fin n)) :
    layerAtomWeight n s q (o, j, D) *
        (TauUpper.atomRow n S (o, j, D) * TauUpper.atomCol n (o, j, D) T) =
      if o ∈ S.val then
        if j ∈ S.val.erase o then
          if Disjoint S.val D ∧ parent T o j ∈ D then
            Cap.bias q D / ((s : ℝ) * q * (1 - q) ^ s) else 0
        else 0
      else 0 := by
  by_cases ho : o ∈ S.val
  · by_cases hj : j ∈ S.val.erase o
    · obtain ⟨hjo, hjS⟩ := mem_erase.mp hj
      by_cases hd : Disjoint S.val D
      · have hoD : o ∉ D := disjoint_left.mp hd ho
        have hjD : j ∉ D := disjoint_left.mp hd hjS
        by_cases hp : parent T o j ∈ D
        · simp [layerAtomWeight, TauUpper.atomRow, TauUpper.atomCol,
            ho, hj, hjS, Ne.symm hjo, hd, hp, hoD, hjD]
        · simp [TauUpper.atomCol, hp, ho, hj]
      · simp [TauUpper.atomRow, ho, hj, hd]
    · by_cases hjS : j ∈ S.val
      · have hjo : j = o := by
          by_contra h
          exact hj (mem_erase.mpr ⟨h, hjS⟩)
        subst j
        simp [layerAtomWeight]
      · simp [TauUpper.atomRow, ho, hj, hjS]
  · simp [TauUpper.atomRow, ho]

/-- Each escaping parent receives weight `1/s` for each root in the row. -/
private lemma layer_atom_reconstruction {n s : ℕ} (hs : 0 < s) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (S : Layer n s) (T : Tree n) :
    subtourSlack T S.val.val =
      ∑ k : TauUpper.Atom n, layerAtomWeight n s q k *
        (TauUpper.atomRow n S.val k * TauUpper.atomCol n k T) := by
  symm
  calc
    _ = ∑ o : Fin n, ∑ j : Fin n, ∑ D : Finset (Fin n),
        layerAtomWeight n s q (o, j, D) *
          (TauUpper.atomRow n S.val (o, j, D) * TauUpper.atomCol n (o, j, D) T) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ o ∈ S.val.val, ∑ j ∈ S.val.val.erase o, ∑ D : Finset (Fin n),
        if Disjoint S.val.val D ∧ parent T o j ∈ D then
          Cap.bias q D / ((s : ℝ) * q * (1 - q) ^ s) else 0 := by
      simp_rw [layer_atom_entry, sum_ite_irrel, sum_const_zero, sum_ite_mem_eq]
    _ = ∑ o ∈ S.val.val, ∑ j ∈ S.val.val.erase o,
        (if parent T o j ∈ S.val.val then (0 : ℝ) else 1) / (s : ℝ) := by
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro j _
      exact layer_mask_sum hs q hq hq1 S.val.val S.property (parent T o j)
    _ = ∑ _o ∈ S.val.val, subtourSlack T S.val.val / (s : ℝ) := by
      apply sum_congr rfl
      intro o ho
      rw [← sum_div, ← TauUpper.rooted_slack T S.val.val o ho]
    _ = subtourSlack T S.val.val := by
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      rw [sum_const, nsmul_eq_mul, S.property, mul_comm, div_mul_cancel₀ _ hs0]

private lemma layer_atom_decomposition {n s : ℕ} (hs : 0 < s) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) :
    IsDominatedDecomposition (layerMatrix n s) (layerAtomWeight n s q)
      (fun S k => TauUpper.atomRow n S.val k) (TauUpper.atomCol n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold layerAtomWeight
    split_ifs
    · exact div_nonneg (Cap.bias_nonneg hq.le hq1.le _) (by positivity)
    · rfl
  · intro S k
    dsimp only [TauUpper.atomRow]
    split_ifs <;> norm_num
  · intro k T
    unfold TauUpper.atomCol
    split_ifs <;> norm_num
  · exact fun S T k => TauUpper.atom_product_le S.val T k
  · exact fun S T => layer_atom_reconstruction hs q hq hq1 S T

/-- Discarding the two endpoints saves precisely a factor `(1-q)^2`. -/
private lemma layer_atom_pair_sum {n s : ℕ} (q : ℝ) (o j : Fin n) (hoj : o ≠ j) :
    (∑ D : Finset (Fin n), layerAtomWeight n s q (o, j, D)) =
      (1 - q) ^ 2 / ((s : ℝ) * q * (1 - q) ^ s) := by
  calc
    _ = (∑ D : Finset (Fin n),
        if Disjoint ({o, j} : Finset (Fin n)) D then Cap.bias q D else 0) /
          ((s : ℝ) * q * (1 - q) ^ s) := by
      rw [sum_div]
      apply sum_congr rfl
      intro D _
      simp only [layerAtomWeight, ne_eq, hoj, not_false_eq_true, true_and,
        disjoint_insert_left, disjoint_singleton_left]
      split_ifs <;> simp
    _ = _ := by
      rw [bias_avoid q ({o, j} : Finset (Fin n))]
      simp [hoj]

/-- At rate `1/s`, the weight for each ordered pair is at most `e`. -/
private lemma layer_pair_cost_le (s : ℕ) (hs : 2 ≤ s) :
    (1 - 1 / (s : ℝ)) ^ 2 /
      ((s : ℝ) * (1 / (s : ℝ)) * (1 - 1 / (s : ℝ)) ^ s) ≤ Real.exp 1 := by
  have hsR : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hs0 : (0 : ℝ) < s := by linarith
  let a : ℝ := 1 - 1 / (s : ℝ)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hs0).mpr hsR)
  have hpow : a ^ s = a ^ 2 * a ^ (s - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hinv : a⁻¹ = 1 + ((s - 1 : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    dsimp only [a]
    field_simp
    ring
  calc
    _ = (a ^ (s - 2))⁻¹ := by
      change a ^ 2 / ((s : ℝ) * (1 / (s : ℝ)) * a ^ s) = _
      rw [mul_one_div_cancel (ne_of_gt hs0), one_mul, hpow, div_mul_eq_div_div,
        div_self (pow_ne_zero _ (ne_of_gt ha)), one_div]
    _ = (1 + ((s - 1 : ℕ) : ℝ)⁻¹) ^ (s - 2) := by rw [← inv_pow, hinv]
    _ ≤ (1 + ((s - 1 : ℕ) : ℝ)⁻¹) ^ (s - 1) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)
    _ ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp

private lemma layer_atom_total (n s : ℕ) (hs : 2 ≤ s) (hn : 1 ≤ n) :
    ∑ k : TauUpper.Atom n, layerAtomWeight n s (1 / (s : ℝ)) k ≤
      Real.exp 1 * n * ((n : ℝ) - 1) := by
  have hroot (o : Fin n) :
      (∑ j : Fin n, ∑ D : Finset (Fin n), layerAtomWeight n s (1 / (s : ℝ)) (o, j, D)) ≤
        ((n : ℝ) - 1) * Real.exp 1 := by
    calc
      _ = ∑ j ∈ (univ : Finset (Fin n)).erase o,
          ∑ D : Finset (Fin n), layerAtomWeight n s (1 / (s : ℝ)) (o, j, D) := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        have hjo : j = o := by simpa using hj
        subst j
        simp [layerAtomWeight]
      _ ≤ ∑ _j ∈ (univ : Finset (Fin n)).erase o, Real.exp 1 := by
        apply sum_le_sum
        intro j hj
        rw [layer_atom_pair_sum _ o j (mem_erase.mp hj).1.symm]
        exact layer_pair_cost_le s hs
      _ = ((n : ℝ) - 1) * Real.exp 1 := by
        simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ o),
          card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  calc
    _ = ∑ o : Fin n, ∑ j : Fin n, ∑ D : Finset (Fin n),
        layerAtomWeight n s (1 / (s : ℝ)) (o, j, D) := by
      simp only [Fintype.sum_prod_type]
    _ ≤ ∑ _o : Fin n, ((n : ℝ) - 1) * Real.exp 1 :=
      sum_le_sum (fun o _ => hroot o)
    _ = Real.exp 1 * n * ((n : ℝ) - 1) := by
      simp [mul_comm, mul_left_comm]

/-- On any nontrivial single row layer, the rooted Bernoulli-mask decomposition has
    total weight at most `e n (n-1)`. -/
theorem layer_selfScaled_upper (n s : ℕ) (hs : 2 ≤ s) (hn : s < n) :
    selfScaledBound (layerMatrix n s) ≤
      ENNReal.ofReal (Real.exp 1 * n * ((n : ℝ) - 1)) := by
  have hs0 : 0 < s := by omega
  have hq : (0 : ℝ) < 1 / (s : ℝ) := by positivity
  have hq1 : 1 / (s : ℝ) < 1 := by
    apply (div_lt_one (by positivity : (0 : ℝ) < s)).mpr
    exact_mod_cast (show 1 < s by omega)
  exact ((selfScaled_spec (layerMatrix n s)).1 _ _ _
    (layer_atom_decomposition hs0 (1 / (s : ℝ)) hq hq1)).trans
      (ENNReal.ofReal_le_ofReal (layer_atom_total n s hs (by omega)))

end
end Lemmata.SpanningTreeXcLowerBound.Sharp
