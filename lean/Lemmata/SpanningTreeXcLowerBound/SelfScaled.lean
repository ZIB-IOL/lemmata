module

public import Lemmata.SpanningTreeXcLowerBound.Statement
public import Mathlib
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
-- As in `Cap/FullLower.lean`: permits kernel-checked unfolding of `subtourSlack`.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

/-!
# An explicit dominated decomposition of the subtour slack matrix

The upper bound `τ₊(M_n) ≤ n (n - 1) H_{n-2}`. Root every tree at a vertex `o` of the row `S`; the
slack is the number of `j ∈ S \ {o}` whose parent towards `o` lies outside `S`. The atom of a root
`o`, a vertex `j ≠ o` and a nonempty mask `D` avoiding `o` and `j` has the rows through `o` and `j`
that avoid `D` and the trees in which the parent of `j` towards `o` lies in `D`; its weight is
`1 / (|D| · C(n-1, |D|))`. A parent outside `S` is counted with total weight `1/|S|` (the mask
identity), and averaging over the roots `o ∈ S` gives the slack exactly. The weights of the masks
of one pair `(o, j)` sum to at most `H_{n-2}`.
-/

namespace Lemmata.SpanningTreeXcLowerBound.TauUpper

open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit Finset
open scoped Classical

theorem mask_identity (N m : ℕ) (h : m < N) :
    ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ) / (((d : ℝ) + 1) * (N.choose (d + 1) : ℝ))
      = 1 / ((N : ℝ) - m) := by
  have hNm : (N : ℝ) - m ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast h))
  calc
    ∑ d ∈ Finset.range (m + 1),
        (m.choose d : ℝ) / (((d : ℝ) + 1) * (N.choose (d + 1) : ℝ)) =
        ∑ d ∈ Finset.range (m + 1),
          ((m.choose d : ℝ) / (N.choose d : ℝ) -
            (m.choose (d + 1) : ℝ) / (N.choose (d + 1) : ℝ)) / ((N : ℝ) - m) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdm : d ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      have hdN : d ≤ N := by omega
      have hdN' : d + 1 ≤ N := by omega
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hB : (N.choose d : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hdN
      have hB' : (N.choose (d + 1) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero hdN'
      have hstepN : (N.choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
          (N.choose d : ℝ) * ((N : ℝ) - d) := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hdN] using
          congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq N d)
      have hstepm : (m.choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
          (m.choose d : ℝ) * ((m : ℝ) - d) := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hdm] using
          congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq m d)
      field_simp
      linear_combination -(m.choose d : ℝ) * hstepN + (N.choose d : ℝ) * hstepm
    _ = 1 / ((N : ℝ) - m) := by
      rw [← Finset.sum_div, Finset.sum_range_sub']
      simp

theorem mask_identity_finset {α : Type*} [DecidableEq α] (Y : Finset α) (N : ℕ) (h : Y.card < N) :
    ∑ D ∈ Y.powerset, (1 : ℝ) / (((D.card : ℝ) + 1) * (N.choose (D.card + 1) : ℝ))
      = 1 / ((N : ℝ) - Y.card) := by
  rw [Finset.sum_powerset_apply_card
    (fun d => (1 : ℝ) / (((d : ℝ) + 1) * (N.choose (d + 1) : ℝ)))]
  simpa only [nsmul_eq_mul, mul_one_div] using mask_identity N Y.card h

theorem pair_weight {α : Type*} [DecidableEq α] (Z : Finset α) (n : ℕ) (hZ : Z.card + 2 = n) :
    ∑ D ∈ Z.powerset.filter (fun D => D.Nonempty),
        (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ))
      ≤ (harmonic (n - 2) : ℝ) := by
  calc
    ∑ D ∈ Z.powerset.filter (fun D => D.Nonempty),
        (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) ≤
        ∑ D ∈ Z.powerset,
          (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro D _ _
      positivity
    _ = ∑ d ∈ Finset.range (Z.card + 1),
        (Z.card.choose d : ℝ) * ((1 : ℝ) / ((d : ℝ) * ((n - 1).choose d : ℝ))) := by
      rw [Finset.sum_powerset_apply_card
        (fun d => (1 : ℝ) / ((d : ℝ) * ((n - 1).choose d : ℝ)))]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.range (Z.card + 1), (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn : d ≤ n - 1 := by
        have := Finset.mem_range.mp hd
        omega
      have hB : (0 : ℝ) < ((n - 1).choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos hdn
      have hC : (Z.card.choose d : ℝ) ≤ ((n - 1).choose d : ℝ) := by
        exact_mod_cast Nat.choose_le_choose d (by omega : Z.card ≤ n - 1)
      calc
        (Z.card.choose d : ℝ) * ((1 : ℝ) / ((d : ℝ) * ((n - 1).choose d : ℝ))) ≤
            ((n - 1).choose d : ℝ) * ((1 : ℝ) / ((d : ℝ) * ((n - 1).choose d : ℝ))) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (d : ℝ)⁻¹ := by
          rw [one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hB), one_mul]
    _ = (harmonic (n - 2) : ℝ) := by
      rw [show n - 2 = Z.card by omega, harmonic, Rat.cast_sum, Finset.sum_range_succ']
      simp

noncomputable section

/-- Atoms: a root `o`, a vertex `j` and a mask `D`. -/
abbrev Atom (n : ℕ) := Fin n × Fin n × Finset (Fin n)

noncomputable def atomWeight (n : ℕ) (k : Atom n) : ℝ :=
  if k.1 ≠ k.2.1 ∧ k.1 ∉ k.2.2 ∧ k.2.1 ∉ k.2.2 ∧ k.2.2.Nonempty then
    1 / ((k.2.2.card : ℝ) * ((n - 1).choose k.2.2.card : ℝ)) else 0

noncomputable def atomRow (n : ℕ) : Matrix (Subtour n) (Atom n) ℝ := fun S k =>
  if k.1 ∈ S.val ∧ k.2.1 ∈ S.val ∧ Disjoint S.val k.2.2 then 1 else 0

noncomputable def atomCol (n : ℕ) : Matrix (Atom n) (Tree n) ℝ := fun k T =>
  if parent T k.1 k.2.1 ∈ k.2.2 then 1 else 0

variable {n : ℕ}

/-- Rooted slack, with the indicator written using membership in the row. -/
lemma rooted_slack (T : Tree n) (S : Finset (Fin n)) (o : Fin n) (ho : o ∈ S) :
    subtourSlack T S = ∑ j ∈ S.erase o, if parent T o j ∈ S then (0 : ℝ) else 1 := by
  simpa only [ite_not] using subtourSlack_eq_splits T S o ho

lemma subtour_slack_nonneg (S : Subtour n) (T : Tree n) : 0 ≤ subtourSlack T S.val := by
  obtain ⟨o, ho⟩ := subtour_nonempty S
  rw [rooted_slack T S.val o ho]
  exact sum_nonneg fun _ _ => by positivity

/-- An active atom witnesses one child whose parent leaves the row. -/
lemma atom_product_le (S : Subtour n) (T : Tree n) (k : Atom n) :
    atomRow n S k * atomCol n k T ≤ subtourMatrix n S T := by
  by_cases hr : k.1 ∈ S.val ∧ k.2.1 ∈ S.val ∧ Disjoint S.val k.2.2
  · by_cases hc : parent T k.1 k.2.1 ∈ k.2.2
    · have hp : parent T k.1 k.2.1 ∉ S.val :=
        fun h => Finset.disjoint_left.mp hr.2.2 h hc
      have hj : k.2.1 ≠ k.1 := by
        intro h
        apply hp
        simpa only [h, parent_root] using hr.1
      simp only [atomRow, atomCol, subtourMatrix, ite_eq_left hr, ite_eq_left hc, one_mul]
      rw [rooted_slack T S.val k.1 hr.1]
      calc
        (1 : ℝ) = (if parent T k.1 k.2.1 ∈ S.val then 0 else 1) := by simp [hp]
        _ ≤ ∑ j ∈ S.val.erase k.1, if parent T k.1 j ∈ S.val then (0 : ℝ) else 1 :=
          single_le_sum (f := fun j => if parent T k.1 j ∈ S.val then (0 : ℝ) else 1)
            (fun _ _ => by positivity) (mem_erase.mpr ⟨hj, hr.2.1⟩)
    · simpa [atomCol, hc, subtourMatrix] using subtour_slack_nonneg S T
  · simpa [atomRow, hr, subtourMatrix] using subtour_slack_nonneg S T

/-- Remove a prescribed element from a mask disjoint from the row. -/
lemma sum_disjoint_containing (S : Finset (Fin n)) (p : Fin n) (hp : p ∉ S)
    (f : Finset (Fin n) → ℝ) :
    (∑ D, if Disjoint S D ∧ p ∈ D then f D else 0) =
      ∑ D ∈ (Sᶜ.erase p).powerset, f (insert p D) := by
  have hrestrict :
      (∑ D, if Disjoint S D ∧ p ∈ D then f D else 0) =
        ∑ D ∈ Sᶜ.powerset, if p ∈ D then f D else 0 := by
    calc
      _ = ∑ D, if D ∈ Sᶜ.powerset then (if p ∈ D then f D else 0) else 0 := by
        apply sum_congr rfl
        intro D _
        simp only [mem_powerset, subset_compl_iff_disjoint_left]
        by_cases hd : Disjoint S D <;> simp [hd]
      _ = _ := sum_ite_mem_eq _ _
  rw [hrestrict]
  calc
    _ = ∑ D ∈ (insert p (Sᶜ.erase p)).powerset, if p ∈ D then f D else 0 := by
      rw [insert_erase (mem_compl.mpr hp)]
    _ = (∑ D ∈ (Sᶜ.erase p).powerset, if p ∈ D then f D else 0) +
        ∑ D ∈ (Sᶜ.erase p).powerset, f (insert p D) := by
      rw [sum_powerset_insert (notMem_erase p Sᶜ)]
      simp only [mem_insert_self, ite_true]
    _ = _ := by
      have hz : (∑ D ∈ (Sᶜ.erase p).powerset, if p ∈ D then f D else 0) = 0 := by
        apply sum_eq_zero
        intro D hD
        have hpD : p ∉ D := fun h => (mem_erase.mp (mem_powerset.mp hD h)).1 rfl
        simp [hpD]
      rw [hz, zero_add]

/-- The total mask weight for a fixed parent is the reciprocal row size. -/
lemma mask_sum (S : Subtour n) (p : Fin n)
    (hmask : ∀ (Y : Finset (Fin n)) (N : ℕ), Y.card < N →
      ∑ D ∈ Y.powerset, (1 : ℝ) / (((D.card : ℝ) + 1) * (N.choose (D.card + 1) : ℝ))
        = 1 / ((N : ℝ) - Y.card)) :
    (∑ D : Finset (Fin n), if Disjoint S.val D ∧ p ∈ D then
      (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) else 0) =
        (if p ∈ S.val then (0 : ℝ) else 1) / (S.val.card : ℝ) := by
  by_cases hp : p ∈ S.val
  · rw [ite_eq_left hp, zero_div]
    apply sum_eq_zero
    intro D _
    have hfalse : ¬ (Disjoint S.val D ∧ p ∈ D) :=
      fun h => disjoint_left.mp h.1 hp h.2
    simp only [ite_eq_right hfalse]
  · rw [ite_eq_right hp, sum_disjoint_containing S.val p hp]
    let Y := S.valᶜ.erase p
    have hcard : Y.card + S.val.card = n - 1 := by
      have he : Y.card + 1 = S.valᶜ.card := card_erase_add_one (mem_compl.mpr hp)
      have hc : S.valᶜ.card + S.val.card = n := by
        simp only [card_compl_add_card, Fintype.card_fin]
      omega
    have hY : Y.card < n - 1 := by
      have hS := S.property.1
      omega
    calc
      _ = ∑ D ∈ Y.powerset,
          (1 : ℝ) / (((D.card : ℝ) + 1) * ((n - 1).choose (D.card + 1) : ℝ)) := by
        apply sum_congr rfl
        intro D hD
        have hpD : p ∉ D := fun h => (mem_erase.mp (mem_powerset.mp hD h)).1 rfl
        simp only [card_insert_of_notMem hpD, Nat.cast_add, Nat.cast_one]
      _ = 1 / (((n - 1 : ℕ) : ℝ) - Y.card) := hmask Y (n - 1) hY
      _ = 1 / (S.val.card : ℝ) := by
        have hc : (Y.card : ℝ) + (S.val.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        congr 1
        linarith

/-- In a nonzero weighted entry, validity of the mask follows from disjointness. -/
lemma atom_entry (S : Subtour n) (T : Tree n) (o j : Fin n) (D : Finset (Fin n)) :
    atomWeight n (o, j, D) * (atomRow n S (o, j, D) * atomCol n (o, j, D) T) =
      if o ∈ S.val then
        if j ∈ S.val.erase o then
          if Disjoint S.val D ∧ parent T o j ∈ D then
            1 / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) else 0
        else 0
      else 0 := by
  by_cases ho : o ∈ S.val
  · by_cases hj : j ∈ S.val.erase o
    · obtain ⟨hjo, hjS⟩ := mem_erase.mp hj
      by_cases hd : Disjoint S.val D
      · have hoD : o ∉ D := disjoint_left.mp hd ho
        have hjD : j ∉ D := disjoint_left.mp hd hjS
        by_cases hp : parent T o j ∈ D
        · have hD : D.Nonempty := ⟨parent T o j, hp⟩
          simp [atomWeight, atomRow, atomCol, ho, hj, hjS, Ne.symm hjo, hd, hp, hoD, hjD, hD]
        · simp [atomCol, hp, ho, hj]
      · simp [atomRow, ho, hj, hd]
    · by_cases hjS : j ∈ S.val
      · have hjo : j = o := by
          by_contra h
          exact hj (mem_erase.mpr ⟨h, hjS⟩)
        subst j
        simp [atomWeight]
      · simp [atomRow, ho, hj, hjS]
  · simp [atomRow, ho]

/-- Averaging the rooted slack over all roots gives exact reconstruction. -/
lemma atom_reconstruction (S : Subtour n) (T : Tree n)
    (hmask : ∀ (Y : Finset (Fin n)) (N : ℕ), Y.card < N →
      ∑ D ∈ Y.powerset, (1 : ℝ) / (((D.card : ℝ) + 1) * (N.choose (D.card + 1) : ℝ))
        = 1 / ((N : ℝ) - Y.card)) :
    subtourSlack T S.val =
      ∑ k : Atom n, atomWeight n k * (atomRow n S k * atomCol n k T) := by
  symm
  calc
    _ = ∑ o : Fin n, ∑ j : Fin n, ∑ D : Finset (Fin n),
        atomWeight n (o, j, D) * (atomRow n S (o, j, D) * atomCol n (o, j, D) T) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ o ∈ S.val, ∑ j ∈ S.val.erase o, ∑ D : Finset (Fin n),
        if Disjoint S.val D ∧ parent T o j ∈ D then
          (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) else 0 := by
      simp_rw [atom_entry, sum_ite_irrel, sum_const_zero, sum_ite_mem_eq]
    _ = ∑ o ∈ S.val, ∑ j ∈ S.val.erase o,
        (if parent T o j ∈ S.val then (0 : ℝ) else 1) / (S.val.card : ℝ) := by
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro j _
      exact mask_sum S (parent T o j) hmask
    _ = ∑ _o ∈ S.val, subtourSlack T S.val / (S.val.card : ℝ) := by
      apply sum_congr rfl
      intro o ho
      rw [← sum_div, ← rooted_slack T S.val o ho]
    _ = subtourSlack T S.val := by
      have hc : (S.val.card : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (card_pos.mpr (subtour_nonempty S)))
      rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hc]

theorem atom_decomposition (n : ℕ)
    (hmask : ∀ (Y : Finset (Fin n)) (N : ℕ), Y.card < N →
      ∑ D ∈ Y.powerset, (1 : ℝ) / (((D.card : ℝ) + 1) * (N.choose (D.card + 1) : ℝ))
        = 1 / ((N : ℝ) - Y.card)) :
    IsDominatedDecomposition (subtourMatrix n) (atomWeight n) (atomRow n) (atomCol n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold atomWeight
    split_ifs <;> positivity
  · intro S k
    unfold atomRow
    split_ifs <;> norm_num
  · intro k T
    unfold atomCol
    split_ifs <;> norm_num
  · exact fun S T k => atom_product_le S T k
  · exact fun S T => atom_reconstruction S T hmask

/-- For distinct markers, valid masks are the nonempty subsets of their complement. -/
lemma atom_pair_sum (o j : Fin n) (hoj : o ≠ j) :
    (∑ D : Finset (Fin n), atomWeight n (o, j, D)) =
      ∑ D ∈ (({o, j} : Finset (Fin n))ᶜ).powerset.filter (fun D => D.Nonempty),
        (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) := by
  calc
    _ = ∑ D : Finset (Fin n),
        if D ∈ (({o, j} : Finset (Fin n))ᶜ).powerset.filter (fun D => D.Nonempty) then
          (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ)) else 0 := by
      apply sum_congr rfl
      intro D _
      dsimp only [atomWeight]
      simp only [ne_eq, hoj, not_false_eq_true, true_and, mem_filter, mem_powerset,
        subset_compl_iff_disjoint_left, disjoint_insert_left, disjoint_singleton_left, and_assoc]
    _ = _ := sum_ite_mem_eq _ _

theorem atom_total (n : ℕ) (hn : 2 ≤ n)
    (hpair : ∀ Z : Finset (Fin n), Z.card + 2 = n →
      ∑ D ∈ Z.powerset.filter (fun D => D.Nonempty),
          (1 : ℝ) / ((D.card : ℝ) * ((n - 1).choose D.card : ℝ))
        ≤ (harmonic (n - 2) : ℝ)) :
    ∑ k, atomWeight n k ≤ (n : ℝ) * ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ) := by
  have hroot (o : Fin n) :
      (∑ j : Fin n, ∑ D : Finset (Fin n), atomWeight n (o, j, D)) ≤
        ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ) := by
    calc
      _ = ∑ j ∈ (univ : Finset (Fin n)).erase o,
          ∑ D : Finset (Fin n), atomWeight n (o, j, D) := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        have hjo : j = o := by simpa using hj
        subst j
        simp [atomWeight]
      _ ≤ ∑ _j ∈ (univ : Finset (Fin n)).erase o, (harmonic (n - 2) : ℝ) := by
        apply sum_le_sum
        intro j hj
        have hoj : o ≠ j := (mem_erase.mp hj).1.symm
        rw [atom_pair_sum o j hoj]
        apply hpair
        have hc : ({o, j} : Finset (Fin n)).card = 2 := by simp [hoj]
        simpa only [hc, Fintype.card_fin] using
          (card_compl_add_card ({o, j} : Finset (Fin n)))
      _ = ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ o),
          card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc
    _ = ∑ o : Fin n, ∑ j : Fin n, ∑ D : Finset (Fin n), atomWeight n (o, j, D) := by
      simp only [Fintype.sum_prod_type]
    _ ≤ ∑ _o : Fin n, ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ) :=
      sum_le_sum (fun o _ => hroot o)
    _ = (n : ℝ) * ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ) := by
      simp [mul_assoc]

end

end Lemmata.SpanningTreeXcLowerBound.TauUpper

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations

/-- `τ₊(M_n) ≤ n (n - 1) H_{n-2}` for `n ≥ 2`, from the explicit dominated decomposition. -/
theorem selfScaled_upper_aux (n : ℕ) (hn : 2 ≤ n) :
    selfScaledBound (subtourMatrix n) ≤
      ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) * (harmonic (n - 2) : ℝ)) :=
  ((selfScaled_spec (subtourMatrix n)).1 _ _ _
    (TauUpper.atom_decomposition n fun Y N h => TauUpper.mask_identity_finset Y N h)).trans
    (ENNReal.ofReal_le_ofReal
      (TauUpper.atom_total n hn fun Z hZ => TauUpper.pair_weight Z n hZ))

end Lemmata.SpanningTreeXcLowerBound
