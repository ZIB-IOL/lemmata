module

public import Lemmata.AffineReductions.Proof.Zeros
public import Lemmata.CommonInfoUDISJ.Main

@[expose] public section

/-!
# Independent sets in the uniform model

For the complete graph on a set `U` of vertices, a vertex set `S` has value `0` if it is disjoint
from `U` and `1` if it meets `U` in one vertex, and no value exceeds `1`. So for the guarantees
`α(G) / ρ` and `α(G)` the rows of the complete graphs in the slack matrix form, together with one
constant row, a shift of the unique disjointness pattern.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations Lemmata.CommonInfoUDISJ

variable {n : ℕ}

/-- The complete graph on the vertex set `U`. -/
def completeOn (U : Finset (Fin n)) : SubGraph n :=
  ⟨(U, Finset.univ.filter fun e : Edge n => e.1.1 ∈ U ∧ e.1.2 ∈ U), fun e he => by
    simpa using he⟩

namespace Proof

theorem indepValue_completeOn (U S : Finset (Fin n)) :
    indepValue (completeOn U) S = ((U ∩ S).card : ℝ) -
      ((Finset.univ.filter fun e : Edge n => e.1.1 ∈ U ∩ S ∧ e.1.2 ∈ U ∩ S).card : ℝ) := by
  unfold indepValue completeOn
  simp only [Finset.filter_filter]
  congr 3
  refine Finset.filter_congr fun e _ => ?_
  simp only [Finset.mem_inter]
  tauto

theorem indepValue_completeOn_of_disjoint {U S : Finset (Fin n)} (h : Disjoint U S) :
    indepValue (completeOn U) S = 0 := by
  rw [indepValue_completeOn, Finset.disjoint_iff_inter_eq_empty.mp h]
  simp

theorem indepValue_completeOn_of_card_one {U S : Finset (Fin n)} (h : (U ∩ S).card = 1) :
    indepValue (completeOn U) S = 1 := by
  rw [indepValue_completeOn, h]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have e : (Finset.univ.filter fun e : Edge n => e.1.1 ∈ U ∩ S ∧ e.1.2 ∈ U ∩ S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨⟨i, j⟩, hij⟩ - ⟨h1, h2⟩
    rw [ha, Finset.mem_singleton] at h1 h2
    simp only at hij h1 h2
    rw [h1, h2] at hij
    exact lt_irrefl _ hij
  rw [e]
  simp

theorem indepValue_completeOn_le_one (U S : Finset (Fin n)) :
    indepValue (completeOn U) S ≤ 1 := by
  rw [indepValue_completeOn]
  set A := U ∩ S with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp
  · set m := A.min' hne with hm
    have hsub : A.erase m ⊆
        (Finset.univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∈ A).image fun e => e.1.2 := by
      intro a ha
      have haA := Finset.mem_of_mem_erase ha
      have hlt : m < a :=
        lt_of_le_of_ne (Finset.min'_le A a haA) (Ne.symm (Finset.ne_of_mem_erase ha))
      exact Finset.mem_image.mpr ⟨⟨(m, a), hlt⟩, by simp [haA, hm, Finset.min'_mem], rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.min'_mem A hne)] at h1
    have h2 : (A.card : ℝ) - 1 ≤
        ((Finset.univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∈ A).card : ℝ) := by
      have h3 : 1 ≤ A.card := Finset.card_pos.mpr hne
      have h4 : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
        push_cast [h3]
        ring
      rw [← h4]
      exact_mod_cast h1
    linarith

theorem indepOpt_completeOn {U : Finset (Fin n)} (hU : U.Nonempty) :
    indepOpt (completeOn U) = 1 := by
  obtain ⟨u, hu⟩ := hU
  refine le_antisymm (ciSup_le fun S => indepValue_completeOn_le_one U S) ?_
  have h1 : indepValue (completeOn U) {u} = 1 :=
    indepValue_completeOn_of_card_one (by
      rw [Finset.inter_singleton_of_mem hu, Finset.card_singleton])
  rw [← h1]
  exact le_ciSup (Set.finite_range fun S => indepValue (completeOn U) S).bddAbove {u}

theorem indepOpt_completeOn_empty : indepOpt (completeOn (∅ : Finset (Fin n))) = 0 := by
  unfold indepOpt
  have e : ∀ S : Finset (Fin n), indepValue (completeOn ∅) S = 0 := fun S =>
    indepValue_completeOn_of_disjoint (Finset.disjoint_empty_left S)
  simp [e]

/-- **Independent sets in the uniform model.** For `0 < ρ ≤ 1`, a linear program for the maximum
independent set problem on the graphs with vertices among `n` given ones, with the completeness
guarantee `α(G) / ρ`, has at least `2 ^ (n ρ / 8) - 1` inequalities. -/
theorem independentSet_uniform (n : ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (r : ℕ)
    (h : fcLP 1 (indepValue (n := n)) (fun G => indepOpt G / ρ) indepOpt ≤ r) :
    (2 : ℝ) ^ ((n : ℝ) * ρ / 8) ≤ r + 1 := by
  classical
  rw [(problem_factorization 1 one_ne_zero _ _ _).1] at h
  have hsound : ∀ G : SubGraph n, IsSoundInstance 1 indepValue indepOpt G := fun G S => by
    rw [one_mul, one_mul]
    exact le_ciSup (Set.finite_range fun S => indepValue G S).bddAbove S
  set M₀ : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
    (problemSlack 1 (indepValue (n := n)) (fun G => indepOpt G / ρ) indepOpt).submatrix
      (fun U => ⟨completeOn U, hsound _⟩) id with hM₀
  have hM₀_apply : ∀ U S, M₀ U S = indepOpt (completeOn U) / ρ - indepValue (completeOn U) S :=
    fun U S => by
      simp [hM₀, problemSlack]
  have h1 : lpRank M₀ ≤ r := ((rank_submatrix _ _ _).2).trans h
  set N : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
    fun U S => M₀ U S + (if U = ∅ then 1 / ρ else 0) with hN
  have h2 : lpRank N ≤ r :=
    (Lemmata.ExtendedFormulations.Proof.lpRank_shift_le M₀ _ fun U => by
      split_ifs <;> positivity).trans h1
  have h3 : nonnegRank N ≤ ((r + 1 : ℕ) : ℕ∞) :=
    ((lpRank_bounds N).2).trans (by
      push_cast
      exact add_le_add_left h2 1)
  have hinv : 1 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ0]
    linarith
  have hNe : ∀ S, N ∅ S = 1 / ρ := fun S => by
    simp only [hN, hM₀_apply, indepOpt_completeOn_empty,
      indepValue_completeOn_of_disjoint (Finset.disjoint_empty_left S), ite_true]
    ring
  have hNn : ∀ U S, U ≠ ∅ → N U S = 1 / ρ - indepValue (completeOn U) S := fun U S hU => by
    simp only [hN, hM₀_apply, indepOpt_completeOn (Finset.nonempty_iff_ne_empty.mpr hU), hU,
      ite_false]
    ring
  have hN0 : ∀ U S, 0 ≤ N U S := fun U S => by
    by_cases hU : U = ∅
    · rw [hU, hNe]
      positivity
    · rw [hNn U S hU]
      linarith [indepValue_completeOn_le_one U S]
  have hNd : ∀ U S, Disjoint U S → N U S = 1 / ρ := fun U S hd => by
    by_cases hU : U = ∅
    · rw [hU, hNe]
    · rw [hNn U S hU, indepValue_completeOn_of_disjoint hd, sub_zero]
  have hN1 : ∀ U S, (U ∩ S).card = 1 → N U S = 1 / ρ - 1 := fun U S hc => by
    have hU : U ≠ ∅ := by
      rintro rfl
      simp at hc
    rw [hNn U S hU, indepValue_completeOn_of_card_one hc]
  have key := nonnegRank_shifted_udisj N (1 / ρ) (by positivity) hN0 hNd hN1 (r + 1)
  by_contra hcon
  push Not at hcon
  have hlt : ((r + 1 : ℕ) : ℝ) < 2 ^ ((Fintype.card (Fin n) : ℝ) / (8 * (1 / ρ))) := by
    have e : (Fintype.card (Fin n) : ℝ) / (8 * (1 / ρ)) = (n : ℝ) * ρ / 8 := by
      rw [Fintype.card_fin]
      field_simp
    rw [e]
    push_cast
    exact hcon
  exact absurd h3 (not_le.mpr (key hlt))

end Proof

end Lemmata.AffineReductions
