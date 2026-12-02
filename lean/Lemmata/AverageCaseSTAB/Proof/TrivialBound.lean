module

public import Lemmata.AverageCaseSTAB.Proof.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The number of vertices is a lower bound

The slack matrix of the stable set problem of a graph on `n` vertices has the rows of the
one-element sets `{i}` and the columns of the stable sets `∅` and `{j}`. The difference of the
column of `∅` and the column of `{j}` is the `j`-th unit vector on these rows, whatever the
shift of an LP factorization is. So an LP factorization with `r` terms factors the identity
matrix of size `n` through `r` dimensions, and `n ≤ r`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The LP rank of the slack matrix of the stable set problem is at least the number of
vertices. -/
theorem card_le_of_lpRank (G : SimpleGraph V) (r : ℕ)
    (hr : lpRank (problemSlack 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => 1 * independentSetOpt G W) (fun W => independentSetOpt G W)) ≤ r) :
    Fintype.card V ≤ r := by
  obtain ⟨T, U, μ, -, -, -, hM⟩ := lpRank_le_iff.mp hr
  have hsound : ∀ W : Finset V, IsSoundInstance 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => independentSetOpt G W) W := fun W I => by
    rw [one_mul, one_mul]
    exact le_independentSetOpt G W I
  have hind : ∀ j : V, IsIndependentSet G ({j} : Finset V) := fun j a ha b hb => by
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact G.irrefl
  have hempty : IsIndependentSet G (∅ : Finset V) := fun a ha =>
    absurd ha (Finset.notMem_empty a)
  let A : Matrix V (Fin r) ℝ := fun i k => T ⟨{i}, hsound _⟩ k
  let X : Matrix (Fin r) V ℝ := fun k j => U k ⟨∅, hempty⟩ - U k ⟨{j}, hind j⟩
  have hAX : A * X = 1 := by
    ext i j
    have h1 := hM ⟨{i}, hsound _⟩ ⟨∅, hempty⟩
    have h2 := hM ⟨{i}, hsound _⟩ ⟨{j}, hind j⟩
    simp only [problemSlack, one_mul] at h1 h2
    have h3 : (((∅ : Finset V) ∩ {i}).card : ℝ) = 0 := by simp
    have h4 : ((({j} : Finset V) ∩ {i}).card : ℝ) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h3] at h1
    rw [h4] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A, X, mul_sub, Finset.sum_sub_distrib]
    linarith
  have h1 : (1 : Matrix V V ℝ).rank = Fintype.card V := Matrix.rank_one
  have h2 := Matrix.rank_mul_le_left A X
  have h3 := Matrix.rank_le_card_width A
  rw [hAX, h1] at h2
  rw [Fintype.card_fin] at h3
  exact h2.trans h3

namespace Proof

/-- **The number of vertices is a lower bound.** The formulation complexity of the stable set
problem of a finite graph is at least its number of vertices. -/
theorem card_le_fcIndependentSet (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ fcIndependentSet G 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  have hle : fcIndependentSet G 1 ≤ r := hr.symm.le
  unfold fcIndependentSet at hle
  rw [(problem_factorization 1 one_ne_zero _ _ _).1] at hle
  have h1 := card_le_of_lpRank G r hle
  rw [← hr] at h
  exact absurd (by exact_mod_cast h : r < Fintype.card V) (not_lt.mpr h1)

end Proof

end Lemmata.AverageCaseSTAB
