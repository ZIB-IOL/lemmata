module

public import Lemmata.MinimumSOSBasis.Exponents

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

lemma fourth_ne_pair (i : Fin n) (p : Pair n) :
    Finsupp.single i 4 ≠ Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 := by
  intro h
  have hp := p.property.ne
  have he := DFunLike.congr_fun h p.val.1
  simp only [Finsupp.add_apply, Finsupp.single_apply] at he
  split_ifs at he <;> omega

lemma gram_coefficient (Q : Gram n) (d : Exponent n) :
    coefficient d (gramPolynomial Q) =
      ∑ a, ∑ b, if a.val + b.val = d then Q a b else 0 := by
  classical
  simp [coefficient, gramPolynomial, MvPolynomial.coeff_monomial, eq_comm]

lemma gram_coefficient_of_collisions (Q : Gram n) (d : Exponent n)
    (S : Finset (Basis n × Basis n))
    (hS : ∀ a b, a.val + b.val = d ↔ (a,b) ∈ S) :
    coefficient d (gramPolynomial Q) = ∑ p ∈ S, Q p.1 p.2 := by
  classical
  rw [gram_coefficient]
  rw [← Finset.sum_product' (f := fun (a b : Basis n) => if a.val + b.val = d then Q a b else 0)]
  simp_rw [hS]
  simp

theorem gram_fourth_coefficient (Q : Gram n) (i : Fin n) :
    coefficient (Finsupp.single i 4) (gramPolynomial Q) = Q (square i) (square i) := by
  classical
  rw [gram_coefficient_of_collisions Q _ {(square i, square i)}]
  · simp
  · intro a b
    simpa using fourth_collision a b i

theorem gram_pair_coefficient (Q : Gram n) (p : Pair n) :
    coefficient (Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2)
      (gramPolynomial Q) = Q (square p.val.1) (square p.val.2) +
      Q (square p.val.2) (square p.val.1) + Q (mixed p.val.1 p.val.2) (mixed p.val.1 p.val.2) := by
  classical
  have hs : square p.val.1 ≠ square p.val.2 :=
    fun h => p.property.ne (square_injective h)
  have hm := square_ne_mixed p.val.1 p
  have hm' := square_ne_mixed p.val.2 p
  rw [gram_coefficient_of_collisions Q _
    {(square p.val.1, square p.val.2), (square p.val.2, square p.val.1),
     (mixed p.val.1 p.val.2, mixed p.val.1 p.val.2)}]
  · simp [hs, hm, hm', add_assoc]
  · intro a b
    simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using pair_collision a b p

theorem graph_fourth_coefficient (G : SimpleGraph (Fin n)) (i : Fin n) :
    coefficient (Finsupp.single i 4) (graphPolynomial G) = 1 := by
  classical
  simp only [coefficient, graphPolynomial, AddMonoidAlgebra.coeff_add]
  simp [single_inj 4 (by decide), fun p => (fourth_ne_pair i p).symm]

theorem graph_pair_coefficient (G : SimpleGraph (Fin n)) (p : Pair n) :
    coefficient (Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2)
      (graphPolynomial G) = if G.Adj p.val.1 p.val.2 then 2 else 0 := by
  classical
  simp only [coefficient, graphPolynomial, AddMonoidAlgebra.coeff_add]
  have hne : ∀ i : Fin n,
      Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 ≠ Finsupp.single i 4 :=
    fun i => (fourth_ne_pair i p).symm
  simp [fun i => (hne i).symm, pair_inj 2 (by decide)]

theorem feasible_square_diagonal {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) (i : Fin n) : Q (square i) (square i) = 1 := by
  rw [← gram_fourth_coefficient Q i, hQ.2, graph_fourth_coefficient]

theorem feasible_pair_equation {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) (p : Pair n) :
    2 * Q (square p.val.1) (square p.val.2) +
      Q (mixed p.val.1 p.val.2) (mixed p.val.1 p.val.2) =
      if G.Adj p.val.1 p.val.2 then 2 else 0 := by
  have h := congrArg (coefficient
    (Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2)) hQ.2
  rw [gram_pair_coefficient, graph_pair_coefficient,
    ← symmetric hQ.1 (square p.val.1) (square p.val.2)] at h
  linarith

end Lemmata.MinimumSOSBasis
