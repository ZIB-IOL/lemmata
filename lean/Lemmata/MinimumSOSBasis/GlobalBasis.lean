module

public import Lemmata.MinimumSOSBasis.Statement
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Finset MvPolynomial MonomialOrder
open scoped Matrix MatrixOrder MonomialOrder

noncomputable section
namespace Lemmata.MinimumSOSBasis

variable {n : ℕ}
local notation "Poly" => MvPolynomial (Fin n) ℝ

/-- At the greatest degree-lex exponent occurring among the summands, the
coefficient at twice this exponent is a sum of real squares without cancellation. -/
theorem sos_summand_degree_le {r d : ℕ} (h : Fin r → Poly)
    (hp : (∑ i, (h i) ^ 2).totalDegree ≤ 2 * d) (i : Fin r) :
    (h i).totalDegree ≤ d := by
  classical
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun k => degLex.toSyn (degLex.degree (h k)))
    ⟨i, mem_univ i⟩
  let a := degLex.degree (h j)
  have hmax (k) : degLex.degree (h k) ≼[degLex] a := hj k (mem_univ k)
  apply (degLex_totalDegree_monotone (hmax i)).trans
  by_contra! hbig
  have hn : h j ≠ 0 := by
    intro hz
    simp [hz] at hbig
  have hc : (∑ k, (h k) ^ 2).coeff (a + a) = ∑ k, ((h k).coeff a) ^ 2 := by
    simp only [coeff_sum, pow_two]
    exact sum_congr rfl fun k _ => degLex.coeff_mul_of_add_of_degree_le (hmax k) (hmax k)
  have hmem : a + a ∈ (∑ k, (h k) ^ 2).support := by
    rw [mem_support_iff, hc]
    intro hz
    have hjz := ((Finset.sum_sq_eq_zero_iff univ (fun k => (h k).coeff a)).mp hz) j (mem_univ j)
    exact (degLex.leadingCoeff_ne_zero_iff.mpr hn) hjz
  have hle : (a + a).degree ≤ (∑ k, (h k) ^ 2).totalDegree := le_totalDegree hmem
  simp only [map_add, a, degree_degLexDegree] at hle
  omega

private def rowPolynomial (c : Basis n → ℝ) : Poly :=
  ∑ a, monomial a.val (c a)

private lemma coeff_rowPolynomial (c : Basis n → ℝ) (a : Basis n) :
    (rowPolynomial c).coeff a.val = c a := by
  classical
  simp [rowPolynomial, coeff_monomial, Subtype.val_inj]

private lemma coeff_rowPolynomial_of_high_degree (c : Basis n → ℝ) (a : Exponent n)
    (ha : ¬ a.degree ≤ 2) : (rowPolynomial c).coeff a = 0 := by
  classical
  have hn (b : Basis n) : b.val ≠ a := fun e => ha (e ▸ b.property)
  simp [rowPolynomial, coeff_monomial, hn]

private lemma rowPolynomial_coeff (h : Poly) (hd : h.totalDegree ≤ 2) :
    rowPolynomial (fun a => h.coeff a.val) = h := by
  ext a
  by_cases ha : a.degree ≤ 2
  · exact coeff_rowPolynomial _ ⟨a, ha⟩
  · rw [coeff_rowPolynomial_of_high_degree _ _ ha]
    exact (coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hd (lt_of_not_ge ha))).symm

/-- Expanding the row squares gives exactly the ordered monomial collisions in the Gram map. -/
private lemma gram_factor {ι : Type*} [Fintype ι] (C : Matrix ι (Basis n) ℝ) :
    gramPolynomial (Cᴴ * C) = ∑ i, (rowPolynomial (C i)) ^ 2 := by
  classical
  simp only [gramPolynomial, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    map_sum, rowPolynomial, pow_two, sum_mul, mul_sum, monomial_mul_monomial]
  calc
    _ = ∑ a : Basis n, ∑ i : ι, ∑ b : Basis n,
        monomial (a.val + b.val) (C i a * C i b) := by
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
    _ = ∑ i : ι, ∑ a : Basis n, ∑ b : Basis n,
        monomial (a.val + b.val) (C i a * C i b) := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

private lemma gram_factor_diagonal {ι : Type*} [Fintype ι] (C : Matrix ι (Basis n) ℝ)
    (a : Basis n) : (Cᴴ * C) a a = 0 ↔ ∀ i, C i a = 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Finset.sum_mul_self_eq_zero_iff, mem_univ, forall_const]

/-- Every quartic SOS basis yields a canonical Gram matrix using at most its monomials. -/
private lemma canonical_of_global {p : Poly} {t : ℕ} (hp : p.totalDegree ≤ 4)
    (hs : HasSOSBasis p t) :
    ∃ Q : Gram n, Q.PosSemidef ∧ gramPolynomial Q = p ∧ (diagonalSupport Q).card ≤ t := by
  classical
  obtain ⟨S, hS, r, h, hsub, he⟩ := hs
  let C : Matrix (Fin r) (Basis n) ℝ := fun i a => (h i).coeff a.val
  have hd (i) : (h i).totalDegree ≤ 2 := sos_summand_degree_le h (he ▸ hp) i
  refine ⟨Cᴴ * C, Matrix.posSemidef_conjTranspose_mul_self C, ?_, ?_⟩
  · rw [gram_factor, ← he]
    exact sum_congr rfl fun i _ => congrArg (· ^ 2) (rowPolynomial_coeff _ (hd i))
  · let e : Basis n ↪ Exponent n := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (diagonalSupport (Cᴴ * C)).map e ⊆ S := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      by_contra hn
      apply (mem_filter.mp hb).2
      apply (gram_factor_diagonal C b).mpr
      exact fun i => not_ne_iff.mp fun hc => hn (hsub i (mem_support_iff.mpr hc))
    simpa using (card_le_card hmap).trans hS

private lemma global_of_canonical {p : Poly} {t : ℕ} {Q : Gram n}
    (hQ : Q.PosSemidef) (hp : gramPolynomial Q = p) (ht : (diagonalSupport Q).card ≤ t) :
    HasSOSBasis p t := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hp ht
  let e : Basis n ↪ Exponent n := ⟨Subtype.val, Subtype.val_injective⟩
  let rows := (Fintype.equivFin (Basis n)).symm
  refine ⟨(diagonalSupport (Cᴴ * C)).map e, by simpa only [card_map] using ht, _, fun i =>
    rowPolynomial (C (rows i)), ?_, ?_⟩
  · intro i a ha
    by_cases hdeg : a.degree ≤ 2
    · let b : Basis n := ⟨a, hdeg⟩
      refine mem_map.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      intro hz
      have hc := (gram_factor_diagonal C b).mp hz (rows i)
      exact (mem_support_iff.mp ha) ((coeff_rowPolynomial _ b).trans hc)
    · exact False.elim ((mem_support_iff.mp ha) (coeff_rowPolynomial_of_high_degree _ _ hdeg))
  · exact (Equiv.sum_comp rows (fun i => (rowPolynomial (C i)) ^ 2)).trans
      ((gram_factor C).symm.trans hp)

/-- Canonical Gram diagonal support and unrestricted real SOS monomial support
give exactly the same threshold for every polynomial of degree at most four. -/
theorem hasSOSBasis_iff_gram {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 4) (t : ℕ) :
    HasSOSBasis p t ↔
      ∃ Q : Gram n, Q.PosSemidef ∧ gramPolynomial Q = p ∧ (diagonalSupport Q).card ≤ t :=
  ⟨canonical_of_global hp, fun ⟨_, hQ, he, ht⟩ => global_of_canonical hQ he ht⟩

end Lemmata.MinimumSOSBasis
