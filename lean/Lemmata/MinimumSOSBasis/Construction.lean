module

public import Lemmata.MinimumSOSBasis.LowerBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

/-- Zero padding along an injective coordinate map. -/
def embedMatrix {ι κ : Type*} [Fintype ι] (f : ι → κ) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  fun a b => ∑ i, ∑ j, if f i = a ∧ f j = b then M i j else 0

theorem embedMatrix_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : (embedMatrix f M).PosSemidef := by
  classical
  let A : Matrix κ ι ℝ := fun a i => if f i = a then 1 else 0
  have he : embedMatrix f M = A * M * Aᴴ := by
    ext a b
    simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, A,
      star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    split_ifs <;> simp_all
  rw [he]
  exact hM.mul_mul_conjTranspose_same A

lemma embedMatrix_apply {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (hf : Function.Injective f) (M : Matrix ι ι ℝ) (i j : ι) :
    embedMatrix f M (f i) (f j) = M i j := by
  classical
  simp [embedMatrix, hf.eq_iff, ite_and]

lemma embedMatrix_diagonal {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (hf : Function.Injective f) (M : Matrix ι ι ℝ) (a : κ) :
    embedMatrix f M a a = ∑ i, if f i = a then M i i else 0 := by
  classical
  apply sum_congr rfl
  intro i _
  by_cases hi : f i = a
  · simp only [hi, true_and, ite_true]
    have he : ∀ j, f j = a ↔ j = i := fun j => by rw [← hi, hf.eq_iff]
    simp [he]
  · simp [hi]

def partitionMatrix (C : Setoid (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if C.r i j then 1 else 0

theorem partitionMatrix_psd (C : Setoid (Fin n)) : (partitionMatrix C).PosSemidef := by
  classical
  let B : Matrix (Fin n) (Quotient C) ℝ := fun i c => if Quotient.mk C i = c then 1 else 0
  have he : partitionMatrix C = B * Bᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, star_trivial]
    simp only [mul_ite, mul_one, mul_zero]
    simp [partitionMatrix, Quotient.eq, eq_comm]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose B

def mixedWeight (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) (p : Pair n) : ℝ :=
  if p ∈ crossing G C then 2 else 0

def partitionGram (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) : Gram n :=
  embedMatrix square (partitionMatrix C) +
  embedMatrix (fun p : Pair n => mixed p.val.1 p.val.2) (Matrix.diagonal (mixedWeight G C))

theorem partitionGram_psd (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) :
    (partitionGram G C).PosSemidef := by
  apply Matrix.PosSemidef.add
  · exact embedMatrix_posSemidef square (partitionMatrix_psd C)
  · apply embedMatrix_posSemidef
    apply Matrix.PosSemidef.diagonal
    intro p
    simp only [mixedWeight]
    split_ifs <;> norm_num

lemma gramPolynomial_add (Q R : Gram n) :
    gramPolynomial (Q + R) = gramPolynomial Q + gramPolynomial R := by
  simp [gramPolynomial, map_add, Finset.sum_add_distrib]

lemma gramPolynomial_embed {ι : Type*} [Fintype ι] (f : ι → Basis n)
    (M : Matrix ι ι ℝ) :
    gramPolynomial (embedMatrix f M) =
      ∑ i, ∑ j, MvPolynomial.monomial ((f i).val + (f j).val) (M i j) := by
  classical
  simp only [gramPolynomial, embedMatrix, map_sum]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  simp [apply_ite, ite_and]

lemma gramPolynomial_embed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Basis n) (d : ι → ℝ) :
    gramPolynomial (embedMatrix f (Matrix.diagonal d)) =
      ∑ i, MvPolynomial.monomial ((f i).val + (f i).val) (d i) := by
  rw [gramPolynomial_embed]
  simp [Matrix.diagonal_apply, apply_ite]

lemma sum_pairs {A : Type*} [AddCommMonoid A] (f : Fin n → Fin n → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      ∑ (p : Pair n), (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  classical
  have hp : ∀ g : Fin n → Fin n → A,
      (∑ (p : Pair n), g p.val.1 p.val.2) = ∑ i, ∑ j, if i < j then g i j else 0 := by
    intro g
    rw [← Finset.sum_subtype (univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (by simp) (fun p => g p.1 p.2)]
    simp [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hp (fun i j => f i j + f j i)]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  have hd : (∑ i, f i i) = ∑ i, ∑ j, if i = j then f i j else 0 := by simp
  rw [hd]
  have hs : (∑ i, ∑ j, if i < j then f j i else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by rw [Finset.sum_comm]
  rw [hs]
  simp only [← Finset.sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt_of_ge h.le]
  · subst j; simp
  · simp [h, h.ne', not_lt_of_ge h.le]

theorem partitionGram_polynomial (G : SimpleGraph (Fin n)) (C : Setoid (Fin n))
    (hC : IsCliquePartition G C) : gramPolynomial (partitionGram G C) = graphPolynomial G := by
  classical
  rw [partitionGram, gramPolynomial_add, gramPolynomial_embed, gramPolynomial_embed_diagonal]
  rw [sum_pairs]
  simp only [square, mixed, Subtype.coe_mk]
  have hdiag : ∀ i : Fin n, Finsupp.single i 2 + Finsupp.single i 2 = Finsupp.single i 4 := by
    intro i; simp [← Finsupp.single_add]
  simp only [hdiag, partitionMatrix, C.refl, ite_true]
  unfold graphPolynomial
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro p _
  have hm : (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1) +
      (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1) =
        Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 := by
    simp [add_add_add_comm, ← Finsupp.single_add]
  rw [hm, add_comm (Finsupp.single p.val.2 2) (Finsupp.single p.val.1 2)]
  rw [← map_add, ← map_add]
  congr 1
  have hsym : C.r p.val.2 p.val.1 ↔ C.r p.val.1 p.val.2 := ⟨C.symm, C.symm⟩
  simp only [mixedWeight, crossing, mem_filter, mem_univ, true_and, hsym]
  by_cases hr : C.r p.val.1 p.val.2
  · have he := hC _ _ p.property.ne hr
    norm_num [hr, he]
  · simp [hr]

theorem partitionGram_square_diagonal (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) (i : Fin n) :
    partitionGram G C (square i) (square i) = 1 := by
  rw [partitionGram, Matrix.add_apply, embedMatrix_apply square square_injective]
  rw [embedMatrix_diagonal _ mixed_injective]
  have hne : ∀ p : Pair n, mixed p.val.1 p.val.2 ≠ square i :=
    fun p => (square_ne_mixed i p).symm
  simp [hne, partitionMatrix]

theorem partitionGram_mixed_diagonal (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) (p : Pair n) :
    partitionGram G C (mixed p.val.1 p.val.2) (mixed p.val.1 p.val.2) = mixedWeight G C p := by
  rw [partitionGram, Matrix.add_apply, embedMatrix_apply _ mixed_injective]
  rw [embedMatrix_diagonal _ square_injective]
  simp [square_ne_mixed]

theorem partitionGram_support (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) :
    diagonalSupport (partitionGram G C) =
      univ.image square ∪ (crossing G C).image (fun p => mixed p.val.1 p.val.2) := by
  classical
  apply Subset.antisymm
  · intro a ha
    obtain ⟨_, hqa⟩ := mem_filter.mp ha
    by_contra hn
    have hn₁ : a ∉ univ.image square := fun h => hn (mem_union_left _ h)
    have hn₂ : a ∉ (crossing G C).image (fun p => mixed p.val.1 p.val.2) :=
      fun h => hn (mem_union_right _ h)
    have hs : ∀ i : Fin n, square i ≠ a := by
      intro i hi; exact hn₁ (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    have hm : ∀ p : Pair n, p ∈ crossing G C → mixed p.val.1 p.val.2 ≠ a := by
      intro p hp hi; exact hn₂ (mem_image.mpr ⟨p, hp, hi⟩)
    apply hqa
    rw [partitionGram, Matrix.add_apply, embedMatrix_diagonal _ square_injective,
      embedMatrix_diagonal _ mixed_injective]
    simp only [hs, ite_false, Finset.sum_const_zero, zero_add, Matrix.diagonal_apply_eq]
    apply sum_eq_zero
    intro p _
    by_cases hp : p ∈ crossing G C
    · simp [hm p hp]
    · simp [mixedWeight, hp]
  · intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ha with hs | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      rw [partitionGram_square_diagonal]; norm_num
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      rw [partitionGram_mixed_diagonal]
      simp [mixedWeight, hp]

theorem partitionGram_support_card (G : SimpleGraph (Fin n)) (C : Setoid (Fin n)) :
    (diagonalSupport (partitionGram G C)).card = n + (crossing G C).card := by
  classical
  rw [partitionGram_support, card_union_of_disjoint]
  · rw [card_image_of_injective _ square_injective,
      card_image_of_injective _ mixed_injective]
    simp
  · apply disjoint_left.mpr
    intro a hs hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨p, _, hp⟩ := mem_image.mp hm
    exact square_ne_mixed i p hp.symm

theorem partition_gram {G : SimpleGraph (Fin n)} {C : Setoid (Fin n)}
    (hC : IsCliquePartition G C) :
    Feasible G (partitionGram G C) ∧
      (diagonalSupport (partitionGram G C)).card = n + (crossing G C).card :=
  ⟨⟨partitionGram_psd G C, partitionGram_polynomial G C hC⟩, partitionGram_support_card G C⟩

end Lemmata.MinimumSOSBasis
