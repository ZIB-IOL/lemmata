module

public import Lemmata.GF128Rank.Field
public import Lemmata.GF128Rank.PackedOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- A packed binary row as the corresponding vector over the base field. -/
def rowVector {n : ℕ} (a : BitVec n) (i : Fin n) : F₂ :=
  if a.getLsbD i.val then 1 else 0

theorem rowVector_packBits {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    rowVector (packBits f) i = if f i then 1 else 0 := by
  rw [rowVector, getLsbD_packBits]

@[simp] theorem rowVector_zero {n : ℕ} : rowVector (0#n) = 0 := by
  ext i
  simp [rowVector]

theorem rowVector_xor {n : ℕ} (a b : BitVec n) :
    rowVector (a ^^^ b) = rowVector a + rowVector b := by
  ext i
  simp only [rowVector, Pi.add_apply, BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;>
    simp [CharTwo.add_self_eq_zero]

theorem rowVector_injective {n : ℕ} : Function.Injective (@rowVector n) := by
  intro a b hab
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := congrFun hab ⟨i, hi⟩
  change (if a.getLsbD i then (1 : F₂) else 0) = (if b.getLsbD i then 1 else 0) at hh
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> rw [ha, hb] at hh <;> simp_all

private theorem inSpanTwo_iff {n : ℕ} (a b x : BitVec n) :
    inSpanTwo a b x = true ↔ rowVector x ∈ span F₂ {rowVector a, rowVector b} := by
  simp only [inSpanTwo, Bool.or_eq_true, beq_iff_eq, mem_span_pair]
  constructor
  · rintro (((rfl | rfl) | rfl) | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp [rowVector_xor]⟩
  · rintro ⟨u, v, he⟩
    rcases eq_zero_or_one u with rfl | rfl <;> rcases eq_zero_or_one v with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (rowVector_injective (by simpa using he.symm))))
    · exact Or.inl (Or.inr (rowVector_injective (by simpa using he.symm)))
    · exact Or.inl (Or.inl (Or.inr (rowVector_injective (by simpa using he.symm))))
    · exact Or.inr (rowVector_injective (by simpa [rowVector_xor] using he.symm))

def rowSpan {n : ℕ} (rows : List (BitVec n)) : Submodule F₂ (Fin n → F₂) :=
  span F₂ (rowVector '' {row | row ∈ rows})

theorem dim_span_pair_le {V : Type*} [AddCommGroup V] [Module F₂ V] (a b : V) :
    finrank F₂ (span F₂ {a, b}) ≤ 2 := by
  classical
  have hh := (finrank_span_finset_le_card (R := F₂) ({a, b} : Finset V)).trans Finset.card_le_two
  have hset : (({a, b} : Finset V) : Set V) = {a, b} := by
    ext x
    simp
  rw [← hset]
  exact hh

/-- Distinct nonzero vectors over the binary field span a plane. -/
theorem dim_span_pair {V : Type*} [AddCommGroup V] [Module F₂ V]
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    finrank F₂ (span F₂ {a, b}) = 2 := by
  let v : Fin 2 → V := fun i => if i = 0 then a else b
  have hh : LinearIndependent F₂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    rw [Fin.sum_univ_two] at hw
    change w 0 • (if (0 : Fin 2) = 0 then a else b) +
      w 1 • (if (1 : Fin 2) = 0 then a else b) = 0 at hw
    simp only [ite_true, one_ne_zero, ite_false] at hw
    rcases eq_zero_or_one (w 0) with h₀ | h₀ <;>
      rcases eq_zero_or_one (w 1) with h₁ | h₁ <;> simp only [h₀, h₁, zero_smul, one_smul,
        zero_add, add_zero] at hw
    · exact Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
    · exact (hb hw).elim
    · exact (ha hw).elim
    · have hba : a = b := by
        have hbb : b + b = 0 := by
          simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]
        exact add_right_cancel (hw.trans hbb.symm)
      exact (hab hba).elim
  have hv : Set.range v = {a, b} := by
    ext x
    simp [v, Fin.exists_fin_two, eq_comm]
  rw [← hv, finrank_span_eq_card hh, Fintype.card_fin]

/-- Soundness and completeness of the packed rank test for binary row spans. -/
theorem packedRankLETwo_iff {n : ℕ} (rows : List (BitVec n)) :
    packedRankLETwo rows = true ↔ finrank F₂ (rowSpan rows) ≤ 2 := by
  classical
  have hspan (a b : BitVec n)
      (hm : ∀ x ∈ rows, inSpanTwo a b x = true) :
      rowSpan rows ≤ span F₂ {rowVector a, rowVector b} := by
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (inSpanTwo_iff a b x).mp (hm x hx)
  unfold packedRankLETwo
  split
  · rename_i hfirst
    simp only [List.find?_eq_none, Bool.not_eq_true', Bool.eq_false_iff,
      beq_iff_eq, not_not] at hfirst
    exact ⟨fun _ => (finrank_mono (hspan 0 0 fun x hx => by
      simp [inSpanTwo, hfirst x hx])).trans (dim_span_pair_le _ _), fun _ => rfl⟩
  · rename_i a ha
    split
    · rename_i hsecond
      simp only [List.find?_eq_none, Bool.not_eq_true', Bool.eq_false_iff, not_not,
        Bool.or_eq_true, beq_iff_eq] at hsecond
      exact ⟨fun _ => (finrank_mono (hspan a 0 fun x hx => by
        rcases hsecond x hx with rfl | rfl <;> simp [inSpanTwo])).trans
        (dim_span_pair_le _ _), fun _ => rfl⟩
    · rename_i b hb
      have ha_mem := List.mem_of_find?_eq_some ha
      have hb_mem := List.mem_of_find?_eq_some hb
      have ha_nz : a ≠ 0 := by simpa using List.find?_some ha
      have hb_nz : b ≠ 0 ∧ b ≠ a := by
        simpa [Bool.or_eq_true, not_or] using List.find?_some hb
      have hdim := dim_span_pair (a := rowVector a) (b := rowVector b)
        (by simpa using rowVector_injective.ne ha_nz)
        (by simpa using rowVector_injective.ne hb_nz.1)
        (rowVector_injective.ne hb_nz.2.symm)
      rw [List.all_eq_true]
      constructor
      · intro hh
        exact (finrank_mono (hspan a b hh)).trans hdim.le
      · intro hh
        have hle : span F₂ {rowVector a, rowVector b} ≤ rowSpan rows := by
          apply span_le.mpr
          intro y hy
          rcases (show y = rowVector a ∨ y = rowVector b by simpa using hy) with rfl | rfl
          · exact subset_span ⟨a, ha_mem, rfl⟩
          · exact subset_span ⟨b, hb_mem, rfl⟩
        have he := eq_of_le_of_finrank_le hle (hh.trans hdim.ge)
        intro x hx
        exact (inSpanTwo_iff a b x).mpr (he ▸ subset_span ⟨x, hx, rfl⟩)

/-- The packed rank test agrees with Mathlib matrix rank. -/
theorem packedRankLETwo_iff_matrixRank {m n : ℕ} (rows : Fin m → BitVec n) :
    packedRankLETwo (List.ofFn rows) = true ↔
      Matrix.rank (Matrix.of fun i j => rowVector (rows i) j) ≤ 2 := by
  rw [packedRankLETwo_iff, Matrix.rank_eq_finrank_span_row]
  have hspan : rowSpan (List.ofFn rows) =
      span F₂ (Set.range (Matrix.of fun i j => rowVector (rows i) j).row) := by
    unfold rowSpan
    congr 1
    ext x
    simp [Matrix.row, List.mem_ofFn]
    rfl
  rw [hspan]

/-- Decode a row-major bit mask, as used in the reference seed and incidence files. -/
def matrixOfPacked {m n : ℕ} (word : BitVec (m * n)) : Matrix (Fin m) (Fin n) F₂ :=
  Matrix.of fun i j => if word.getLsbD (i.val * n + j.val) then 1 else 0

theorem packedRows_eq_matrix {m n : ℕ} (word : BitVec (m * n)) :
    Matrix.of (fun i j => rowVector (packedRows word i) j) = matrixOfPacked word := by
  ext i j
  simp [rowVector, packedRows, matrixOfPacked]

theorem packedRankLETwo_iff_packedMatrix {m n : ℕ} (word : BitVec (m * n)) :
    packedRankLETwo (List.ofFn (packedRows word)) = true ↔ (matrixOfPacked word).rank ≤ 2 := by
  rw [packedRankLETwo_iff_matrixRank, packedRows_eq_matrix]

end Lemmata.GF128Rank
