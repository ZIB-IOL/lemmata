module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Logic.Equiv.Embedding

@[expose] public section

/-!
# Counting injective maps

The number of injective maps from `W` to `V` that send a given set of `j` elements into a given
set of `a` elements is `a (a - 1) ⋯ (a - j + 1)` times the number of ways to continue. Compared
with the number of all injective maps this is at most a fraction `(a / n) ^ j` if `a ≤ n`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The number of injective maps that send a set `T` into a set `A`. -/
theorem card_embedding_mapsTo (T : Finset W) (A : Finset V) :
    (univ.filter fun f : W ↪ V => ∀ x ∈ T, f x ∈ A).card =
      A.card.descFactorial T.card *
        (Fintype.card V - T.card).descFactorial (Fintype.card W - T.card) := by
  classical
  let e : (W ↪ V) ≃ Σ h : {x // x ∈ T} ↪ V, {x // x ∉ T} ↪ ↥(Set.range h)ᶜ :=
    (Equiv.embeddingCongr (Equiv.sumCompl (· ∈ T)).symm (Equiv.refl V)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  have he : ∀ (f : W ↪ V) (a : {x // x ∈ T}), (e f).1 a = f a.1 := fun f a => rfl
  have hfib : ∀ h : {x // x ∈ T} ↪ V, Fintype.card ({x // x ∉ T} ↪ ↥(Set.range h)ᶜ) =
      (Fintype.card V - T.card).descFactorial (Fintype.card W - T.card) := by
    intro h
    rw [Fintype.card_embedding_eq, Fintype.card_compl_set,
      Set.card_range_of_injective h.injective, Fintype.card_subtype_compl, Fintype.card_coe]
  have hbase : (univ.filter fun h : {x // x ∈ T} ↪ V => ∀ a, h a ∈ A).card =
      A.card.descFactorial T.card := by
    have h1 : (univ.filter fun h : {x // x ∈ T} ↪ V => ∀ a, h a ∈ A).card =
        Fintype.card {h : {x // x ∈ T} ↪ V // ∀ a, h a ∈ (A : Set V)} := by
      rw [Fintype.card_subtype]
      rfl
    rw [h1, Fintype.card_congr (Equiv.codRestrict {x // x ∈ T} (A : Set V)),
      Fintype.card_embedding_eq]
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [Finset.card_filter, ← hbase, Finset.card_filter, Finset.sum_mul]
  rw [Fintype.sum_equiv e (fun f : W ↪ V => if ∀ x ∈ T, f x ∈ A then 1 else 0)
    (fun s => if ∀ a, s.1 a ∈ A then 1 else 0) (fun f => by
      have : (∀ x ∈ T, f x ∈ A) ↔ ∀ a, (e f).1 a ∈ A := by
        simp only [he, Subtype.forall]
      simp only [this]), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  change ∑ _y : {x // x ∉ T} ↪ ↥(Set.range h)ᶜ, (if ∀ a, h a ∈ A then 1 else 0) = _
  rw [Finset.sum_const, Finset.card_univ, hfib, smul_eq_mul, Nat.mul_comm]

/-- Falling factorials and powers: `v (v - 1) ⋯ (v - j + 1) / (n (n - 1) ⋯ (n - j + 1))` is at
most `(v / n) ^ j` if `v ≤ n`. -/
theorem descFactorial_mul_pow_le {v n : ℕ} (h : v ≤ n) (j : ℕ) :
    v.descFactorial j * n ^ j ≤ v ^ j * n.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (v - j) * n ≤ v * (n - j) := by
      rcases Nat.lt_or_ge v j with hj | hj
      · rw [Nat.sub_eq_zero_of_le hj.le, zero_mul]
        exact Nat.zero_le _
      · have h2 : v * j ≤ j * n := by
          rw [Nat.mul_comm v j]
          exact Nat.mul_le_mul_left j h
        rw [Nat.sub_mul, Nat.mul_sub]
        exact Nat.sub_le_sub_left h2 _
    calc (v - j) * v.descFactorial j * (n ^ j * n)
        = (v - j) * n * (v.descFactorial j * n ^ j) := by ring
      _ ≤ v * (n - j) * (v ^ j * n.descFactorial j) := Nat.mul_le_mul h1 ih
      _ = v ^ j * v * ((n - j) * n.descFactorial j) := by ring

end Lemmata.AverageCaseSTAB
