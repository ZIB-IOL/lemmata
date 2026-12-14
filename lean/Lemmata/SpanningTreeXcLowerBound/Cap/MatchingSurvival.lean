module

public import Mathlib

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Finset

private def Respects {V : Type*} (es : List (V × V)) (R : Finset V) : Prop :=
  ∀ e ∈ es, ¬ (e.1 ∈ R ∧ e.2 ∉ R)

private def weight {V : Type*} (u : ℝ) (s R : Finset V) : ℝ :=
  u ^ #R * (1 - u) ^ (#s - #R)

private noncomputable def mass {V : Type*} (u : ℝ) (s : Finset V)
    (es : List (V × V)) : ℝ := by
  classical
  exact ∑ R ∈ s.powerset, if Respects es R then weight u s R else 0

private lemma respects_cons {V : Type*} (e : V × V) (es : List (V × V))
    (R : Finset V) :
    Respects (e :: es) R ↔ ¬ (e.1 ∈ R ∧ e.2 ∉ R) ∧ Respects es R := by
  simp [Respects]

private lemma respects_insert {V : Type*} [DecidableEq V] {a : V}
    {es : List (V × V)} (ha : a ∉ es.flatMap (fun e => [e.1, e.2]))
    (R : Finset V) : Respects es (insert a R) ↔ Respects es R := by
  have hf : ∀ e ∈ es, e.1 ≠ a ∧ e.2 ≠ a := by
    simpa [List.mem_flatMap, eq_comm] using ha
  unfold Respects
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  simp only [mem_insert, (hf e he).1, (hf e he).2, false_or]

private lemma three_weights (u : ℝ) (m r : ℕ) (hr : r ≤ m) :
    u ^ r * (1 - u) ^ (m + 2 - r) +
      u ^ (r + 1) * (1 - u) ^ (m + 1 - r) +
      u ^ (r + 2) * (1 - u) ^ (m - r) =
    (1 - u * (1 - u)) * (u ^ r * (1 - u) ^ (m - r)) := by
  rw [show m + 2 - r = (m - r) + 2 by omega,
    show m + 1 - r = (m - r) + 1 by omega]
  simp only [pow_add, pow_one, pow_two]
  ring

private lemma mass_cons {V : Type*} [DecidableEq V] (u : ℝ) (s : Finset V)
    (es : List (V × V)) (v w : V) (hvw : v ≠ w) (hv : v ∉ s) (hw : w ∉ s)
    (hves : v ∉ es.flatMap (fun e => [e.1, e.2]))
    (hwes : w ∉ es.flatMap (fun e => [e.1, e.2])) :
    mass u (insert v (insert w s)) ((v, w) :: es) =
      (1 - u * (1 - u)) * mass u s es := by
  classical
  have hvi : v ∉ insert w s := by simp [hvw, hv]
  unfold mass
  rw [sum_powerset_insert hvi, sum_powerset_insert hw, sum_powerset_insert hw]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun R hR => ?_
  have hRs : R ⊆ s := mem_powerset.mp hR
  have hvR : v ∉ R := notMem_mono hRs hv
  have hwR : w ∉ R := notMem_mono hRs hw
  have hvwR : v ∉ insert w R := by simp [hvw, hvR]
  by_cases hgood : Respects es R
  · simp only [respects_cons, respects_insert hves, respects_insert hwes]
    simp only [mem_insert, hvR, hwR, hvw, Ne.symm hvw, hgood,
      eq_self, false_or, true_or, false_and, true_and, and_true,
      not_false_eq_true, not_true_eq_false, ite_true, ite_false, zero_add]
    simp only [weight, card_insert_of_notMem hvi, card_insert_of_notMem hw,
      card_insert_of_notMem hwR, card_insert_of_notMem hvwR, Nat.add_sub_add_right]
    simpa only [Nat.add_assoc] using three_weights u #s #R (card_le_card hRs)
  · simp [respects_cons, respects_insert hves, respects_insert hwes, hgood]

private theorem mass_eq {V : Type*} [DecidableEq V] (u : ℝ) (es : List (V × V))
    (hes : (es.flatMap (fun e => [e.1, e.2])).Nodup) (s : Finset V)
    (hsub : ∀ e ∈ es, e.1 ∈ s ∧ e.2 ∈ s) :
    mass u s es = (1 - u * (1 - u)) ^ es.length := by
  classical
  induction es generalizing s with
  | nil =>
      simpa [mass, Respects, weight] using sum_pow_mul_eq_add_pow u (1 - u) s
  | cons e es ih =>
      rcases e with ⟨v, w⟩
      have hnd :
          (v ≠ w ∧ v ∉ es.flatMap (fun e => [e.1, e.2])) ∧
          w ∉ es.flatMap (fun e => [e.1, e.2]) ∧
          (es.flatMap (fun e => [e.1, e.2])).Nodup := by
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or] using hes
      rcases hnd with ⟨⟨hvw, hves⟩, hwes, htail⟩
      have hvfresh : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v := by
        simpa [List.mem_flatMap, eq_comm] using hves
      have hwfresh : ∀ e ∈ es, e.1 ≠ w ∧ e.2 ≠ w := by
        simpa [List.mem_flatMap, eq_comm] using hwes
      have hv : v ∈ s := (hsub (v, w) (by simp)).1
      have hw : w ∈ s := (hsub (v, w) (by simp)).2
      let t := (s.erase v).erase w
      have hvt : v ∉ t := by simp [t]
      have hwt : w ∉ t := by simp [t]
      have hs : insert v (insert w t) = s := by
        dsimp [t]
        rw [insert_erase (mem_erase.mpr ⟨Ne.symm hvw, hw⟩), insert_erase hv]
      have hsub' : ∀ e ∈ es, e.1 ∈ t ∧ e.2 ∈ t := by
        intro e he
        have hh := hsub e (List.mem_cons_of_mem (v, w) he)
        simp only [t, mem_erase]
        exact ⟨⟨(hwfresh e he).1, (hvfresh e he).1, hh.1⟩,
          ⟨(hwfresh e he).2, (hvfresh e he).2, hh.2⟩⟩
      rw [← hs, mass_cons u t es v w hvw hvt hwt hves hwes,
        ih htail t hsub', List.length_cons, pow_succ, mul_comm]

/-- For k vertex-disjoint oriented pairs (v, w), the u-biased mass of the masks R that respect all of
    them (never v ∈ R and w ∉ R) is exactly (1 - u(1-u))^k. -/
theorem matching_survival {V : Type*} [Fintype V] [DecidableEq V] (u : ℝ)
    (es : List (V × V)) (hes : (es.flatMap (fun e => [e.1, e.2])).Nodup) :
    ∑ R : Finset V,
        (if ∀ e ∈ es, ¬ (e.1 ∈ R ∧ e.2 ∉ R) then
          u ^ #R * (1 - u) ^ (Fintype.card V - #R) else 0)
      = (1 - u * (1 - u)) ^ es.length := by
  classical
  calc
    _ = mass u (univ : Finset V) es := by
      unfold mass Respects weight
      rw [powerset_univ, card_univ]
      refine sum_congr rfl fun R _ => ?_
      split_ifs <;> rfl
    _ = _ := mass_eq u es hes univ (by simp)

end Lemmata.SpanningTreeXcLowerBound.Cap

#print axioms Lemmata.SpanningTreeXcLowerBound.Cap.matching_survival
