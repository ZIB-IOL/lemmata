module

public import Lemmata.RollingBallRegret.FiniteOracle
public import Mathlib.Tactic

/-! Ordered minimizers agree across truncations whenever each discarded
candidate is strictly worse than a retained minimizer. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Hull
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem select_append (q b : Space n) (xs ys : List (Space n)) :
    select q b (xs++ys) = select q (select q b ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,select,ih]

private theorem change_fallback (q b c : Space n) (xs : List (Space n)) (hc : ⟪q,c⟫ ≤ ⟪q,b⟫)
    (strict : ⟪q,select q b xs⟫ < ⟪q,c⟫) : select q c xs = select q b xs := by
  induction xs with
  | nil => exact False.elim ((not_lt_of_ge hc) strict)
  | cons x xs ih =>
    by_cases h : ⟪q,x⟫ ≤ ⟪q,select q b xs⟫
    · simp only [select,ite_eq_left h] at strict ⊢
      apply ite_eq_left
      rcases List.mem_cons.mp (select_mem q c xs) with he | hm
      · rw [he]; exact strict.le
      · exact h.trans (select_min q b xs _ (List.mem_cons_of_mem _ hm))
    · simp only [select,ite_eq_right h] at strict ⊢
      rw [ih strict,ite_eq_right h]

theorem select_append_strict (q b : Space n) (xs ys : List (Space n))
    (h : ∀ y ∈ ys, ⟪q,select q b xs⟫ < ⟪q,y⟫) : select q b (xs++ys) = select q b xs := by
  rw [select_append]
  rcases List.mem_cons.mp (select_mem q b ys) with he | hm
  · rw [he]
  · exact change_fallback q b _ xs (select_min q b ys b List.mem_cons_self) (h _ hm)

end Lemmata.RollingBallRegret.Hull
