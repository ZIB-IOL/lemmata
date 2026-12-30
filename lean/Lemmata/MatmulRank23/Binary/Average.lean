module

public import Lemmata.MatmulRank23.Binary.Weight
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

variable {V : Type} [AddCommGroup V] [Fintype V]

/-- A binary coordinate that is nonzero somewhere is balanced by translation. -/
theorem twice_sum_bit_le (f : V → F₂) (hf : ∀ x y, f (x + y) = f x + f y) :
    2 * (∑ x, if f x = 0 then 0 else 1 : ℕ) ≤ Fintype.card V := by
  by_cases h : ∀ x, f x = 0
  · simp [h]
  push Not at h
  obtain ⟨y, hy⟩ := h
  have hb : ∀ a b : F₂, b ≠ 0 →
      (if a = 0 then 0 else 1 : ℕ) + (if a + b = 0 then 0 else 1) = 1 := by decide
  let g : V → ℕ := fun x => if f x = 0 then 0 else 1
  change 2 * ∑ x, g x ≤ _
  have he : ∀ x, g x + g (x + y) = 1 := by
    intro x
    unfold g
    rw [hf]
    exact hb _ _ hy
  calc
    _ = ∑ x, (g x + g (x + y)) := by
      rw [sum_add_distrib, two_mul, ← show (∑ x, g (x + y)) = ∑ x, g x from
        Equiv.sum_comp (Equiv.addRight y) g]
    _ ≤ _ := by simp [he]

variable {n r : ℕ}

theorem eval_add (a x y : Mat n) : eval a (x + y) = eval a x + eval a y := by
  simp [eval, mul_add, sum_add_distrib]

/-- Double-count nonzero evaluations on an additive family of tests. -/
theorem weight_sum_le (a : Fin r → Mat n) (f : V → Mat n)
    (hf : ∀ x y, f (x + y) = f x + f y)
    (s : Finset (Fin r)) (hs : ∀ x, active a (f x) ⊆ s) :
    2 * (∑ x, (active a (f x)).card) ≤ s.card * Fintype.card V := by
  have hw (x : V) : (active a (f x)).card =
      ∑ i ∈ s, if eval (a i) (f x) = 0 then 0 else 1 := by
    have he : active a (f x) = s.filter (fun i => eval (a i) (f x) ≠ 0) := by
      ext i
      exact ⟨fun h => mem_filter.mpr ⟨hs x h, (mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
    rw [he, card_filter]
    simp
  simp_rw [hw]
  rw [sum_comm, mul_sum]
  exact (sum_le_sum (s := s) (fun i _ =>
    twice_sum_bit_le (fun x => eval (a i) (f x))
      (by intros; rw [hf, eval_add]))).trans (by simp)

/-- If all nonzero tests have weight at least d, a j-space needs at least
d times (2^j - 1) divided by 2^(j-1) positions. -/
theorem support_bound (a : Fin r → Mat n) (f : V → Mat n)
    (hf : ∀ x y, f (x + y) = f x + f y)
    (s : Finset (Fin r)) (hs : ∀ x, active a (f x) ⊆ s)
    (d : ℕ) (hd : ∀ x, x ≠ 0 → d ≤ (active a (f x)).card) :
    2 * ((Fintype.card V - 1) * d) ≤ s.card * Fintype.card V := by
  classical
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (weight_sum_le a f hf s hs)
  calc
    _ = ∑ _x ∈ (univ : Finset V).erase 0, d := by simp
    _ ≤ ∑ x ∈ univ.erase 0, (active a (f x)).card :=
      sum_le_sum fun x hx => hd x (mem_erase.mp hx).1
    _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)

/-- Test along a single row. -/
def rowTest (v : Fin 3 → F₂) : Mat 3 :=
  fun p => if p.1 = 0 then v p.2 else 0

theorem rowTest_add (x y : Fin 3 → F₂) : rowTest (x + y) = rowTest x + rowTest y := by
  funext p
  by_cases h : p.1 = 0 <;> simp [rowTest, h]

theorem rowTest_ne {v : Fin 3 → F₂} (hv : v ≠ 0) : rowTest v ≠ 0 := by
  intro he
  apply hv
  funext j
  simpa [rowTest] using congrFun he (0, j)

/-- Seven nonzero row tests count each position at most four times. -/
theorem short_row (a : Fin 22 → Mat 3) :
    ∃ v, v ≠ 0 ∧ (active a (rowTest v)).card ≤ 12 := by
  by_contra! h
  have he := support_bound a rowTest rowTest_add univ (fun _ => subset_univ _) 13 h
  have hc : Fintype.card (Fin 3 → F₂) = 8 := by
    simp [F₂, ZMod.card]
  rw [hc, card_univ, Fintype.card_fin] at he
  omega

end Lemmata.MatmulRank23.Binary
