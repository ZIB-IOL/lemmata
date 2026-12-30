module

public import Lemmata.MatmulRank23.Binary.PackingCount

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

theorem binary_size {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank F₂ V := by
  rw [Module.card_eq_pow_finrank (K := F₂), ZMod.card]

theorem pow_two_linear {d : ℕ} (h : 3 ≤ d) : 8 * d ≤ 2 ^ d + 16 := by
  induction d, h using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have : 8 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    rw [pow_succ]
    omega

namespace Packing

variable {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]
    {f : V →ₗ[F₂] Word} {F : Positions} {t : ℕ}
    (h : Packing f F t) {s : Positions} (hs : ∀ x, supp (f x) ⊆ s)
include h hs

theorem total_deficit {m : ℕ} (hm : s.card ≤ m) :
    20 * Fintype.card V ≤ m * Fintype.card V + 20 +
      8 * (level f univ 6).card + 4 * (level f univ 8).card := by
  have hw := (sum_weight_le f s hs).trans (Nat.mul_le_mul_right _ hm)
  have hh := h.deficit univ (mem_univ 0)
  rw [card_univ] at hh
  omega

theorem three_space (ht : t ≤ 10) (hd : 3 ≤ Module.finrank F₂ V) : 16 ≤ s.card := by
  by_contra! he
  have hh := h.total_deficit hs (show s.card ≤ 15 by omega)
  rw [binary_size] at hh
  have hc : 8 ≤ 2 ^ Module.finrank F₂ V := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hl := pow_two_linear hd
  by_cases hz : ∃ z, wt (f z) = 6
  · obtain ⟨z, hz⟩ := hz
    have hu := h.six_count univ
    have hn : level f univ 8 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have := (h.with_six hz (mem_level.mp hx).2).2
      omega
    rw [hn, card_empty] at hh
    omega
  · push Not at hz
    have hn : level f univ 6 = ∅ := eq_empty_of_forall_notMem
      fun x hx => hz x (mem_level.mp hx).2
    rw [hn, card_empty] at hh
    have hu := h.few_eights (level f univ 8) (fun _ hx => (mem_level.mp hx).2) hz
    omega

theorem four_space (hd : 4 ≤ Module.finrank F₂ V) : 18 ≤ s.card := by
  by_contra! he
  have hh := h.total_deficit hs (show s.card ≤ 17 by omega)
  rw [binary_size] at hh
  have hc : 16 ≤ 2 ^ Module.finrank F₂ V := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hl := pow_two_linear (show 3 ≤ Module.finrank F₂ V by omega)
  have hu := h.six_count univ
  by_cases hz : ∃ z, wt (f z) = 6
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (supp (f z)).card by change 0 < wt _; omega)
    have hb (u : Finset V) (hu : ∀ x ∈ u, wt (f x) = 8)
        (heq : ∀ x ∈ u, ∀ y ∈ u, f x i = f y i) : u.card ≤ 2 := by
      have hx := h.exterior_count hz s hs u hu hi heq
      have hf := (card_le_card (inter_subset_left (s₁ := F) (s₂ := s))).trans h.size
      by_contra! hh
      have := Nat.mul_le_mul_left (11 - (F ∩ s).card) (show 3 ≤ u.card by omega)
      omega
    let u := level f univ 8
    have h0 := hb (u.filter (fun x => f x i = 0))
      (fun _ hx => (mem_level.mp (mem_filter.mp hx).1).2)
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have h1 := hb (u.filter (fun x => ¬ f x i = 0))
      (fun _ hx => (mem_level.mp (mem_filter.mp hx).1).2)
      (fun _ hx _ hy => (show ∀ a b : F₂, a ≠ 0 → b ≠ 0 → a = b by decide)
        _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    have := card_filter_add_card_filter_not (s := u) (fun x => f x i = 0)
    unfold u at this h0 h1
    omega
  · push Not at hz
    have := h.few_eights (level f univ 8) (fun _ hx => (mem_level.mp hx).2) hz
    omega

end Packing
end Lemmata.MatmulRank23.Binary
