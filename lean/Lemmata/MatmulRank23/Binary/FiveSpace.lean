module

public import Lemmata.MatmulRank23.Binary.Missing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Packing

open Finset

variable {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]
    {f : V →ₗ[F₂] Word} {F : Positions} {t : ℕ}
    (h : Packing f F t) {s : Positions} (hs : ∀ x, supp (f x) ⊆ s)
    (hd : 5 ≤ Module.finrank F₂ V) (hm : s.card ≤ 19)

include h hs hd hm

theorem no_six {z : V} (hz : wt (f z) = 6) : False := by
  have he : F ∩ s ⊆ supp (f z) := by
    intro i hi
    by_contra hn
    obtain ⟨hf, hi⟩ := mem_inter.mp hi
    have hc := h.missing_count hs hd hm hi
    have hu := h.six_count (missing f i)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (level f (missing f i) 8).card by omega)
    obtain ⟨hx, hw⟩ := mem_level.mp hx
    have hne : i ∉ supp (f x) := by simp [mem_missing.mp hx]
    have hb : (supp (f z) ∪ supp (f x)) ⊆ F ∪ supp (f x) :=
      union_subset_union (h.six z hz) (Subset.refl _)
    have hlt := card_lt_card (show (supp (f z) ∪ supp (f x)) ⊂ F ∪ supp (f x) from
      ⟨hb, fun hh => by
        have := hh (mem_union_left (supp (f x)) hf)
        simp [hn, hne] at this⟩)
    rw [(h.with_six hz hw).1] at hlt
    exact (not_lt_of_ge ((h.eight x hw).trans h.limit)) hlt
  have hf : (F ∩ s).card ≤ 6 := (card_le_card he).trans hz.le
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (supp (f z)).card by change 0 < wt _; omega)
  have hc := h.missing_count hs hd hm (hs z hi)
  have h0 : level f (missing f i) 6 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx, hw⟩ := mem_level.mp hx
    rw [h.unique_six hw hz] at hx
    exact mem_supp.mp hi (mem_missing.mp hx)
  rw [h0, card_empty] at hc
  let u := level f (missing f i) 8
  have heq (x : V) (hx : x ∈ u) : f x i = 0 := mem_missing.mp (mem_level.mp hx).1
  have hext := h.exterior_count hz s hs u (fun _ hx => (mem_level.mp hx).2) hi
    (fun x hx y hy => (heq x hx).trans (heq y hy).symm)
  have hh := Nat.mul_le_mul_left (11 - (F ∩ s).card) (show 3 ≤ u.card by unfold u; omega)
  omega

theorem five_contradiction : False := by
  have hn : ∀ x, wt (f x) ≠ 6 := fun _ hx => h.no_six hs hd hm hx
  let E := level f univ 8
  let uses := fun i => E.filter (fun x => ¬ f x i = 0)
  have hmiss (i : Fin 22) (hi : i ∈ s) : (uses i).card + 3 ≤ E.card := by
    have hc := h.missing_count hs hd hm hi
    have h0 : level f (missing f i) 6 = ∅ := eq_empty_of_forall_notMem
      fun x hx => hn x (mem_level.mp hx).2
    rw [h0, card_empty] at hc
    have he : level f (missing f i) 8 = E.filter (fun x => f x i = 0) := by
      ext; simp [E, and_comm]
    rw [he] at hc
    have hh := card_filter_add_card_filter_not (s := E) (fun x => f x i = 0)
    unfold uses
    omega
  have hout (i : Fin 22) (hi : i ∉ F) : (uses i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨hy, hiy⟩ := mem_filter.mp hy
    by_contra hne
    exact hn _ (h.shared_six (mem_level.mp hx).2 (mem_level.mp hy).2
      (mem_supp.mpr hix) (mem_supp.mpr hiy) hi hne)
  have hw (x : V) (hx : x ∈ E) : (∑ i ∈ s, if f x i ≠ 0 then 1 else 0 : ℕ) = 8 := by
    have he : s.filter (fun i => f x i ≠ 0) = supp (f x) := by
      ext i
      exact ⟨fun h => mem_supp.mpr (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨hs x h, mem_supp.mp h⟩⟩
    rw [← card_filter, he]
    exact (mem_level.mp hx).2
  have hsum : ∑ i ∈ s, (uses i).card = E.card * 8 := by
    simp only [uses, card_filter]
    rw [sum_comm]
    exact sum_const_nat hw
  have he : 3 ≤ E.card := by
    have hu := h.six_count univ
    have hc : 32 ≤ Fintype.card V := by
      rw [binary_size]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
    by_cases h0 : s = ∅
    · have hhh := h.total_deficit hs (show s.card ≤ 0 by simp [h0])
      unfold E
      omega
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h0
    exact le_trans (Nat.le_add_left _ _) (hmiss i hi)
  have hb (i : Fin 22) (hi : i ∈ s) :
      (uses i).card ≤ 1 + (if i ∈ F then E.card - 3 else 0) := by
    split
    · have := hmiss i hi
      omega
    · exact hout i (by assumption)
  have hh := sum_le_sum hb
  rw [hsum, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hh
  have hl := (card_le_card (show s.filter (· ∈ F) ⊆ F from fun _ hi => (mem_filter.mp hi).2)).trans h.size
  have := Nat.mul_le_mul_right (E.card - 3) hl
  omega

omit hm in
theorem five_space : 20 ≤ s.card := by
  by_contra! hlt
  exact h.five_contradiction hs hd (by omega)

end Lemmata.MatmulRank23.Binary.Packing
