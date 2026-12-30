module

public import Lemmata.MatmulRank23.Binary.Capacities

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open TensorRank

/-- The two local bounds entering the last section of the argument. -/
def LocalBounds (a : Labels) : Prop := EvenDyads a 10 ∧ PencilBound a 11

namespace Decomposes

variable {a b c : Labels} (h : Decomposes 3 22 a b c)
    (ha : LocalBounds a) (hb : LocalBounds b) (hc : LocalBounds c)

include h ha hb hc

theorem dyads_seven : Dyads a 7 := by
  intro x hx
  have hn : x ≠ 0 := by
    intro he
    rw [he] at hx
    exact absurd hx (by change (0 : Matrix (Fin 3) (Fin 3) F₂).rank ≠ 1; simp)
  have hl := (h.rotate.sides hc.1 ha.1).2.first_caps hb.1 ha.1 hn
    (h.forward x) ha.2
  have hr := (h.rotate.rotate.sides ha.1 hb.1).1.first_caps hc.1 ha.1 hn
    (h.rotate.rotate.forward.reverse x) ha.2
  have hs := h.selected_rank x
  change _ + _ ≤ rk x * 3 + weight a x at hs
  have he := ha.1 x hx
  have hw : rk x * 3 ≤ weight a x := h.weight_ge x
  unfold weight at *
  omega

theorem dyads_eleven : Dyads a 11 := by
  intro x hx
  have hn : x ≠ 0 := by
    intro he
    rw [he] at hx
    exact absurd hx (by change (0 : Matrix (Fin 3) (Fin 3) F₂).rank ≠ 1; simp)
  have h7 := h.dyads_seven ha hb hc
  have hp := pencil_twelve ha.1 h7
  have hl := (h.rotate.sides hc.1 ha.1).2.last_caps hb.1 ha.1 hn
    (h.forward x) (h.rotate.dyads_seven hb hc ha) hp
  have hr := (h.rotate.rotate.sides ha.1 hb.1).1.last_caps hc.1 ha.1 hn
    (h.rotate.rotate.forward.reverse x) (h.rotate.rotate.dyads_seven hc ha hb) hp
  have hs := h.selected_rank x
  change _ + _ ≤ rk x * 3 + weight a x at hs
  have he := ha.1 x hx
  specialize h7 x hx
  unfold weight at *
  omega

theorem even_twelve : EvenDyads a 12 := by
  intro x hx hw
  have := h.dyads_eleven ha hb hc x hx
  omega

theorem all_eight : Floor a 8 := by
  intro x hn
  have hp := rk_pos hn
  have hw : rk x * 3 ≤ weight a x := h.weight_ge x
  by_cases hx : rk x = 1
  · exact (show 8 ≤ 11 by decide).trans (h.dyads_eleven ha hb hc x hx)
  by_contra! hlt
  change weight a x < 8 at hlt
  have hz : rk x = 2 := by omega
  have hs := h.selected_rank x
  change _ + _ ≤ rk x * 3 + weight a x at hs
  by_cases hb6 : (rowsOn b (active a x)).rank ≤ 6
  · have hh := Finset.card_le_card (h.forward.six_capacity hz hb6)
    have hc' := physical_bound (h.rotate.even_twelve hb hc ha) (rank_two_ruling true hz)
    unfold weight at *
    omega
  · have hc6 : (rowsOn c (active a x)).rank ≤ 6 := by omega
    have hh := Finset.card_le_card (h.rotate.rotate.forward.reverse.six_capacity hz hc6)
    have hc' := physical_bound (h.rotate.rotate.even_twelve hc ha hb) (rank_two_ruling (!true) hz)
    unfold weight at *
    omega

/-- The local bounds exclude the entire 22-position scheme. -/
theorem impossible : False :=
  h.not_all_eight (h.all_eight ha hb hc) (h.rotate.all_eight hb hc ha)
    (h.rotate.rotate.all_eight hc ha hb)

end Decomposes

theorem rank_of_local_bounds
    (localBound : ∀ a b c : Labels, Decomposes 3 22 a b c → LocalBounds a) :
    23 ≤ Tensor.rank (matmulTensor 3) := by
  by_contra! h
  obtain ⟨a,b,c,hd⟩ := (rankLE_iff_decomposes 3 22).mp
    ((Tensor.rank_le_iff _ _).mp (by omega))
  exact hd.impossible (localBound a b c hd) (localBound b c a hd.rotate)
    (localBound c a b hd.rotate.rotate)

end Lemmata.MatmulRank23.Binary
