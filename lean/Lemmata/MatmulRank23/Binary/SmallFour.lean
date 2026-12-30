module

public import Lemmata.MatmulRank23.Binary.SquareDual

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}

theorem width_deficit (C : Code F₂ I) {v : Finset I} (hv : v ⊆ s) :
    width C s + v.card ≤ width C v + s.card := by
  have hh := width_le_card (shorten C v) (s \ v)
  rw [card_sdiff_of_subset hv] at hh
  have := card_le_card hv
  rw [width_gain C hv]
  omega

theorem Slice.small_four (h : Slice a b n q) (hs : width (plane a) sᶜ ≤ 2)
    (hc : s.card ≤ 11) :
    s.card = 11 ∧ width (plane a) sᶜ = 2 ∧ width (rows n) s = 6 ∧
      ∃ (l : Vec) (p : Axis), Narrow a s l p ∧ ∀ j k, k ∈ s → column n l j k = 0 := by
  have hn : width (rows n) s < 9 := by
    obtain ⟨v,hv,hd⟩ := h.four_find hs
    have := width_deficit (rows n) hv
    omega
  obtain ⟨l,p,hl,he⟩ := h.narrow hs hn
  obtain ⟨v,hv,hd⟩ := h.square_find hl
  have := width_deficit (rows n) hv
  obtain ⟨hu,hw⟩ := h.square_width hl
  exact ⟨by omega,he,by omega,l,p,hl,hw (by omega)⟩

end Lemmata.MatmulRank23.Binary.Code
