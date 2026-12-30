module

public import Lemmata.MatmulRank23.Binary.Padding
public import Lemmata.MatmulRank23.Binary.Threshold

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Padded

open Code Finset Module

variable {a b c : Labels} {i : Fin 22} (h : Padded i a b c)

def others (i : Fin 22) : Positions := ({i} : Positions)ᶜ

theorem excluded {s : Positions} (hs : s ⊆ others i) : i ∉ s :=
  fun hi => mem_compl.mp (hs hi) (mem_singleton_self _)

include h

theorem inactive (x : Test) : active a x ⊆ others i := by
  intro j hj
  apply mem_compl.mpr
  intro he
  rw [mem_singleton.mp he] at hj
  exact zero_inactive h.first x hj

theorem three : Limited a (others i) 3 3 := by
  intro d x hx s hs hk hr
  have hh := h.scheme.initial d x hx (insert i s) (by rwa [zero_insert h.first])
    (by rwa [zero_rank h.first])
  rw [card_insert_of_notMem (excluded hs)] at hh
  omega

theorem four : Limited a (others i) 4 5 := by
  intro d x hx s hs hk hr
  have hc := testing_small hx (s := insert i s) (d := d) (a := a)
    (by rwa [zero_insert h.first]) (by rwa [zero_rank h.first])
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at hc
  have hh : (insert i s).card ≤ 6 := by
    cases d
    · exact h.scheme.backward.four_pad hp hv hc h.scheme.rotate.pencil_seven h.second
        (mem_insert_self _ _)
    · exact h.scheme.orient.four_pad hp hv hc h.scheme.rotate.rotate.pencil_seven h.third
        (mem_insert_self _ _)
  rw [card_insert_of_notMem (excluded hs)] at hh
  omega

theorem start : Threshold a (others i) 4 := ⟨h.three,h.four,fun he => absurd he (by decide)⟩

theorem nine : PencilBound a 9 :=
  (h.scheme.threshold_local (Or.inl rfl) h.inactive h.rotate.start h.rotate.rotate.start).2

end Lemmata.MatmulRank23.Binary.Padded
