module

public import Lemmata.MatmulRank23.Binary.Nine

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {i : Fin 22} {d : Bool} {u v : Vec} {p : Axis} {s : Positions} {T : Space}

theorem Oriented.lost_le_one (h : Oriented d a b c) (hp : u p = 1)
    (hc : PhysicalBound c 10) (hs : width (plane (projected d a u p)) sᶜ ≤ 2)
    (he : Covered (plane (projected d a u p)) s) (ht : s.card ≤ 13) :
    width (rows (lost d b u)) s ≤ 1 := by
  by_contra! hq
  have hh := (h.slice hp).four_cost hs he
  obtain ⟨l,r,hl,_⟩ := (h.slice hp).narrow hs (by omega)
  have hw := (h.slice hp).local_cost he ((h.slice hp).square_find hl)
  obtain ⟨hu,hz⟩ := (h.slice hp).square_width hl
  have hn : l ≠ 0 := fun h => one_ne_zero (hl.pivot.symm.trans (congrFun h r))
  have := hc.column_bound hn (hz (by omega))
  omega

theorem Oriented.fourteen_pad (h : Oriented d a b c) (hp : u p = 1) (hv : v ≠ 0)
    (ht : T ≤ block d (lineMap d u v)) (hd : 4 ≤ dim T)
    (hb : PencilBound b 9) (hc : PhysicalBound c 10) (ha : a i = 0) (hz : b i = 0)
    (hh : (silent a T).card + 13 ≤ 22) : (silent a T).card + 14 ≤ 22 := by
  by_contra! hlt
  obtain ⟨hw,hcov⟩ := h.block_support hp hv ht
  let s := (silent a T)ᶜ
  have he : s.card + (silent a T).card = 22 :=
    (card_compl_add_card _).trans (Fintype.card_fin _)
  have hs : width (plane (projected d a u p)) sᶜ ≤ 2 := by
    rw [show sᶜ = silent a T from compl_compl _]
    omega
  have hq := h.lost_le_one hp hc hs hcov (by omega)
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hn : i ∉ s := fun hi => mem_compl.mp hi (zero_silent ha _)
  have := hb.pad hu hz hn hq
  omega

namespace Padded

variable (h : Padded i a b c)
include h

theorem fourteen : BlockFloor a 4 14 := by
  intro d x hx T ht hd
  have hh := h.scheme.block_thirteen d x hx T ht hd
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at ht
  cases d
  · exact h.scheme.backward.fourteen_pad hp hv ht hd h.rotate.nine
      h.scheme.rotate.rotate.physical_ten h.first h.second hh
  · exact h.scheme.orient.fourteen_pad hp hv ht hd h.rotate.rotate.nine
      h.scheme.rotate.physical_ten h.first h.third hh

theorem five : Limited a (others i) 5 7 := by
  intro d x hx s hs hk hr
  have hc : Capacity a 5 8 := h.fourteen.capacity (by decide) (by decide)
  have hh := hc d x hx (insert i s) (by rwa [zero_insert h.first])
    (by rwa [zero_rank h.first])
  rw [card_insert_of_notMem (excluded hs)] at hh
  omega

theorem finish : Threshold a (others i) 5 := ⟨h.three,h.four,fun _ => h.five⟩

theorem local_bounds : LocalBounds a :=
  h.scheme.threshold_local (Or.inr rfl) h.inactive h.rotate.finish h.rotate.rotate.finish

theorem impossible : False :=
  h.scheme.impossible h.local_bounds h.rotate.local_bounds h.rotate.rotate.local_bounds

end Padded
end Lemmata.MatmulRank23.Binary
