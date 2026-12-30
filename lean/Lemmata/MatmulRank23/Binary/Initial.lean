module

public import Lemmata.MatmulRank23.Binary.Coordinates

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset

variable {a b c : Labels} {d : Bool}

theorem Oriented.silent_le_four (h : Oriented d a b c) {x : Test} (hx : rk x = 1) :
    (silent a (block d x)).card ≤ 4 := by
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he]
  refine le_trans (card_le_card ?_) (h.delete hp).2
  intro l hl
  apply mem_compl.mpr
  intro ho
  obtain ⟨r,i,hi⟩ := (mem_filter.mp ho).2
  rw [← plane_eval] at hi
  exact hi (mem_silent.mp hl _ (plane_mem hv hp _ _))

/-- Initial ruling capacity for either direction of traversal.
No minimality assumption is needed. -/
theorem Decomposes.initial (h : Decomposes 3 22 a b c) : Capacity a 3 4 := by
  intro d x hx s hs hr
  have he : K a s = block d x := by
    apply Submodule.eq_of_le_of_finrank_le hs
    change dim _ ≤ dim _
    have := block_dim d x
    have := K_dim a s
    omega
  have hh := card_le_card (subset_silent a s)
  rw [he] at hh
  cases d
  · exact hh.trans (h.backward.silent_le_four hx)
  · exact hh.trans (h.orient.silent_le_four hx)

end Lemmata.MatmulRank23.Binary
