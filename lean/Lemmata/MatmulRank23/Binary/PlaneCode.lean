module

public import Lemmata.MatmulRank23.Binary.RulingWord

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions}

theorem line_rank (d : Bool) (hu : u ≠ 0) (hv : v ≠ 0) : rk (lineMap d u v) = 1 := by
  have hr : Ruling (LinearMap.range (lineMap d u)) := ⟨d,u,hu,rfl⟩
  exact hr.one (LinearMap.mem_range_self _ v)
    (fun hh => hv (lineMap_injective d hu (hh.trans (map_zero _).symm)))

namespace Oriented

variable (h : Oriented d a b c) (hp : u p = 1)

include h hp

theorem plane_code (hv : v ≠ 0) :
    (block d (lineMap d u v)).map (encode a) = plane (projected d a u p) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,i⟩,rfl⟩
    exact ⟨_,plane_mem hv hp r i,funext (plane_eval d u p r i a)⟩
  · rw [(h.slice hp).dim]
    refine le_trans (Submodule.finrank_map_le _ _) ?_
    have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
    have hh := block_dim d (lineMap d u v)
    rw [line_rank d hu hv] at hh
    change dim _ ≤ 6
    omega

theorem plane_testing (hv : v ≠ 0) (s : Positions) :
    (block d (lineMap d u v)).map (testing a s) = puncture (plane (projected d a u p)) s := by
  rw [testing,Submodule.map_comp,h.plane_code hp hv]

theorem width_two (hs : 8 ≤ s.card) : 2 ≤ width (plane (projected d a u p)) s := by
  by_contra! hlt
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  rw [width,← h.plane_testing hp hu] at hlt
  have := h.four hp hu (s := s) (by omega)
  omega

theorem ruling_twelve (hb : PencilBound b 7) :
    (silent b (rulingSpace d u)).card ≤ 10 := by
  let o := (silent b (rulingSpace d u))ᶜ
  have e : Exterior (lost d b u) o := ruling_exterior d u b
  have hc : o.card + (silent b (rulingSpace d u)).card = 22 :=
    (card_compl_add_card _).trans (Fintype.card_fin _)
  have he := (e.cost (h.slice hp) (h.pivot hp)).1.trans (e.cost (h.slice hp) (h.pivot hp)).2
  by_contra! hlt
  obtain ⟨x,hx⟩ := e.eleven (h.slice hp) (h.pivot hp) (h.width_two hp (by omega))
    (Fintype.card_fin _) (by omega)
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have := hb.group_size hu e x
  omega

end Oriented

def PhysicalBound (a : Labels) (m : ℕ) : Prop :=
  ∀ R, Ruling R → (silent a R).card ≤ m

theorem Decomposes.physical_ten (h : Decomposes 3 22 a b c) : PhysicalBound a 10 := by
  rintro _ ⟨d,u,hu,rfl⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp' : u p = 1 := (bits _).resolve_left hp
  cases d
  · exact h.rotate.rotate.backward.ruling_twelve hp' h.pencil_seven
  · exact h.rotate.orient.ruling_twelve hp' h.pencil_seven

end Lemmata.MatmulRank23.Binary
