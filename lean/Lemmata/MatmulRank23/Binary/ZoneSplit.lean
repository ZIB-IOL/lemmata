module

public import Lemmata.MatmulRank23.Binary.ZoneLift
public import Lemmata.MatmulRank23.Binary.ZoneBase

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    (h : PointCut d a b c u p x k) (hs : Stage k)
    {l : Vec} {r : Axis} {y : Pair} (ha : DyadAxis x l r y)

namespace PointCut
include h hs ha

theorem split :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    SplitBy (remGrid m x l r) (rows (onSet (column (table d c) l) o)) := by
  intro m o
  have hh := h.data hs
  rw [(h.scheme.slice h.pivot).column_base ha]
  apply (h.lifted hs ha).split_base (activeOn (lost d b u) o)
    (fun _ hi => (mem_filter.mp hi).2) (r := k+1)
  · intro j s hf
    apply hh.cell (label m j.val)
    intro i hi
    have he := ha.same (hf i hi).1 (hf i hi).2
    have hz : ∀ z : Label, label m i.val + label m j.val = z → label m i.val = z + label m j.val := by
      intro z hz
      rw [← hz,add_assoc,ZModModule.add_self,add_zero]
    rcases he with he|he
    · exact ⟨0,by rw [zero_smul]; exact hz 0 he⟩
    · exact ⟨1,by rw [one_smul]; exact hz x he⟩
  · have he : finrank F₂ (rows (onSet (lost d b u) o)) = k := by
      rw [rows_onSet]; exact hh.dim
    rw [he]
    apply lt_of_lt_of_le _ hh.support
    rcases hs.range with rfl|rfl <;> decide

end PointCut

end Lemmata.MatmulRank23.Binary
