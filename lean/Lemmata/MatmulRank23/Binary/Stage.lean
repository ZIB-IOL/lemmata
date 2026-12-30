module

public import Lemmata.MatmulRank23.Binary.PointCut
public import Lemmata.MatmulRank23.Binary.Flip

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

def Globally (P : Labels → Prop) : Prop := ∀ {a b c}, Decomposes 3 22 a b c → P a

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}

theorem Oriented.global {P : Labels → Prop} (h : Oriented d a b c) (hp : Globally P) : P a := by
  cases d
  · exact hp h.reverse
  · exact hp h.direct

structure Stage (k : ℕ) : Prop where
  range : k = 1 ∨ k = 2
  floor : Globally (fun a => BlockFloor a 4 (12+k))
  physical : Globally (fun a => PhysicalBound a (11-k))
  pencil : Globally (fun a => PencilBound a (6+k))

theorem first_stage : Stage 1 where
  range := Or.inl rfl
  floor := fun h => h.block_thirteen
  physical := fun h => h.physical_ten
  pencil := fun h => h.pencil_seven

structure PointCut (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (x : Label) (k : ℕ) : Prop where
  scheme : Oriented d a b c
  pivot : u p = 1
  nonzero : x ≠ 0
  many : 8 ≤ (zone (projected d a u p) x).card + k

namespace PointCut

variable (h : PointCut d a b c u p x k) (hs : Stage k)
include h hs

theorem data : PointData (projected d a u p) (lost d b u) x k :=
  h.scheme.cut_data h.pivot h.nonzero hs.range (h.scheme.global (fun h => h.block_thirteen))
    (h.scheme.cycle.cycle.global hs.pencil) (h.scheme.cycle.cycle.global hs.physical) h.many

theorem size : (zone (projected d a u p) x).card + k = 8 := (h.data hs).size

theorem dyad : ¬Planar x := (h.data hs).not_planar (h.scheme.slice h.pivot)

end PointCut
end Lemmata.MatmulRank23.Binary
