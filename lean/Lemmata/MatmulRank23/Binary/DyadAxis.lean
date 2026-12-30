module

public import Lemmata.MatmulRank23.Binary.ZoneFlip
public import Lemmata.MatmulRank23.Binary.CellTypes

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure DyadAxis (x : Label) (l : Vec) (p : Axis) (y : Pair) : Prop where
  pivot : l p = 1
  nonzero : y ≠ 0
  product : ∀ r i, x r i = y r * l i

theorem dyad_axis {x : Label} (hx : x ≠ 0) (hn : ¬Planar x) :
    ∃ l p y, DyadAxis x l p y := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hr
  have he : x r p = 1 := (bits _).resolve_left hp
  refine ⟨x r,p,(fun s => x s p),he,fun h => hp (congrFun h r),?_⟩
  intro s i
  have hv : x s = 0 ∨ x s = x r := by
    change x r ≠ 0 at hr
    fin_cases s <;> fin_cases r <;> unfold Planar at hn <;> grind
  rcases hv with hz|hz
  · simp [hz]
  · rw [hz,he,one_mul]

def gridMap (l : Vec) (p : Axis) (z : Label) : Cell :=
  fun r i => z r (p.succAbove i) + l (p.succAbove i) * z r p

def sideMap (p : Axis) (y : Pair) (z : Label) := detPair y (fun r => z r p)

theorem grid_add (l p z w) :
    gridMap l p (z+w) = gridMap l p z + gridMap l p w := by
  funext r i
  simp [gridMap,mul_add,add_add_add_comm]

theorem side_add (p y z w) :
    sideMap p y (z+w) = sideMap p y z + sideMap p y w := by
  simp [sideMap,detPair,mul_add,add_add_add_comm]

theorem grid_zero {l : Vec} {p : Axis} {z : Label} (hp : l p = 1) :
    gridMap l p z = 0 ↔ ∀ r i, z r i = l i * z r p := by
  constructor
  · intro h r i
    by_cases hi : i = p
    · simp [hi,hp]
    obtain ⟨t,rfl⟩ := (Fin.exists_succAbove_eq hi)
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun h r) t)
  · intro h
    funext r i
    exact CharTwo.add_eq_zero.mpr (h _ _)

variable {x : Label} {l : Vec} {p : Axis} {y : Pair} (h : DyadAxis x l p y)
include h

theorem DyadAxis.kernel (z : Label) :
    gridMap l p z = 0 ∧ sideMap p y z = 0 ↔ z = 0 ∨ z = x := by
  rw [grid_zero h.pivot]
  constructor
  · rintro ⟨hz,he⟩
    by_cases hn : (fun r => z r p) = (0 : Pair)
    · left
      funext r i
      rw [hz,show z r p = 0 from congrFun hn r,mul_zero]
      rfl
    · have hh := detPair_zero y _ h.nonzero hn he
      right
      funext r i
      rw [hz,h.product,hh,mul_comm]
  · rintro (rfl|rfl)
    · simp [sideMap,detPair]
    · refine ⟨fun r i => by rw [h.product,h.product,h.pivot,mul_one,mul_comm],?_⟩
      simp [sideMap,detPair,h.product,h.pivot,CharTwo.add_eq_zero,mul_comm]

end Lemmata.MatmulRank23.Binary.Code
