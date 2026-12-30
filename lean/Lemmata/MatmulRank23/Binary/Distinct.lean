module

public import Lemmata.MatmulRank23.Binary.Optimize

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} {i j : Fin 22}

@[simp] theorem lost_add (d b u i j) :
    point (lost d (addAt b i j) u) i = point (lost d b u) i + point (lost d b u) j := by
  funext t
  simp [point,lost,Finset.sum_apply,coord,view,mul_add,sum_add_distrib]

theorem lost_other {s : Fin 22} (h : s ≠ i) (j) :
    point (lost d (addAt b i j) u) s = point (lost d b u) s := by
  funext t
  simp [point,lost,Finset.sum_apply,coord,addAt_other h]

@[simp] theorem mem_movingSet : i ∈ movingSet d b u ↔ point (lost d b u) i ≠ 0 := by
  simp [movingSet]

theorem moving_drop (he : point (lost d b u) j = point (lost d b u) i)
    (hj : point (lost d b u) j ≠ 0) :
    (movingSet d (addAt b j i) u).card < (movingSet d b u).card := by
  apply card_lt_card
  have hn : j ∉ movingSet d (addAt b j i) u := by
    rw [mem_movingSet,lost_add,he,ZModModule.add_self]; simp
  constructor
  · intro l hl
    have hh : l ≠ j := fun e => hn (e ▸ hl)
    rwa [mem_movingSet,lost_other hh,← mem_movingSet] at hl
  · exact fun h => hn (h (mem_movingSet.mpr hj))

namespace Optimal

variable (h : Optimal d a b c u p x k l r y)
include h

theorem different_first (hi : i ∈ topSet d a u p l r) (hij : i ≠ j) (he : c i = c j) :
    gridMap l r (label (projected d a u p) i) ≠ gridMap l r (label (projected d a u p) j) :=
  h.remains hi (h.cut.scheme.flip hij he)

theorem different_second (hi : i ∈ topSet d a u p l r) (hij : i ≠ j) (he : b i = b j) :
    gridMap l r (label (projected d a u p) i) ≠ gridMap l r (label (projected d a u p) j) :=
  h.remains hi (h.cut.scheme.cycle.flip hij.symm he.symm).cycle.cycle

theorem different_active (hi : i ∈ topSet d a u p l r) (hij : i ≠ j)
    (he : point (lost d b u) i = point (lost d b u) j) (hn : point (lost d b u) j ≠ 0) :
    c i ≠ c j := by
  intro hc
  have hh := h.least _ _ _ (h.cut.flipped (h.outside hi) (h.cut.scheme.flip hij hc))
  have := moving_drop he.symm hn
  have := card_le_card (top_add hi j)
  unfold score at hh
  omega

end Optimal

end Lemmata.MatmulRank23.Binary
