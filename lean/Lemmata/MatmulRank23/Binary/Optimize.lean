module

public import Lemmata.MatmulRank23.Binary.ZoneSplit

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} {i j : Fin 22}

def topSet (d : Bool) (a : Labels) (u : Vec) (p : Axis) (l : Vec) (r : Axis) :=
  gridSet (grid (projected d a u p) l r)

def movingSet (d : Bool) (b : Labels) (u : Vec) :=
  (group (lost d b u) 0)ᶜ

def score (d : Bool) (a b : Labels) (u : Vec) (p : Axis) (l : Vec) (r : Axis) :=
  (topSet d a u p l r).card * 23 + (movingSet d b u).card

structure Optimal (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (x : Label)
    (k : ℕ) (l : Vec) (r : Axis) (y : Pair) : Prop where
  cut : PointCut d a b c u p x k
  axis : DyadAxis x l r y
  least : ∀ a' b' c', PointCut d a' b' c' u p x k →
    score d a b u p l r ≤ score d a' b' u p l r

theorem PointCut.optimize (h : PointCut d a b c u p x k) (hs : Stage k) :
    ∃ a' b' c' l r y, Optimal d a' b' c' u p x k l r y := by
  classical
  obtain ⟨l,r,y,hy⟩ := dyad_axis h.nonzero (h.dyad hs)
  let P (m : ℕ) := ∃ a b c, PointCut d a b c u p x k ∧ score d a b u p l r = m
  have he : ∃ m, P m := ⟨_,a,b,c,h,rfl⟩
  obtain ⟨a',b',c',hc,hm⟩ := Nat.find_spec he
  exact ⟨a',b',c',l,r,y,hc,hy,fun z w v hh => hm.le.trans (Nat.find_min' he ⟨z,w,v,hh,rfl⟩)⟩

@[simp] theorem mem_topSet :
    i ∈ topSet d a u p l r ↔ gridMap l r (label (projected d a u p) i) ≠ 0 :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem top_add (hi : i ∈ topSet d a u p l r) (j) :
    topSet d (addAt a i j) u p l r ⊆ topSet d a u p l r := by
  intro t ht
  by_cases hh : t = i
  · exact hh.symm ▸ hi
  rwa [mem_topSet,projected_other _ _ _ _ hh,← mem_topSet] at ht

variable (h : Optimal d a b c u p x k l r y)
include h

theorem Optimal.outside (hi : i ∈ topSet d a u p l r) : i ∉ zone (projected d a u p) x := by
  intro hz
  exact mem_topSet.mp hi ((h.axis.zone _).mp hz).1

theorem Optimal.remains (hi : i ∈ topSet d a u p l r)
    {b' c' : Labels} (he : Oriented d (addAt a i j) b' c') :
    gridMap l r (label (projected d a u p) i) ≠ gridMap l r (label (projected d a u p) j) := by
  have hh := h.least _ _ _ (h.cut.flipped (h.outside hi) he)
  have hc : (movingSet d b' u).card ≤ 22 := card_le_univ _
  unfold score at hh
  have eq := eq_of_subset_of_card_le (top_add hi j) (by omega)
  have hn := mem_topSet.mp (eq.symm ▸ hi : i ∈ topSet d (addAt a i j) u p l r)
  rw [projected_add,grid_add] at hn
  exact fun h => hn (by rw [h,ZModModule.add_self])

end Lemmata.MatmulRank23.Binary
