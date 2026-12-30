module

public import Lemmata.MatmulRank23.Binary.Quotient

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset

def unitTest (d : Bool) (i j : Axis) : Test := Pi.single (axes d (i,j)) 1

theorem unit_view (d : Bool) (i j r s : Axis) :
    view d (unitTest d i j) r s = if r = i ∧ s = j then 1 else 0 := by
  simp [view, unitTest, Pi.single_apply, Prod.ext_iff]

theorem unit_eval (d : Bool) (i j : Axis) (a : Test) :
    eval a (unitTest d i j) = view d a i j := by
  simp [eval,unitTest,Pi.single_apply,view]

theorem eval_smul (a x : Test) (c : F₂) : eval a (c • x) = c * eval a x := by
  simp [eval,mul_sum,mul_left_comm]

def planeTest (d : Bool) (u : Vec) (p : Axis) (r : Fin 2) (i : Axis) : Test :=
  unitTest d (p.succAbove r) i + u (p.succAbove r) • unitTest d p i

theorem plane_eval (d : Bool) (u : Vec) (p : Axis) (r : Fin 2) (i : Axis) (a : Labels) (l : Fin 22) :
    eval (a l) (planeTest d u p r i) = projected d a u p r i l := by
  simp [planeTest,eval_add,eval_smul,unit_eval,projected,coord]

theorem plane_mem {d : Bool} {u v : Vec} (hv : v ≠ 0) {p : Axis} (hp : u p = 1)
    (r : Fin 2) (i : Axis) : planeTest d u p r i ∈ block d (lineMap d u v) := by
  rw [line_block hv]
  intro k
  have he (j k) : view d (planeTest d u p r i) j k =
      view d (unitTest d (p.succAbove r) i) j k + u (p.succAbove r) * view d (unitTest d p i) j k :=
    rfl
  by_cases hk : k = i <;>
    simp [he,unit_view,mul_add,sum_add_distrib,hk,hp,CharTwo.add_self_eq_zero]

theorem block_line (d : Bool) {x : Test} (hx : rk x = 1) :
    ∃ (u v : Vec) (p : Axis), u p = 1 ∧ v ≠ 0 ∧ block d x = block d (lineMap d u v) := by
  have hn : x ≠ 0 := by
    intro he
    have h0 : testMatrix x = 0 := by rw [he]; rfl
    simp [rk,h0] at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (view_ne d hn)
  let u := view d x i
  obtain ⟨p,hp⟩ : ∃ p, u p ≠ 0 := Function.ne_iff.mp hi
  refine ⟨u,u,p,(bits _).resolve_left hp,hi,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro y hy
    rw [line_block hi]
    rw [mem_block] at hy
    intro k
    exact congrFun (congrFun hy i) k
  · have hr : Ruling (LinearMap.range (lineMap d u)) := ⟨d,u,hi,rfl⟩
    have he := hr.one (LinearMap.mem_range_self _ u)
      (fun hh => hi (lineMap_injective d hi (hh.trans (map_zero _).symm)))
    have := block_dim d x
    have := block_dim d (lineMap d u u)
    change dim _ ≤ dim _
    omega

end Lemmata.MatmulRank23.Binary
