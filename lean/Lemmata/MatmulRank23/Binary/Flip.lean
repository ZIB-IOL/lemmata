module

public import Lemmata.MatmulRank23.Binary.TwentyTwo

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset

variable {a b c : Labels} {d : Bool} {i j : Fin 22}

def addAt (a : Labels) (i j : Fin 22) : Labels := fun l => if l = i then a i + a j else a l

@[simp] theorem addAt_self : addAt a i j i = a i + a j := by simp [addAt]

theorem addAt_other {l : Fin 22} (h : l ≠ i) : addAt a i j l = a l := by simp [addAt,h]

theorem Oriented.direct (h : Oriented true a b c) : Decomposes 3 22 a c b := by
  intro x y z
  have he := h x.1 z.2 x.2 z.1 y
  change (∑ l, a l x * b l z * c l y) = _ at he
  simp only [mul_right_comm (a _ x) (c _ y),he]
  apply if_congr _ rfl rfl
  simp only [Prod.ext_iff,eq_comm]
  tauto

theorem Oriented.reverse (h : Oriented false a b c) : Decomposes 3 22 a b c := by
  intro x y z
  have he := h x.2 y.1 x.1 y.2 (z.2,z.1)
  change (∑ l, a l x * b l y * c l z) = _ at he
  rw [he]
  simp [eq_comm,and_comm]

theorem Oriented.cycle (h : Oriented d a b c) : Oriented d c a b := by
  cases d
  · exact h.reverse.rotate.rotate.backward
  · exact h.direct.rotate.orient

theorem Oriented.nonzero (h : Oriented d a b c) (i : Fin 22) : a i ≠ 0 := by
  cases d
  · exact h.reverse.nonzero _
  · exact h.direct.nonzero _

theorem flip_sum {x y z : Word} (hij : i ≠ j) (hz : z i = z j) :
    (∑ l, (if l = i then x i + x j else x l) * (if l = j then y j + y i else y l) * z l) =
      ∑ l, x l * y l * z l := by
  have hs (l) : (if l = i then x i + x j else x l) * (if l = j then y j + y i else y l) * z l =
      x l * y l * z l + (if i = l then x j * y i * z j else 0) +
        (if j = l then x j * y i * z j else 0) := by
    by_cases h : l = i
    · subst l; simp [hij,hij.symm,hz,add_mul]
    by_cases h' : l = j
    · subst l; simp [hij,hij.symm,mul_add,add_mul]
    simp [h,h',Ne.symm h,Ne.symm h']
  simp only [hs,sum_add_distrib]
  simp [add_assoc,CharTwo.add_self_eq_zero]

theorem Oriented.flip (h : Oriented d a b c) (hij : i ≠ j) (he : c i = c j) :
    Oriented d (addAt a i j) (addAt b j i) c := by
  intro r s l k p
  rw [← h r s l k p]
  have hz : table d c p i = table d c p j := congrArg (fun x => view d x p.1 p.2) he
  simpa [dotProduct,coord,addAt,view,ite_apply] using
    flip_sum (x := coord d a r l) (y := coord d b k s) hij hz

end Lemmata.MatmulRank23.Binary
