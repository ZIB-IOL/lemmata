module

public import Lemmata.MatmulRank23.Binary.Incidence

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def multiplicity (i : Axis) (x : Cell) : ℕ :=
  ∑ j : Axis, if x ∈ through i j then 1 else 0

def rowKind : Axis → Kind := ![.first,.second,.both]

theorem multiplicity_eq (i : Axis) (x : Cell) :
    multiplicity i x = if x = 0 then 0 else
      if kind x = .unit ∨ kind x = rowKind i then 1 else 0 := by
  simp only [multiplicity,Fin.sum_univ_three,in_through]
  revert i x
  decide

theorem tally (x : Cell) :
    ∑ i, multiplicity i x = (if x = 0 then 0 else 1) + (if x ∈ invertibles then 2 else 0) := by
  simp only [Fin.sum_univ_three,multiplicity_eq,in_invertibles]
  revert x
  decide

theorem sum_through (m : Cell → ℕ) (i : Axis) :
    ∑ j, ∑ x ∈ through i j, m x = ∑ x, multiplicity i x * m x := by
  have he (j) : through i j = univ.filter (fun x => x ∈ through i j) := by ext; simp
  conv_lhs =>
    enter [2,j]
    rw [he j,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [multiplicity,sum_mul,ite_mul,one_mul,zero_mul]

theorem total_through (m : Cell → ℕ) :
    ∑ i, ∑ j, ∑ x ∈ through i j, m x =
      (∑ x ∈ univ.erase 0, m x) + 2 * ∑ x ∈ invertibles, m x := by
  simp_rw [sum_through]
  rw [sum_comm]
  have he : invertibles = univ.filter (fun x => x ∈ invertibles) := by ext; simp
  have hz : (univ.erase 0 : Finset Cell) = univ.filter (fun x => x ≠ 0) := by ext; simp
  rw [hz,he,sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul,tally]
  simp [add_mul,ite_mul,mul_ite]

end Lemmata.MatmulRank23.Binary.Code
