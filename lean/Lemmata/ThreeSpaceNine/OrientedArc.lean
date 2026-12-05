module

public import Lemmata.ThreeSpaceColoring.NeighborCircle

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- An origin and an orientation for real angular coordinates. -/
structure AngularAxis where
  origin : AngularCircle
  reverse : Bool

namespace AngularAxis

noncomputable def point (A : AngularAxis) (x : ℝ) : AngularCircle :=
  A.origin + if A.reverse then -(x:AngularCircle) else (x:AngularCircle)

noncomputable def shift (A : AngularAxis) (x : ℝ) : AngularAxis := ⟨A.point x,A.reverse⟩

noncomputable def reflect (A : AngularAxis) (x : ℝ) : AngularAxis := ⟨A.point x,!A.reverse⟩

theorem shift_point (A : AngularAxis) (a x : ℝ) : (A.shift a).point x = A.point (a+x) := by
  obtain ⟨p,r⟩ := A
  cases r <;> simp only [point,shift,AddCircle.coe_add,Bool.false_eq_true,ite_false,ite_true] <;> abel

theorem reflect_point (A : AngularAxis) (a x : ℝ) : (A.reflect a).point x = A.point (a-x) := by
  obtain ⟨p,r⟩ := A
  cases r <;> simp only [point,reflect,AddCircle.coe_sub,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> abel

@[simp] theorem point_zero (A : AngularAxis) : A.point 0 = A.origin := by simp [point]

theorem continuous_point (A : AngularAxis) : Continuous A.point := by
  obtain ⟨p,r⟩ := A
  have H := AddCircle.continuous_mk' (2*π)
  cases r
  · exact continuous_const.add H
  · exact continuous_const.add H.neg

theorem isOpenMap_point (A : AngularAxis) : IsOpenMap A.point := by
  obtain ⟨p,r⟩ := A
  have H : IsOpenMap ((↑) : ℝ → AngularCircle) := QuotientAddGroup.isOpenMap_coe
  cases r
  · exact (isOpenMap_add_left p).comp H
  · exact (isOpenMap_add_left p).comp ((Homeomorph.neg AngularCircle).isOpenMap.comp H)

theorem neg_pi_angle : -(π:AngularCircle) = (π:AngularCircle) := by
  have h : (π:AngularCircle)+(π:AngularCircle) = 0 := by
    rw [← AddCircle.coe_add,← two_mul,AddCircle.coe_period]
  exact neg_eq_of_add_eq_zero_right h

theorem point_add_pi (A : AngularAxis) (x : ℝ) : A.point (x+π) = A.point x + (π:AngularCircle) := by
  obtain ⟨p,r⟩ := A
  cases r <;> simp only [point,Bool.false_eq_true,ite_false,ite_true,AddCircle.coe_add,neg_add_rev,neg_pi_angle] <;> abel

theorem point_two_pi (A : AngularAxis) (x : ℝ) : A.point (x+2*π) = A.point x := by
  rw [two_mul,← add_assoc,point_add_pi,point_add_pi,add_assoc,← AddCircle.coe_add,← two_mul,AddCircle.coe_period,add_zero]

theorem point_step (A : AngularAxis) (x : ℝ) :
    if A.reverse then A.point (x+neighborAngle)+(neighborAngle:AngularCircle) = A.point x
    else A.point x+(neighborAngle:AngularCircle) = A.point (x+neighborAngle) := by
  obtain ⟨p,r⟩ := A
  cases r <;> simp only [point,Bool.false_eq_true,ite_false,ite_true,AddCircle.coe_add] <;> abel

theorem endpoint_mem {S : Set AngularCircle} (A : AngularAxis) (hS : IsClosed S)
    {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Ioo a b, A.point x ∈ S) :
    A.point a ∈ S ∧ A.point b ∈ S := by
  have h' : closure (Ioo a b) ⊆ A.point ⁻¹' S := closure_minimal (fun x hx => h x hx) (hS.preimage A.continuous_point)
  rw [closure_Ioo hab.ne] at h'
  exact ⟨h' ⟨le_rfl,hab.le⟩,h' ⟨hab.le,le_rfl⟩⟩

end AngularAxis

end Lemmata.ThreeSpaceNine
