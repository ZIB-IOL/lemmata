module

public import Lemmata.ThreeSpaceNine.ContactGeometry

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

/-- The angular interval measured from p with real endpoints a and b. -/
def angularArc (p : AngularCircle) (a b : ℝ) : Set AngularCircle :=
  (fun x : ℝ => p+(x:AngularCircle)) '' Ioo a b

theorem isOpen_angularArc (p : AngularCircle) (a b : ℝ) : IsOpen (angularArc p a b) := by
  have H : IsOpenMap ((↑) : ℝ → AngularCircle) := QuotientAddGroup.isOpenMap_coe
  exact ((isOpenMap_add_left p).comp H) _ isOpen_Ioo

theorem preconnected_angularArc (p : AngularCircle) (a b : ℝ) : IsPreconnected (angularArc p a b) :=
  isPreconnected_Ioo.image _ (continuous_const.add (AddCircle.continuous_mk' (2*π))).continuousOn

theorem neighborAngle_bounds : 0 < neighborAngle ∧ 2*neighborAngle < π := by
  rw [← arccos_one_third]
  exact ⟨arccos_pos.mpr (by norm_num),by linarith [arccos_lt_pi_div_two.mpr (by norm_num : (0:ℝ) < 1/3)]⟩

theorem add_angle_ne_self (p : AngularCircle) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (2*π)) :
    p+(x:AngularCircle) ≠ p := by
  intro he
  have hx' : (x:AngularCircle) = ((0:ℝ):AngularCircle) := by simpa using add_left_cancel (show p+(x:AngularCircle) = p+0 by simpa using he)
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0:ℝ)) (p := 2*π)
    (show x ∈ Ico 0 (0+2*π) by simpa using ⟨hx.1.le,hx.2⟩)
    (show (0:ℝ) ∈ Ico 0 (0+2*π) by constructor <;> linarith [pi_pos])).mp hx'
  exact hx.1.ne' this

end Lemmata.ThreeSpaceNine
