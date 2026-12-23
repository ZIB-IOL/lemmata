module

public import Lemmata.TspBounds.TspKit.PrismSpinTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Two extra spin estimates compare each of the first contacts
both separately and together with the third. -/
noncomputable section
namespace Prism.Tensor.Joint
open TspKit Finset Radix _root_.Lemmata.TspBounds.Prism.Tensor.Cube
open Weave (Color)
open Typical (spin)
set_option maxHeartbeats 1300000
def contact (x : Bool) : Color := if x then 1 else 0
def coeff (b : Bool) : ℕ := if b then 3 else 8
def extra (b : Bool) : ℕ := if b then 1000 else 0
def upper (b : Bool) := 100000001*(1000-coeff b)
def lower (b : Bool) := 100000000*(1000+coeff b)
def more (b : Bool) := 100000001*extra b
def less (b : Bool) := 100000000*extra b

def check (d : Signs) (x b : Bool) (L : Witness) :=
  Cube.test L (400000000000 * (8*volume))
    (upper b * half d (contact x) false + more b * half d 2 false)
    (lower b * half d (contact x) true + less b * half d 2 true)

def constraint (W : Mask → ℝ) (i : Color) :=
  moment W i ≤ 0.008*sums W ∧ moment W i + moment W 2 ≤ 0.003*sums W
def Bound := ∀ y, (∀ j, allowed (y j)) → ∀ d x, constraint (entry y d) (contact x)
def Ready (d : Signs) := ∀ x b, ∃ L, check d x b L = true

lemma mass (W : Mask → ℝ) (i : Color) :
    sums W = Cube.side W i false + Cube.side W i true := by
  rw [sums,Cube.side,Cube.side,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases p i <;> simp
lemma spin_eq (W : Mask → ℝ) (i : Color) :
    moment W i = Cube.side W i false - Cube.side W i true := by
  rw [moment,Cube.side,Cube.side,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases p i <;> simp [spin]

lemma tested {y} (hy : ∀ i, allowed (y i)) (d : Signs) (x b : Bool)
    (L : Witness) (h : check d x b L = true) :
    (upper b:ℝ)*Cube.side (expanded y d) (contact x) false +
    (more b:ℝ)*Cube.side (expanded y d) 2 false ≤
    (lower b:ℝ)*Cube.side (expanded y d) (contact x) true +
    (less b:ℝ)*Cube.side (expanded y d) 2 true := by
  have ha : upper b + more b ≤ 400000000000 := by cases b <;> decide +kernel
  have hb : lower b + less b ≤ 400000000000 := by cases b <;> decide +kernel
  have haa := Rep.add (Rep.mul (upper b) (side_bound d (contact x) false y))
    (Rep.mul (more b) (side_bound d 2 false y))
  have hbb := Rep.add (Rep.mul (lower b) (side_bound d (contact x) true y))
    (Rep.mul (less b) (side_bound d 2 true y))
  rw [← Nat.add_mul] at haa hbb
  exact deduct hy (Rep.bound haa (Nat.mul_le_mul_right _ ha))
    (Rep.bound hbb (Nat.mul_le_mul_right _ hb)) L h

theorem of_checks (h : ∀ d, Ready d) : Bound := by
  intro y hy d x
  obtain ⟨L,hL⟩ := h d x false
  obtain ⟨R,hR⟩ := h d x true
  have hl := tested hy d x false L hL
  have hr := tested hy d x true R hR
  norm_num [upper,lower,more,less,coeff,extra] at hl hr
  have hi := scaled_side hy d (contact x) false
  have hj := scaled_side hy d (contact x) true
  have ht := scaled_side hy d 2 false
  have hu := scaled_side hy d 2 true
  rw [constraint,mass _ (contact x),spin_eq,spin_eq]
  constructor <;> apply le_of_mul_le_mul_left _ (Cube.scale_pos y)
  · linarith only [hl,hi.1,hj.2]
  linarith only [hr,hi.1,hj.2,ht.1,hu.2]

end Prism.Tensor.Joint
