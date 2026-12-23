module

public import Lemmata.TspBounds.TspKit.PrismScalar
public import Lemmata.TspBounds.TspKit.GridChord

@[expose] public section

namespace Lemmata.TspBounds

/-! Expose the two exterior spins separately. The shifted signs enter
only by translating a five-sign vector. This leaves an array with eight
columns, one for each choice of exterior physical bits. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin parity)
open Weave (Color)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
abbrev Mask := Rim Bool
abbrev Signals := Core Bool
abbrev Short := Core Bits

def face (h p : Mask) : Face := fun c => (h c,p c)
def zip : Mask × Mask ≃ Face where
  toFun x := face x.1 x.2
  invFun u := (fun i => (u i).1,fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def clear : Mask := fun _ => false
def offset (h : Mask) : Signs := ![h 0,h 1,h 2,false,false]
def shift (d s : Signs) : Signs := fun i => d i ^^ s i
def changeSign (d : Signs) : Equiv.Perm Signs :=
  Function.Involutive.toPerm (shift d) (by intro s; funext i; simp [shift])

lemma shift_shift (d s : Signs) : shift d (shift d s) = s := (changeSign d).left_inv s
lemma shift_comm (d s t : Signs) : shift d (shift s t) = shift s (shift d t) := by
  funext i
  simp only [shift]
  cases d i <;> cases s i <;> cases t i <;> rfl

lemma stamp_eq (t : Signals) (h p : Mask) :
    stamp t (face h p) = shift (offset h) (stamp t (face clear p)) := by
  funext i
  fin_cases i <;>
    norm_num [stamp,shift,offset,signbit,face,seat,rowPin,signal,Typical.parity,clear,Bool.xor_assoc]

lemma select (t : Signals) (h p : Mask) (d : Signs) :
    stamp t (face h p) = d ↔ stamp t (face clear p) = shift (offset h) d := by
  rw [stamp_eq]
  constructor
  · intro H;rw [← H,shift_shift]
  · intro H;rw [H,shift_shift]

lemma best_face (t : Signals) (s : Short) (h p : Mask) :
    best t s (face h p) = best t s (face clear p) := by rfl

def factor (y : ℝ) (s : Bits) :=
  ((if s.1 then y else 1)*(if s.2 then y else 1))/(1+y^2)
def scale (y : Core ℝ) (s : Short) := ∏ i, factor (y i) (s i)
def base (t : Signals) (s : Short) (d : Signs) (p : Mask) :=
  if stamp t (face clear p) = d then best t s (face clear p) else 0
def entry (y : Core ℝ) (d : Signs) (p : Mask) :=
  16 * (∑ t : Signals, ∑ s : Short, scale y s * base t s d p)
def raw (y : Core ℝ) (v : Rim (Letter → ℝ)) (d : Signs) :=
  ∑ h : Mask, ∑ p : Mask, (∏ i, v i (h i,p i)) * entry y (shift (offset h) d) p
def freq (a : Core Scalar.Label) : Core ℝ := fun i => Saddle.y (a i).x
def law (a : Rim Scalar.Label) : Rim (Letter → ℝ) := fun i => Scalar.v (a i)

lemma factor_nn {y} (h : 0 ≤ y) (s) : 0 ≤ factor y s := by unfold factor; split_ifs <;> positivity
lemma scale_nn {y} (h : ∀ i, 0 ≤ y i) (s) : 0 ≤ scale y s :=
  prod_nonneg fun _ _ => factor_nn (h _) _
lemma base_nn (t s d p) : 0 ≤ base t s d p := by unfold base; split; exact best_nn _ _ _;exact le_rfl
lemma entry_nn {y} (h : ∀ i, 0 ≤ y i) (d p) : 0 ≤ entry y d p :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (scale_nn h _) (base_nn _ _ _ _))

lemma base_at (t : Signals) (s : Short) (h p : Mask) (d : Signs) (a b : ℝ) :
    (if stamp t (face h p) = d then a*(b*best t s (face h p)) else 0) =
      a*(b*base t s (shift (offset h) d) p) := by
  unfold base
  split
  next he => rw [ite_eq_left ((select _ _ _ _).mp he),best_face]
  next he => rw [ite_eq_right (mt (select _ _ _ _).mpr he),mul_zero,mul_zero]

theorem raw_eq (a : Core Scalar.Label) (b : Rim Scalar.Label) (d : Signs) :
    Scalar.Z a b d = raw (freq a) (law b) d := by
  unfold Scalar.Z raw
  rw [← Equiv.sum_comp zip,Fintype.sum_prod_type]
  have hc : (Fintype.card Signals : ℝ) = 64 := by norm_num [Signals,Core]
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hz : zip (h,p) = face h p := rfl
  simp only [hz,Fintype.expect_eq_sum_div_card,hc,base_at,← mul_sum,entry]
  change 4^5 * (((∏ i, law b i (h i,p i)) *
    ∑ t : Signals, ∑ s : Short, scale (freq a) s * base t s (shift (offset h) d) p)/64) = _
  ring

end Prism.Tensor
