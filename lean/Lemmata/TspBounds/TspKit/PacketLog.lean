module

public import Lemmata.TspBounds.TspKit.PacketTangent

@[expose] public section

namespace Lemmata.TspBounds

/-! Any selected exponent gives a valid tangent upper bound.
The exponent finder only affects the sharpness. -/
noncomputable section
namespace TspKit.PacketLog
open Real
set_option maxHeartbeats 1500000

def step (v k d : ℕ) :=
  bif Nat.beq (Nat.shiftRight v (Nat.add (Nat.add k d) 7)) 0 then k else Nat.add k d

def pick (v : ℕ) :=
  let a := step v 3000 1024
  let b := step v a 512
  let c := step v b 256
  let d := step v c 128
  let e := step v d 64
  let f := step v e 32
  let g := step v f 16
  let h := step v g 8
  let i := step v h 4
  let j := step v i 2
  step v j 1

def index (v k : ℕ) := Nat.mod (Nat.shiftRight v k) 128
def lin (v k i : ℕ) :=
  Nat.add (Nat.div (Nat.shiftRight (Nat.mul v 1000000000) k) (Nat.add 128 i)) 1
def tangent (v k i : ℕ) :=
  Nat.add (Nat.add (Nat.mul (Nat.add k 7) 693147181) (height i)) (lin v k i)
def top : ℕ := 4098000000000
def read (v : ℕ) :=
  let k := pick v
  Nat.min top (tangent v k (index v k))

lemma lin_le (v k i : ℕ) :
    (unit:ℝ)*(v/((2:ℝ)^k*(128+i))) ≤ lin v k i := by
  let d := 2^k*(128+i)
  have he : lin v k i = v*unit/d+1 := by
    change ((v*unit) >>> k)/(128+i)+1 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  have hd : 0 < d := by unfold d;positivity
  have hh : v*unit < lin v k i * d := by
    rw [he]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hr : (v:ℝ)*unit ≤ lin v k i * ((2:ℝ)^k*(128+i)) := by
    unfold d at hh
    exact_mod_cast hh.le
  rw [← mul_div_assoc,mul_comm (unit:ℝ)]
  exact (div_le_iff₀ (by positivity)).mpr hr

lemma estimate (v k i : ℕ) (hv : 0 < (v:ℝ)) (hi : i < 128) :
    (unit:ℝ)*log v + unit ≤ tangent v k i := by
  let d := (2:ℝ)^k*(128+i)
  have hd : 0 < d := by unfold d;positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hv hd)
  rw [Real.log_div hv.ne' hd.ne'] at hh
  have he : log d = (k+7:ℝ)*log 2 + log ((128+(i:ℝ))/128) := by
    rw [Real.log_div (by positivity) (by positivity),show log 128 = (7:ℝ)*log 2 by
      convert Real.log_pow 2 7 using 1; norm_num]
    rw [show log d = _ from Real.log_mul (by positivity : (2:ℝ)^k ≠ 0)
      (by positivity : 128+(i:ℝ) ≠ 0),Real.log_pow]
    ring
  rw [he] at hh
  change _ ≤ (↑((k+7)*693147181 + height i + lin v k i) : ℝ)
  push_cast
  unfold d at hh
  linarith only [mul_le_mul_of_nonneg_left hh pos.le,
    mul_le_mul_of_nonneg_left ln2_upper (by positivity : 0 ≤ (k:ℝ)+7),
    ordinate i hi,lin_le v k i]

lemma read_le (v) : read v ≤ top := by
  simp only [read,Nat.min_eq_min,min_le_iff,le_refl,true_or]

lemma log_le (v : ℕ) (hv : 0 < (v:ℝ)) (ht : v ≤ 2^4096) :
    (unit:ℝ)*log v + unit ≤ read v := by
  unfold read
  rw [Nat.min_eq_min,Nat.cast_min,le_min_iff]
  refine ⟨?_,estimate _ _ _ hv (Nat.mod_lt _ (by decide : 0 < 128))⟩
  have hg := Real.log_le_log hv (show (v:ℝ) ≤ 2^4096 by exact_mod_cast ht)
  rw [Real.log_pow] at hg
  have hh := mul_le_mul_of_nonneg_left hg pos.le
  have he := ln2_upper
  norm_num [unit,top] at hh he ⊢
  linarith only [hh,he]

def offset (s : ℕ) := unit + s*693147180
theorem sound (v s : ℕ) {z : ℝ} (hz : 0 < z) (h : z ≤ v/(2:ℝ)^s) (ht : v ≤ 2^4096) :
    (unit:ℝ)*log z + offset s ≤ read v := by
  have hv : 0 < (v:ℝ) := (div_pos_iff_of_pos_right (by positivity)).mp (hz.trans_le h)
  have hl := Real.log_le_log hz h
  rw [Real.log_div hv.ne' (by positivity),Real.log_pow] at hl
  unfold offset
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl pos.le,log_le v hv ht,
    mul_le_mul_of_nonneg_left ln2_lower (Nat.cast_nonneg (α := ℝ) s)]

end TspKit.PacketLog
