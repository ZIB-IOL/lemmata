module

public import Lemmata.TspBounds.TspKit.LogChord
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Lemmata.TspBounds

/-! A logarithm upper bound for packed products. Each table entry
is certified by an integer lower bound on the exponential. -/
noncomputable section
namespace TspKit.PacketLog
open Real Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
def unit : ℕ := 1000000000
def data : ℕ := 167597918219800860158079573735135059790759618431709538373810086335804470440462069782978612015074419871693015026189576548433973876086815187499075291853979532866373033593619734916869135283083753622259495893583218826760414258110475202356302943252575008094398129123454360340182967511512935793911745240827003337529700024937410160047414378170830862175563108205716893438445245269424906035117269221991437633568496557624443800658719441777465121336427182501133035690391089537734796167302267082619557160082483154153102058947473458157609844024021178334041578273114474723060339025488164464130573431215473434685738657183161854420518657986138924285356998388122025620783480747696629074053064594255974247262834742524960453284393173809807149540789015678930572777534810010690708339545648867953735453477097839841007017565330561322196307063613860862260543012182471356220039118875454201919169267248137743436273783414773423146740367322836868450987426941884261660079434771880476870065464507226159322320629016631382640941691175177646795477132340708254026931844948671150481927542658155952885736687425219815666765212022720699156947549227340362610035768698995614198402151565538305553951913271092240325086259871825343950930712265100343997496740545426920375844865
def height (i : ℕ) := Nat.land (Nat.shiftRight data (Nat.mul 32 i)) 4294967295

def part (d x : ℕ) := 120*d^5+120*d^4*x+60*d^3*x^2+20*d^2*x^3+5*d*x^4+x^5
def base (d : ℕ) := 120*d^5
def valid (i : ℕ) :=
  (128+i)*base (32*unit)^32 ≤ 128*part (32*unit) (height i)^32

lemma all_valid : ∀ i : Fin 128,
    (128+i.val)*base (32*unit)^32 ≤ 128*part (32*unit) (height i.val)^32 := by
  decide +kernel

lemma exp_part (d n : ℕ) (hd : 0 < (d:ℝ)) :
    (part d n:ℝ)/(base d:ℝ) ≤ exp ((n:ℝ)/d) := by
  have hh := Real.sum_le_exp_of_nonneg (show 0 ≤ (n:ℝ)/d by positivity) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold part base
  push_cast
  field_simp
  ring

lemma pos : (0:ℝ) < unit := by norm_num [unit]

lemma ordinate_aux (i n : ℕ) (hi : (128+i)*base (32*unit)^32 ≤ 128*part (32*unit) n^32) :
    (unit:ℝ)*log ((128+(i:ℝ))/128) ≤ n := by
  rw [mul_comm,← le_div_iff₀ pos,Real.log_le_iff_le_exp (by positivity)]
  let d := 32*unit
  have hd : 0 < (d:ℝ) := by norm_num [d,unit]
  have ht := exp_part d n hd
  have hh : (128+(i:ℝ))/128 ≤ ((part d n:ℝ)/(base d:ℝ))^32 := by
    have hu : 0 < (base d:ℝ) := by unfold base; push_cast; positivity
    rw [div_pow,div_le_div_iff₀ (by norm_num) (pow_pos hu _),mul_comm _ (128:ℝ)]
    have h := (Nat.cast_le (α := ℝ)).mpr hi
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  refine hh.trans ((pow_le_pow_left₀ (by positivity) ht 32).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  have := pos
  congr 1
  unfold d
  push_cast
  field_simp

lemma ordinate (i : ℕ) (hi : i < 128) :
    (unit:ℝ)*log ((128+(i:ℝ))/128) ≤ height i :=
  ordinate_aux i (height i) (all_valid ⟨i,hi⟩)

lemma ln2_upper : (unit:ℝ)*log 2 ≤ 693147181 := by
  rw [unit]
  push_cast
  linarith only [Real.log_two_lt_d9]
lemma ln2_lower : (693147180:ℝ) ≤ (unit:ℝ)*log 2 := by
  rw [unit]
  push_cast
  linarith only [Real.log_two_gt_d9]

end TspKit.PacketLog
