module

public import Lemmata.TspBounds.Weighted.MatrixChain

@[expose] public section

namespace Lemmata.TspBounds

/-! Charges in Mesh. The ordinary switch reads the input twist. At a junction
both pairs are link ports, the twist is fixed to zero, and we discard its
one-unit rail in the lower bound. All scalar comparisons use rational bounds. -/
noncomputable section
namespace Mesh
open Finset TspCount
open TspWeighted (Reading valid Vec Mat)

def toll (t : Bool) (x : Reading) : ℕ :=
  if x.1 ^^ x.2.1 then (if t ^^ x.1 ^^ x.2.2.1 then 608 else 0)
  else if x.1 then (if x.2.2.1 then 497 else 565)
  else if x.2.2.1 then 1019 else 411

def joint (x : Reading) : ℕ :=
  if x.1 ^^ x.2.1 then (if x.1 ^^ x.2.2.1 then 536 else 0)
  else if x.1 ^^ x.2.2.1 then 536 else 454

def z : ℝ := 200 / 201
def C : ℝ := 118864 / 100000
def p : ℝ := 1142222 / 1000000
def P : ℝ := 1241944 / 1000000

def E : ℝ := 128750410 / 1000000000
def A : ℝ := 59727606 / 1000000000
def B : ℝ := 6205590 / 1000000000
def F : ℝ := 83843097 / 1000000000
def U : ℝ := 1048198604 / 1000000000
def S : ℝ := 103898186 / 1000000000
def Y : ℝ := 69022534 / 1000000000

lemma z_pos : 0 < z := by norm_num [z]
lemma z_lt : z < 1 := by norm_num [z]
lemma C_pos : 0 < C := by norm_num [C]
lemma p_gt : 1 < p := by norm_num [p]
lemma P_pos : 0 < P := by norm_num [P]

def term (t : Bool) (x : Reading) : ℝ := if valid x then z ^ toll t x else 0
def mass (x : Reading) : ℝ := ∑ t, term t x
def fixed (x : Reading) : ℝ := if valid x then z ^ joint x else 0

lemma term_nn (t : Bool) (x : Reading) : 0 ≤ term t x := by
  unfold term
  split
  · exact pow_nonneg z_pos.le _
  · exact le_rfl

lemma mass_nn (x : Reading) : 0 ≤ mass x := sum_nonneg fun _ _ => term_nn _ _

lemma fixed_nn (x : Reading) : 0 ≤ fixed x := by
  unfold fixed
  split
  · exact pow_nonneg z_pos.le _
  · exact le_rfl

set_option exponentiation.threshold 3000
set_option maxHeartbeats 1000000
lemma e_up : z^411 ≤ E := by norm_num [z,E]
lemma a_up : z^565 ≤ A := by norm_num [z,A]
lemma b_up : z^1019 ≤ B := by norm_num [z,B]
lemma f_up : z^497 ≤ F := by norm_num [z,F]
lemma u_up : 1+z^608 ≤ U := by norm_num [z,U]
lemma s_up : z^454 ≤ S := by norm_num [z,S]
lemma y_up : z^536 ≤ Y := by norm_num [z,Y]

end Mesh
