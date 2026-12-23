module

public import Lemmata.TspBounds.Weighted.MatrixChain

@[expose] public section

namespace Lemmata.TspBounds

/-!
The four readings are the two exterior list parities and the two exterior
check parities. Prices in this file are in units of S = 104000. We use the
parameter choice suggested in Sebastian's Catbox post 914. The vector
and open chain operations are those of Weighted.MatrixChain.
-/
noncomputable section
namespace Weave
open Finset TspCount
open TspWeighted (Reading valid Vec Mat sq applyM sq_nn product suffix suffix_step)

def toll (t : Bool) (p : Reading) : ℕ :=
  if p.1 ^^ p.2.1 then (if t ^^ p.1 ^^ p.2.2.1 then 28 else 0)
  else if p.1 then (if p.2.2.1 then 25 else 27)
  else if p.2.2.1 then 51 else 23

def z : ℝ := 74/83
def C : ℝ := 112871/100000
def E : ℝ := z^23
def A : ℝ := z^27
def B : ℝ := z^51
def F : ℝ := z^25
def U : ℝ := 1+z^28

lemma z_pos : 0 < z := by norm_num [z]
lemma z_lt : z < 1 := by norm_num [z]
lemma C_pos : 0 < C := by norm_num [C]

def term (t : Bool) (p : Reading) : ℝ := if valid p then z^toll t p else 0
def mass (p : Reading) : ℝ := ∑ t, term t p

lemma term_nn (t : Bool) (p) : 0 ≤ term t p := by
  unfold term
  split
  · exact pow_nonneg z_pos.le _
  · exact le_rfl

lemma mass_nn (p) : 0 ≤ mass p := sum_nonneg fun _ _ => term_nn _ _

def matrix (X Y : Vec) : Mat :=
  fun i j => ∑ a, ∑ b, mass (i,j,a,b) * X a * Y b

lemma matrix_formula (X Y : Vec) :
    matrix X Y false false = 2*(E*(X false*Y false)+B*(X true*Y true)) ∧
    matrix X Y false true = U*(X false*Y true+X true*Y false) ∧
    matrix X Y true false = U*(X false*Y true+X true*Y false) ∧
    matrix X Y true true = 2*(A*(X false*Y false)+F*(X true*Y true)) := by
  simp [matrix,mass,term,toll,valid,E,A,B,F,U]
  (repeat' apply And.intro) <;> ring

def center : ℝ := (E+A+B+F)/2
def slope : ℝ := (E+A-B-F)/2
def offset : ℝ := (E-A+B-F)/2
def tilt : ℝ := (E-A-B+F)/2

set_option maxHeartbeats 1000000 in
lemma certificate :
    0 ≤ slope ∧ slope ≤ center ∧ center + slope ≤ C ∧
    0 < slope^2 + U^2 - tilt^2 ∧
    ((C-center)*slope + offset*tilt)^2 ≤
      (slope^2+U^2-tilt^2)*((C-center)^2-U^2-offset^2) := by
  norm_num [center,slope,offset,tilt,E,A,B,F,U,C,z]

lemma disc {v q : ℝ} (hv : v^2+q^2=1) :
    0 ≤ center+slope*v ∧ center+slope*v ≤ C ∧
    (offset+tilt*v)^2+(U*q)^2 ≤ (C-(center+slope*v))^2 := by
  obtain ⟨hs,ho,he,hp,hc⟩ := certificate
  have hl : -1 ≤ v := by nlinarith [sq_nonneg q]
  have hr : v ≤ 1 := by nlinarith [sq_nonneg q]
  refine ⟨by nlinarith,by nlinarith,?_⟩
  let a := slope^2+U^2-tilt^2
  let b := (C-center)*slope+offset*tilt
  apply le_of_mul_le_mul_left _ hp
  change a * _ ≤ a * _
  linear_combination hc + sq_nonneg (a*v-b) + a*U^2 * hv

lemma symmetric_estimate (m h r x y : ℝ) (hm : 0 ≤ m) (hm' : m ≤ C)
    (hd : h^2+r^2 ≤ (C-m)^2) :
    ((m+h)*x+r*y)^2+(r*x+(m-h)*y)^2 ≤ C^2*(x^2+y^2) := by
  have hb : (h*x+r*y)^2 + (r*x-h*y)^2 ≤ (C-m)^2*(x^2+y^2) := by
    convert mul_le_mul_of_nonneg_right hd (show 0 ≤ x^2+y^2 by positivity) using 1
    ring
  have hu : (h*x+r*y)*x+(r*x-h*y)*y ≤ (C-m)*(x^2+y^2) := by
    rcases hm'.eq_or_lt with he|hl
    · rw [he,sub_self] at hd ⊢
      have hh : h = 0 := by nlinarith [sq_nonneg r]
      have hr : r = 0 := by nlinarith [sq_nonneg h]
      simp [hh,hr]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    linear_combination (hb + sq_nonneg ((C-m)*x-(h*x+r*y)) +
      sq_nonneg ((C-m)*y-(r*x-h*y))) / 2
  linear_combination hb + 2*m * hu

end Weave
