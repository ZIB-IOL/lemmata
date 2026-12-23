module

public import Lemmata.TspBounds.TspKit.HomogeneousBox
public import Lemmata.TspBounds.TspKit.PrismChartSeed

@[expose] public section

namespace Lemmata.TspBounds

/-! A division-free certificate for the cost of the shuffled marked
junctions. The two sides have degree 46 in the saddle and 10 in the
imbalance between the two short pools. -/
noncomputable section
namespace Prism.Strata.Short.Word
open TspKit.Homogeneous Box
open Saddle (a b)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

lemma rangeA : 84923 ≤ 1000000*a ∧ 1000000*a ≤ 84924 := by
  have hh := Chart.toll2466
  norm_num [TspKit.Directed.Q] at hh
  unfold a
  constructor <;> linarith only [hh.1,hh.2]

lemma rangeB : 63228 ≤ 1000000*b ∧ 1000000*b ≤ 63229 := by
  have hh := Chart.toll2761
  norm_num [TspKit.Directed.Q] at hh
  unfold b
  constructor <;> linarith only [hh.1,hh.2]

lemma rangeG : 991220000000 ≤ 10^12*(1+a^2-4*b^2) ∧
    10^12*(1+a^2-4*b^2) ≤ 991222000000 := by
  have A := rangeA
  have B := rangeB
  have hA := pow_le_pow_left₀ (by norm_num) A.1 2
  have hA' := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 84923).trans A.1) A.2 2
  have hB := pow_le_pow_left₀ (by norm_num) B.1 2
  have hB' := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 63228).trans B.1) B.2 2
  constructor <;> linarith only [hA,hB,hA',hB']

def A := scalar (1000000*a) 84923 84924 (by norm_num;exact rangeA.1) (by norm_num;exact rangeA.2)
def B := scalar (1000000*b) 63228 63229 (by norm_num;exact rangeB.1) (by norm_num;exact rangeB.2)
def R := scalar (10^12*(1+a^2-4*b^2)) 991220000000 991222000000
  (by push_cast;exact rangeG.1) (by push_cast;exact rangeG.2)

def M : Box := 1000000
def I := x+xc
def K := y+yc
def C := A+2*B
def D := M*I^2+C*x^2
def Y := x*(C*I^2+M*x^2)
def W := D*I^2+x*Y
def p := M*xc*(I+x)*(I^2+x^2)*K+x*Y*yc
def q := x*(K+y)*D*I
def u := D*I^2*K+x*Y*y
def v := x*yc*D*I

def U (s t : Box) := M*s^2+A*t^2
def V (s t : Box) := M*t^2+A*s^2
def T (s t : Box) := 2*B*s*t
def G (s t : Box) := M*A*(s^4+t^4)+R*s^2*t^2
def H (s t : Box) := V s t * D^2 * I^2 + U s t * Y^2 + 2*T s t *D*Y*I
def N := M*((p*u)^2+(q*v)^2)+A*((p*v)^2+(q*u)^2)+4*B*p*q*u*v
def L := H p q * G u v + H u v * G p q
def left := 250*N*L
def right := 133*W*D^4*I^4*K^4*L+300*W^2*D^2*I^2*K^2*G p q*G u v

set_option maxHeartbeats 0 in
theorem checked : Formula.test left.high right.low = true := by decide +kernel

theorem ordered {w} (h : UnitBox w) : left.val w ≤ right.val w :=
  Box.le checked h

end Prism.Strata.Short.Word
