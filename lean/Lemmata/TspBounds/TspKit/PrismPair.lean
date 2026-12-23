module

public import Lemmata.TspBounds.TspKit.PrismShort
public import Lemmata.TspBounds.TspKit.BalancePairs

@[expose] public section

namespace Lemmata.TspBounds

/-! The exact four-letter connector. The coordinates of a letter
are the shifted bit H and the physical bit P. Their xor gives Y. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open Typical (Bits spin)
set_option maxHeartbeats 1500000
abbrev Letter := Bool × Bool

def emit (t p e : Bool) : Letter := (p ^^ t ^^ e,p)
def signal (a : Letter) := a.1 ^^ a.2
def ratePair (x : ℝ) (s : Bits) := bitRate x s.1*bitRate x s.2
def read (s p : Bits) := Typical.record s.1 s.2 p

lemma signal_emit (t p e : Bool) : signal (emit t p e) = (t ^^ e) := by
  cases t <;> cases p <;> cases e <;> rfl
lemma ratePair_nn {x : ℝ} (hx : 0 ≤ x) (s : Bits) : 0 ≤ ratePair x s :=
  mul_nonneg (bitRate_nn hx _) (bitRate_nn hx _)

namespace Pair
open Real
open Saddle (y)

def single (x : ℝ) (t : Bool) (p : Bits) :=
  ∑ s : Bits, ratePair x s * weight connector t (read s p)
def K (x : ℝ) (a b : Letter) :=
  if signal a = signal b then 0 else single x (signal a) (a.2,b.2)/2

def s := exp (-3.212)
def plus := exp (-2.140)+exp (-2.886)
def minus := exp (-5.352)+exp (-2.792)
def k := (plus+minus)/2
def z := (plus-minus)/2
def A (x : ℝ) := 1+s*y x^2
def B (x : ℝ) := s+y x^2
def C (x : ℝ) := k*y x
def D (x : ℝ) := z*y x
def det (x : ℝ) := A x*B x-C x^2
def g (x : ℝ) := D x^2/det x

def L (x : ℝ) (a b : Bool) :=
  if a = b then (if a then B x else A x) else C x
def L' (x : ℝ) (a b : Bool) :=
  if a = b then (if a then B x else A x) else -C x
def T (x : ℝ) (a b : Bool) := if a = b then 0 else D x
def M (x : ℝ) (a b : Letter) :=
  (L x a.1 b.1 + (spin a.2 + spin b.2)*T x a.1 b.1 +
    spin a.2*spin b.2*g x*L' x a.1 b.1)/4

lemma K_nn {x : ℝ} (hx : 0 ≤ x) (a b : Letter) : 0 ≤ K x a b := by
  unfold K; split
  · exact le_rfl
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (ratePair_nn hx _) (weight_nn _ _ _)) (by norm_num)

lemma single_table (x : ℝ) (t : Bool) (p : Bits) :
    single x t p =
      if p.1 = p.2 then (if p.1 then minus else plus)*y x
      else if p.1 ^^ t then B x else A x := by
  rcases p with ⟨a,b⟩
  cases t <;> cases a <;> cases b <;>
    norm_num [single,Fintype.sum_prod_type,Fintype.sum_bool,weight,toll,connector,read,TspWeighted.valid,
      Typical.record,ratePair,bitRate,minus,plus,B,A,s] <;> ring

lemma K_table (x : ℝ) (a b : Letter) :
    K x a b =
    (L x a.1 b.1 + (spin a.2 + spin b.2)*T x a.1 b.1 -
      spin a.2*spin b.2*L' x a.1 b.1)/4 := by
  rcases a with ⟨i,p⟩
  rcases b with ⟨j,q⟩
  cases i <;> cases p <;> cases j <;> cases q <;>
    simp [K,signal,single_table,L,L',T,C,D,k,z,spin] <;> ring

end Pair
end Prism
