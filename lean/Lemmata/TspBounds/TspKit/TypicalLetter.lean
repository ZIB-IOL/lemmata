module

public import Lemmata.TspBounds.TspKit.TypicalChoice
public import Lemmata.TspBounds.TspKit.Shuffles

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Exact single-device partition sums with two tilts. Both short bits
are aligned, so the bit for the end numbered one is complemented. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open TspWeighted (Reading valid Vec)

abbrev Bits := Bool × Bool
def spin (i : Bool) : ℝ := if i then -1 else 1
def value (p : Bits) (i : Bool) := if i then p.2 else p.1
def residue (r : Bool) (p : Bits) : Bits := (p.1 ^^ r,p.2 ^^ r ^^ true)
def halfspin (p : Bits) := (spin p.1+spin p.2)/2

def body (r : Bool) (p : Reading) : ℝ :=
  if valid p then exp (-((toll r p : ℝ)/1000)) else 0
def cap (p : Reading) : ℝ :=
  if valid p then exp (-((joint p : ℝ)/1000)) else 0

def record (a b : Bool) (p : Bits) : Reading := (a,!b,p.1,p.2)
def align (a b d e : Bool) : Reading := (a,!b,d,!e)
def adjust (g t : ℝ) (r : Bool) (p : Bits) := g*halfspin p - t*halfspin (residue r p)
def letter (g t : ℝ) (a b r : Bool) (p : Bits) :=
  body r (record a b p) * exp (adjust g t r p)
def meanLetter (g t : ℝ) (a b : Bool) := 𝔼 r, ∑ p, letter g t a b r p

lemma body_nn (r : Bool) (p : Reading) : 0 ≤ body r p := by unfold body; split <;> positivity
lemma cap_nn (p : Reading) : 0 ≤ cap p := by unfold cap; split <;> positivity
lemma letter_nn (g t : ℝ) (a b r : Bool) (p : Bits) :
    0 ≤ letter g t a b r p := mul_nonneg (body_nn _ _) (exp_pos _).le
lemma meanLetter_nn (g t : ℝ) (a b : Bool) :
    0 ≤ meanLetter g t a b := expect_nonneg fun _ _ => sum_nonneg fun _ _ => letter_nn _ _ _ _ _ _

set_option maxHeartbeats 1500000 in
lemma local_terms (g t : ℝ) (a b : Bool) :
    meanLetter g t a b =
      if a then (if b then high t else right g) else (if b then left g else low t) := by
  unfold meanLetter
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  cases a <;> cases b <;>
    norm_num [meanLetter,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,
      letter,body,record,valid,toll,adjust,halfspin,residue,spin,left,right,low,high,stepA] <;>
    simp only [← exp_add] <;> ring_nf

lemma matrix (g t : ℝ) (x y : Vec) :
    (∑ a, ∑ b, meanLetter g t a b * (x a * y b)) =
    duo t (left g) (right g) (x false) (y false) (x true) (y true) := by
  simp [local_terms,duo]
  ring

set_option maxHeartbeats 1500000 in
lemma junction_form (x y : Vec) :
    (∑ a, ∑ b, ∑ d, ∑ e, cap (align a b d e) * (x a*y b*(x d*y e))) =
    fork (x false) (y false) (x true) (y true) := by
  norm_num [Fintype.sum_bool,cap,align,valid,joint,fork,stepW,pairU]
  ring

end Typical
