module

public import Lemmata.TspBounds.TspKit.PrismOrbitEstimate

@[expose] public section

namespace Lemmata.TspBounds

/-! A zero exterior field makes two adjacent sign contributions equal.
We need the symmetry of the integer calculation itself here. -/
namespace Prism.Tensor.Pack.Mirror
open TspKit Finset Radix
open scoped BigOperators
open Weave (Color)
set_option maxHeartbeats 1500000

def Stable (g : Signs → ℕ) (i : Color) := ∀ d, g (flip i d) = g d

lemma flip_twice (i d) : flip i (flip i d) = d := by
  exact shift_shift _ d

lemma flip_commute (i k d) : flip i (flip k d) = flip k (flip i d) := by
  exact shift_comm _ _ d

lemma stable_blend (i k c) (g : Signs → ℕ) (h : Stable g i) : Stable (blend k c g) i := by
  intro d
  rw [blend,blend,h,flip_commute,h]

lemma fresh (i g) : Stable (blend i 0 g) i := by
  intro d
  rw [blend,blend,flip_twice,show weight 0 false = weight 0 true by decide +kernel,add_comm]

lemma constant (x : WordC) (g) (i : Color) (hi : x i = 0) : Stable (value x g) i := by
  rw [value]
  fin_cases i
  · apply stable_blend
    apply stable_blend
    change x 0 = 0 at hi
    rw [hi]
    exact fresh _ _
  · apply stable_blend
    change x 1 = 0 at hi
    rw [hi]
    exact fresh _ _
  · change x 2 = 0 at hi
    rw [hi]
    exact fresh _ _

def four (z : ℕ) (a b c : Bool) :=
  ∏ i : Bool, ∏ j : Bool, digit radix (address ![a,b,c,i,j]) z

lemma four_lane (g : Signs → ℕ) (h : ∀ d, g d < 2^122) (a b c) :
    four (lane g) a b c = ∏ i : Bool, ∏ j : Bool, g ![a,b,c,i,j] := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [lane,unpack (by decide : 0 < radix) _ _ _ (lane_small g h)]
  simp [address_injective.eq_iff]

lemma four0 (g : Signs → ℕ) (h : ∀ d, g d < 2^122) (hs : Stable g 0) (b c) :
    four (lane g) true b c = four (lane g) false b c := by
  rw [four_lane _ h,four_lane _ h]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  convert hs ![false,b,c,i,j] using 2
  funext k
  fin_cases k <;> simp [flip,changeSign,shift,offset,unit]

lemma four1 (g : Signs → ℕ) (h : ∀ d, g d < 2^122) (hs : Stable g 1) (a c) :
    four (lane g) a true c = four (lane g) a false c := by
  rw [four_lane _ h,four_lane _ h]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  convert hs ![a,false,c,i,j] using 2
  funext k
  fin_cases k <;> simp [flip,changeSign,shift,offset,unit]

lemma four2 (g : Signs → ℕ) (h : ∀ d, g d < 2^122) (hs : Stable g 2) (a b) :
    four (lane g) a b true = four (lane g) a b false := by
  rw [four_lane _ h,four_lane _ h]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  convert hs ![a,b,false,i,j] using 2
  funext k
  fin_cases k <;> simp [flip,changeSign,shift,offset,unit]

end Prism.Tensor.Pack.Mirror
