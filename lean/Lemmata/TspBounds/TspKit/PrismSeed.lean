module

public import Lemmata.TspBounds.TspKit.PrismCanonical
public import Lemmata.TspBounds.TspKit.PrismRounding

@[expose] public section

namespace Lemmata.TspBounds

/-! A 64 by 32 by 8 seed array. To restore the six omitted bits
translate the five signs and multiply by the corresponding monomial. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000

def seed (q : Word) (d : Signs) (p : Mask) :=
  ∑ j : Word, base (center q j) (reading q j) d p
def monomial (q k : Word) (y : Core ℝ) :=
  ∏ i, (if q i then y i else if k i then (y i)^2 else 1)
def denominator (y : Core ℝ) := ∏ i, (1+(y i)^2)
def recover (coeff : Word → Signs → Mask → ℝ) (y : Core ℝ) (d : Signs) (p : Mask) :=
  ∑ q, ∑ k, monomial q k y * coeff q (shift (action k) d) p

lemma mono_nn {y} (h : ∀ i, 0 ≤ y i) (q k) : 0 ≤ monomial q k y := by
  refine prod_nonneg fun i _ => ?_
  split
  · exact h _
  split <;> positivity
lemma denominator_pos (y) : 0 < denominator y := prod_pos fun _ _ => by positivity

lemma monomial_eq (q j k : Word) (y : Core ℝ) :
    scale y (restore k (reading q j)) = monomial q k y / denominator y := by
  rw [monomial,denominator,← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [restore,reading]
  have he (r a b : Bool) (x : ℝ) :
      factor x (if b then mirror (bit r a) else bit r a) =
      (if r then x else if b then x^2 else 1)/(1+x^2) := by
    cases r <;> cases a <;> cases b <;> simp [factor,mirror,bit,sq]
  exact he _ _ _ _

lemma restore_sum (y : Core ℝ) (d : Signs) (p : Mask) :
    (∑ t, ∑ s, scale y s * base t s d p) =
      ∑ q, ∑ k, (monomial q k y/denominator y) * seed q (shift (action k) d) p := by
  let G (z : Signals × Short) := scale y z.2 * base z.1 z.2 d p
  have he := (Equiv.sum_comp coding G).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  refine he.trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [seed,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change scale y (restore k (reading q j)) * base (turns k (center q j))
    (restore k (reading q j)) d p = _
  rw [monomial_eq,translated]

theorem recover_seed (y : Core ℝ) (d : Signs) (p : Mask) :
    entry y d p = 16/denominator y * recover seed y d p := by
  rw [entry,restore_sum,recover]
  simp only [mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun k _ => by ring

end Prism.Tensor
