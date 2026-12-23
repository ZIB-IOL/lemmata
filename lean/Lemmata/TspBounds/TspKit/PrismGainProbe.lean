module

public import Lemmata.TspBounds.TspKit.PrismScalar

@[expose] public section

namespace Lemmata.TspBounds

/-! Scale only the simultaneous deviation test. The original probe
is still used inside the weighted sum and in the local rebate. -/
noncomputable section
namespace Prism.Gain
open TspKit Finset TspCount LocalTest Real
open scoped BigOperators
open Typical (Route Twists Shorts Longs pass decode)
open TspWeighted (valid)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ}

def boosted : Question (Kind l) := fun x y d => 1000*probe x y d
def offset : ℝ := RowTest.tol/1000

lemma boosted_bounded : Test.bounded (boosted (l := l)) := by
  intro x y d
  have hp := add_pos_of_pos_of_nonneg tiny_pos (Z_nn x y d)
  have hl : -1000 ≤ log (tiny + Z x y d) :=
    (le_log_iff_exp_le hp).mpr (le_add_of_nonneg_right (Z_nn _ _ _))
  have hu : log (tiny + Z x y d) ≤ 1000 := by
    refine (log_le_iff_le_exp hp).mpr ?_
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1000) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    linarith only [he,tiny_one,Z_upper x y d]
  rw [boosted,probe,abs_le,RowTest.height]
  constructor <;> linarith only [hl,hu]

lemma boosted_standard {D : Draw l n} {y : Twists (5*l) n}
    (ht : Test.standard (boosted (l := l)) D y) (z : Kinds l n) :
    Test.debit probe D y z ≤ 4*(l:ℝ)*n*(Test.center probe z+offset) := by
  have he := ht z
  simp only [Test.debit,Test.center,boosted,← mul_sum,← mul_expect] at he
  unfold Test.debit Test.center offset
  linarith only [he]

def boost (a : ℝ) (l n : ℕ) :=
  exp ((mass (5*l) n:ℝ)*(a-τ) + (4*(l:ℝ)*n)*(offset-RowTest.tol))

lemma boost_pos (a : ℝ) (l n : ℕ) : 0 < boost a l n := exp_pos _

lemma reprice (a : ℝ) (z : Kinds l n) :
    boost a l n * Prism.raise probe z =
      exp ((mass (5*l) n:ℝ)*a + 4*(l:ℝ)*n*(Test.center probe z+offset)) := by
  rw [boost,Prism.raise,← exp_add]
  congr 1;ring

lemma witness {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n}
    (ht : Test.standard (boosted (l := l)) D y) {a : ℝ} (x : Shorts (5*l) n) (p : Longs (5*l) n)
    (hl : ∀ i, low (x i)) (hp : pass (wire D) p) (hv : ∀ i, valid (decode σ x p i))
    (hb : (points (tags l n) σ (wire D) y x p:ℝ) < 1000*(mass (5*l) n:ℝ)*a) :
    1 ≤ boost a l n * count D probe σ y := by
  let v := emitted D y p
  let z := kindOf x v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (in_total D probe σ y x v hl) (boost_pos a l n).le)
  rw [← mul_assoc,reprice]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (raw_lower D probe z σ y x p hp hv) (exp_pos _).le)
  rw [← exp_add]
  apply one_le_exp_iff.mpr
  linarith only [boosted_standard ht z,hb]

end Prism.Gain
