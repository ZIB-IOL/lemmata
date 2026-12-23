module

public import Lemmata.TspBounds.TspKit.PrismMarkedSum
public import Lemmata.TspBounds.TspKit.PrismRate

@[expose] public section

namespace Lemmata.TspBounds

/-! Scale the price by the exact switch and packet counts and retain
the explicit polynomial overhead of the two short shuffles. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}

def AllowsMarked (a : ℝ) := a + 0.00000012 ≤ 2/3*log 2 - target
def overheadMarked (l : ℕ) := Short.extra (5*l)*overhead l
def perKind (l n : ℕ) := overheadMarked l^(3*n)*exp (-RowTest.save)^(4*l*n)

namespace Plan
variable {p : Plan} {a : ℝ} {z : Kinds l n}

def scaleUp (p : Plan) (a : ℝ) (z : Kinds l n) :=
  exp ((mass (5*l) n:ℝ)*a + p.toll z)
lemma scaleUp_pos (p : Plan) (a : ℝ) (z : Kinds l n) : 0 < p.scaleUp a z := exp_pos _

lemma Ready.saved [NeZero n] (h : p.Ready (Scalar.label ∘ z)) (ha : AllowsMarked a) :
    (mass (5*l) n:ℝ)*a + p.toll z + p.activityBill z +
      (mass (5*l) n:ℝ)*(𝔼 i, localTerm (z i)) + ((4*l*n:ℕ):ℝ)*(-5*log 2) ≤
      ((4*l*n:ℕ):ℝ)*(-RowTest.save) := by
  have he : 0 ≤ (l:ℝ)*n := by positivity
  have hh := mul_le_mul_of_nonneg_left h.saving he
  have hu := mul_le_mul_of_nonneg_left (show a + 0.00000012 ≤ 2/3*log 2 - target from ha) he
  unfold toll activityBill mass
  push_cast
  norm_num [RowTest.save,RowTest.heat,RowTest.tol]
  linarith only [hh,hu,he]

lemma Ready.weighted [NeZero n] (h : p.Ready (Scalar.label ∘ z)) (ha : AllowsMarked a) :
    p.scaleUp a z * (p.markedBulk z * (outerBulk z * (1/32:ℝ)^(4*l*n))) ≤ perKind l n := by
  rw [markedBulk,overheadBill,mul_assoc _ (bulk z),← mul_assoc (bulk z),all_lists,
    factor32,scaleUp,perKind,← exp_nat_mul]
  have ho : 0 < overhead l := lt_of_lt_of_le one_pos (overhead_one _)
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.saved ha))
    (pow_nonneg (show 0 ≤ overheadMarked l from
      mul_nonneg (by unfold Short.extra;positivity) ho.le) (3*n))
  rw [exp_add,exp_add,exp_add] at he
  unfold overheadMarked at he ⊢
  rw [mul_pow] at he ⊢
  convert he using 1
  ring

def check (p : Plan) (a : ℝ) (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n)
    (z : Kinds l n) := p.watch D σ y z + p.scaleUp a z * p.subcount D z σ y

lemma check_nn (p : Plan) (a : ℝ) (D : Draw l n) (σ y z) : 0 ≤ p.check a D σ y z :=
  add_nonneg (p.watch_nn _ _ _ _) (mul_nonneg (p.scaleUp_pos _ _).le (p.subcount_nn _ _ _ _))

theorem Ready.check_mean [NeZero l] [NeZero n] (h : p.Ready (Scalar.label ∘ z))
    (ha : AllowsMarked a) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, p.check a D σ y z) ≤ riskBound l n + perKind l n := by
  simp only [check,expect_add_distrib,← mul_expect]
  exact add_le_add (p.watch_mean z) ((mul_le_mul_of_nonneg_left (p.subcount_bound z)
    (p.scaleUp_pos a z).le).trans (h.weighted ha))

end Plan
end Prism.Strata
