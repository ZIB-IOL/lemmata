module

public import Lemmata.TspBounds.TspKit.PrismMarkTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Conditional on a fixed population, there are three public tests.
The first two use the long assignments and the last uses two short
permutations per list. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount Real
open Typical (Twists Route Connected)
open Weave (Name name_card)
open scoped BigOperators Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {l n : ℕ} {V : Type}

def multiply (a : ℝ) (f : Question V) : Question V := fun x y d => a*f x y d
def allowance (V : Type) [Fintype V] (l n : ℕ) :=
  2*(Test.inflation V l n*exp (-RowTest.save)^(4*l*n))

lemma below {D : Draw l n} {y : Twists (5*l) n} (hc : Connected (wire D))
    {a : ℝ} (ha : 0 < a) {f : Question V} {z : Data V n}
    (h : Test.spike (multiply a f) D y z < 1) :
    Test.debit f D y z ≤ 4*(l:ℝ)*n*(Test.center f z + RowTest.tol/a) := by
  rw [Test.spike,ite_eq_left hc] at h
  have ht := exp_lt_one_iff.mp h
  simp only [Test.charge,Test.center,multiply,← mul_expect,← mul_sum,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at ht
  have he := neg_of_mul_neg_right ht RowTest.heat_pos.le
  unfold Test.debit Test.center
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm a (4*(l:ℝ)*n),mul_add a,mul_div_cancel₀ _ ha.ne']
  linarith only [he]

lemma spike_mean [Fintype V] [NeZero l] [NeZero n] {f : Question V} (h : Test.bounded f)
    (z : Data V n) : (𝔼 D : Draw l n, 𝔼 y, Test.spike f D y z) ≤ allowance V l n := by
  refine (expect_le_expect (fun D _ => Test.twist_average f D z)).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (Test.assignment f h z) (by norm_num)

namespace Plan
variable (p : Plan)
def watch (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) (z : Kinds l n) :=
  Test.spike (multiply 500 p.ask) D y z +
    (∑ c, Test.spike (multiply 10000 p.survey) D y (paint z c)) +
    Link.risk σ (p.field D y z)

lemma bounded_ask : Test.bounded (multiply 500 (p.ask (l := l))) := by
  intro a b d
  rw [multiply,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 500),RowTest.height]
  linarith only [p.ask_bound a b d]
lemma bounded_survey : Test.bounded (multiply 10000 (p.survey (l := l))) := by
  intro a b d
  rw [multiply,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000),RowTest.height]
  linarith only [p.survey_abs a b d]
lemma watch_nn (D : Draw l n) (σ y z) : 0 ≤ p.watch D σ y z :=
  add_nonneg (add_nonneg (Test.spike_nn _ _ _ _) (sum_nonneg fun _ _ => Test.spike_nn _ _ _ _))
    (Link.risk_nn _ _)

def riskBound (l n : ℕ) := allowance (Kind l) l n +
  (Fintype.card Palette:ℝ)^(3*n)*allowance (Painted l) l n + Link.budget (5*l) n

variable [NeZero l] [NeZero n]
theorem watch_mean (z : Kinds l n) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, p.watch D σ y z) ≤ riskBound l n := by
  simp only [watch,expect_add_distrib,Fintype.expect_const]
  refine add_le_add (add_le_add (spike_mean p.bounded_ask z) ?_) ?_
  · simp only [expect_sum_comm]
    refine (sum_le_sum (s := univ) (fun c _ => spike_mean p.bounded_survey (paint z c))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,Nat.cast_pow]
  have he (D : Draw l n) :
      (𝔼 σ : Route (5*l) n, 𝔼 y, Link.risk σ (p.field D y z)) ≤ Link.budget (5*l) n := by
    rw [expect_comm]
    exact (expect_le_expect (fun y _ => Link.risk_mean (p.field D y z))).trans_eq (Fintype.expect_const _)
  exact (expect_le_expect (fun D _ => he D)).trans_eq (Fintype.expect_const _)



def toll (p : Plan) (z : Kinds l n) :=
  4*(l:ℝ)*n*Test.center p.ask z +
  (mass (5*l) n:ℝ)/2*(𝔼 i, p.junction (Scalar.label (z i))) + (mass (5*l) n:ℝ)*0.0000001

theorem standard {p : Plan} {z : Kinds l n} (hp : p.Ready (Scalar.label ∘ z))
    {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n} (hc : Connected (wire D))
    (h : p.watch D σ y z < 1) :
    Test.debit p.ask D y z + Link.penalty σ (p.field D y z) ≤ p.toll z := by
  let m := p.field D y z
  let c := p.shades z m
  have hn := Link.risk_nn σ m
  have ha := Test.spike_nn (multiply 500 p.ask) D y z
  have hs := sum_nonneg (s := univ) (fun u _ =>
    Test.spike_nn (multiply 10000 p.survey) D y (paint z u))
  have hi := single_le_sum (f := fun u => Test.spike (multiply 10000 p.survey) D y (paint z u))
    (fun _ _ => Test.spike_nn _ _ _ _) (mem_univ c)
  unfold watch at h
  have hr : Link.risk σ m < 1 := by unfold m;linarith only [ha,hs,h]
  have hw := below hc (by norm_num : (0:ℝ)<500) (f := p.ask) (z := z) (by
    unfold m at hn;linarith only [hs,h,hn])
  have ht := below hc (by norm_num : (0:ℝ)<10000) (f := p.survey) (z := paint z c) (by
    unfold m at hn;linarith only [ha,hi,h,hn])
  have hl := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hln : 0 ≤ (l:ℝ)*n := by positivity
  have hd : Link.diff p (Scalar.label ∘ z) m ≤ 3*(n:ℝ)*Link.eps := by
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<10) hl)
    have he := p.distance_eq D y z
    dsimp only at he
    unfold c m at *
    norm_num [RowTest.tol] at ht
    unfold Link.eps
    linarith only [ht,he,hln]
  have hj := Link.penalty_le hp (fun i => p.field_abs D y z i) hr hd
  have hn' := Nat.cast_ne_zero (R := ℝ) |>.mpr (NeZero.ne n)
  have he : (mass (5*l) n:ℝ)/2*(𝔼 i, p.junction (Scalar.label (z i))) =
      (5*(l:ℝ))*(∑ i, p.junction (Scalar.label (z i))) := by
    rw [Fintype.expect_eq_sum_div_card,name_card,mass]
    push_cast
    field_simp
    ring
  unfold toll
  rw [he,mass]
  push_cast at hj ⊢
  unfold RowTest.tol at hw
  unfold Link.eps at hj
  simp only [Function.comp_apply] at hj
  linarith only [hw,hj,hln]

end Plan
end Prism.Strata
