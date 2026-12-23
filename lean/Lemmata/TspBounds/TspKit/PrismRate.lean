module

public import Lemmata.TspBounds.TspKit.PrismSum

@[expose] public section

namespace Lemmata.TspBounds

/-! Extract the logarithmic cost per ordinary switch from the
exact finite weighted count. The only analytic assumption in this
step is the stated inequality on the empirical label distribution. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount LocalTest Real
open scoped BigOperators
open Typical (Row Slot Contact Wiring Seat)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ}

def localTerm (a : Kind l) :=
  log (gross a.x)/2 + 4/5*log (divisor a) + 1/5*log a.capacity

def Saving (f : Question (Kind l)) : Prop :=
  ∀ {n : ℕ} [NeZero n] (z : Kinds l n),
    (𝔼 i, localTerm (z i)) + 2/15*Test.center f z ≤ 2/3*log 2 - τ - RowTest.tol

def overhead (l : ℕ) := (10*(l:ℝ)+1)^4*(4*(l:ℝ)+1)^4
def unitBudget (l n : ℕ) := overhead l^(3*n)*exp (-RowTest.save)^(4*l*n)
def totalBudget (l n : ℕ) := (Fintype.card (Kind l):ℝ)^(3*n)*unitBudget l n

lemma overhead_one (l : ℕ) : 1 ≤ overhead l := by
  have ha : 1 ≤ 10*(l:ℝ)+1 := by simp
  have hb : 1 ≤ 4*(l:ℝ)+1 := by simp
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)

lemma one_list (a : Kind l) :
    shortPrice a * a.connectorCost = overhead l * exp (10*(l:ℝ)*localTerm a) := by
  have he : 10*(l:ℝ)*localTerm a = ((5*l:ℕ):ℝ)*log (gross a.x) +
      ((2*(4*l):ℕ):ℝ)*log (divisor a) + ((2*l:ℕ):ℝ)*log a.capacity := by
    unfold localTerm; push_cast;ring
  rw [he,exp_add,exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log (gross_pos _),
    exp_log (divisor_pos _),exp_log (Kind.capacity_pos _)]
  rw [shortPrice,shortCost,Kind.connectorCost,Kind.extra,Typical.seats,
    show Fintype.card Letter = 4 by decide,overhead]
  push_cast
  ring

lemma all_lists [NeZero n] (z : Kinds l n) :
    bulk z*outerBulk z = overhead l^(3*n) *
      exp ((mass (5*l) n:ℝ)*(𝔼 i, localTerm (z i))) := by
  rw [bulk,outerBulk,← prod_mul_distrib]
  simp only [one_list,prod_mul_distrib,prod_const,card_univ,name_card,← Real.exp_sum,← mul_sum]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fintype.expect_eq_sum_div_card,name_card,mass]
  refine congrArg (fun x : ℝ => overhead l^(3*n)*exp x) ?_
  push_cast
  field_simp
  ring

lemma factor32 (j : ℕ) : (1/32:ℝ)^j = exp ((j:ℝ)*(-5*log 2)) := by
  rw [exp_nat_mul,neg_mul,exp_neg]
  have he : exp (5*log 2) = 32 := by
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [he,one_div]

lemma scaled_save [NeZero n] {f : Question (Kind l)} (h : Saving f) (z : Kinds l n) :
    (mass (5*l) n:ℝ)*τ + 4*l*n*(Test.center f z+RowTest.tol) +
    ((mass (5*l) n:ℝ)*(𝔼 i, localTerm (z i))) +
    ((4*l*n:ℕ):ℝ)*(-5*log 2) ≤ ((4*l*n:ℕ):ℝ)*(-RowTest.save) := by
  have he : 0 ≤ (l:ℝ)*n := by positivity
  have hh := mul_le_mul_of_nonneg_left (h z) he
  unfold mass
  push_cast
  norm_num [RowTest.save,RowTest.tol,RowTest.heat] at hh ⊢
  linarith only [hh,he]

lemma weighted_bound [NeZero n] {f : Question (Kind l)} (h : Saving f) (z : Kinds l n) :
    raise f z * (bulk z * (outerBulk z * (1/32:ℝ)^(4*l*n))) ≤ unitBudget l n := by
  rw [← mul_assoc (bulk z),all_lists,factor32,raise,unitBudget,← exp_nat_mul]
  have ho : 0 < overhead l := lt_of_lt_of_le one_pos (overhead_one _)
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (scaled_save h z))
    (pow_nonneg ho.le (3*n))
  rw [exp_add,exp_add] at he
  convert he using 1
  ring

theorem count_bound [NeZero l] [NeZero n] {f : Question (Kind l)}
    (hf : Sound f) (hs : Saving f) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, count D f σ y) ≤ totalBudget l n := by
  simp only [count,expect_sum_comm,← mul_expect]
  refine (sum_le_sum (fun z _ => (mul_le_mul_of_nonneg_left (subtotal_bound hf z)
    (raise_pos f z).le).trans (weighted_bound hs z))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,Nat.cast_pow]
  rfl

end Prism
