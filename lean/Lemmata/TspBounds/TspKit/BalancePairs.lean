module

public import Lemmata.TspBounds.TspKit.BalanceScale

@[expose] public section

namespace Lemmata.TspBounds

/-! Pairing a fixed histogram on shuffled two-ended positions.
A comparison of two quadratic forms on the positive orthant yields
a product bound at one external field per histogram. -/
noncomputable section
namespace TspKit.Balance
open Finset TspCount
open scoped BigOperators
open Histogram (pairing power freq)
set_option maxHeartbeats 600000
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {M K : A → A → ℝ}

def couples (K : A → A → ℝ) (x : I × Bool → A) :=
  ∏ i, K (x (i,false)) (x (i,true))

omit [Fintype A] [DecidableEq I] in
lemma couples_nn (hk : ∀ a b, 0 ≤ K a b) (x : I × Bool → A) :
    0 ≤ couples K x := prod_nonneg fun _ _ => hk _ _

def both (A : Type) : (Bool → A) ≃ A × A where
  toFun x := (x false,x true)
  invFun u b := if b then u.2 else u.1
  left_inv x := by funext b; cases b <;> rfl
  right_inv _ := rfl

lemma two_ends (K : A → A → ℝ) (r : A → ℝ) :
    (∑ x : Bool → A, K (x false) (x true) * power r x) = form K r := by
  rw [← Equiv.sum_comp (both A).symm,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun a _ => ?_
  rw [act,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [power,Fintype.prod_bool]
  change K a b * (r b * r a) = r a * (K a b * r b)
  ring

lemma transform (K : A → A → ℝ) (r : A → ℝ) :
    pairing (couples (I := I) K) r = form K r ^ Fintype.card I := by
  have he := Fintype.prod_sum
    (fun (_ : I) (x : Bool → A) => K (x false) (x true) * power r x)
  rw [prod_const,card_univ,two_ends] at he
  refine Eq.trans ?_ he.symm
  rw [pairing,← Equiv.sum_comp (Equiv.curry I Bool A)]
  refine sum_congr rfl fun x _ => ?_
  rw [power,Fintype.prod_prod_type,couples,← prod_mul_distrib]
  rfl

variable [DecidableEq A] [Nonempty I]

structure Field (M : A → A → ℝ) (u : A → ℕ) (r : A → ℝ) : Prop where
  nn : 0 ≤ r
  normal : form M r = 1
  balanced : ∀ i, (u i:ℝ) = (∑ j, u j : ℕ)*(r i*act M r i)

theorem pairs (h : Positive M) (hk : ∀ a b, 0 ≤ K a b)
    (hu : ∀ r : A → ℝ, 0 ≤ r → form K r ≤ form M r)
    (x : I × Bool → A) {r : A → ℝ} (hf : Field M (Histogram.hist x) r) :
    (𝔼 e : Equiv.Perm (I × Bool), couples K (x ∘ e)) ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card A * power (act M r) x := by
  have he (a) : freq x a = act M r a * r a := by
    rw [freq,hf.balanced,Histogram.total,mul_div_cancel_left₀ _ (by positivity),mul_comm]
  have hh := Histogram.factor (couples_nn hk) x (act_nn h hf.nn) hf.nn he
  rw [transform] at hh
  have ha : 0 ≤ form K r := sum_nonneg fun i _ =>
    mul_nonneg (hf.nn i) (sum_nonneg fun j _ => mul_nonneg (hk i j) (hf.nn j))
  have hb : form K r ≤ 1 := (hu r hf.nn).trans_eq hf.normal
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (Histogram.power_nn (act_nn h hf.nn) _) (pow_le_one₀ ha hb)) (by positivity))

end TspKit.Balance
