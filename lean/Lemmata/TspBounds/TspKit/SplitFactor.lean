module

public import Lemmata.TspBounds.TspKit.Replacement
public import Lemmata.TspBounds.Common.Chain

@[expose] public section

namespace Lemmata.TspBounds

/-! Factor a fixed histogram frequency as w(a) p(a). On a
permutation the product of the w's is fixed. The remaining test
can be summed against p without any restriction on frequencies.
All weights can vanish, including at the boundary of the simplex. -/
noncomputable section
namespace TspKit.Histogram
open Finset TspCount
open scoped BigOperators
set_option maxHeartbeats 600000
variable {I A : Type} [DecidableEq I] [Fintype I] [DecidableEq A] [Fintype A]

def freq (x : I → A) (a : A) : ℝ := (hist x a:ℝ) / Fintype.card I
def power (w : A → ℝ) (x : I → A) := ∏ i, w (x i)
def pairing (F : (I → A) → ℝ) (p : A → ℝ) := ∑ x, F x * power p x

omit [DecidableEq I] [Fintype A] in
lemma freq_nn (x : I → A) (a : A) : 0 ≤ freq x a := by unfold freq; positivity

omit [DecidableEq I] [DecidableEq A] [Fintype A] in
lemma power_nn {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (x : I → A) : 0 ≤ power w x :=
  prod_nonneg fun _ _ => hw _

omit [DecidableEq A] in
lemma pairing_nn {F : (I → A) → ℝ} {w : A → ℝ} (hf : ∀ x, 0 ≤ F x)
    (hw : ∀ a, 0 ≤ w a) : 0 ≤ pairing F w := sum_nonneg fun _ _ => mul_nonneg (hf _) (power_nn hw _)

lemma iid (F : (I → A) → ℝ) (x : I → A) :
    (𝔼 s : I → I, F (x ∘ s)) = pairing F (freq x) := by
  let hit (z : I → A) (i j : I) := if x j = z i then (1:ℝ) else 0
  have he (z : I → A) (i) : (𝔼 j, hit z i j) = freq x (z i) := by
    simp [Fintype.expect_eq_sum_div_card,freq,hist,hit]
  have hh (s : I → I) : F (x ∘ s) = ∑ z : I → A, F z * ∏ i, hit z i (s i) := by
    have hg (z : I → A) : (∏ i, hit z i (s i)) = if x ∘ s = z then (1:ℝ) else 0 := by
      simp [hit,prod_boole,funext_iff]
    simp [hg]
  simp_rw [hh,expect_sum_comm,← mul_expect,mean_prod,he]
  rfl

theorem factor [Nonempty I] {F : (I → A) → ℝ} (hf : ∀ x, 0 ≤ F x) (x : I → A)
    {w p : A → ℝ} (hw : ∀ a, 0 ≤ w a) (hp : ∀ a, 0 ≤ p a)
    (he : ∀ a, freq x a = w a * p a) :
    (𝔼 π : Equiv.Perm I, F (x ∘ π)) ≤
    ((Fintype.card I:ℝ)+1)^Fintype.card A * (power w x * pairing F p) := by
  classical
  let G (z : I → A) := if power w z = power w x then F z else 0
  have hg (z) : 0 ≤ G z := by unfold G; split; exact hf _; exact le_rfl
  have hh (π : Equiv.Perm I) : F (x ∘ π) = G (x ∘ π) := by
    unfold G
    have hu : power w (x ∘ π) = power w x := Equiv.prod_comp π (w ∘ x)
    rw [ite_eq_left hu]
  simp_rw [hh]
  refine (replacement (I := I) rfl G hg x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [iid,pairing,pairing,mul_sum]
  refine sum_le_sum fun z _ => ?_
  unfold G
  split
  next h =>
    have hu : power (freq x) z = power w z * power p z := by simp [power,he,prod_mul_distrib]
    rw [hu,h,mul_left_comm]
  rw [zero_mul]
  exact mul_nonneg (power_nn hw _) (mul_nonneg (hf _) (power_nn hp _))



theorem pair_factor [Nonempty I] {F : (I → A) → (I → A) → ℝ} (hf : ∀ x y, 0 ≤ F x y)
    (x y : I → A) {w p q : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (he : ∀ a, freq x a = w a * p a) (hg : ∀ a, freq y a = w a * q a) :
    (𝔼 π : Equiv.Perm I, 𝔼 σ : Equiv.Perm I, F (x ∘ π) (y ∘ σ)) ≤
    (((Fintype.card I:ℝ)+1)^Fintype.card A)^2 *
      ((power w x * power w y) * (pairing (fun a => pairing (F a) q) p)) := by
  let c := ((Fintype.card I:ℝ)+1)^Fintype.card A
  have hc : 0 ≤ c := by unfold c; positivity
  have ht := factor (fun a => pairing_nn (hf a) hq) x hw hp he
  refine (expect_le_expect (fun (π : Equiv.Perm I) _ => factor (hf (x ∘ π)) y hw hq hg)).trans ?_
  rw [← mul_expect,← mul_expect]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (power_nn hw _)) hc).trans_eq ?_
  unfold c
  ring

end TspKit.Histogram
