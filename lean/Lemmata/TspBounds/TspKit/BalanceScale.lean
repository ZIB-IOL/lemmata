module

public import Lemmata.TspBounds.TspKit.BalanceForm

@[expose] public section

namespace Lemmata.TspBounds

/-! Scale a single letter. The maximum over the positive part of
the ellipsoid gives a univariate polynomial inequality near zero.
Differentiating it works also for zero histogram coordinates. -/
noncomputable section
namespace TspKit.Balance
open Finset Filter
open scoped Topology
set_option maxHeartbeats 800000
variable {A : Type} [Fintype A] [DecidableEq A] {M : A → A → ℝ} {x : A → ℝ}

def bump (x : A → ℝ) (i : A) (t : ℝ) (j : A) :=
  x j + if j = i then t*x i else 0

omit [Fintype A] in
lemma bump_nn (hx : 0 ≤ x) (i : A) {t : ℝ} (ht : -1 < t) : 0 ≤ bump x i t := by
  intro j
  change 0 ≤ x j + _
  by_cases h : j = i
  · rw [ite_eq_left h,h]
    nlinarith [show 0 ≤ x i from hx i]
  rw [ite_eq_right h,add_zero]
  exact hx _

lemma bump_act (M : A → A → ℝ) (x : A → ℝ) (i : A) (t : ℝ) (j : A) :
    act M (bump x i t) j = act M x j + M j i * (t*x i) := by
  simp [act,bump,mul_add,sum_add_distrib,mul_ite]

lemma bump_form (h : Positive M) (hx : x ∈ sphere M) (i : A) (t : ℝ) :
    form M (bump x i t) = 1 + 2*(x i*act M x i)*t + (M i i*x i^2)*t^2 := by
  have he : form M (bump x i t) =
      form M x + (∑ j, x j*M j i)*(t*x i) + t*x i*act M (bump x i t) i := by
    conv_lhs => rw [form]
    simp only [show ∀ j, bump x i t j = x j + if j = i then t*x i else 0 from fun _ => rfl,
      add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    congr 1
    simp only [bump_act,mul_add,sum_add_distrib,form,← mul_assoc,← sum_mul]
  have hs : ∑ j, x j*M j i = act M x i := sum_congr rfl fun j _ => by rw [h.sym j i,mul_comm]
  rw [he,hs,show form M x = 1 from hx.2,bump_act]
  ring

lemma bump_power (x : A → ℝ) (u : A → ℕ) (i : A) (t : ℝ) :
    monomial u (bump x i t) = monomial u x * (1+t)^u i := by
  have he (j) : (bump x i t j)^u j = x j^u j * (if j=i then (1+t)^u j else 1) := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,← mul_pow,bump,ite_eq_left rfl]
      congr 1;ring
    simp [bump,h]
  simp only [monomial,he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

lemma at_max {u : A → ℕ} (hx : x ∈ sphere M) (hp : 0 < monomial u x)
    (hm : IsMaxOn (monomial u) (sphere M) x) (i : A) {t : ℝ} (ht : -1 < t)
    (hb : 0 < form M (bump x i t)) :
    (1+t)^(2*u i) ≤ (form M (bump x i t))^(∑ j, u j) := by
  have he : monomial u (unit M (bump x i t)) ≤ monomial u x :=
    hm (normalized (bump_nn hx.1 i ht) hb)
  rw [scaled,bump_power,div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hb) _)] at he
  have hh := le_of_mul_le_mul_left he hp
  have hz := pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ 1+t) _) hh 2
  rw [← pow_mul,mul_comm (u i),← pow_mul,mul_comm _ 2,pow_mul (Real.sqrt _),Real.sq_sqrt hb.le] at hz
  exact hz

lemma slope {a b : ℝ} {d N : ℕ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, (1+t)^(2*d) ≤ (1+2*a*t+b*t^2)^N) :
    (d:ℝ) = N*a := by
  let f (t : ℝ) := (1+2*a*t+b*t^2)^N - (1+t)^(2*d)
  have he : IsLocalMin f 0 := by
    filter_upwards [h] with t ht
    simpa [f] using sub_nonneg.mpr ht
  have hd := hasDerivAt_id' (0:ℝ)
  have h₁ := (((hd.const_mul (2*a)).const_add 1).add ((hd.fun_pow 2).const_mul b)).fun_pow N
  have h₂ := (hd.const_add 1).fun_pow (2*d)
  have hh := he.hasDerivAt_eq_zero (h₁.sub h₂)
  simp at hh
  linarith

theorem scale [Nonempty A] (h : Positive M) (u : A → ℕ) :
    ∃ r : A → ℝ, 0 ≤ r ∧ form M r = 1 ∧
      ∀ i, (u i:ℝ) = (∑ j, u j : ℕ)*(r i*act M r i) := by
  obtain ⟨x,hx,hp,hm⟩ := optimum h u
  refine ⟨x,hx.1,hx.2,fun i => slope (b := M i i*x i^2) ?_⟩
  let f (t : ℝ) := 1+2*(x i*act M x i)*t+M i i*x i^2*t^2
  have hc : Continuous f := by unfold f; fun_prop
  have ht := hc.continuousAt.eventually (lt_mem_nhds (show 0 < f 0 by simp [f]))
  filter_upwards [ht,lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht' hg
  rw [← bump_form h hx i t]
  exact at_max hx hp hm i hg (by rw [bump_form h hx];exact ht')

end TspKit.Balance
