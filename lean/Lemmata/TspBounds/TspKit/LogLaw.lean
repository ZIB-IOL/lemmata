module

public import Lemmata.TspBounds.TspKit.LawBilinear
public import Lemmata.TspBounds.TspKit.PairedChord

@[expose] public section

namespace Lemmata.TspBounds

/-! Any discrete distribution of knots suffices if its mean logarithm
dominates the input coordinate. This also covers zero coordinates. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {A : Type} [Fintype A] {v : A → ℝ} {x a b c : ℝ} {p : Law A}

structure Dominates (x : ℝ) (v : A → ℝ) (p : Law A) : Prop where
  nn : 0 ≤ x
  pos : ∀ i, 0 < v i
  bound : x ≤ exp (p.integrate (fun i => log (v i)))

lemma exp_integral (p : Law A) (f : A → ℝ) :
    exp (p.integrate f) ≤ p.integrate (fun i => exp (f i)) := by
  simpa only [Law.integrate,smul_eq_mul] using
    convexOn_exp.map_sum_le (p := f) (fun i _ => p.nn i) p.total (fun i _ => Set.mem_univ _)

lemma Dominates.atom (h : Dominates x v p) (u : A → ℝ) (n : ℕ) :
    x^n * exp (p.integrate u) ≤ p.integrate (fun i => v i ^ n * exp (u i)) := by
  calc
    _ ≤ exp (p.integrate (fun i => log (v i)))^n * exp (p.integrate u) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.nn h.bound n) (exp_pos _).le
    _ = exp (p.integrate (fun i => n * log (v i) + u i)) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Law.integrate_add,Law.integrate_mul]
    _ ≤ _ := by
      simpa only [Real.exp_add,Real.exp_nat_mul,exp_log (h.pos _)] using
        exp_integral p (fun i => n * log (v i) + u i)

lemma Dominates.poly_le (h : Dominates x v p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < poly a b c x) (hv : ∀ i, 0 < poly a b c (v i)) :
    log (poly a b c x) ≤ p.integrate (fun i => log (poly a b c (v i))) := by
  let u := fun i => -log (poly a b c (v i))
  have he : poly a b c x * exp (p.integrate u) ≤
      p.integrate (fun i => poly a b c (v i) * exp (u i)) := by
    have h0 := mul_le_mul_of_nonneg_left (h.atom u 0) ha
    have h1 := mul_le_mul_of_nonneg_left (h.atom u 1) hb
    have h2 := mul_le_mul_of_nonneg_left (h.atom u 2) hc
    have hh (i) : poly a b c (v i) * exp (u i) =
        a * ((v i)^0 * exp (u i)) + b * ((v i)^1 * exp (u i)) +
        c * ((v i)^2 * exp (u i)) := by unfold poly;ring
    simp only [hh,Law.integrate_add,Law.integrate_mul]
    unfold poly
    linear_combination h0+h1+h2
  have hh (i) : poly a b c (v i) * exp (u i) = 1 := by
    rw [show u i = -log (poly a b c (v i)) from rfl,exp_neg,exp_log (hv i),mul_inv_cancel₀ (hv i).ne']
  simp only [hh,Law.const_integrate] at he
  have ht : p.integrate u = -p.integrate (fun i => log (poly a b c (v i))) := by
    simp only [Law.integrate,u,mul_neg,sum_neg_distrib]
  rw [ht,← exp_log hx] at he
  rw [← exp_add,exp_le_one_iff,← sub_eq_add_neg,sub_nonpos] at he
  exact he

end TspKit.LogChord
