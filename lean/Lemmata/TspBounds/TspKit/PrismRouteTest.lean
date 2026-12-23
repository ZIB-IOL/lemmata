module

public import Lemmata.TspBounds.TspKit.PrismJunctionDistance

@[expose] public section

namespace Lemmata.TspBounds

/-! Conditional on all marks, each short matching is a permutation of
the ordinary switches of its own list. Two independent draws suffice
for the exponential test after paying two fixed alphabet factors. -/
noncomputable section
namespace Prism.Strata.Link
open TspKit Finset TspCount Real
open Typical (Arc Inner index)
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : ℕ}

abbrev Map (k : ℕ) := Fin k × Bool ≃ Arc k

def routing (k : ℕ) : Inner k ≃ Map k × Map k where
  toFun σ := ((index k).trans (σ false),(index k).trans (σ true))
  invFun x := stitch ((index k).symm.trans x.1,(index k).symm.trans x.2)
  left_inv σ := by
    funext b
    cases b <;> ext i <;> simp [stitch]
  right_inv x := by
    apply Prod.ext <;> ext i <;> simp [stitch]

def pins {V : Type} (σ : Inner k) (v : Arc k → V) (j : Fin k) (b : Bool) : Bool → V :=
  fun t => v (σ b (index k (j,t)))
def logTest (σ : Inner k) (g : Arc k → Grid) :=
  ∑ j : Fin k, eval (pins σ g j false) (pins σ g j true)
def coeff (g : Arc k → Grid) (a b : Bool → Grid) :=
  RowTest.heat*(10000*eval a b-10000*cost (read ∘ g)-RowTest.tol)
def alarm (σ : Inner k) (g : Arc k → Grid) :=
  exp (RowTest.heat*(10000*logTest σ g-k*(10000*cost (read ∘ g)+RowTest.tol)))
def routeExtra (k : ℕ) := Histogram.extra (Fin k) Bool Bool Grid

lemma alarm_eq (σ : Inner k) (g : Arc k → Grid) :
    alarm σ g = Histogram.across (fun a b => exp (coeff g a b))
      (g ∘ (routing k σ).1) (g ∘ (routing k σ).2) := by
  have he : alarm σ g = exp (∑ j, coeff g (pins σ g j false) (pins σ g j true)) := by
    simp only [alarm,coeff,logTest,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    congr 1;ring
  rw [he,exp_sum]
  rfl

variable [NeZero k]
lemma fixed (g : Arc k → Grid) :
    (𝔼 x : Bool → Arc k, 𝔼 y : Bool → Arc k, exp (coeff g (g ∘ x) (g ∘ y))) ≤
      exp (-RowTest.save) := by
  let f (z : (Bool → Arc k) × (Bool → Arc k)) := 10000*eval (g ∘ z.1) (g ∘ z.2)
  have he (z) : |f z| ≤ RowTest.height := by
    rw [show f z = _ from rfl,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000)]
    unfold RowTest.height
    linarith only [eval_abs (g ∘ z.1) (g ∘ z.2)]
  have hh := RowTest.small f he
  rw [mean_pair f] at hh
  simp only [f,← mul_expect,eval_cost,mean_pair] at hh
  exact hh

theorem alarm_bound (g : Arc k → Grid) :
    (𝔼 σ : Inner k, alarm σ g) ≤ routeExtra k * exp (-RowTest.save)^k := by
  let F (a b : Bool → Grid) := exp (coeff g a b)
  have hn (a b) : 0 ≤ F a b := (exp_pos _).le
  have hc := Fintype.card_congr (index k)
  have he := Histogram.two_draws hc hc F hn g g
  rw [Fintype.card_fin] at he
  rw [Fintype.expect_equiv (routing k) _ (fun r => Histogram.across F (g ∘ r.1) (g ∘ r.2))
    (fun σ => alarm_eq σ g)]
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (fixed g) _) ?_)
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => hn _ _
  unfold Histogram.extra
  positivity

end Prism.Strata.Link
