module

public import Lemmata.TspBounds.TspKit.PrismFairBound
public import Lemmata.TspBounds.TspKit.PairedMono
public import Lemmata.TspBounds.TspKit.PrismGrid

@[expose] public section

namespace Lemmata.TspBounds

/-! Replace the three shifted biases by the smaller absolute bias
and pay for all three renormalizations in a single-list function. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest
open scoped BigOperators
open Weave (Color)
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {y : Core ℝ} {B V : Rim ℝ}

lemma weaken (hy : ∀ i, allowed (y i)) (hb : ∀ i, bounded (B i)) (hv : ∀ i, bounded (V i))
    (h : ∀ i, |V i| ≤ |B i|) : score y B ≤ score y V := by
  have H (z : Rim ℝ) (hz : ∀ i, bounded (z i)) (i) (he : z i = B i) :
      score y z ≤ score y (Function.update z i (V i)) := by
    have hu : 0 ≤ LogChord.outside (z i) := by
      unfold LogChord.outside
      have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hz i)) 2
      rw [sq_abs] at hh
      linarith
    have ht : LogChord.outside (z i) ≤ LogChord.outside (V i) := by
      unfold LogChord.outside
      have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      rw [sq_abs,sq_abs] at hh
      rw [he];linarith
    have hp : ∀ j, bounded (Function.update z i (V i) j) := by
      intro j
      by_cases hj : j = i
      · subst j;simpa using hv i
      rw [Function.update_of_ne hj]; exact hz _
    have := (paired_external hy hz i).mono hu ht
      (by rw [Function.update_eq_self]; exact sample_pos hy hz) (sample_pos hy hp)
    simpa only [score,LogChord.avg,Function.update_eq_self] using this
  simpa using LogChord.many bounded (score y) B V hb hv H univ

lemma reduce (hb : Boundary) (u : Core Label) (v : Rim Label) :
    (𝔼 d, Scalar.logMass u v d) ≤ lost v + score (freq u) (common ∘ v) := by
  have he := expect_le_expect (s := univ) (fun d _ => log_le hb u v d)
  rw [expect_add_distrib,Fintype.expect_const] at he
  refine he.trans (add_le_add le_rfl (weaken (freq_ok u) (new_ok v) (fun i => common_ok _) ?_))
  intro i
  rw [Function.comp_apply,abs_of_nonneg (common_nn _)]
  exact common_le _ _

def debit (v : Label) := ∑ i, log (charge (E i) v)
def cost (v : Label) := Scalar.fee v + 2/15*debit v
def price (v : Label) := Saddle.y v.x

variable {J : Type} [Fintype J] [Nonempty J]

lemma mean_at (f : J → ℝ) (i : Color) : (𝔼 b : Rim J, f (b i)) = 𝔼 j, f j := by
  let g (c : Color) (j : J) := if c = i then f j else 1
  have he (c) : (𝔼 j, g c j) = if c = i then (𝔼 j, f j) else 1 := by
    by_cases h : c = i <;> simp [g,h]
  have hh := mean_prod g
  simp only [he] at hh
  simpa [g] using hh

lemma mean_lost (w : J → Label) : (𝔼 b : Rim J, lost (w ∘ b)) = 𝔼 j, debit (w j) := by
  simp only [lost,debit,Function.comp_apply,expect_sum_comm]
  exact sum_congr rfl fun i _ => mean_at (fun j => log (charge (E i) (w j))) i

theorem corrected (hb : Boundary) (w : J → Label) :
    (𝔼 j, Scalar.fee (w j)) + 2/15*Scalar.mean w ≤
      (𝔼 j, cost (w j)) + 2/15*mean (price ∘ w) (common ∘ w) := by
  have hh : Scalar.mean w ≤ (𝔼 j, debit (w j)) + mean (price ∘ w) (common ∘ w) := by
    refine (expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ)
      (fun b _ => reduce hb (w ∘ a) (w ∘ b)))).trans_eq ?_
    simp only [expect_add_distrib,mean_lost,Fintype.expect_const]
    rfl
  simp only [cost,expect_add_distrib,← mul_expect]
  linarith only [hh]

end Prism.Tensor
