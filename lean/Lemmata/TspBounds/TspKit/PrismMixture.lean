module

public import Lemmata.TspBounds.TspKit.LogMany
public import Lemmata.TspBounds.TspKit.PrismPolar

@[expose] public section

namespace Lemmata.TspBounds

/-! A label may use any joint law of knot indices. Only its
expected price and two logarithmic moments matter. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Real Finset TspCount LogChord
open scoped BigOperators
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L]

structure Suitable (target : ℝ) (v : Label) (k : PairLaw) : Prop where
  inside : Dominates (LogChord.inside (price v)) (LogChord.inside ∘ T) k.left
  outside : Dominates (LogChord.outside (Joint.common s v)) (LogChord.outside ∘ U) k.right
  cost : Joint.cost s v + k.integrate priceTable ≤ target

def PriceBound (target : ℝ) := ∀ v, ∃ k, Suitable target v k
def ListBound (target : ℝ) := ∀ {I : Type} [Fintype I] [Nonempty I] (w : I → Label),
    (𝔼 i, Scalar.fee (w i)) + 2/15*Scalar.mean w ≤ target

lemma grid_many {target : ℝ} (v : L → Label) (g : L → PairLaw)
    (h : ∀ i, Suitable target (v i) (g i)) :
    mean (price ∘ v) (Joint.common s ∘ v) ≤
    polynomial T U (Law.mix g).left (Law.mix g).right := by
  let y := price ∘ v
  let B := Joint.common s ∘ v
  let p := Law.mix (fun i => (g i).left)
  let q := Law.mix (fun i => (g i).right)
  have he (b : Rim L) :
      (𝔼 a : Core L, score (y ∘ a) (B ∘ b)) ≤
        Law.iid p (fun a : Core A => score (T ∘ a) (B ∘ b)) := by
    have hu (i) : bounded ((B ∘ b) i) := Joint.common_ok _ _
    exact many_round (fun x => sample x (B ∘ b)) (fun _ hz => sample_pos hz hu)
      (fun _ hz => paired_internal hz hu) (fun _ => price_ok _) T_ok
      (fun i => (g i).left) (fun i => (h i).inside)
  have hf (a : Core A) :
      (𝔼 b : Rim L, score (T ∘ a) (B ∘ b)) ≤
        Law.iid q (fun b : Rim C => score (T ∘ a) (U ∘ b)) := by
    have ht (i) : allowed ((T ∘ a) i) := T_ok _
    exact many_round (sample (T ∘ a)) (fun _ hz => sample_pos ht hz)
      (fun _ hz => paired_external ht hz) (fun _ => Joint.common_ok _ _) U_ok
      (fun i => (g i).right) (fun i => (h i).outside)
  rw [mean,expect_comm,Law.left_mix,Law.right_mix]
  refine (expect_le_expect (fun b _ => he b)).trans ?_
  have hi : (𝔼 b : Rim L, Law.iid p (fun a : Core A => score (T ∘ a) (B ∘ b))) =
      Law.iid p (fun a : Core A => 𝔼 b : Rim L, score (T ∘ a) (B ∘ b)) := by
    simp only [Law.iid,Law.eval,expect_sum_comm,← mul_expect]
  rw [hi]
  exact Law.mono _ hf

theorem scalar_many {W D target} (h : Aligned W) (e : Valid D) (hp : PriceBound target) :
    ListBound target := by
  intro I _ _ w
  choose g hg using fun i => hp (w i)
  have he := grid_many w g hg
  have hh := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/15)).trans
    (polynomial_bound h e (Law.mix g))
  refine (Joint.corrected (by norm_num [s] : 0 ≤ s) w).trans ((add_le_add le_rfl hh).trans ?_)
  rw [Law.integrate_mix,← expect_add_distrib]
  exact (expect_le_expect (fun i _ => (hg i).cost)).trans_eq (Fintype.expect_const _)

end Prism.Tensor.Pack.Quad
