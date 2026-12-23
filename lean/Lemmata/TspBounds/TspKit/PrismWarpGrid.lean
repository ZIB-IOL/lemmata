module

public import Lemmata.TspBounds.TspKit.PrismMixture
public import Lemmata.TspBounds.TspKit.PrismWarpPair

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior rounding comes first. The internal rounding can then use the
coefficient comparison throughout the clipped cube. -/
noncomputable section
namespace Prism.Warp
open TspKit LogChord Tensor Tensor.Pack Tensor.Pack.Quad Real Finset
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L]

structure Suitable (target : ℝ) (v : Label) (k : PairLaw) : Prop where
  inside : Dominates (moment (price v)) (moment ∘ T) k.left
  outside : Dominates (LogChord.outside (Joint.common s v)) (LogChord.outside ∘ U) k.right
  cost : Joint.cost s v + k.integrate priceTable ≤ target

def PriceBound (target : ℝ) := ∀ v, ∃ k, Suitable target v k

lemma swap_laws (p : Law A) (q : Law C) :
    Law.iid q (fun b : Rim C => Law.iid p (fun a : Core A => score (T ∘ a) (U ∘ b))) =
      polynomial T U p q := by
  simp only [polynomial,Law.iid,Law.eval,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma inside_law (hc : Conditions) {y : L → ℝ} (hy : ∀ j, allowed (y j))
    (p : L → Law A) (hp : ∀ j, Dominates (moment (y j)) (moment ∘ T) (p j)) (b : Rim C) :
    (𝔼 a : Core L, score (y ∘ a) (U ∘ b)) ≤
      Law.iid (Law.mix p) (fun a : Core A => score (T ∘ a) (U ∘ b)) := by
  have hb (j) : narrow ((U ∘ b) j) := U_narrow _
  have he (a : Core L) : score (y ∘ a) (U ∘ b) ≤ score ((clip ∘ y) ∘ a) (U ∘ b) :=
    clip_le (fun j => hy (a j)) (fun j => (hb j).ok)
  refine (expect_le_expect (fun a _ => he a)).trans ?_
  apply Law.expectation (clip ∘ y) T p (fun z => score z (U ∘ b))
    (fun j => clipped (hy j)) T_kept
  intro j i z hz hi
  exact update_law hc hz hb i (by rw [hi];exact moment_clip (hy j) (hp j))

lemma grid_many (hc : Conditions) {target : ℝ} (v : L → Label) (g : L → PairLaw)
    (h : ∀ i, Suitable target (v i) (g i)) :
    Tensor.mean (price ∘ v) (Joint.common s ∘ v) ≤
    polynomial T U (Law.mix g).left (Law.mix g).right := by
  let y := price ∘ v
  let B := Joint.common s ∘ v
  let q := Law.mix (fun i => (g i).right)
  have he (a : Core L) :
      (𝔼 b : Rim L, score (y ∘ a) (B ∘ b)) ≤
        Law.iid q (fun b : Rim C => score (y ∘ a) (U ∘ b)) := by
    have ht (i) : allowed ((y ∘ a) i) := price_ok _
    exact many_round (Tensor.sample (y ∘ a)) (fun _ hz => sample_pos ht hz)
      (fun _ hz => paired_external ht hz) (fun _ => Joint.common_ok _ _) U_ok
      (fun i => (g i).right) (fun i => (h i).outside)
  rw [Tensor.mean,Law.left_mix,Law.right_mix,← swap_laws]
  refine (expect_le_expect (fun a _ => he a)).trans ?_
  have hi : (𝔼 a : Core L, Law.iid q (fun b : Rim C => score (y ∘ a) (U ∘ b))) =
      Law.iid q (fun b : Rim C => 𝔼 a : Core L, score (y ∘ a) (U ∘ b)) := by
    simp only [Law.iid,Law.eval,expect_sum_comm,← mul_expect]
  rw [hi]
  exact Law.mono _ (inside_law hc (y := y) (fun _ => price_ok _)
    (fun i => (g i).left) (fun i => (h i).inside))

theorem scalar_many (hc : Conditions) {W D target} (h : Aligned W) (e : Valid D)
    (hp : PriceBound target) : ListBound target := by
  intro I _ _ w
  choose g hg using fun i => hp (w i)
  have he := grid_many hc w g hg
  have hh := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/15)).trans
    (polynomial_bound h e (Law.mix g))
  refine (Joint.corrected (by norm_num [s] : 0 ≤ s) w).trans ((add_le_add le_rfl hh).trans ?_)
  rw [Law.integrate_mix,← expect_add_distrib]
  exact (expect_le_expect (fun i _ => (hg i).cost)).trans_eq (Fintype.expect_const _)

end Prism.Warp
