module

public import Lemmata.TspBounds.TspKit.PrismFair

@[expose] public section

namespace Lemmata.TspBounds

/-! Reduction from nine independent real labels to a homogeneous
polynomial of bidegree (6,3) on two finite probability simplices. -/
noncomputable section
namespace Prism.Tensor
open TspKit Real Finset TspCount LocalTest LogChord
open scoped BigOperators
open Weave (Color)
set_option maxHeartbeats 1300000
variable {J A C : Type} [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C] {T : A → ℝ} {U : C → ℝ} {y B : J → ℝ}

def polynomial (T : A → ℝ) (U : C → ℝ) (p : Law A) (q : Law C) :=
  Law.iid p fun a : Core A => Law.iid q fun b : Rim C => score (T ∘ a) (U ∘ b)

def mean (y B : J → ℝ) := 𝔼 a : Core J, 𝔼 b : Rim J, score (y ∘ a) (B ∘ b)

theorem grid (hT : ∀ a, allowed (T a)) (hU : ∀ b, bounded (U b))
    (hy : ∀ j, allowed (y j)) (hB : ∀ j, bounded (B j))
    (e : ∀ j, Interval LogChord.inside T (y j))
    (f : ∀ j, Interval LogChord.outside U (B j)) :
    mean y B ≤ polynomial T U (Law.mix (fun j => (e j).law)) (Law.mix (fun j => (f j).law)) := by
  let p := Law.mix (fun j => (e j).law)
  let q := Law.mix (fun j => (f j).law)
  have he (b : Rim J) :
      (𝔼 a : Core J, score (y ∘ a) (B ∘ b)) ≤
        Law.iid p (fun a : Core A => score (T ∘ a) (B ∘ b)) := by
    have hu (i) : bounded ((B ∘ b) i) := hB _
    exact LogChord.round (fun x => sample x (B ∘ b)) (fun _ hz => sample_pos hz hu)
      (fun _ hz => paired_internal hz hu) hy hT e
  have hf (a : Core A) :
      (𝔼 b : Rim J, score (T ∘ a) (B ∘ b)) ≤
        Law.iid q (fun b : Rim C => score (T ∘ a) (U ∘ b)) := by
    have ht (i) : allowed ((T ∘ a) i) := hT _
    exact LogChord.round (sample (T ∘ a)) (fun _ hz => sample_pos ht hz)
      (fun _ hz => paired_external ht hz) hB hU f
  rw [mean,expect_comm]
  refine (expect_le_expect (fun b _ => he b)).trans ?_
  have hi : (𝔼 b : Rim J, Law.iid p (fun a : Core A => score (T ∘ a) (B ∘ b))) =
      Law.iid p (fun a : Core A => 𝔼 b : Rim J, score (T ∘ a) (B ∘ b)) := by
    simp only [Law.iid,Law.eval,expect_sum_comm,← mul_expect]
  rw [hi]
  exact Law.mono _ hf

end Prism.Tensor
