module

public import Lemmata.TspBounds.TspKit.PairedChord

@[expose] public section

namespace Lemmata.TspBounds

/-! A coordinate can be increased before rounding, even if its
endpoint is zero. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {D S : Type} [Fintype S] {z : D → S → ℝ} {μ : D → ℝ} {x y : D}

theorem Paired.mono (h : Paired μ z) (hu : 0 ≤ μ x) (hv : μ x ≤ μ y)
    (hx : ∀ s, 0 < z x s) (hy : ∀ s, 0 < z y s) : avg z x ≤ avg z y := by
  obtain ⟨e,he⟩ := h
  have hh (s) : log (z x s * z x (e s)) ≤ log (z y s * z y (e s)) := by
    refine log_le_log (mul_pos (hx _) (hx _)) ?_
    obtain ⟨a,b,c,ha,hb,hc,hz⟩ := he s
    rw [hz,hz,poly,poly]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hb))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hv _) hc)
  have ht := expect_le_expect (s := univ) (fun s _ => hh s)
  rw [paired_sum e hx,paired_sum e hy] at ht
  linarith

variable {I : Type} [DecidableEq I]

lemma many (P : D → Prop) (F : (I → D) → ℝ) (x y : I → D)
    (hx : ∀ i, P (x i)) (hy : ∀ i, P (y i)) (h : ∀ z, (∀ i, P (z i)) →
      ∀ i, z i = x i → F z ≤ F (Function.update z i (y i))) (s : Finset I) :
    F x ≤ F (fun i => if i ∈ s then y i else x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z := fun i => if i ∈ s then y i else x i
    have hz (j) : P (z j) := by unfold z;split;exact hy _;exact hx _
    refine ih.trans ((h z hz i (by simp [z,hi])).trans_eq ?_)
    apply congrArg F
    funext j
    by_cases hej : j = i
    · subst j;simp
    simp [z,hej]

end TspKit.LogChord
