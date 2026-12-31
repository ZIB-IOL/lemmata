module

public import Lemmata.RollingBallRegret.Unknown.SignFrame
public import Mathlib.Tactic

/-! Condition the independent word law on coherence. Deletion gives
a test on each surviving fiber. Its numerator is bounded in the original
product space and its denominator loses at most a factor of two. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Signs Real
open scoped RealInnerProductSpace
variable {T m : ℕ} {C : ℝ} (U : LowerUnits T m C)

namespace Layout

theorem half (hC : 10000000 ^ 2 ≤ C) :
    Fintype.card (Name U → Word (slots T m ^ 5)) ≤
      2 * Fintype.card ↥(assignments U (tolerance T m)) := by
  rw [Fintype.card_coe, Fintype.card_fun]
  suffices h : 4 * (Fintype.card (Name U) : ℝ) ^ 2 ≤
      exp (((slots T m ^ 5 : ℕ) : ℝ) * tolerance T m ^ 2 / 2) by
    simpa only [Fintype.card_fun] using coherent_size (Name U) (shared_orth (slots T m))
      (pow_pos (slots_pos U.ht U.hm) 5) (tolerance_accurate U hC).nonneg h
  apply le_trans _ (tolerance_budget U hC)
  have hn : (1 : ℝ) ≤ slots T m := by exact_mod_cast slots_pos U.ht U.hm
  gcongr
  exact le_mul_of_one_le_left (by positivity) hn

theorem inhabited (hC : 10000000 ^ 2 ≤ C) :
    Nonempty ↥(assignments U (tolerance T m)) := by
  have hp := Fintype.card_pos (α := Name U → Word (slots T m ^ 5))
  exact Fintype.card_pos_iff.mp (by have := half U hC; omega)

theorem test_budget (hC : 10000000 ^ 2 ≤ C) (b : Name U) :
    2 * ((2 * slots T m * tests U : ℕ) : ℝ) ≤
      exp (((slots T m ^ 5 : ℕ) : ℝ) * tolerance T m ^ 2 / 2) := by
  apply le_trans _ (tolerance_budget U hC)
  have hq : 1 ≤ Fintype.card (Name U) := Fintype.card_pos_iff.mpr ⟨b⟩
  have ht : tests U ≤ slots T m * (Fintype.card (Name U)) ^ 2 := by
    rw [tests, Fintype.card_prod]
    apply Nat.mul_le_mul
    · simp [Call, slots]; nlinarith
    simpa [sq] using Nat.mul_le_mul_left (Fintype.card (Name U)) hq
  have hr := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hr ⊢
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (slots T m))]

theorem tail_at (hC : 10000000 ^ 2 ≤ C) {B : ℕ}
    (budget : ∀ _b : Name U, 2 * ((2 * B * tests U : ℕ) : ℝ) ≤
      exp (((slots T m ^ 5 : ℕ) : ℝ) * tolerance T m ^ 2 / 2)) :
    TailAt B (frame (tolerance_accurate U hC)) := by
  intro b v hv he
  let s := univ.filter fun j => tolerance T m < |⟪v j, tag j b.val⟫|
  let bad := s.image Subtype.val
  have hb : bad.card * (2 * B * tests U) ≤
      Fintype.card (Name U → Word (slots T m ^ 5)) := by
    apply sign_sample (shared_orth _) (pow_pos (slots_pos U.ht U.hm) _)
      (tolerance_accurate U hC).nonneg (budget b) bad b
    intro f hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    refine ⟨v j, hv j, ?_⟩
    intro g hg h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hg
    rw [he j l (agree _ h), ← legal_tag l b]
    exact (mem_filter.mp hl).2
  have hc := hb.trans (half U hC)
  unfold bad at hc
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  change s.card * B * tests U ≤ _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact le_trans (by ring_nf; exact le_rfl) hc

theorem tail (hC : 10000000 ^ 2 ≤ C) : Tail (frame (tolerance_accurate U hC)) :=
  tail_at U hC (test_budget U hC)

end Layout

theorem frame_construction : FrameConstruction := by
  let C := max ((10000000 : ℝ) ^ 2) (exp 10000000)
  have hC : 10000000 ^ 2 ≤ C := le_max_left ..
  have hj : 10000000 ≤ log C := by
    exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) (le_max_right ..))
  refine ⟨C, by linarith, by linarith, 0, 3, ?_⟩
  intro T m _ _ U
  have hp := pow_pos (slots_pos U.ht U.hm) 5
  refine ⟨Layout.dim (slots T m), ?_, ?_, tolerance T m,
    ↥(Layout.assignments U (tolerance T m)), inferInstance, Layout.inhabited U hC,
    _, Layout.tail U hC⟩
  · rw [Layout.dimension]; omega
  rw [Layout.dimension]; omega

end Lemmata.RollingBallRegret.Unknown.Tree
