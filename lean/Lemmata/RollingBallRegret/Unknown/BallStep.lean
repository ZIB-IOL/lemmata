module

public import Lemmata.RollingBallRegret.Unknown.Birth
public import Mathlib.Tactic

/-! Comparing the winner with a fresh child bounds the ball component
on every available coordinate. The others are hidden tags. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame.ApproxBest
open Finset Classical Real LowerUnits Minimax Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} {F : Frame U n η}
  {x : Node (slots T m)} {v : Space n} {s : Finset (Node (slots T m))}
  {δ : ℝ} (h : F.ApproxBest v x δ) (hide : F.Hidden v s) (hs : Marked U s) (hn : s.card < (slots T m))
  (low : x.height T m ≤ U.d ^ 2 / 4)

include h in
private theorem convert_bound {z q : ℝ} (hz : 0 ≤ z)
    (hq : τ T m * q ≤ (2 * τ T m * z + 2 * τ T m ^ 2) / U.A + (η + δ)) :
    U.a * q ≤ 2 * z + 3 * τ T m := by
  have ht := step_pos U
  have ha := U.A_pos
  rcases le_total q 0 with hq₀ | hq₀
  · exact (mul_nonpos_of_nonneg_of_nonpos U.pos.le hq₀).trans (by positivity)
  apply (mul_le_mul_of_nonneg_right (show U.a ≤ U.A from le_max_left ..) hq₀).trans
  apply le_of_mul_le_mul_left _ ht
  rw [← sub_le_iff_le_add, le_div_iff₀ ha] at hq
  linarith only [hq, h.margin, mul_nonneg U.A_pos.le F.accuracy.nonneg, sq_nonneg (τ T m)]

include h hide hs hn low

theorem child_score (a : Coord (slots T m)) (ha : ∀ b, a = .inr b → b ∈ insert x s) :
    τ T m * ⟪v, F.axis a⟫ ≤
      (2 * τ T m * Grid.value (τ T m) x.grid a + 2 * τ T m ^ 2) / U.A + (η + δ) := by
  have hm := (h.one_birth hide hs hn.le).2
  obtain ⟨c, hc⟩ := fresh (some x) x.guess (a ::ₘ x.grid)
    (show (insert x s).card ≤ (slots T m) from (card_insert_le ..).trans hn)
  have hl := child_ok low hm.closed hm.legal ((card_insert_le ..).trans hn)
    (mem_insert_self ..) a ha c
  have hh := (abs_le.mp (hide.price_bound hl (fun he => hc (mem_insert_of_mem he)))).2
  have hv := h.optimal _ hl
  rw [F.score, show (child x a c).parent = some x from rfl, show trail (some x) = x.path from rfl,
    show (child x a c).guess = x.guess from rfl,
    show (child x a c).grid = a ::ₘ x.grid from make_grid, F.correction_add,
    inner_add_right, real_inner_smul_right, child_height, point, inner_sub_right,
    inner_add_right, inner_add_right, real_inner_smul_right] at hv
  have hu : ⟪v, F.e⟫ ≤ 1 := (real_inner_le_norm ..).trans (by rw [h.unit, F.unit, one_mul])
  have ht := step_pos U
  have ha' := U.A_pos
  have hz := Grid.nonneg ht.le x.grid a
  have hb := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (2 * τ T m * Grid.value (τ T m) x.grid a + 2 * τ T m ^ 2) / U.A by positivity)
  simp only [add_div] at hv hb ⊢
  linarith only [hv, hh, hb]

theorem ball_step {a : Coord (slots T m)} (ha : Valid U a) :
    U.a * ⟪F.axis a, v⟫ ≤ 2 * Grid.value (τ T m) x.grid a + 3 * τ T m := by
  rw [real_inner_comm]
  apply convert_bound h (Grid.nonneg (step_pos U).le _ _)
  by_cases hav : ∀ b, a = .inr b → b ∈ insert x s
  · exact h.child_score hide hs hn low _ hav
  push Not at hav
  obtain ⟨b, rfl, hb⟩ := hav
  have hh := (abs_le.mp (hide b (ha b rfl) (fun h => hb (mem_insert_of_mem h)))).2
  have ht := step_pos U
  have hu : τ T m ≤ 1 := by linarith [(small_step U).2, show U.d ≤ 1 from min_le_right ..]
  apply le_trans _ (le_add_of_nonneg_left (by
    have := Grid.nonneg ht.le x.grid (.inr b)
    have := U.A_pos
    positivity))
  exact (mul_le_mul_of_nonneg_left hh ht.le).trans
    ((mul_le_of_le_one_left F.accuracy.nonneg hu).trans (le_add_of_nonneg_right h.nonneg))

end Lemmata.RollingBallRegret.Unknown.Tree.Frame.ApproxBest

namespace Lemmata.RollingBallRegret.Unknown.Tree.Frame.Best
open LowerUnits Node
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} {F : Frame U n η}
  {x : Node (slots T m)} {v : Space n} {s : Finset (Node (slots T m))}

theorem ball_step (h : F.Best v x) (hide : F.Hidden v s) (hs : Marked U s)
    (hn : s.card < slots T m) (low : x.height T m ≤ U.d ^ 2 / 4)
    {a : Coord (slots T m)} (ha : Valid U a) :
    U.a * ⟪F.axis a, v⟫ ≤ 2 * Grid.value (τ T m) x.grid a + 3 * τ T m :=
  h.approx.ball_step hide hs hn low ha

end Lemmata.RollingBallRegret.Unknown.Tree.Frame.Best
