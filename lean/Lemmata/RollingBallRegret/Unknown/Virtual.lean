module

public import Lemmata.RollingBallRegret.Unknown.Distance
public import Lemmata.RollingBallRegret.Unknown.Payment
public import Mathlib.Tactic

/-! Combine the core, ball and distance estimates in virtual units. The
gradients below are masked to zero during the initialization prefix.
The regret test uses the actual, unmasked gradients. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Finset Refresh Core
open scoped RealInnerProductSpace
variable {n p T : ℕ} {a M B : ℝ} {w u : Space n}

/-- Evaluate the post-feedback ball target at the cumulative gradient. -/
noncomputable def ballAt (B : ℝ) (g : ℕ → Space n) (t : ℕ) :=
  ball B (∑ i ∈ range (t + 1), g i)

theorem ball_suffix (hB : 0 < B) (hw : ‖w‖ ≤ 1) (g : ℕ → Space n)
    (hg : ∀ t < p, g t = 0) :
    ∑ t ∈ Ico p T, ⟪g t,ballAt B g t - w⟫ ≤ B := by
  apply le_trans _ (ball_regret hB g T hw)
  unfold ballAt
  apply le_of_eq
  refine sum_subset (fun t ht => mem_range.mpr (mem_Ico.mp ht).2) ?_
  intro t ht hn
  have h : t < p := lt_of_not_ge fun h => hn (mem_Ico.mpr ⟨h, mem_range.mp ht⟩)
  rw [hg _ h, inner_zero_left]

/-- At `29 / (a ρ)` the quadratic cost in `track_distance` is exactly
absorbed by the core update. -/
theorem virtual_regret {ι : Type*} [Fintype ι] (z g v c Y : ℕ → Space n)
    (L : ι → ℕ) (ρ : ι → ℝ)
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ha : 0 < a) (hM : 0 < M) (hB : 0 < B)
    (hρ : ∀ j, 0 < ρ j) [Nonempty ι]
    (hL : ∀ j, 0 < L j) (hp : ∀ j, 3 * L j ≤ p) (hdiv : ∀ j, L j ∣ p)
    (hz : ∀ i < p, z i = 0) (hg : ∀ i < p, g i = 0)
    (hgrad : ∀ t ∈ Ico p T, ‖g t‖ ≤ 1)
    (hv : ∀ t ∈ Ico p T, ‖v t‖ = 1) (hhalf : ∀ t ∈ Ico p T, ⟪v t,u - c t⟫ ≤ 0)
    (hupd : ∀ t ∈ Ico p T, z t = update (fun j => 29 / (a * ρ j))
      (fun j => average z (L j) t) (g t) (v t) (c t))
    (hplay : ∀ t ∈ Ico p T, ‖z t + a • ballAt B g t - Y t‖ ≤ 15 / (a * M) +
      29 * (∑ j, cost (z t) (average z (L j) t) (ρ j)) / a) :
    ∑ t ∈ Ico p T, ⟪g t,Y t - (u + a • w)⟫ ≤
      T * (15 / (a * M)) + 3 * (∑ j, 29 / (a * ρ j) * L j) + a * B := by
  let W := fun j => 29 / (a * ρ j)
  have hW (j : ι) : 0 < W j := div_pos (by norm_num) (mul_pos ha (hρ j))
  have hs : 0 < ∑ j, W j := sum_pos (fun j _ => hW j) univ_nonempty
  have hcore := payment z g v c L W hu (fun j => (hW j).le) hs hL hp hdiv hz hv hhalf hupd
  let Q := fun t => ∑ j, W j * ‖z t - average z (L j) t‖ ^ 2
  have hq (t : ℕ) : 29 * (∑ j, cost (z t) (average z (L j) t) (ρ j)) / a = Q t := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold cost W
    rw [norm_sub_rev]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hstep (t : ℕ) (ht : t ∈ Ico p T) :
      ⟪g t,Y t - (u + a • w)⟫ ≤ 15 / (a * M) + (⟪g t,z t - u⟫ + Q t) +
        a * ⟪g t,ballAt B g t - w⟫ := by
    have h := hplay t ht
    rw [hq, norm_sub_rev] at h
    have he := (real_inner_le_norm (g t) (Y t - (z t + a • ballAt B g t))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hgrad t ht)).trans h)
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at he ⊢
    linarith
  apply (sum_le_sum hstep).trans
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le T p) (by positivity)) hcore)
    (mul_le_mul_of_nonneg_left (ball_suffix hB hw g hg) ha.le)

end Lemmata.RollingBallRegret.Unknown
