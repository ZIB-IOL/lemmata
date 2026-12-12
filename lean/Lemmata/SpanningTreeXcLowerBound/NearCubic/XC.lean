module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Lower

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Unrestricted extension complexity for the public complete graph
spanning-tree polytope. The residual statement keeps all tree columns.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}
open Lemmata.ExtendedFormulations
open Lemmata.SpanningTreeMinSplit (Tree subtourSlack fullSlack)
open Lemmata.SpanningTreeXcLowerBound (rank_le_xc)
set_option exponentiation.threshold 2500

theorem extension_bound (hn : 0 < n) (hl : 10^4 ≤ log n) :
    ((⌊(n:ℝ)^3/(10^90*(log n)^7)⌋₊ + 1 : ℕ) : ℕ∞) ≤
      xc (spanningTreePolytope (Fin n)) := by
  have c := at_log hn hl
  have hb : 3 ≤ n := by
    have he : (3:ℝ) ≤ n := by linarith [c.nbig]
    exact_mod_cast he
  exact (full_lower c).trans (rank_le_xc n hb)

theorem exact_bound (hn : 0 < n) (hl : 10^4 ≤ log n)
    (he : HasExtension (spanningTreePolytope (Fin n)) r) :
    (n:ℝ)^3/(10^90*(log n)^7) < r := by
  have ht := (extension_bound hn hl).trans (xc_le_iff.mpr he)
  have hb : ⌊(n:ℝ)^3/(10^90*(log n)^7)⌋₊ + 1 ≤ r := by exact_mod_cast ht
  refine (Nat.lt_floor_add_one _).trans_le ?_
  exact_mod_cast hb

theorem exact_extensions : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    HasExtension (spanningTreePolytope (Fin n)) r → (n:ℝ)^3/(10^90*(log n)^7) < r := by
  filter_upwards [eventually_scale,eventually_gt_atTop 0] with n c hn
  exact fun r => exact_bound hn c.big

theorem growing_gain (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    HasExtension (spanningTreePolytope (Fin n)) r → C*(n:ℝ)^2*log n < r := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_scale,exact_extensions,ht.eventually (eventually_ge_atTop C)]
    with n c h hc
  intro r he
  refine lt_of_le_of_lt ?_ (h r he)
  have hn := c.np
  have hl := c.Lp
  have hb := c.dom (x := 10^90) (by norm_num) (by decide : 9 ≤ 50)
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 10^90*(log n)^8)
  field_simp
  linarith

theorem residual_bound (hn : 0 < n) (hl : 10^4 ≤ log n)
    (m : ℕ) (hm : m ≤ n/32) (A : Fin m → Tree n) :
    ((⌊(n:ℝ)^3/(10^90*(log n)^7)⌋₊ + 1 : ℕ) : ℕ∞) ≤
      nonnegativeRank (BranchingAnchor.residual (n/8) A) :=
  anchor_lower (at_log hn hl) (by unfold layerSize; omega) A

theorem logarithmic_anchors (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    (m:ℝ) ≤ C*log n → ∀ A : Fin m → Tree n, (lowerBound n : ℕ∞) ≤
      nonnegativeRank (BranchingAnchor.residual (n/8) A) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_scale,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop C)]
    with n c hn hc
  intro m hm A
  refine residual_bound hn c.big m ?_ A
  have hs := c.dom (x := 32) (by norm_num) (by decide : 2 ≤ 50)
  have hu := mul_le_mul_of_nonneg_right hc c.Lp.le
  have hh : 32*m ≤ n := by exact_mod_cast (by linarith : 32*(m:ℝ) ≤ n)
  omega

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
