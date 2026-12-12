module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Support

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A comparison with the central binomial coefficient pays at most
2^(4k) in the lower bound for mass. The consecutive-mass ratio is
controlled directly.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open Filter
variable {n s k r : ℕ} {L : ℝ}
namespace Scale
variable (c : Scale n s k L)
include c
set_option exponentiation.threshold 2500

lemma mass_lower : 1 ≤ (n:ℝ)^405 * mass s k 1 := by
  let m := s-4*k+1
  let g := 2*s-4*k
  have hk := c.kpos
  have hf := c.fits
  have he : 2*m+(4*k-2) = g := by unfold m g; omega
  have hm := BranchingScale.near_mode g m (4*k-2) he
  have hj : 2*m+1 ≤ n := by have := c.shi; unfold m; omega
  have h1 : ((2*m:ℕ)+1:ℝ) ≤ n := by exact_mod_cast hj
  have h2 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 4*k-2 ≤ 4*k by omega)).trans c.two_pow
  have hle : ((2*m:ℕ)+1:ℝ) * 2^(4*k-2) ≤ (n:ℝ)^405 := by
    rw [show 405 = 404+1 from rfl,pow_succ']
    exact mul_le_mul h1 h2 (by positivity) c.np.le
  exact hm.trans (mul_le_mul_of_nonneg_right hle (bin_nonneg _ (by norm_num) (by norm_num) _))

lemma mass_pos : 0 < mass s k 1 := by
  by_contra! h
  linarith [c.mass_lower,mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ (n:ℝ)^405) h]

lemma consecutive : 500*k*mass s k 2 ≤ (500*(k:ℝ)+1)*mass s k 1 := by
  let m := s-4*k+1
  let g := 2*s-4*k
  have hk := c.kpos
  have hf := c.fits
  have hg : m < g := by unfold m g; omega
  have hv := bin_ratio g (1/2) m hg
  have hj : (g:ℝ) ≤ 2*m+4*k := by
    exact_mod_cast (show g ≤ 2*m+4*k by unfold m g; omega)
  have hm : (s:ℝ) ≤ m+4*k := by
    exact_mod_cast (show s ≤ m+4*k by unfold m; omega)
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (500*(k:ℝ))*((g:ℝ)-m) ≤ (500*(k:ℝ)+1)*(m+1) := by nlinarith [c.room]
  change 500*k*bin g (1/2) (m+1) ≤ (500*(k:ℝ)+1)*bin g (1/2) m
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
  have h' : 0 ≤ bin g (1/2) m := c.mass_pos.le
  linarith [mul_le_mul_of_nonneg_right ht h',congrArg (fun a : ℝ => (k:ℝ)*a) hv]

lemma additive (hr : (r:ℝ) ≤ target n L) :
    (r:ℝ)*((4*k-2)*tolerance n*n) ≤ mass s k 1/4 := by
  have hn := c.np
  have hk : (1:ℝ) ≤ k := by exact_mod_cast c.kpos
  have hb : 4*(k:ℝ) ≤ n := by
    exact_mod_cast (show 4*k ≤ n by have := c.fits; have := c.shi; omega)
  have hv : 4*(k:ℝ)-2 ≤ n := by linarith
  have hx : 0 ≤ 4*(k:ℝ)-2 := by linarith
  have hr' := hr.trans c.tgt_le
  unfold tolerance
  calc
    _ ≤ (n:ℝ)^3 * (n*(1/(n:ℝ)^500)*n) := by gcongr
    _ ≤ 1 / ((n:ℝ)^405*4) := by
      field_simp
      have hh := pow_le_pow_right₀ c.n1 (show 1 ≤ 90 by decide)
      rw [pow_one] at hh
      linarith [c.nbig]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [c.mass_lower]

end Scale
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
