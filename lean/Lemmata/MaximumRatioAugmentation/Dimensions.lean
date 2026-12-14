module

public import Lemmata.MaximumRatioAugmentation.Stages
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Prefix cut, padding and both explicit constants; no numerical sampling in these lemmas. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic

def prefixDim (m q : ℕ) := 30*m^2+2*q+m.log2+1

private theorem root_ineq {n m : ℝ} (hm : 0<m) (hlo : 77*m^2<n) (hhi : n<90*m^2) :
    n*Real.sqrt n < 15*m*(n-31*m^2) := by
  have hn : 0≤n := by nlinarith [sq_nonneg m]
  let u := 10*m-Real.sqrt n
  have hs := Real.sq_sqrt hn
  have hsp := Real.sqrt_nonneg n
  have hu : 0≤u := sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg m]⟩)
  have hu' : u ≤ 3*m/2 := by
    have hl : 17*m/2 ≤ Real.sqrt n := (Real.le_sqrt (by positivity) hn).mpr (by nlinarith [sq_nonneg m])
    dsimp [u]; linarith
  have hsq := mul_self_le_mul_self hu hu'
  have hpos := mul_nonneg (show 0≤15*m by positivity) (sub_nonneg.mpr hsq)
  have hcube := pow_nonneg hu 3
  dsimp [u] at hpos hcube
  rw [← hs] at *
  nlinarith [show 0<m^3 by positivity]

/-- The actual m and q used by `cor:lower-all-n`, including floor/parity slack. -/
theorem large_parameters {n : ℕ} (hn : 2^14 ≤ n) :
    ∃ m q : ℕ, 12≤m ∧ 0<q ∧ q≤30*m^2-1 ∧ prefixDim m q ≤ n ∧ n≤prefixDim m q+1 ∧
      (n:ℝ)*Real.sqrt n < 10*(3*m*q:ℕ) ∧
      (n:ℝ)*Real.sqrt n < 20*(q*((3*m+1)/2):ℕ) := by
  have ex : ∃ m : ℕ, n+m<90*m^2 := ⟨n+1, by nlinarith⟩
  let m := Nat.find ex
  have hi : n+m<90*m^2 := Nat.find_spec ex
  have hm : 14≤m := by
    by_contra! h
    have h' := Nat.mul_self_le_mul_self (show m≤13 by omega)
    norm_num at hn; nlinarith
  have hmin : ¬ n+(m-1)<90*(m-1)^2 := Nat.find_min ex (show m-1<m by omega)
  have hlo : 77*m^2 < n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk] at hmin ⊢
    rw [show 14+k-1=13+k by omega] at hmin
    push Not at hmin; nlinarith
  let rest := n-30*m^2-m.log2-1
  let q := rest/2
  have hlog := Nat.log2_le_self m
  have hml : m+2<m^2 := by nlinarith [Nat.mul_self_le_mul_self hm, Nat.mul_le_mul_right m hm]
  have hr : n=30*m^2+m.log2+1+rest := by dsimp [rest]; omega
  have hq : 2*q≤rest ∧ rest≤2*q+1 := by dsimp [q]; omega
  have hcount : n<31*m^2+2*q := by omega
  have qpos : 0<q := by omega
  have qmax : q ≤ 30*m^2-1 := by omega
  have hp := root_ineq (m:=(m:ℝ)) (n:=(n:ℝ)) (by positivity) (by exact_mod_cast hlo)
    (by exact_mod_cast (show n<90*m^2 by omega))
  have hcount' : (n:ℝ)<31*(m:ℝ)^2+2*(q:ℝ) := by exact_mod_cast hcount
  have hfull : (n:ℝ)*Real.sqrt n<10*(3*m*q:ℕ) := by
    push_cast; nlinarith [mul_pos (show (0:ℝ)<m by positivity) (sub_pos.mpr hcount')]
  refine ⟨m,q,by omega,qpos,qmax,?_,?_,hfull,?_⟩
  · dsimp [prefixDim]; omega
  · dsimp [prefixDim]; omega
  · have half : 3*m ≤ 2*((3*m+1)/2) := by omega
    have he : (3*m*q:ℕ) ≤ 2*(q*((3*m+1)/2)) := by nlinarith [Nat.mul_le_mul_right q half]
    exact hfull.trans_le (by exact_mod_cast (show 10*(3*m*q)≤20*(q*((3*m+1)/2)) by omega))

/-- Companion cases of cor:lower-all-dimensions in the paper. -/
theorem bridge_parameters {n : ℕ} (lo : 86^2 ≤ n) (hi : n<2^14) :
    prefixDim 12 1536 ≤ n ∧ (n:ℝ)*Real.sqrt n < 86*(1536*((3*12+1)/2):ℕ) := by
  refine ⟨le_trans (by decide : prefixDim 12 1536 ≤ 86^2) lo,?_⟩
  have hn : (n:ℝ) < 16384 := by exact_mod_cast hi
  have hr : Real.sqrt n ≤ 128 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  norm_num; nlinarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤n by positivity)]

theorem cube_range {n : ℕ} (hn : n≤86^2) : (n:ℝ)*Real.sqrt n ≤ 86*n := by
  have hr : Real.sqrt n ≤ 86 := Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hn⟩
  nlinarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤n by positivity)]

end Lemmata.MaximumRatioAugmentation.Arithmetic
