module

public import Lemmata.PerfectComm.Colored.Marks

/-! Uniform integer estimates for the coloring step. The packing
threshold is W/2^(8k), the earlier records have degree W/2^(128k). -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted Iterated
variable {b u n h k t D : ℕ} {W : ℝ}

private lemma count_trials (hd : 4 ≤ D) (bd : b ≤ D) (nd : n ≤ D) :
    trials b D * (b*n) * (4*D) ≤ D^16 := by
  have d : 1 ≤ D := by omega
  have dp : 0 < D := by omega
  have add (a r : ℕ) (le : a ≤ D^r) : a+1 ≤ D^(r+1) := by
    rw [pow_succ]
    have lo : 0 < D^r := by positivity
    have mul := Nat.mul_le_mul_left (D^r) hd
    omega
  have b1 : b+1 ≤ D^2 := add b 1 (by simpa using bd)
  have b2 : b*D ≤ D^2 := (Nat.mul_le_mul_right D bd).trans_eq (by ring)
  have val := add ((b+1)*(b*D)) 4 ((Nat.mul_le_mul b1 b2).trans_eq (by ring))
  have d2 : 4*D ≤ D^2 := (Nat.mul_le_mul_right D hd).trans_eq (by ring)
  unfold trials
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul d2 val) (Nat.mul_le_mul bd nd)) d2).trans
  apply le_trans (b:=D^11) (le_of_eq (by ring))
  exact Nat.pow_le_pow_right dp (by decide)

lemma charge_trials (pw : 0 ≤ W) (pk : 0 < k)
    (bd : b ≤ 2^(8*k)) (nd : n ≤ 2^(8*k)) (len : t ≤ b*n) :
    (trials b (2^(8*k)):ℝ) * (t*(W / 2^(128*k))) ≤ W / 2^(8*k) / 4 := by
  have hd : 4 ≤ (2:ℕ)^(8*k) := Nat.pow_le_pow_right (i:=2) (j:=8*k) (by decide : 0 < (2:ℕ)) (by omega)
  have cost := (Nat.mul_le_mul_right (4*2^(8*k)) (Nat.mul_le_mul_left (trials b (2^(8*k))) len)).trans
    (count_trials hd bd nd)
  rw [← pow_mul,show 8*k*16 = 128*k by ring] at cost
  have real : (trials b (2^(8*k)):ℝ) * t * (4 * 2^(8*k)) ≤ 2^(128*k) := by
    exact_mod_cast cost
  rw [← mul_assoc,← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right real pw]

end Lemmata.PerfectComm.Colored
