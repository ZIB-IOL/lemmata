module

public import Lemmata.PerfectComm.Weighted.Records

/-! Choosing the parameters with all constants outside the graph and
input quantifiers. Large steps reduce mass, small steps consume positions. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {k C e j : ℕ} {c r m W : ℝ}

def shrink (c : ℝ) := 1 - c/4
def target (k : ℕ) (m : ℝ) := m / 2^(4*k)
def allowance (c r m : ℝ) := 2*m / (c*r)

structure Rates (c r : ℝ) (k C e : ℕ) : Prop where
  pc : 0 < c
  uc : c ≤ 1
  pk : 0 < k
  lr : 1 ≤ r
  names : 8*(C:ℝ)*k*2^k ≤ c*r
  decay : (shrink c)^(C*k) ≤ 1/(2:ℝ)^(4*k)
  slots : (2:ℝ)^(4*k) * r^5 ≤ c * 2^e

theorem choose_rates (pc : 0 < c) (uc : c ≤ 1) :
    ∃ C D : ℕ, ∀ k : ℕ, 0 < k → ∃ r : ℝ, Rates c r k C (D*k) := by
  have ps : 0 < shrink c := by unfold shrink; linarith
  obtain ⟨C,small⟩ := exists_pow_lt_of_lt_one
    (by norm_num : (0:ℝ) < 1/2^4) (by unfold shrink; linarith : shrink c < 1)
  obtain ⟨B,large⟩ := pow_unbounded_of_one_lt (8*((C:ℝ)+1)/c) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ pc] at large
  refine ⟨C,4+6*(B+2),?_⟩
  intro k pk
  let r : ℝ := 2^((B+2)*k)
  have pr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have large' : 8*((C:ℝ)+1) ≤ c*2^(B*k) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show B ≤ B*k by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h pc.le]
  refine ⟨r,pc,uc,pk,pr,?_,?_,?_⟩
  · have k2 : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    unfold r
    rw [add_mul,pow_add,show 2*k = k+k by omega,pow_add]
    calc
      _ ≤ 8*(C:ℝ)*2^k*2^k := by gcongr
      _ = 8*(C:ℝ)*(2^k*2^k) := by ring
      _ ≤ (c*2^(B*k))*(2^k*2^k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · rw [pow_mul,pow_mul,← one_pow k (M:=ℝ),← div_pow]
    exact pow_le_pow_left₀ (pow_nonneg ps.le _) small.le _
  · have h : 1 ≤ c*r := by
      have hh : (2:ℝ)^(B*k) ≤ r :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k (by omega))
      have hn : (0:ℝ) ≤ C := by positivity
      linarith [mul_le_mul_of_nonneg_left hh pc.le]
    have eq : (2:ℝ)^((4+6*(B+2))*k) = 2^(4*k)*r^6 := by
      unfold r
      rw [add_mul,pow_add,← pow_mul]
      ring_nf
    rw [eq]
    have hr : 0 < r := by linarith
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(4*k)*r^5)]

namespace Rates

variable (p : Rates c r k C e)
include p

lemma pr : 0 < r := by linarith [p.lr]

lemma ps : 0 < shrink c := by unfold shrink; linarith [p.uc]

lemma nonneg (pm : 0 ≤ m) : 0 ≤ allowance c r m :=
  div_nonneg (by linarith) (mul_pos p.pc p.pr).le

lemma budget (pm : 0 ≤ m) (w : W ≤ m) : W * (shrink c)^(C*k) ≤ target k m := by
  apply le_trans (mul_le_mul_of_nonneg_right w (pow_nonneg p.ps.le _))
  exact (mul_le_mul_of_nonneg_left p.decay pm).trans_eq (by unfold target; ring)

lemma pay {W' : ℝ} (h : W * (shrink c)^(j+1) ≤ target k m) (drop : W' ≤ W * shrink c) :
    W' * (shrink c)^j ≤ target k m := by
  apply (mul_le_mul_of_nonneg_right drop (pow_nonneg p.ps.le j)).trans
  rw [pow_succ] at h
  linarith only [h]

lemma position (pm : 0 ≤ m) (large : target k m < W) :
    m ≤ c * W / r^5 * 2^e := by
  have pr := p.pr
  have pc := p.pc
  unfold target at large
  rw [div_lt_iff₀ (by positivity)] at large
  have pw : 0 ≤ W := (div_nonneg pm (by positivity : (0:ℝ) ≤ 2^(4*k))).trans
    (show m/2^(4*k) ≤ W by rw [div_le_iff₀ (by positivity)]; exact large.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right large.le (by positivity : 0 ≤ r^5),
    mul_le_mul_of_nonneg_left p.slots pw]

lemma names_cost (pm : 0 ≤ m) :
    (2:ℝ)^k * (2*((C:ℝ)*k)*allowance c r m) ≤ m/2 := by
  have pc := p.pc
  have pr := p.pr
  unfold allowance
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p.names pm]

end Rates

end Lemmata.PerfectComm.Weighted
