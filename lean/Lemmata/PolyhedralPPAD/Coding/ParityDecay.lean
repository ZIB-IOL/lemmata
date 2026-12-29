module

public import Lemmata.PolyhedralPPAD.Coding.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A bounded-degree neighbourhood admits a profile that changes by at
most a factor two across each edge. Truncate at a logarithmic radius so
that even the components away from the root have a positive floor. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Coding.Parity

variable {I : Type} [DecidableEq I] (N : I → Finset I) (r : I)

def ball : ℕ → Finset I
  | 0 => {r}
  | d+1 => (ball d).biUnion N

lemma ball_card {B : ℕ} (h : ∀ i, (N i).card ≤ B) (d : ℕ) :
    (ball N r d).card ≤ B ^ d := by
  induction d with
  | zero => simp [ball]
  | succ d ih =>
    rw [ball,pow_succ]
    exact (card_biUnion_le_card_mul _ _ _ (fun i _ => h i)).trans (Nat.mul_le_mul_right _ ih)

lemma ball_root (h : r ∈ N r) (d : ℕ) : r ∈ ball N r d := by
  induction d with
  | zero => simp [ball]
  | succ d ih => exact mem_biUnion.mpr ⟨r,ih,h⟩

def profile : ℕ → I → ℝ
  | 0,_ => 1
  | d+1,i => if i ∈ ball N r d then profile d i else (2 ^ (d+1) : ℝ)⁻¹

lemma profile_root (h : r ∈ N r) (d : ℕ) : profile N r d r = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [profile,ball_root N r h,ih]

lemma profile_bounds (d : ℕ) (i : I) :
    (2 ^ d : ℝ)⁻¹ ≤ profile N r d i ∧ profile N r d i ≤ 1 := by
  induction d with
  | zero => simp [profile]
  | succ d ih =>
    have h : (2 ^ (d+1) : ℝ)⁻¹ ≤ (2 ^ d : ℝ)⁻¹ := by
      rw [pow_succ,mul_inv]
      linarith [show 0 < (2 ^ d : ℝ)⁻¹ by positivity]
    rw [profile]
    split <;> constructor <;> linarith

lemma profile_outside {i j : I} (h : j ∈ N i) {d : ℕ} (hj : j ∉ ball N r d) :
    profile N r d i = (2 ^ d : ℝ)⁻¹ := by
  cases d with
  | zero => simp [profile]
  | succ d =>
    have hi : i ∉ ball N r d := fun hi => hj (mem_biUnion.mpr ⟨i,hi,h⟩)
    simp [profile,hi]

lemma profile_edge {i j : I} (h : j ∈ N i) (d : ℕ) :
    profile N r d i ≤ 2 * profile N r d j := by
  induction d with
  | zero => norm_num [profile]
  | succ d ih =>
    have hx : profile N r (d+1) i ≤ profile N r d i := by
      rw [profile]
      split
      · exact le_rfl
      · rw [pow_succ,mul_inv]
        linarith [(profile_bounds N r d i).1,show 0 < (2 ^ d : ℝ)⁻¹ by positivity]
    apply hx.trans
    rw [profile]
    split
    · exact ih
    · rename_i hj
      rw [profile_outside N r h hj,pow_succ,mul_inv]
      exact le_of_eq (by ring)

variable [Fintype I]

lemma profile_sum {B : ℕ} (hb : ∀ i, (N i).card ≤ B) (hs : ∀ i, i ∈ N i) (d : ℕ) :
    ∑ i, profile N r d i ≤ (B : ℝ) ^ d + Fintype.card I * (2 ^ d : ℝ)⁻¹ := by
  have he (i) : profile N r d i ≤
      (if i ∈ ball N r d then (1 : ℝ) else 0) + (2 ^ d : ℝ)⁻¹ := by
    by_cases h : i ∈ ball N r d
    · simp only [h,ite_true]
      exact (profile_bounds N r d i).2.trans (le_add_of_nonneg_right (by positivity))
    · simp [h,profile_outside N r (hs i) h]
  apply (sum_le_sum (s := univ) (fun i _ => he i)).trans
  simp only [sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,filter_mem_eq_inter,
    univ_inter]
  exact add_le_add_left (by exact_mod_cast ball_card N r hb d) _

/-- At d = floor(log base 2B of n), the ball contribution is at most
the tail contribution. The exponent 1/(2B) is uniform for fixed B. -/
theorem decay {B n : ℕ} (hb : 0 < B) (hn : 0 < n) :
    ∃ d : ℕ, ((B : ℝ) ^ d + n * (2 ^ d : ℝ)⁻¹) / n ≤
      4 * (n : ℝ) ^ (-((↑(2*B : ℕ) : ℝ)⁻¹)) := by
  let d := Nat.log (2*B) n
  let k := 2*B
  have hk : 1 < k := by unfold k; omega
  have h0 : (0 : ℝ) < n := by positivity
  have h1 : (2 : ℝ)^d * B^d ≤ n := by
    exact_mod_cast (show 2^d * B^d ≤ n by rw [← mul_pow]; exact Nat.pow_log_le_self _ hn.ne')
  have h2 : (n : ℝ) ≤ ((2 : ℝ)^(d+1)) ^ k := by
    have hu : n ≤ k ^ (d+1) := (Nat.lt_pow_succ_log_self hk n).le
    have hv := hu.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _)
    rw [← pow_mul,Nat.mul_comm,pow_mul] at hv
    exact_mod_cast hv
  have h3 := Real.rpow_le_rpow h0.le h2 (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),pow_succ] at h3
  have h4 : (B : ℝ)^d ≤ n * (2 ^ d : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact h1
  refine ⟨d,?_⟩
  rw [Real.rpow_neg h0.le]
  calc
    _ ≤ (2 * (n * (2 ^ d : ℝ)⁻¹)) / n := by gcongr; linarith
    _ = 2 / (2 ^ d : ℝ) := by field_simp
    _ ≤ 4 * ((n : ℝ) ^ ((k : ℝ)⁻¹))⁻¹ := by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

end Lemmata.PolyhedralPPAD.Coding.Parity
