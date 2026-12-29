module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Oracle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The polynomial cut count and rounding parameters for exact projection

With `B = 2^k`, take initial radius `B²`, retained radius `B⁻¹²`, tolerance
`B⁻¹⁶`, and `20k` bits for the dyadic grid and the base precision.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
noncomputable section

def param (k : ℕ) : CutPar :=
  (20*k, wadd (powBits (4*k), []) (natW 4), powBits (4*k))

def start (d k : ℕ) : CState :=
  ((List.range d).map (fun _ => zw),
    table d d fun i j => if decide (i = j) then (powBits (22*k), []) else zw)

def steps (d k : ℕ) := (2*d*(d+1)*(14*k)+2)*2

section Poly
variable {α : Type} [Coded α] {d k : α → ℕ}

@[fun_prop] theorem poly_param (hk : Poly k) : Poly (fun s => param (k s)) := by
  unfold param; fun_prop

@[fun_prop] theorem poly_start (hd : Poly d) (hk : Poly k) :
    Poly (fun s => start (d s) (k s)) := by
  unfold start; exact (poly_rangeMap (by fun_prop) hd).pair (poly_table hd hd (by fun_prop))

@[fun_prop] theorem poly_steps (hd : Poly d) (hk : Poly k) :
    Poly (fun s => steps (d s) (k s)) := by
  unfold steps; fun_prop

end Poly

variable {d k : ℕ}

lemma start_rep (d k : ℕ) :
    RepV (start d k).1 (fun _ : Fin d => 0) ∧
    RepM (start d k).2 (fun i j : Fin d => if i = j then 2 ^ (22*k) else 0) := by
  refine ⟨⟨by simp [start], fun i => ?_⟩, by simp [start, table], ?_, fun i j => ?_⟩
  · simp only [start, vAt_range i.isLt, val_zw]
  · intro l hl
    simp only [start, table, List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    simp
  · simp only [start, table, mAt_range i.isLt j.isLt]
    by_cases h : i = j
    · simp [h, bv_powBits]
    · simp [h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

lemma count_bound (d k : ℕ) {B : ℝ} (hb : B = 2^k) (hB : 16 ≤ B) :
    ellCount d (B^2) (1/B^12) * 2 ≤ steps d k := by
  have hp : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  have hr : 1 / B ^ 12 ≤ (1 : ℝ) := by
    rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ h1
  have he := ellCount_le d (by positivity : 0 < 1 / B ^ 12)
    (hr.trans (show 1 ≤ B^2 from one_le_pow₀ h1))
  have hlog : Real.log (B^2 / (1 / B^12)) ≤ 14 * (k : ℝ) := by
    rw [show B^2 / (1 / B^12) = B^14 by rw [one_div, div_inv_eq_mul]; ring, hb, ← pow_mul, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast; nlinarith
  unfold steps
  apply Nat.mul_le_mul_right
  have h : (ellCount d (B^2) (1/B^12) : ℝ) ≤
      2 * d * ((d : ℝ)+1) * (14 * k) + 2 := he.trans (by gcongr)
  exact_mod_cast h

lemma schedule {B : ℝ} (hb : B = 2^k) (hB : 16 ≤ B) (hd : 0 < d) (hdB : (d : ℝ) ≤ B) :
    1 ≤ (param k).1 ∧ 0 < bv (param k).2.2 ∧
    (((val (param k).2.1 : ℚ) / bv (param k).2.2 : ℚ) : ℝ) =
      1 + 4 * (1/B^16) / (1/B^12) ∧
    28 / (2 : ℝ) ^ (param k).1 + (d : ℝ) ^ 2 / 2 ^ (20*k) ≤ 1/B^16 ∧
    1/B^16 ≤ 1/B^12 / (20 * d * (d+1)) ∧ 1/B^16 ≤ 1/B^12 / 8 ∧
    1/B^16 ≤ ((2 ^ (22*k) : ℤ) : ℝ) / 2 ^ (20*k) := by
  have hp : 0 < B := by linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hb; linarith
  have e (i : ℕ) : (2 : ℝ)^(i*k) = B^i := by rw [hb, Nat.mul_comm, pow_mul]
  have hsq : 256 ≤ B^2 := by nlinarith
  have hd2 : (d : ℝ)^2 ≤ B^2 := by gcongr
  have h4 : 256 * B^2 ≤ B^4 := by nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg B)]
  have he : 20 * (d : ℝ) * (d+1) ≤ B^4 := by
    calc _ ≤ 20 * B * (B+1) := by gcongr
      _ ≤ _ := by nlinarith
  simp only [param, bv_powBits, val_add, val_Wnil, val_natW]
  push_cast
  rw [e 4, e 20, e 22]
  refine ⟨by omega, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp; nlinarith
  · field_simp; exact he
  · field_simp; linarith
  · field_simp
    exact one_le_pow₀ (by linarith)

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
