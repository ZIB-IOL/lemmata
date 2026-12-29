module

public import Lemmata.PolyhedralPPAD.Complexity.PDRepair
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Explicit power-of-two scales for the membership route

All constants of `PDRepair.pd_repair` are powers of two whose exponents are explicit natural
numbers, polynomial in `n`, `m`, a bit length `l` and `r`: with `1 ≤ l`, `n + 1 ≤ 2^l`,
`m ≤ 2^l`, `H ≤ 2^l` (take `l = size (n + m + H)`, `lbits`) and the tolerance `2^{-r}`
(`2^{-r} ≤ ρ` for `r = size (den ρ)`, `rbits`):

`W = 2^{6l(n+1)}`, `K = 2^{8l + 6l(n+1)}`, `τ = 2^{-tE}`, `B = 2^{tE + l}`, `C = 2^{bE + 2l + 2}`,
`N = 2^{cE + l + r + 2}` with `tE = r + 4 + l + dE + kE·m`, `dE = 4l + 6l(n+1)`.

`scales_ok` discharges `hpow`, `hC`, `h1`–`h3` and bounds the final gain by `2^{-r}`;
`pd_repair_scaled` restates `pd_repair_exists` with these scales.
-/

namespace Lemmata.PolyhedralPPAD
namespace PDScales

open WeakEOL PDColour Repair PDRepair

/-- Exponent of `W`. -/
def wE (n l : ℕ) : ℕ := 6 * l * (n + 1)
/-- Exponent bounding `D = p² m H W`. -/
def dE (n l : ℕ) : ℕ := 4 * l + wE n l
/-- Exponent of `K`. -/
def kE (n l : ℕ) : ℕ := 8 * l + wE n l
/-- Exponent of `1/τ`. -/
def tE (n m l r : ℕ) : ℕ := r + 4 + l + dE n l + kE n l * m
/-- Exponent of `B`. -/
def bE (n m l r : ℕ) : ℕ := tE n m l r + l
/-- Exponent of `C`. -/
def cE (n m l r : ℕ) : ℕ := bE n m l r + 2 * l + 2
/-- Exponent of `N`. -/
def nE (n m l r : ℕ) : ℕ := cE n m l r + l + r + 2

lemma aux_div {X Y Z : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) (hZ : 0 < Z) :
    X / (Z * Y) ≤ 1 / Z := by
  rw [div_le_div_iff₀ (by positivity) hZ]; nlinarith

variable {n m l r : ℕ} {H : ℝ}

/-- **The scales satisfy every hypothesis of `pd_repair`**, and the final gain bound is at most
`2^{-r}`. -/
theorem scales_ok (hl : 1 ≤ l) (hn : n + 1 ≤ 2 ^ l) (hm : m ≤ 2 ^ l) (hH0 : 0 ≤ H)
    (hH : H ≤ 2 ^ l) :
    let W : ℝ := 2 ^ wE n l
    let K : ℝ := 2 ^ kE n l
    let τ : ℝ := 1 / 2 ^ tE n m l r
    let B : ℝ := 2 ^ bE n m l r
    let C : ℝ := 2 ^ cE n m l r
    let N : ℕ := 2 ^ nE n m l r
    (∀ k, k < n + 1 → (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2) ^ k ≤ W) ∧
    1 + B * ((n + m + 1 : ℕ) * H) ≤ C ∧
    (n + m : ℕ) * (C * (1 / N)) + n ≤ B * τ ∧
    ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m) ≤ 1 / 2 ∧
    n * (H * (4 * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W))) ≤ K ∧
    (n + m : ℕ) * (C * (1 / N)) + 8 * n * (((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W * (τ * K ^ m)) ≤
      1 / 2 ^ r := by
  intro W K τ B C N
  have hp : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ l := by exact_mod_cast hn
  have hn' : (n : ℝ) ≤ 2 ^ l := by
    have : (n : ℝ) + 1 ≤ 2 ^ l := by exact_mod_cast hn
    linarith
  have hm' : (m : ℝ) ≤ 2 ^ l := by exact_mod_cast hm
  have hs : ((n + m + 1 : ℕ) : ℝ) ≤ 2 ^ (l + 1) := by
    have : (n + m + 1 : ℝ) ≤ 2 ^ l + 2 ^ l := by
      have : (n : ℝ) + 1 ≤ 2 ^ l := by exact_mod_cast hn
      linarith
    push_cast; rw [pow_succ]; linarith
  have hs' : ((n + m : ℕ) : ℝ) ≤ 2 ^ (l + 1) := by
    refine le_trans ?_ hs; exact_mod_cast Nat.le_succ _
  have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  -- `D = p² m H W ≤ 2^dE`
  set D : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * m * H * W with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hD : D ≤ 2 ^ dE n l := by
    have e : (2 : ℝ) ^ dE n l = (2 ^ l) ^ 2 * 2 ^ l * 2 ^ l * W := by
      simp only [dE, W]; ring
    rw [e, hDdef]; gcongr
  -- `D τ K^m = 2^{-(r+4+l)}` at most
  have hDτ : D * (τ * K ^ m) ≤ 1 / 2 ^ (r + 4 + l) := by
    have e : (2 : ℝ) ^ tE n m l r = 2 ^ (r + 4 + l) * (2 ^ dE n l * K ^ m) := by
      simp only [tE, K]; ring
    have : D * (τ * K ^ m) = D * K ^ m / 2 ^ tE n m l r := by simp only [τ]; ring
    rw [this, e]
    exact aux_div (by positivity) (mul_le_mul_of_nonneg_right hD (by positivity))
      (by positivity) (by positivity)
  -- `(n+m) C / N ≤ 2^{-(r+1)}`
  have hCN : (n + m : ℕ) * (C * (1 / N)) ≤ 1 / 2 ^ (r + 1) := by
    have e : ((N : ℕ) : ℝ) = 2 ^ (r + 1) * (2 ^ (l + 1) * C) := by
      simp only [N, C, nE]; push_cast; ring
    have : (n + m : ℕ) * (C * (1 / N)) = ((n + m : ℕ) : ℝ) * C / N := by ring
    rw [this, e]
    exact aux_div (by positivity) (mul_le_mul_of_nonneg_right hs' (by positivity))
      (by positivity) (by positivity)
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hpow`
    have hg : 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2 ≤ 2 ^ (6 * l) := by
      calc 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2 ≤ 2 * (2 ^ l) ^ 2 * 2 ^ l * (2 ^ l) ^ 2 := by
            gcongr
        _ = 2 ^ (5 * l + 1) := by ring
        _ ≤ 2 ^ (6 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * m * H ^ 2) ^ k ≤ (2 ^ (6 * l)) ^ k :=
          pow_le_pow_left₀ (by positivity) hg k
      _ = 2 ^ (6 * l * k) := by rw [← pow_mul]
      _ ≤ W := pow_le_pow_right₀ (by norm_num) (by
          simp only [wE]; exact Nat.mul_le_mul_left _ (by omega))
  · -- `hC`
    have : B * ((n + m + 1 : ℕ) * H) ≤ 2 ^ (bE n m l r + 2 * l + 1) := by
      calc B * ((n + m + 1 : ℕ) * H) ≤ B * (2 ^ (l + 1) * 2 ^ l) := by gcongr
        _ = _ := by simp only [B]; ring
    have h1 : (1 : ℝ) ≤ 2 ^ (bE n m l r + 2 * l + 1) := one_le_pow₀ (by norm_num)
    have e : C = 2 * 2 ^ (bE n m l r + 2 * l + 1) := by simp only [C, cE]; ring
    rw [e]; linarith
  · -- `h1`
    have hBτ : B * τ = 2 ^ l := by
      simp only [B, τ, bE]; rw [pow_add]; field_simp
    rw [hBτ]
    have : (1 : ℝ) / 2 ^ (r + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have : (n : ℝ) + 1 ≤ 2 ^ l := by exact_mod_cast hn
    linarith
  · -- `h2`
    refine hDτ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ 2 ^ (r + 4 + l) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · -- `h3`
    calc (n : ℝ) * (H * (4 * D)) ≤ 2 ^ l * (2 ^ l * (4 * 2 ^ dE n l)) := by gcongr
      _ = 2 ^ (2 * l + 2 + dE n l) := by ring
      _ ≤ K := pow_le_pow_right₀ (by norm_num) (by simp only [kE, dE]; omega)
  · -- final gain bound
    have h8 : 8 * (n : ℝ) * (D * (τ * K ^ m)) ≤ 1 / 2 ^ (r + 1) := by
      calc 8 * (n : ℝ) * (D * (τ * K ^ m)) ≤ 8 * 2 ^ l * (1 / 2 ^ (r + 4 + l)) := by gcongr
        _ = 1 / 2 ^ (r + 1) := by
          rw [show r + 4 + l = (r + 1) + 3 + l by omega, pow_add, pow_add]; field_simp; ring
    have e : (1 : ℝ) / 2 ^ r = 1 / 2 ^ (r + 1) + 1 / 2 ^ (r + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e]; linarith

/-- The bit length `l = size (n + m + H)` meets the hypotheses of `scales_ok` when `1 ≤ H`. -/
lemma lbits {n m h : ℕ} (hh : 1 ≤ h) :
    1 ≤ Nat.size (n + m + h) ∧ n + 1 ≤ 2 ^ Nat.size (n + m + h) ∧
      m ≤ 2 ^ Nat.size (n + m + h) ∧ h ≤ 2 ^ Nat.size (n + m + h) := by
  have hlt := Nat.lt_size_self (n + m + h)
  refine ⟨Nat.size_pos.mpr (by omega), by omega, by omega, by omega⟩

/-- The tolerance: `2^{-size(den ρ)} ≤ ρ` for rational `ρ > 0`. -/
lemma rbits {ρ : ℚ} (hρ : 0 < ρ) : (1 : ℝ) / 2 ^ Nat.size ρ.den ≤ ρ := by
  have hd := Nat.lt_size_self ρ.den
  have hnum : (1 : ℤ) ≤ ρ.num := Rat.num_pos.mpr hρ
  have hden : (0 : ℝ) < ρ.den := by exact_mod_cast ρ.den_pos
  have e : (ρ : ℝ) = (ρ.num : ℝ) / ρ.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [e, div_le_div_iff₀ (by positivity) hden]
  have h1 : (ρ.den : ℝ) ≤ 2 ^ Nat.size ρ.den := by exact_mod_cast hd.le
  have h2 : (1 : ℝ) ≤ ρ.num := by exact_mod_cast hnum
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (Nat.size ρ.den)]

/-- **`pd_repair_exists` at the explicit scales**: every valid fully coloured top node of
`sCol (pdF M.apply Ai bi 2^bE) 2^nE` yields an integer homogeneous vector whose point is feasible,
in the cube, and has every gain against a feasible point at most `2^{-r}`. -/
theorem pd_repair_scaled {n m : ℕ} (M : Matching (Fin n)) (Ai : Fin m → Fin n → ℤ)
    (bi : Fin m → ℤ) {l r : ℕ} {H : ℝ} (hl : 1 ≤ l) (hn : n + 1 ≤ 2 ^ l) (hm : m ≤ 2 ^ l)
    (hH0 : 0 ≤ H) (hH : H ≤ 2 ^ l)
    (hA : ∀ j i, |(Ai j i : ℝ)| ≤ H) (hbH : ∀ j, |(bi j : ℝ)| ≤ H)
    (hbox : ∀ y : Fin n → ℝ, (∀ j, resid Ai bi y j ≤ 0) → y ∈ cube (Fin n))
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid Ai bi u₀ j ≤ 0)
    {x : Node (n + m)} (hx : Valid (2 ^ nE n m l r) x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF M.apply (rA Ai) (rb bi) (2 ^ bE n m l r)) (2 ^ nE n m l r)) x) :
    ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
      (∀ j, resid Ai bi (repPt num) j ≤ 0) ∧ repPt num ∈ cube (Fin n) ∧
      ∀ u ∈ cube (Fin n), (∀ j, resid Ai bi u j ≤ 0) → Gain M (repPt num) u ≤ 1 / 2 ^ r := by
  obtain ⟨hpow, hC, h1, h2, h3, hfin⟩ := scales_ok (r := r) hl hn hm hH0 hH
  obtain ⟨num, hpos, hfeas, hcube, hgain⟩ := pd_repair_exists M Ai bi
    (Nat.pos_of_ne_zero (by positivity)) (by positivity) hH0 (by positivity) (by positivity)
    (one_le_pow₀ (by norm_num)) hA hbH hbox hu₀ hC hpow h1 h2 h3 hx he hfc
  exact ⟨num, hpos, hfeas, hcube, fun u hu hAu => (hgain u hu hAu).trans hfin⟩

end PDScales
end Lemmata.PolyhedralPPAD
