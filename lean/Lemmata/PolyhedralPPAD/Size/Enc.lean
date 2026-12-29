module

public import Lemmata.PolyhedralPPAD.Lookup.Inst
public import Lemmata.PolyhedralPPAD.Lookup.Rows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The size of the standard encoding

Manuscript: Section 5.2, "`κ ≈ log|bits|/log log|bits|`,
so `m = q^{κ+1}` is polynomial".

For a local graph `Γ` with `B = |Bits Γ|` bits and the standard encoding `stdEnc Γ`:

* `card_F_le`: `|F| = 2^t ≤ 16κ²`;
* `m_eq`: `m = |F|^(κ+1)`;
* **`m_le`**: `m ≤ 2^18 · B^16`. The minimality of `κ` gives `(κ−1)^(κ−1) < B` when `κ ≥ 3`,
  and `(16κ²)^(κ+1) ≤ ((κ−1)^(κ−1))^16`;
* `card_Line`: `|Line F n| = n·|F|^(n−1)`; `card_RSW_le`: `|RSW| ≤ |F|^κ`;
* the tables are at most `m`: `|Sites| ≤ m`, `|Line| ≤ m`, `|RSW| ≤ m`, `|F| ≤ m`, `κ ≤ m`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG

variable (Γ : LocalGraph)

lemma card_bits_pos : 0 < Fintype.card (Bits Γ) := by
  have := Γ.hL
  have : 0 < Fintype.card (Fin (Γ.L - 1)) := by rw [Fintype.card_fin]; omega
  rw [Fintype.card_sum]; omega

lemma card_F_le : 2 ^ tdeg Γ ≤ 16 * kap Γ ^ 2 := by
  have hk := (kap_spec Γ).1
  have h1 : 1 < 8 * kap Γ ^ 2 := by nlinarith
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  have ht := tdeg_pos Γ
  unfold tdeg at ht ⊢
  have : 2 ^ Nat.clog 2 (8 * kap Γ ^ 2) = 2 * 2 ^ (Nat.clog 2 (8 * kap Γ ^ 2)).pred := by
    rw [← pow_succ', Nat.add_one, Nat.succ_pred_eq_of_pos ht]
  omega

lemma m_eq : (stdEnc Γ).m = (2 ^ tdeg Γ) ^ (kap Γ + 1) := by
  show Fintype.card (Sites (FF Γ) (kap Γ) × (Fin (tdeg Γ) → ZMod 2)) = _
  rw [Fintype.card_prod, card_sites, card_FF, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    pow_succ]

/-- The core estimate: `16(j+1)² ≤ j⁸` and hence `(16(j+1)²)^(j+2) ≤ (j^j)^16` for `j ≥ 2`. -/
lemma core_ineq (j : ℕ) (hj : 2 ≤ j) : (16 * (j + 1) ^ 2) ^ (j + 2) ≤ (j ^ j) ^ 16 := by
  have h1 : 16 * (j + 1) ^ 2 ≤ j ^ 8 := by
    have a : (j + 1) ^ 2 ≤ 4 * j ^ 2 := by nlinarith
    have b : 64 ≤ j ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ j ^ 6 := Nat.pow_le_pow_left hj 6
    calc 16 * (j + 1) ^ 2 ≤ 16 * (4 * j ^ 2) := by omega
      _ = 64 * j ^ 2 := by ring
      _ ≤ j ^ 6 * j ^ 2 := Nat.mul_le_mul_right _ b
      _ = j ^ 8 := by ring
  calc (16 * (j + 1) ^ 2) ^ (j + 2) ≤ (j ^ 8) ^ (j + 2) := Nat.pow_le_pow_left h1 _
    _ = j ^ (8 * j + 16) := by rw [← pow_mul]; ring_nf
    _ ≤ j ^ (16 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (j ^ j) ^ 16 := by rw [← pow_mul]; ring_nf

/-- **The array length is polynomial in the number of bits**: `m ≤ 2^18 · B^16`. -/
theorem m_le : (stdEnc Γ).m ≤ 2 ^ 18 * Fintype.card (Bits Γ) ^ 16 := by
  set B := Fintype.card (Bits Γ)
  have hB : 1 ≤ B := card_bits_pos Γ
  have hk := (kap_spec Γ).1
  have hF := card_F_le Γ
  rw [m_eq]
  have step : (2 ^ tdeg Γ) ^ (kap Γ + 1) ≤ (16 * kap Γ ^ 2) ^ (kap Γ + 1) :=
    Nat.pow_le_pow_left hF _
  refine step.trans ?_
  rcases Nat.eq_or_lt_of_le hk with h2 | h3
  · rw [← h2]
    have : 1 ≤ B ^ 16 := Nat.one_le_pow _ _ hB
    norm_num
    omega
  · -- `κ ≥ 3`: the minimality of `κ` at `j = κ − 1`
    set j := kap Γ - 1 with hjdef
    have hj : 2 ≤ j := by omega
    have hmin : ¬ (2 ≤ j ∧ B ≤ j ^ j) := Nat.find_min (exists_kappa Γ) (by
      show j < kap Γ; omega)
    have hjB : j ^ j < B := by
      by_contra h; exact hmin ⟨hj, by omega⟩
    have hk' : kap Γ = j + 1 := by omega
    rw [hk']
    calc (16 * (j + 1) ^ 2) ^ (j + 1 + 1) = (16 * (j + 1) ^ 2) ^ (j + 2) := by ring_nf
      _ ≤ (j ^ j) ^ 16 := core_ineq j hj
      _ ≤ B ^ 16 := Nat.pow_le_pow_left hjB.le _
      _ ≤ 2 ^ 18 * B ^ 16 := Nat.le_mul_of_pos_left _ (by positivity)

/-! ### The tables -/

lemma card_Line (F : Type) [Fintype F] : ∀ n, Fintype.card (Line F (n + 1)) =
    (n + 1) * Fintype.card F ^ n
  | 0 => by
      show Fintype.card ((Line F 0 × F) ⊕ Sites F 0) = _
      rw [Fintype.card_sum, Fintype.card_prod, card_sites]
      have : Fintype.card (Line F 0) = 0 := Fintype.card_eq_zero (α := Empty)
      rw [this]; simp
  | n + 1 => by
      show Fintype.card ((Line F (n + 1) × F) ⊕ Sites F (n + 1)) = _
      rw [Fintype.card_sum, Fintype.card_prod, card_sites, card_Line F n]
      ring

variable {Γ} (𝔈 : Enc Γ)

lemma card_F_le_m : Fintype.card 𝔈.F ≤ 𝔈.m := by
  show _ ≤ Fintype.card (Sites 𝔈.F 𝔈.κ × 𝔈.V)
  rw [Fintype.card_prod, card_sites]
  have hF : 1 ≤ Fintype.card 𝔈.F := Fintype.card_pos
  have hV : 1 ≤ Fintype.card 𝔈.V := 𝔈.hV
  calc Fintype.card 𝔈.F = Fintype.card 𝔈.F ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card 𝔈.F ^ 𝔈.κ := Nat.pow_le_pow_right hF 𝔈.hκ
    _ ≤ _ := Nat.le_mul_of_pos_right _ hV

lemma card_sites_le_m : Fintype.card (Sites 𝔈.F 𝔈.κ) ≤ 𝔈.m := by
  show _ ≤ Fintype.card (Sites 𝔈.F 𝔈.κ × 𝔈.V)
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ 𝔈.hV

lemma kap_le_F : 𝔈.κ ≤ Fintype.card 𝔈.F := by
  have h := 𝔈.hq
  have hk : (𝔈.κ : ℝ) ≤ 8 * (𝔈.κ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ 𝔈.κ := by exact_mod_cast 𝔈.hκ
    nlinarith
  exact_mod_cast hk.trans h

lemma card_line_le_m : Fintype.card (Line 𝔈.F 𝔈.κ) ≤ 𝔈.m := by
  obtain ⟨n, hn⟩ : ∃ n, 𝔈.κ = n + 1 := ⟨𝔈.κ - 1, by have := 𝔈.hκ; omega⟩
  have hF : 1 ≤ Fintype.card 𝔈.F := Fintype.card_pos
  have hkF := kap_le_F 𝔈
  refine le_trans ?_ (card_sites_le_m 𝔈)
  rw [card_sites, hn, card_Line, pow_succ]
  rw [hn] at hkF
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hkF

/-- A Reed–Solomon word is determined by its `κ` coefficients. -/
lemma card_RSW_le : Fintype.card 𝔈.RSW ≤ Fintype.card 𝔈.F ^ 𝔈.κ := by
  classical
  let g : (Fin 𝔈.κ → 𝔈.F) → (𝔈.F → 𝔈.F) := fun c x => ∑ i, c i * x ^ (i : ℕ)
  have hsurj : ∀ f : 𝔈.RSW, ∃ c, g c = f.1 := by
    intro f
    obtain ⟨P, hP, hf⟩ := f.2
    refine ⟨fun i => P.coeff i, funext fun x => ?_⟩
    rw [hf x, Polynomial.eval_eq_sum_range' hP]
    simp only [g]
    rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x ^ i)]
  have : Fintype.card 𝔈.RSW ≤ Fintype.card (Fin 𝔈.κ → 𝔈.F) := by
    refine Fintype.card_le_of_surjective (fun c => ?_) ?_
    · exact if h : g c ∈ rsCode 𝔈.κ then ⟨g c, h⟩ else 𝔈.cw 0
    · intro f
      obtain ⟨c, hc⟩ := hsurj f
      refine ⟨c, ?_⟩
      have hm : g c ∈ rsCode 𝔈.κ := hc ▸ f.2
      simp only [dite_eq_left_iff, hm, not_true_eq_false, IsEmpty.forall_iff, dif_pos]
      exact Subtype.ext hc
  simpa [Fintype.card_fun] using this

lemma card_RSW_le_m : Fintype.card 𝔈.RSW ≤ 𝔈.m := by
  refine (card_RSW_le 𝔈).trans ?_
  rw [← card_sites]; exact card_sites_le_m 𝔈

lemma kap_le_m : 𝔈.κ ≤ 𝔈.m := (kap_le_F 𝔈).trans (card_F_le_m 𝔈)

end Lemmata.PolyhedralPPAD.Lookup
