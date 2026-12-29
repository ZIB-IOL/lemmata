module

public import Lemmata.PolyhedralPPAD.Lookup.Decode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Explicit local decoding by signs

The decoder of `lem:lookup` (`Field.dec`) picks, by choice, the
code word within `1/4` of an output array. This file gives an explicit replacement that reads
only `|V|` coordinates per bit and compares signs.

* `wd_site`: the tensor code word of `x` at the site of bit `b` is `bitF (x b)`.
* `bitDec c b`: `true` iff, at the `|V|` positions `(site b, w)`, the signs of `c` are those of
  `χ(1, ·)`.
* **`bitDec_eq`**: if `c` is within `1/4` of the sign array `sgn x` in every coordinate, then
  `bitDec c b = x b` for every bit `b`.

The decision uses `|V| = |F|` coordinates and `|F|` sign comparisons per bit.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG

variable {Γ : LocalGraph} (𝔈 : Enc Γ)

namespace Enc

lemma wd_site (x : Bits Γ → Bool) (b : Bits Γ) : 𝔈.wd x (𝔈.site b) = 𝔈.bitF (x b) := by
  unfold wd site
  rw [enc_emb 𝔈.lam_inj]
  unfold arr
  rw [sum_eq_single b (fun b' _ hb' => if_neg fun h => hb' (𝔈.info_inj h)) (by simp)]
  simp

/-- **The sign decision for bit `b`.** -/
noncomputable def bitDec (c : Fin 𝔈.m → ℝ) (b : Bits Γ) : Bool := by
  classical
  exact decide (∀ w : 𝔈.V, (0 < c (𝔈.eK.symm (𝔈.site b, w)) ↔ 𝔈.χ 1 w = 1))

lemma sgn_at (x : Bits Γ → Bool) (b : Bits Γ) (w : 𝔈.V) :
    𝔈.sgn x (𝔈.eK.symm (𝔈.site b, w)) = 𝔈.χ (𝔈.bitF (x b)) w := by
  unfold sgn Wword
  rw [Equiv.apply_symm_apply, wd_site]

lemma pos_iff {c s : ℝ} (hs : s = 1 ∨ s = -1) (h : |c - s| ≤ 1 / 4) : (0 < c ↔ s = 1) := by
  rw [abs_le] at h
  rcases hs with rfl | rfl
  · simp only [iff_true]; linarith
  · constructor
    · intro; linarith
    · intro h'; norm_num at h'

lemma chi_ne : ∃ w, 𝔈.χ 0 w ≠ 𝔈.χ 1 w := by
  by_contra hc
  push Not at hc
  have h := 𝔈.orth 0 1
  rw [if_neg zero_ne_one] at h
  have : ∑ w, 𝔈.χ 0 w * 𝔈.χ 1 w = Fintype.card 𝔈.V := by
    have : ∀ w, 𝔈.χ 0 w * 𝔈.χ 1 w = 1 := fun w => by
      rw [← hc w]; rcases 𝔈.sign 0 w with h1 | h1 <;> rw [h1] <;> norm_num
    rw [sum_congr rfl fun w _ => this w, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hV : (0 : ℝ) < Fintype.card 𝔈.V := by exact_mod_cast 𝔈.hV
  linarith

/-- **Explicit decoding.** If every coordinate of `c` is within `1/4` of the sign array of
`x`, the sign decision recovers every bit of `x`. -/
theorem bitDec_eq {c : Fin 𝔈.m → ℝ} {x : Bits Γ → Bool}
    (h : ∀ i, |c i - 𝔈.sgn x i| ≤ 1 / 4) (b : Bits Γ) : 𝔈.bitDec c b = x b := by
  classical
  have key : ∀ w, (0 < c (𝔈.eK.symm (𝔈.site b, w)) ↔ 𝔈.χ (𝔈.bitF (x b)) w = 1) := fun w => by
    have := h (𝔈.eK.symm (𝔈.site b, w))
    rw [sgn_at] at this
    exact pos_iff (𝔈.sign _ _) this
  unfold bitDec
  cases hb : x b
  · rw [hb] at key
    simp only [bitF, Bool.false_eq_true, ite_false] at key
    rw [decide_eq_false_iff_not]
    intro hall
    obtain ⟨w, hw⟩ := chi_ne 𝔈
    have e := (key w).symm.trans (hall w)
    rcases 𝔈.sign 0 w with h0 | h0 <;> rcases 𝔈.sign 1 w with h1 | h1 <;>
      simp_all <;> norm_num at *
  · rw [hb] at key
    simp only [bitF, ite_true] at key
    rw [decide_eq_true_iff]
    exact key

end Enc

end Lemmata.PolyhedralPPAD.Lookup
