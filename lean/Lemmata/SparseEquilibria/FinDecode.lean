module

public import Lemmata.SparseEquilibria.FinReplace

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Decoding the strings of `thm:finite`: the points `X, Y`

"For a row string choose at every prefix a point of `S` whose letter law is the conditional law
of the next letter, and let `X ∈ S` be the average of these `λ` points; thus `Z₀ = p(X)` is the
average of the conditional letter laws."

* `tval_sum`, **`satAll_avg`**: the row system is closed under averages of `λ > 0` points;
* `LetterMap.map_avg`: an affine letter map commutes with such averages;
* **`decode_pt`** (generic): for a legal nonnegative law `r` on strings and a string `s` with
  `r s > 0`, `Z₀ r s = p(X)` for a point `X` of the row system;
* `finX hn r s`: the decoded point (the strict point when no such point exists);
  **`finX_mem`** (`finX ∈ S` always), **`Z0_finX`** (`Z₀ r s = p(finX r s)` for a legal law and
  `r s > 0`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

section Generic
variable {V : Type*} {lam : ℕ}

lemma tval_sum (l : List (V × ℝ)) (z : Fin lam → V → ℝ) :
    tval l (∑ k, z k) = ∑ k, tval l (z k) := by
  have := map_sum (tvalL l) z univ
  simp only [tvalL_apply] at this
  exact this

/-- **The row system is closed under averages.** -/
theorem satAll_avg {rs : List (SRow V)} (hl : 0 < lam) {z : Fin lam → V → ℝ}
    (hz : ∀ k, SatAll rs (z k)) : SatAll rs ((lam : ℝ)⁻¹ • ∑ k, z k) := by
  intro r hr
  have hL : (0 : ℝ) < lam := by exact_mod_cast hl
  have e : tval r.terms ((lam : ℝ)⁻¹ • ∑ k, z k) = (lam : ℝ)⁻¹ * ∑ k, tval r.terms (z k) := by
    rw [tval_smul, tval_sum]
  unfold SRow.Sat
  rw [e]
  by_cases he : r.eq = true
  · have hk : ∀ k, tval r.terms (z k) = r.rhs := fun k => by
      have := hz k r hr; unfold SRow.Sat at this; simpa [he] using this
    simp only [he, ite_true, hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hk : ∀ k, tval r.terms (z k) ≤ r.rhs := fun k => by
      have := hz k r hr; unfold SRow.Sat at this; simpa [he] using this
    simp only [he, Bool.false_eq_true, ite_false]
    have : ∑ k, tval r.terms (z k) ≤ ∑ _k : Fin lam, r.rhs := sum_le_sum fun k _ => hk k
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [inv_mul_le_iff₀ hL]; linarith

variable {rs : List (SRow V)} {Λ : Type*} [Fintype Λ]

/-- An affine letter map commutes with averages of `λ > 0` points. -/
lemma LetterMap.map_avg (P : LetterMap rs Λ) (hl : 0 < lam) (z : Fin lam → V → ℝ) :
    P.p ((lam : ℝ)⁻¹ • ∑ k, z k) = (lam : ℝ)⁻¹ • ∑ k, P.p (z k) := by
  have hL : (lam : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hd : ∀ x, P.p x = P.p.linear x + P.p 0 := fun x => by
    have := P.p.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this, sub_add_cancel]
  rw [hd, map_smul, map_sum]
  simp_rw [hd (z _)]
  rw [sum_add_distrib, smul_add, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hL, one_smul]

/-- **The decoded point** (generic): for a legal nonnegative law `r` on strings and a string `s`
with `r s > 0`, the average `Z₀ r s` of the conditional letter laws is `p(X)` for a point `X` of
the row system. -/
theorem decode_pt (P : LetterMap rs Λ) (hnn : ∀ z, SatAll rs z → ∀ l, 0 ≤ P.p z l)
    (hl : 0 < lam) {r : Str Λ lam → ℝ} (hL : StrLegal P.sliceE lam r) (h0 : ∀ s, 0 ≤ r s)
    {s : Str Λ lam} (hs : 0 < r s) : ∃ X, SatAll rs X ∧ Z0 r s = P.p X := by
  have hp : ∀ k, 0 < prefP r k s := fun k => by
    rw [← cmass_spre]; exact hs.trans_le (le_cmass h0 s)
  choose z hz e using fun k => next_letter P hnn hL h0 k s (hp k)
  refine ⟨(lam : ℝ)⁻¹ • ∑ k, z k, satAll_avg hl hz, ?_⟩
  rw [P.map_avg hl]
  funext l
  unfold Z0
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, e, condL_eq]
  rw [div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun k _ => by rw [div_eq_inv_mul]

end Generic

/-! ### The decoded points for `thm:finite` -/

variable {A : FullInstance} {H lam : ℕ}

/-- **The decoded point** of a string `s` under a law `r`: a point `X ∈ S` with `Z₀ r s = p(X)`
when one exists, else the strict point. -/
def finX (hn : 0 < A.n) (r : FStr A H lam → ℝ) (s : FStr A H lam) : FVar A H ⊕ FVar A H → ℝ :=
  if h : ∃ X, SatAll (finRows A H) X ∧ Z0 r s = (finLetter A H).p X then h.choose
  else finStrict hn

/-- **`finX ∈ S`.** -/
theorem finX_mem (hn : 0 < A.n) (r : FStr A H lam → ℝ) (s : FStr A H lam) :
    SatAll (finRows A H) (finX hn r s) := by
  unfold finX
  split_ifs with h
  · exact h.choose_spec.1
  · exact finStrict_mem hn

/-- **`Z₀ = p(X)`** for a legal law and a string of positive probability. -/
theorem Z0_finX (hn : 0 < A.n) (hl : 0 < lam) {r : FStr A H lam → ℝ} (hr : IsLaw r)
    (hL : r ∈ finLegal A H lam) {s : FStr A H lam} (hs : 0 < r s) :
    Z0 r s = (finLetter A H).p (finX hn r s) := by
  have h := decode_pt (finLetter A H) (finLetter_nonneg hn) hl hL hr.1 hs
  unfold finX
  split_ifs with h'
  · exact h'.choose_spec.2
  · exact absurd h h'

end Lemmata.SparseEquilibria.Exchange
