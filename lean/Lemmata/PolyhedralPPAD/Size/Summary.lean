module

public import Lemmata.PolyhedralPPAD.Size.Encoded
public import Lemmata.PolyhedralPPAD.Assembly.SignDec

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:core` with the polynomial size bounds, in one statement per class

* **`core_matching_summary`** (class (1)): one `ρ > 0` and one polynomial `C·sz^d` such that
  for every End-of-Line instance `E` the matching instance `instE E` has at most `C·sz^d`
  edges and vertices, and every point of its polytope with gap at most `ρ` is decoded by the
  explicit sign rule `decEs` to a solution of `E`.
* **`core_full_summary`** (class (2)): the same for `instF E`, with the number of coordinates
  and of sets, the denominator of `ζ`, and the lower bound `c₀/(C·sz^d) ≤ ζ(E)`.

`sz E ≤ |E.encode|` (`sz_le_length`), so the polynomial is also one in the input length.
For the polynomial-time reductions see `Complexity/PDBinCore.lean`.
-/

namespace Lemmata.PolyhedralPPAD.Size

open Asm

/-- **Class (1), summary.** -/
theorem core_matching_summary : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ E : EndOfLine,
    ((instE E).H.ne : ℝ) ≤ C * (sz E : ℝ) ^ d ∧ ((instE E).H.nv : ℝ) ≤ C * (sz E : ℝ) ^ d ∧
    ∀ x : Fin (instE E).H.ne → ℝ, x ∈ (instE E).H.matchingPolytope →
      GapLE (instE E).H.matchingPolytope (instE E).M x ρ → E.IsSolution (decEs E x) := by
  obtain ⟨ρ, hρ, hsound⟩ := eol_reduction_sign
  obtain ⟨C, hC, d, hd⟩ := PolyB.add poly_nE poly_nvE
  refine ⟨ρ, hρ, C, hC, d, fun E => ⟨?_, ?_, fun x hx hg => hsound E x hx hg⟩⟩
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hd E)
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hd E)

/-- **Class (2), summary.** -/
theorem core_full_summary : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ E : EndOfLine,
    ((instF E).n : ℝ) ≤ C * (sz E : ℝ) ^ d ∧ ((instF E).sets.length : ℝ) ≤ C * (sz E : ℝ) ^ d ∧
    ((zetaE E).den : ℝ) ≤ C * (sz E : ℝ) ^ d ∧ (c0 : ℝ) / (C * (sz E : ℝ) ^ d) ≤ zetaE E ∧
    ∀ x : Fin (instF E).n → ℝ, x ∈ (instF E).polytope →
      GapLE (instF E).polytope (instF E).M x ρ → E.IsSolution (decFs E x) := by
  obtain ⟨ρ, hρ, hsound⟩ := eol_reduction_full_sign
  have h := PolyB.add (PolyB.add (PolyB.add poly_nF poly_setsF) poly_zeta_den) poly_Dz
  obtain ⟨C₀, hC₀, d, hd⟩ := h
  set C := C₀ + 1
  have hC : 0 < C := by positivity
  have hle : ∀ E : EndOfLine, C₀ * (sz E : ℝ) ^ d ≤ C * (sz E : ℝ) ^ d := fun E => by
    have := pow_nonneg (Nat.cast_nonneg (sz E) : (0 : ℝ) ≤ sz E) d
    nlinarith
  refine ⟨ρ, hρ, C, hC, d, fun E => ?_⟩
  have hE := (hd E).trans (hle E)
  have a1 : (0 : ℝ) ≤ (instF E).n := Nat.cast_nonneg _
  have a2 : (0 : ℝ) ≤ (instF E).sets.length := Nat.cast_nonneg _
  have a3 : (0 : ℝ) ≤ (zetaE E).den := Nat.cast_nonneg _
  have a4 : (0 : ℝ) ≤ Dz E := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, by linarith, ?_, fun x hx hg => hsound E x hx hg⟩
  have hD : (0 : ℝ) < Dz E := by exact_mod_cast Dz_pos E
  have hDle : (Dz E : ℝ) ≤ C * (sz E : ℝ) ^ d := by linarith
  have h0 : (0 : ℝ) ≤ c0 := by exact_mod_cast c0_pos.le
  rw [zetaE_eq]; push_cast
  exact div_le_div_of_nonneg_left h0 hD hDle

end Lemmata.PolyhedralPPAD.Size
