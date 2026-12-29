module

public import Lemmata.PolyhedralPPAD.Assembly.MainR
public import Lemmata.PolyhedralPPAD.Lookup.SignDec

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Both reductions with the explicit sign decoder

`decE`, `decF` call `Field.dec`, which selects a label by choice.
Here the decoders are replaced by explicit local rules: register bit `j` is
`bitDec c (reg j)`, a comparison of the signs of the `|V| = |F|` output variables at the site
of bit `j` with the sign row `χ(1, ·)`. In total the decoders read `n·|F|` coordinates.

* `dec_some`: `Field.dec` returns `v` only for code words within `1/4`.
* `signReg_eq`: then the sign rule returns exactly the register of `v`.
* **`eol_reduction_sign`**, **`eol_reduction_full_sign`**: the two soundness theorems with
  `decEs`, `decFs` in place of `decE`, `decF`.
-/

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Compiler
open _root_.Lemmata.PolyhedralPPAD.Field

lemma _root_.Lemmata.PolyhedralPPAD.Field.dec_some {m : ℕ} {G : Graph} {C : Code G m} {o : LkOut m}
    {v : G.Lb} (h : Field.dec C o = some v) : ∀ i, |o.cb i - C.c v i| ≤ 1 / 4 := by
  unfold Field.dec at h
  split_ifs at h with hh
  · cases h; exact Classical.choose_spec hh

variable (E : EndOfLine)

/-- The bit of register position `j`. -/
def reg (j : Fin E.n) : Bits (graph E) := Sum.inr (Sum.inl j)

/-- **The sign rule** for the register, applied to an array `c`. -/
noncomputable def signReg (c : Fin (encE E).m → ℝ) : Fin E.n → Bool :=
  fun j => (encE E).bitDec c (reg E j)

theorem signReg_eq {o : LkOut (encE E).m} {v : (LocalGraph.toGraph (recip E)).Lb}
    (h : Field.dec ((encE E).toCode (recip E)) o = some v) : signReg E o.cb = decode E v.1 := by
  funext j
  have hc := Field.dec_some h
  exact (encE E).bitDec_eq hc (reg E j)

/-- The explicit decoder for class (1). -/
noncomputable def decEs (x : Fin (instE E).H.ne → ℝ) : Fin E.n → Bool :=
  signReg E (Ob ((QE E).decode x ∘ Sum.inl) false).cb

/-- The explicit decoder for class (2). -/
noncomputable def decFs (x : Fin (instF E).n → ℝ) : Fin E.n → Bool :=
  signReg E (Ov ((QE E).decodeZ (hζ := zetaE_ok E) x ∘ Sum.inl) false).cb

/-- **Class (1) with the explicit sign decoder.** -/
theorem eol_reduction_sign : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (x : Fin (instE E).H.ne → ℝ),
    x ∈ (instE E).H.matchingPolytope → GapLE (instE E).H.matchingPolytope (instE E).M x ρ →
    E.IsSolution (decEs E x) := by
  refine ⟨rho, rho_pos, fun E x hx hgap => ?_⟩
  obtain ⟨hs, hg⟩ := (QE E).sound hx hgap
  obtain ⟨v, hv, hend⟩ := quad_sound (encE E) (recip E) hs hg
  have hsol := lem_graph E v hend
  rw [← signReg_eq E hv] at hsol
  exact hsol

/-- **Class (2) with the explicit sign decoder.** -/
theorem eol_reduction_full_sign : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (E : EndOfLine) (x : Fin (instF E).n → ℝ),
    x ∈ (instF E).polytope → GapLE (instF E).polytope (instF E).M x ρ →
    E.IsSolution (decFs E x) := by
  refine ⟨rhoF, rhoF_pos, fun E x hx hgap => ?_⟩
  obtain ⟨v, hv, hend⟩ := quad_soundR (encE E) (recip E) (ζ := zetaE E) (hζ := zetaE_ok E)
    (x := x) hx hgap (zeta_h1 E) (zeta_h2 E)
  have hsol := lem_graph E v hend
  rw [← signReg_eq E hv] at hsol
  exact hsol

end Lemmata.PolyhedralPPAD.Asm
