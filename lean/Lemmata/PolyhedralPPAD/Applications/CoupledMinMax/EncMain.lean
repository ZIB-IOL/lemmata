module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncSize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: `thm:minmax` and `thm:bounded` at one common hard gap

Manuscript: `thm:minmax`, `thm:bounded` and the nonvacuity remark after `thm:minmax`.

`minmax_encoded` and `minmax_general` each assert `∃ ρ`; two separate existentials need not
give the same gap. **`minmax_main`** fixes **one** rational `ρ ∈ (0, 1]` (from
`minmax_core_sound`, built on `core_binary_complete`), sets `a = ρ/128`, `C_* = 1/(2a)`, and
proves for this single `a`, for both core classes and all six encoded families (`thm:minmax`
example, `thm:minmax` for all allowed rational `γ, δ`, `thm:bounded`):

* `Poly` builders and decoders;
* for every End-of-Line instance `E` (and all `γ > 0`, `0 < δ ≤ 2aq`): positive dimension, the
  promises `MMInst.Promises` with the instance's own rational parameters, `Gδ = C_* ε`,
  soundness (every solution with rational witnesses decodes to a solution of `E`), and a
  solution with rational witnesses of bit size `≤ P(source size)`, one polynomial `P`
  (`HardAt`);
* the parameter values of the manuscript (`ParamsE`: `ε = 4a²`, `δ = a`, `G = 2`, `L = 2`,
  `B = d/(2q)`; `ParamsB`: `ε = 2a²`, `δ = a`, `G = 1`, `L = 2`, `B = 1`; `ParamsG`:
  `ε = 4aγqδ`, `G = 2γq`, `L = 2γ`, `B = γd/2`, the instance's `δ`).

The further promises of `minmax_promises` (concavity in `y` and squared diameter `≤ 2` for
`thm:bounded`; a strict point for class (2)) hold for every `0 < a ≤ 1`, so `minmax_promises` applied
to `ρ/128` (`ρ ≤ 1`) gives them at the gap of `minmax_main`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval)
open Superstring.BitCode
open Asm OutF OutE PDBin

/-- **One hard encoded instance** at band width `a`: positive dimension, the promises,
`Gδ = ε/(2a)`, soundness through the decoder `dec` into the solutions `Sol` of the source, and a
solution with rational witnesses of bit size `≤ N`. -/
def HardAt (a : ℚ) (I : MMInst) (Sol : List Bool → Prop) (dec : List QEnt → List Bool)
    (N : ℕ) : Prop :=
  0 < I.1 ∧ I.Promises I.1 ∧ (I.lipG : ℝ) * I.del = 1 / (2 * (a : ℝ)) * I.eps ∧
    (∀ xs ys : List QEnt, I.Sol I.1 (ptOf xs I.1) (ptOf ys I.1) → Sol (dec xs)) ∧ HasSolW I N

/-- The `thm:minmax` example parameters. -/
def ParamsE (I : MMInst) (a : ℚ) : Prop :=
  I.eps = 4 * a ^ 2 ∧ I.del = a ∧ I.lipG = 2 ∧ I.smL = 2 ∧
    (I.bndB : ℝ) = I.1 / (2 * ⌈Real.sqrt I.1⌉₊)

/-- The `thm:bounded` parameters. -/
def ParamsB (I : MMInst) (a : ℚ) : Prop :=
  I.eps = 2 * a ^ 2 ∧ I.del = a ∧ I.lipG = 1 ∧ I.smL = 2 ∧ I.bndB = 1

/-- The `thm:minmax` parameters for given `γ`, `δ`. -/
def ParamsG (I : MMInst) (a : ℚ) (γ δ : QEnt) : Prop :=
  (I.eps : ℝ) = 4 * a * qval γ * ⌈Real.sqrt I.1⌉₊ * qval δ ∧ I.del = qval δ ∧
    (I.lipG : ℝ) = 2 * qval γ * ⌈Real.sqrt I.1⌉₊ ∧ (I.smL : ℝ) = 2 * qval γ ∧
    (I.bndB : ℝ) = qval γ * (I.1 / 2)

lemma mmE_params (a : ℚ) (d : ℕ) (src : List ℕ) (R : List PRowE) : ParamsE (mmE a d src R) a := by
  refine ⟨by simp [mmE, MMInst.eps], by simp [mmE, MMInst.del], by simp [mmE, MMInst.lipG],
    by simp [mmE, MMInst.smL], ?_⟩
  simp only [MMInst.bndB, mmE, bndE, qval, bv_bitsL_self, Complexity.bv_mulB, bv_qbOf,
    Bool.false_eq_true, ite_false]
  simp [Complexity.bv]

lemma mmB_params (a : ℚ) (d : ℕ) (src : List ℕ) (R : List PRowE) : ParamsB (mmB a d src R) a := by
  refine ⟨by simp [mmB, MMInst.eps], by simp [mmB, MMInst.del], by simp [mmB, MMInst.lipG],
    by simp [mmB, MMInst.smL], by simp [mmB, MMInst.bndB]⟩

lemma mmG_params (a : ℚ) (γ δ : QEnt) (d : ℕ) (src : List ℕ) (R : List PRowE) :
    ParamsG (mmG a γ δ d src R) a γ δ :=
  ⟨mmG_eps a γ δ, mmG_del a γ δ, mmG_lipG a γ δ, mmG_smL a γ δ, mmG_bndB a γ δ⟩

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **`thm:minmax` and `thm:bounded`, encoded, both core classes, at one common gap.** There is
one rational `ρ ∈ (0, 1]` such that, with `a = ρ/128`: the six builders and the four decoders
are `Poly`, and there is one polynomial `P` such that for every End-of-Line instance `E`, each
encoded instance (example, bounded, and general for all rational `γ > 0`, `0 < δ ≤ 2aq`) is
`HardAt a` (dimension, promises, `Gδ = ε/(2a)`, soundness, a solution with rational witnesses of
bit size `≤ P(s)`, `s` the source size) with the manuscript's parameter values. -/
theorem minmax_main : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧
    Poly (mmE1 (ρ / 128)) ∧ Poly (mmB1 (ρ / 128)) ∧ Poly (mmG1 (ρ / 128)) ∧
    Poly (mmE2 (ρ / 128)) ∧ Poly (mmB2 (ρ / 128)) ∧ Poly (mmG2 (ρ / 128)) ∧
    Poly uDecE ∧ Poly uDecF ∧ Poly bDecE ∧ Poly bDecF ∧
    ∃ P : Polynomial ℕ, ∀ E : EndOfLine,
      ((HardAt (ρ / 128) (mmE1 (ρ / 128) E.encode) (EOLSol E) (fun xs => uDecE (E.encode, xs))
          (P.eval (bitSize E.encode)) ∧ ParamsE (mmE1 (ρ / 128) E.encode) (ρ / 128)) ∧
        (HardAt (ρ / 128) (mmB1 (ρ / 128) E.encode) (EOLSol E) (fun xs => bDecE (E.encode, xs))
          (P.eval (bitSize E.encode)) ∧ ParamsB (mmB1 (ρ / 128) E.encode) (ρ / 128)) ∧
        (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
          (qval δ : ℝ) ≤ 2 * ((ρ / 128 : ℚ) : ℝ) *
            ⌈Real.sqrt (mmG1 (ρ / 128) (E.encode, γ, δ)).1⌉₊ →
          HardAt (ρ / 128) (mmG1 (ρ / 128) (E.encode, γ, δ)) (EOLSol E)
            (fun xs => uDecE (E.encode, xs)) (P.eval (bitSize (E.encode, γ, δ))) ∧
          ParamsG (mmG1 (ρ / 128) (E.encode, γ, δ)) (ρ / 128) γ δ)) ∧
      ((HardAt (ρ / 128) (mmE2 (ρ / 128) E.encode) (EOLSol E) (fun xs => uDecF (E.encode, xs))
          (P.eval (bitSize E.encode)) ∧ ParamsE (mmE2 (ρ / 128) E.encode) (ρ / 128)) ∧
        (HardAt (ρ / 128) (mmB2 (ρ / 128) E.encode) (EOLSol E) (fun xs => bDecF (E.encode, xs))
          (P.eval (bitSize E.encode)) ∧ ParamsB (mmB2 (ρ / 128) E.encode) (ρ / 128)) ∧
        (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
          (qval δ : ℝ) ≤ 2 * ((ρ / 128 : ℚ) : ℝ) *
            ⌈Real.sqrt (mmG2 (ρ / 128) (E.encode, γ, δ)).1⌉₊ →
          HardAt (ρ / 128) (mmG2 (ρ / 128) (E.encode, γ, δ)) (EOLSol E)
            (fun xs => uDecF (E.encode, xs)) (P.eval (bitSize (E.encode, γ, δ))) ∧
          ParamsG (mmG2 (ρ / 128) (E.encode, γ, δ)) (ρ / 128) γ δ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hE, hF, -⟩ := core_binary_complete
  obtain ⟨ρ, hρ, hρ1, h⟩ := minmax_core_sound
  have ha : (0 : ℚ) < ρ / 128 := by positivity
  have ha1 : ρ / 128 ≤ 1 := by linarith
  obtain ⟨P, hP⟩ := minmax_witness_size ha
  refine ⟨ρ, hρ, hρ1, poly_mmE1 _, poly_mmB1 _, poly_mmG1 _, poly_mmE2 _, poly_mmB2 _,
    poly_mmG2 _, hE, hF, poly_bDecE, poly_bDecF, P, fun E => ?_⟩
  obtain ⟨⟨πE, πV, -, ha1', hs1, hb1⟩, ⟨-, ha2, hs2, hb2⟩⟩ := h E
  obtain ⟨⟨wE1, wB1, wG1⟩, ⟨wE2, wB2, wG2⟩⟩ := hP E
  obtain ⟨⟨pE1, pB1, pG1⟩, ⟨pE2, pB2, pG2⟩⟩ := minmax_promises ha ha1 E
  have hn1 := dim1_pos E πE πV
  have hn2 := dim2_pos E
  have e1 : ∀ l : List Bool, l = E.encode →
      (mmE1 (ρ / 128) l).1 = ((instE E).perm πE πV).H.ne := fun l hl => hl ▸ ha1'.ne
  have e1' : (mmB1 (ρ / 128) E.encode).1 = ((instE E).perm πE πV).H.ne := ha1'.ne
  have e1'' : ∀ γ δ, (mmG1 (ρ / 128) (E.encode, γ, δ)).1 = ((instE E).perm πE πV).H.ne :=
    fun _ _ => ha1'.ne
  have e2 : (mmE2 (ρ / 128) E.encode).1 = (outF E).n := ha2.n
  have e2' : (mmB2 (ρ / 128) E.encode).1 = (outF E).n := ha2.n
  have e2'' : ∀ γ δ, (mmG2 (ρ / 128) (E.encode, γ, δ)).1 = (outF E).n := fun _ _ => ha2.n
  refine ⟨⟨⟨⟨e1 _ rfl ▸ hn1, pE1.1, pE1.2,
      fun xs ys hsol => enc1E_sound ha1' hn1 hρ hs1 xs ys hsol, wE1⟩, mmE_params _ _ _ _⟩,
    ⟨⟨e1' ▸ hn1, pB1.1, pB1.2.1, fun xs ys hsol => enc1B_sound ha1' hn1 hb1 xs ys hsol, wB1⟩,
      mmB_params _ _ _ _⟩,
    fun γ δ hγ hδ hδq => ?_⟩,
    ⟨⟨⟨e2 ▸ hn2, pE2.1, pE2.2.1,
      fun xs ys hsol => enc2E_sound ha2 hn2 hρ hs2 xs ys hsol, wE2⟩, mmE_params _ _ _ _⟩,
    ⟨⟨e2' ▸ hn2, pB2.1, pB2.2.1, fun xs ys hsol => enc2B_sound ha2 hn2 hb2 xs ys hsol, wB2⟩,
      mmB_params _ _ _ _⟩,
    fun γ δ hγ hδ hδq => ?_⟩⟩
  · obtain ⟨q1, q2⟩ := pG1 γ δ hγ hδ hδq
    have hδq' : (qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) *
        ⌈Real.sqrt (mmG1 (ρ / 128) (E.encode, γ, δ)).1⌉₊ := by push_cast at hδq; exact hδq
    exact ⟨⟨e1'' γ δ ▸ hn1, q1, q2, fun xs ys hsol => enc1G_sound ha1' hs1 hγ hδ hδq' xs ys hsol,
      wG1 γ δ hγ hδ hδq⟩, mmG_params _ _ _ _ _ _⟩
  · obtain ⟨q1, q2, -⟩ := pG2 γ δ hγ hδ hδq
    have hδq' : (qval δ : ℝ) ≤ 2 * ((ρ : ℝ) / 128) *
        ⌈Real.sqrt (mmG2 (ρ / 128) (E.encode, γ, δ)).1⌉₊ := by push_cast at hδq; exact hδq
    exact ⟨⟨e2'' γ δ ▸ hn2, q1, q2, fun xs ys hsol => enc2G_sound ha2 hs2 hγ hδ hδq' xs ys hsol,
      wG2 γ δ hγ hδ hδq⟩, mmG_params _ _ _ _ _ _⟩

end Lemmata.PolyhedralPPAD.MinMax
