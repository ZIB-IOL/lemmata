module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerWitness
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerRows
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerSensitivity
public import Lemmata.PolyhedralPPAD.Complexity.PaperMembership

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
End-of-Line hardness of `thm:perflower` at the very same rational gap as the
binary core theorem. One builder and one reader handle all three tasks. The
numeric data can be supplied as part of the input, fixed, or chosen by a
polynomial function of the End-of-Line encoding.
-/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutE OutF MinMax

attribute [local irreducible] Asm.QE OutE.build1 Asm.uDecE rows1

/-- All the promises on the target, with the parameters actually written,
a supplied centre, the extended matching and exact gradient evaluation. -/
structure Valid (I : Code) (p : Parameters) (n : ℕ) (M : Matching (Fin n)) : Prop where
  dim : I.1.2.1 = n
  dim_pos : 0 < n
  params : I.2.1 = p
  legal : Legal p
  scale_den : 0 < bv I.2.2.2
  scale_eq : (qval I.2.2 : ℝ) = qval p.1 / (4 * ⌈Real.sqrt n⌉₊)
  rows : ∀ r ∈ inequalities I, 0 < bv r.2.2.2.2
  region : ∀ x, (∀ r ∈ inequalities I, Holds r x) ↔ x ∈ domain I n
  src : SrcOK (sources I) M
  pair : ∀ i : Fin n ⊕ Fin 2, (wires I).getD (addr i) 0 =
    (((ext M).src i).map (fun j => addr j + 1)).getD 0
  supplied : RatW (n + 2) (centre I) ∧ point n (centre I) ∈ domain I n
  promises : Promises (domain I n) M (qval p.1) (qval p.2.1) (qval p.2.2)
  exact_ratio : sensitivity (domain I n) M (qval p.2.1) =
    Real.sqrt (1 + (qval p.2.1 : ℝ) ^ 2 / 4) + qval p.2.1 / 2
  oracle : ∀ xs us, RatW (n + 2) xs → RatW (n + 2) us →
    (evaluate (I, xs, us)).length = n + 2 ∧ ∀ i : Fin n ⊕ Fin 2,
      Represents ((evaluate (I, xs, us)).getD (addr i) wz)
        (grad M (qval p.2.2) (qval p.2.1) (point n xs) (point n us) i)

theorem pack_valid {b : MICode} {p : Parameters} {A : MatchingInstance}
    (h : Agree1 b A) (hn : 0 < A.H.ne) (hp : Legal p) :
    Valid (pack b p) p A.H.ne A.M := by
  have hd : (pack b p).1.2.1 = A.H.ne := h.ne
  have hs : SrcOK (sources (pack b p)) A.M := srcOK1 h
  have hq : 0 < qval (pack b p).2.2 := scale_pos (h.ne.symm ▸ hn) hp.1
  have hD : 0 < qval (pack b p).2.1.1 := hp.1
  refine ⟨hd, hn, rfl, hp, positive_den hq, ?_, inequalities_den hq hD,
    inequalities_iff hq hD, hs, wires_ok hd hs,
    centre_ok h hn hp, ?_, ?_, fun _ _ => evaluate_ok hd hs hp⟩
  · simpa only [pack, Fintype.card_fin] using scale_formula h p
  · rw [domain_eq h]
    exact pack_promises h hn hp
  · rw [domain_eq h]
    exact (sensitivity_exact (matchingPolytope_nonempty A) (qval (scale b.2.1 p.1))
      (D := qval p.1) (by exact_mod_cast hp.1) A.M
      (s := qval p.2.1) (by exact_mod_cast hp.2.1)).1

/-- One simultaneous short answer exists. Soundness requires only one of
the three inequalities and applies regardless of the answer length. -/
def HardAt (E : EndOfLine) (p : Parameters) (c : ℝ) (I : Code)
    (read : List QEnt → List Bool) (N : ℕ) : Prop :=
  (∃ n M, Valid I p n M) ∧ Short I c N ∧ ∀ t xs, Sol I c t xs → EOLSol E (read xs)

def Machines : Prop :=
  FiniteTM build ∧ FiniteTM reader ∧ FiniteTM centre ∧ FiniteTM wires ∧
  FiniteTM inequalities ∧ FiniteTM evaluate

theorem machines : Machines :=
  ⟨poly_build.finiteTM, poly_reader.finiteTM, poly_centre.finiteTM,
    poly_wires.finiteTM, poly_inequalities.finiteTM, poly_evaluate.finiteTM⟩

/-- The parameter codes are part of the input, including their actual bit lengths. -/
def Reduction (ρ : ℝ) : Prop :=
  Machines ∧ (∃ P : Polynomial ℕ, ∀ z, bitSize (build z) ≤ P.eval (bitSize z)) ∧
  ∀ c : ℝ, Cutoff ρ c → ∃ B : Polynomial ℕ, ∀ (E : EndOfLine) (p : Parameters), Legal p →
    let z := (E.encode, p)
    HardAt E p c (build z) (fun xs => reader (z, xs)) (B.eval (bitSize (build z)))

theorem at_core {ρ : ℝ} (h : ∀ E, Class1At E ρ) : Reduction ρ := by
  refine ⟨machines, poly_build.output_size, fun c hc => ?_⟩
  obtain ⟨B,hB⟩ := short_answers hc.1
  refine ⟨B, fun E p hp => ?_⟩
  obtain ⟨πE, πV, -, hb, hd⟩ := h E
  have hn := dim1_pos E πE πV
  refine ⟨⟨_, _, pack_valid hb hn hp⟩, hB hb hn hp, fun t xs hx => ?_⟩
  exact hd _ (sol_decode hb hn hp hc hx).2

/-- Ordinary reductions on End-of-Line encodings, including parameter families
chosen by the source instance. -/
def Family (ρ : ℝ) (f : List Bool → Parameters) : Prop :=
  let make := fun l => build (l, f l)
  let read := fun z : List Bool × List QEnt => reader ((z.1, f z.1), z.2)
  FiniteTM make ∧ FiniteTM read ∧ ∀ c : ℝ, Cutoff ρ c →
    ∃ B : Polynomial ℕ, ∀ E : EndOfLine, HardAt E (f E.encode) c (make E.encode)
      (fun xs => read (E.encode, xs)) (B.eval (bitSize (make E.encode)))

theorem family {ρ : ℝ} (h : Reduction ρ) {f : List Bool → Parameters} (hf : Poly f)
    (hp : ∀ E : EndOfLine, Legal (f E.encode)) : Family ρ f := by
  have hz : Poly (fun l => (l, f l)) := Poly.id.pair hf
  refine ⟨(poly_build.comp hz).finiteTM,
    (poly_reader.comp ((hz.comp fst).pair snd)).finiteTM, fun c hc => ?_⟩
  obtain ⟨B, hB⟩ := h.2.2 c hc
  exact ⟨B, fun E => hB E _ (hp E)⟩

open PaperMembership (binaryRat binaryRat_ok)

/-- Fixed rational parameters use ordinary binary encodings without padding. -/
theorem fixed {ρ : ℝ} (h : Reduction ρ) (D s α : ℚ)
    (hD : 0 < D) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    Family ρ (fun _ => (binaryRat D, binaryRat s, binaryRat α)) := by
  apply family h (const _)
  intro E
  simp only [Legal, (binaryRat_ok D).2, (binaryRat_ok s).2, (binaryRat_ok α).2]
  exact ⟨hD, hs, hs1, hα⟩

end Lemmata.PolyhedralPPAD.Performative.Lower

namespace Lemmata.PolyhedralPPAD.Performative
open Superstring.BitCode OutF PDBin PDDec Lower

/-- Matching hardness (`thm:perflower`). The gap and binary tolerance come
directly from the common core. No loss in the core gap or in the cutoffs. -/
theorem perflower : ∃ (ρ : ℚ) (t : Tol), 0 < ρ ∧ TolOK t ρ ∧
    (∀ E : EndOfLine, Class1At E ρ ∧ ClassBAt E ρ) ∧ Reduction ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ρ, t, hρ, ht, h⟩ := core_binary_complete
  exact ⟨ρ, t, hρ, ht, h, at_core fun E => (h E).1⟩

end Lemmata.PolyhedralPPAD.Performative
