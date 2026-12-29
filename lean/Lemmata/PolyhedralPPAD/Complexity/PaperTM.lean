module

public import Lemmata.PolyhedralPPAD.Complexity.FiniteTM
public import Lemmata.PolyhedralPPAD.Complexity.PaperMembership
public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncMain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Finite-alphabet TM2 versions of the paper endpoints. The witnesses are
extracted inside each existential so the machine, gap, game, decoder and
correctness statement refer to the same functions and parameter choices.
-/

namespace Lemmata.PolyhedralPPAD.PaperTM
open Superstring.BitCode Complexity Asm

section Core
open PDDec PDData PDBin

theorem core :
    FiniteTM (make toPD1 genCol) ∧ FiniteTM (readSol toPD1) ∧ Member1 genCol ∧
    FiniteTM makeB ∧ FiniteTM readB ∧ MemberB ∧
    FiniteTM OutE.build1 ∧ FiniteTM hardB ∧ FiniteTM Asm.uDecE ∧ FiniteTM Asm.uDecF ∧
    ∃ (ρ : ℚ) (t : Tol), 0 < ρ ∧ TolOK t ρ ∧
      ∀ E : EndOfLine, OutF.Class1At E ρ ∧ ClassBAt E ρ := by
  obtain ⟨b₁,d₁,m₁,b₂,d₂,m₂,h₁,h₂,u₁,u₂,tail⟩ := core_binary_complete
  exact ⟨b₁.finiteTM,d₁.finiteTM,m₁,b₂.finiteTM,d₂.finiteTM,m₂,
    h₁.finiteTM,h₂.finiteTM,u₁.finiteTM,u₂.finiteTM,tail⟩

end Core

section GeneralVI
open PaperMembership

theorem membership :
    FiniteTM viBuild ∧ FiniteTM viRead ∧
    ∀ {n m k : ℕ} (L : Matrix (Fin m) (Fin (n+1)) ℚ) (K : Matrix (Fin k) (Fin (n+1)) ℚ)
      (M : Matrix (Fin n) (Fin n) ℚ) (ρ : ℚ), 0 < ρ →
      (region L K).Nonempty → region L K ⊆ cube (Fin n) →
      (∃ q, Agree q L K M ρ) ∧
      ∀ q, Agree q L K M ρ → Solved (viBuild q) (fun w => viRead (q,w)) (region L K) M ρ := by
  obtain ⟨b,d,h⟩ := prop_membership
  exact ⟨b.finiteTM,d.finiteTM,h⟩

end GeneralVI

section Coupled
open MinMax

theorem minmax : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧
    FiniteTM (mmE1 (ρ / 128)) ∧ FiniteTM (mmB1 (ρ / 128)) ∧ FiniteTM (mmG1 (ρ / 128)) ∧
    FiniteTM (mmE2 (ρ / 128)) ∧ FiniteTM (mmB2 (ρ / 128)) ∧ FiniteTM (mmG2 (ρ / 128)) ∧
    FiniteTM uDecE ∧ FiniteTM uDecF ∧ FiniteTM bDecE ∧ FiniteTM bDecF ∧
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
  obtain ⟨ρ,hρ,h₁,b₁,b₂,b₃,b₄,b₅,b₆,d₁,d₂,d₃,d₄,h⟩ := minmax_main
  exact ⟨ρ,hρ,h₁,b₁.finiteTM,b₂.finiteTM,b₃.finiteTM,b₄.finiteTM,b₅.finiteTM,b₆.finiteTM,
    d₁.finiteTM,d₂.finiteTM,d₃.finiteTM,d₄.finiteTM,h⟩

end Coupled

end Lemmata.PolyhedralPPAD.PaperTM
