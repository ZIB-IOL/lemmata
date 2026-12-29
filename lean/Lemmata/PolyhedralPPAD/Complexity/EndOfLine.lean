module

public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.FinRange

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Boolean circuits and End-of-Line

Provenance: adapted from `lean/OAI/Computability/GeneralizedCircuits/Mesh.lean` of the
OpenAI mathematics repository (revision `3344da599`, Apache License 2.0). Copied:
`BitString`, `encodeNat`, `encodeList`, `BooleanGate`, `BooleanCircuit`,
`BooleanCircuit.wireValue/eval/encode`, `EndOfLine`, `EndOfLine.IsSolution`,
`EndOfLine.encode/length`, `exists_other_endpoint`, `EndOfLine.exists_solution`.
Modifications: Lean module header, public imports, explicit elaboration options and
namespace `Lemmata.PolyhedralPPAD`; the generalized-circuit part and the
statement `QuasilinearPCPStatement` (an unproved goal proposition) were *not* copied, and
nothing in this development refers to a PCP for PPAD.

The convention coincides with the manuscript (Section 2, paragraph "End-of-Line"):
circuits `S, P_c : {0,1}^b → {0,1}^b` with `P_c(0) = 0 ≠ S(0)` and `P_c(S(0)) = 0`; a
solution is `x ≠ 0` with `P_c(S(x)) ≠ x` or `S(P_c(x)) ≠ x`.

`EndOfLine.exists_solution` is an existence statement only. It is never used to produce
the output of a reduction: every decoder in this development is an explicit function of the
target answer.
-/

namespace Lemmata.PolyhedralPPAD

abbrev BitString := List Bool

def encodeNat (n : ℕ) : BitString :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

def encodeList {α : Type*} (f : α → BitString) (l : List α) : BitString :=
  encodeNat l.length ++ l.flatMap f

/-- Gates of fan-in at most two. -/
inductive BooleanGate (V : Type)
  | and : V → V → BooleanGate V
  | or : V → V → BooleanGate V
  | not : V → BooleanGate V
  deriving DecidableEq

def BooleanGate.eval {V : Type} (v : V → Bool) : BooleanGate V → Bool
  | .and a b => v a && v b
  | .or a b => v a || v b
  | .not a => !v a

def BooleanGate.encode {n : ℕ} : BooleanGate (Fin n) → BitString
  | .and a b => [false, false] ++ encodeNat a.val ++ encodeNat b.val
  | .or a b => [false, true] ++ encodeNat a.val ++ encodeNat b.val
  | .not a => [true, false] ++ encodeNat a.val

/-- A Boolean circuit with `n` inputs and `n` outputs; gate `i` reads wires `< n + i`. -/
structure BooleanCircuit (n : ℕ) where
  gateCount : ℕ
  gate : (i : Fin gateCount) → BooleanGate (Fin (n + i.val))
  output : Fin n → Fin (n + gateCount)

def BooleanCircuit.wireValue {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool)
    (k : ℕ) : Bool :=
  if hi : k < n then x ⟨k, hi⟩
  else if hg : k - n < C.gateCount then
    (C.gate ⟨k - n, hg⟩).eval (fun i => C.wireValue x i.val)
  else false
termination_by k
decreasing_by
  have hi := i.isLt
  simp only at hi
  omega

def BooleanCircuit.eval {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool) :
    Fin n → Bool :=
  fun i => C.wireValue x (C.output i).val

def BooleanCircuit.encode {n : ℕ} (C : BooleanCircuit n) : BitString :=
  encodeNat n ++ encodeList encodeNat (List.range n) ++
    encodeList (fun i : Fin C.gateCount =>
      encodeNat (n + i.val) ++ (C.gate i).encode) (List.finRange C.gateCount) ++
    encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n)

/-- An End-of-Line instance. -/
structure EndOfLine where
  n : ℕ
  n_pos : 0 < n
  S : BooleanCircuit n
  P : BooleanCircuit n
  pred_zero : P.eval (fun _ => false) = (fun _ => false)
  succ_zero : S.eval (fun _ => false) ≠ (fun _ => false)
  pred_succ_zero : P.eval (S.eval (fun _ => false)) = (fun _ => false)

def EndOfLine.IsSolution (I : EndOfLine) (v : Fin I.n → Bool) : Prop :=
  v ≠ (fun _ => false) ∧
    (I.P.eval (I.S.eval v) ≠ v ∨ I.S.eval (I.P.eval v) ≠ v)

instance (I : EndOfLine) (v : Fin I.n → Bool) : Decidable (I.IsSolution v) := by
  unfold EndOfLine.IsSolution; infer_instance

def EndOfLine.encode (I : EndOfLine) : BitString := I.S.encode ++ I.P.encode

def EndOfLine.length (I : EndOfLine) : ℕ := I.encode.length

theorem exists_other_endpoint {α : Type*} [Finite α] (S P : α → α) (z : α)
    (hP : P z = z) (hS : S z ≠ z) (hPS : P (S z) = z) :
    ∃ v, v ≠ z ∧ P (S v) ≠ v := by
  classical
  by_contra h
  have hinv : Function.LeftInverse P S := by
    intro v
    by_cases hv : v = z
    · simpa [hv] using hPS
    · by_contra hne
      exact h ⟨v, hv, hne⟩
  obtain ⟨v, hv⟩ := (Finite.surjective_of_injective hinv.injective) z
  have hvz : v = z := by
    calc
      v = P (S v) := (hinv v).symm
      _ = z := by rw [hv, hP]
  exact hS (hvz ▸ hv)

/-- Totality of End-of-Line (existence only). -/
theorem EndOfLine.exists_solution (I : EndOfLine) : ∃ v, I.IsSolution v := by
  obtain ⟨v, hv, hps⟩ := exists_other_endpoint I.S.eval I.P.eval (fun _ => false)
    I.pred_zero I.succ_zero I.pred_succ_zero
  exact ⟨v, hv, Or.inl hps⟩

end Lemmata.PolyhedralPPAD
