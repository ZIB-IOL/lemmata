module

public import Lemmata.PolyhedralPPAD.Logical.Program

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Directions as rational linear forms

Manuscript: Section 8, "Include a pinned variable `p₀ = 1` and write every direction as
`D_i = ∑_j c_ij p_j`, absorbing constants into `p₀`."

`LF X = (X → ℚ) × ℚ` is a rational affine form `a ↦ ∑ₓ c(x)·a(x) + k`. `Aff.lin` writes an
affine map of a clip program, applied to slots that are themselves affine forms, as an affine
form (`Aff.lin_val`). `Prog.Llin`, `Prog.outLin` do this for the inputs of free slots and for
the outputs.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lemmata.PolyhedralPPAD.Logical

/-- Rational affine forms on `X`. -/
abbrev LF (X : Type) : Type := (X → ℚ) × ℚ

namespace LF

variable {X : Type} [Fintype X]

/-- The value of a form. -/
noncomputable def val (f : LF X) (a : X → ℝ) : ℝ := ∑ x, (f.1 x : ℝ) * a x + f.2

lemma val_add (f g : LF X) (a : X → ℝ) : (f + g).val a = f.val a + g.val a := by
  simp only [val, Prod.fst_add, Prod.snd_add, Pi.add_apply, Rat.cast_add, add_mul,
    sum_add_distrib]
  ring

lemma val_smul (q : ℚ) (f : LF X) (a : X → ℝ) : (q • f).val a = q * f.val a := by
  simp only [val, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
    mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by ring

lemma val_zero (a : X → ℝ) : (0 : LF X).val a = 0 := by simp [val]

lemma val_sum {ι : Type} (s : Finset ι) (f : ι → LF X) (a : X → ℝ) :
    (∑ i ∈ s, f i).val a = ∑ i ∈ s, (f i).val a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, val_add, ih]

lemma val_sub (f g : LF X) (a : X → ℝ) : (f - g).val a = f.val a - g.val a := by
  rw [sub_eq_add_neg, val_add, show -g = (-1 : ℚ) • g by simp, val_smul]; push_cast; ring

/-- A constant. -/
def cst (k : ℚ) : LF X := (0, k)

lemma val_cst (k : ℚ) (a : X → ℝ) : (cst k : LF X).val a = k := by simp [cst, val]

/-- `c · a(x) + k`. -/
def atom [DecidableEq X] (x : X) (c k : ℚ) : LF X := (fun y => if y = x then c else 0, k)

lemma val_atom [DecidableEq X] (x : X) (c k : ℚ) (a : X → ℝ) :
    (atom x c k).val a = c * a x + k := by
  simp only [val, atom]
  rw [sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

end LF

variable {X : Type} [Fintype X] {m : ℕ}

/-- An affine map of a clip program, on slots and scalars given by forms. -/
noncomputable def _root_.Lemmata.PolyhedralPPAD.Logical.Aff.lin {N nSc : ℕ} (A : Aff m N nSc)
    (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X) (i : Fin m) : LF X :=
  ∑ s, A.pt s • S s i + ∑ s, A.av s • (((m : ℚ))⁻¹ • ∑ i', S s i') + ∑ k, A.sc k • T k +
    LF.cst (A.cst i)

theorem _root_.Lemmata.PolyhedralPPAD.Logical.Aff.lin_val {N nSc : ℕ} (A : Aff m N nSc)
    (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X) (a : X → ℝ) (i : Fin m) :
    (A.lin S T i).val a = A.eval (fun s i => (S s i).val a) (fun k => (T k).val a) i := by
  simp only [Aff.lin, Aff.eval, LF.val_add, LF.val_sum, LF.val_smul, LF.val_cst, avg]
  push_cast
  simp only [div_eq_inv_mul]

section Prog

variable {nIn nSc nOut : ℕ} (P : Prog m nIn nSc nOut)

/-- Slots as forms. -/
def slotsF (Su : Fin nIn → Fin m → LF X) (SU : Fin P.nF → Fin m → LF X) :
    Fin (nIn + P.nF) → Fin m → LF X := Fin.append Su SU

/-- The input of free slot `j` as a form. -/
noncomputable def Llin (S : Fin (nIn + P.nF) → Fin m → LF X) (T : Fin nSc → LF X)
    (j : Fin P.nF) (i : Fin m) : LF X :=
  (P.inp j).lin (fun s => S (Fin.castLE (by have := j.isLt; omega) s)) T i

/-- The output `k` as a form. -/
noncomputable def outLin (S : Fin (nIn + P.nF) → Fin m → LF X) (T : Fin nSc → LF X)
    (k : Fin nOut) (i : Fin m) : LF X :=
  (P.out k).lin S T i

lemma slots_val (Su : Fin nIn → Fin m → LF X) (SU : Fin P.nF → Fin m → LF X) (a : X → ℝ) :
    P.slots (fun s i => (Su s i).val a) (fun s i => (SU s i).val a) =
      fun s i => (slotsF P Su SU s i).val a := by
  funext s i
  unfold Prog.slots slotsF
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem Llin_val (Su : Fin nIn → Fin m → LF X) (SU : Fin P.nF → Fin m → LF X)
    (T : Fin nSc → LF X) (a : X → ℝ) (j : Fin P.nF) (i : Fin m) :
    (Llin P (slotsF P Su SU) T j i).val a =
      P.L (fun s i => (Su s i).val a) (fun k => (T k).val a) (fun s i => (SU s i).val a) j i := by
  unfold Llin Prog.L
  rw [Aff.lin_val, slots_val]
  rfl

theorem outLin_val (Su : Fin nIn → Fin m → LF X) (SU : Fin P.nF → Fin m → LF X)
    (T : Fin nSc → LF X) (a : X → ℝ) (k : Fin nOut) (i : Fin m) :
    (outLin P (slotsF P Su SU) T k i).val a =
      P.output (fun s i => (Su s i).val a) (fun k => (T k).val a)
        (fun s i => (SU s i).val a) k i := by
  unfold outLin Prog.output
  rw [Aff.lin_val, slots_val]

end Prog

end Lemmata.PolyhedralPPAD.Asm
