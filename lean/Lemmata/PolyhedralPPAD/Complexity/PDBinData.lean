module

public import Lemmata.PolyhedralPPAD.Complexity.PDBinEmit

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary data, part 3: binary full instances

`BCode = (n, sets, ζ, sources, x0)` with `ζ` and every coordinate of `x0` a **binary** fraction
`Tol = (num bits, den bits)`. `expand : BCode → OutF.FCode` (via `unpack`) is used **only in the
specification**: `BAgree q A := OutF.Agree2 (expand q) A`; no algorithm expands a binary number
to unary. The rows `rowsMat q` are built directly from binary words (`aW`, `bW`, `val_aW`,
`val_bW`), **`rep_rowsMat`** (represents `aug (sysA c S) (sysB U V)` for the agreeing code),
**`poly_rowsMat`**.
-/

namespace Lemmata.PolyhedralPPAD.PDBin

open Superstring.BitCode Superstring.BitCode.Poly PDDec WeakBits WeakEOL WeakCirc Circ
open Complexity (bv QEnt qval)
open PDColour PDRepair Repair PDScales
open PDCirc (blk sum_blk mem_blk tval_lt sum_lt_pow wval_eq lsum_fin blkFn)

variable {α : Type} [Coded α] {d w n m : ℕ}
variable {G : (Fin d → ℝ) → Fin d → ℝ} {e : ℕ} {A : Mat}
variable {D J : Mat} {Ai : Fin m → Fin n → ℤ} {bi : Fin m → ℤ}
open PDSign PDData PDSystems


/-! Binary fractions. The map expand is used exclusively in the specification. -/

abbrev BCode := ℕ × List (List ℕ) × Tol × List ℕ × List Tol
def unpack (q : Tol) : ℕ × ℕ := (bv q.1, bv q.2)
def expand (q : BCode) : OutF.FCode :=
  (q.1,q.2.1,unpack q.2.2.1,q.2.2.2.1,q.2.2.2.2.map unpack)

def BAgree (q : BCode) (A : FullInstance) : Prop := OutF.Agree2 (expand q) A

def aW (q : BCode) (j i : ℕ) : PDDec.Word :=
  if decide (j < q.1) then (if decide (i = j) then natW 1 else zw)
  else if decide (j < q.1 + q.1) then (if decide (i = j - q.1) then wneg (natW 1) else zw)
  else if decide (j < q.1 + q.1 + q.2.1.length) then
    (if decide (i ∈ q.2.1[j - (q.1 + q.1)]?.getD []) then (q.2.2.1.2,[]) else zw)
  else if decide (i ∈ q.2.1[j - (q.1 + q.1) - q.2.1.length]?.getD []) then ([],q.2.2.1.2) else zw

def bW (q : BCode) (j : ℕ) : PDDec.Word :=
  if decide (j < q.1) then natW 1 else if decide (j < q.1 + q.1) then zw
  else if decide (j < q.1 + q.1 + q.2.1.length) then wadd (q.2.2.1.2,[]) (q.2.2.1.1,[])
  else (q.2.2.1.1, q.2.2.1.2)

lemma val_aW (q : BCode) (j i : ℕ) : PDDec.val (aW q j i) = codeA (toPD2 (expand q)) j i := by
  change PDDec.val (aW q j i) =
    if j < q.1 then (if i = j then 1 else 0)
    else if j < q.1 + q.1 then (if i = j - q.1 then -1 else 0)
    else if j < q.1 + q.1 + q.2.1.length then
      (if i ∈ q.2.1[j - (q.1 + q.1)]?.getD [] then (bv q.2.2.1.2 : ℤ) else 0)
    else if i ∈ q.2.1[j - (q.1 + q.1) - q.2.1.length]?.getD [] then -(bv q.2.2.1.2 : ℤ) else 0
  simp only [aW, decide_eq_true_eq]
  split_ifs <;> simp [PDDec.val, zw, wneg, natW, bv_bitsL]

lemma val_bW (q : BCode) (j : ℕ) : PDDec.val (bW q j) = codeB (toPD2 (expand q)) j := by
  change PDDec.val (bW q j) =
    if j < q.1 then 1 else if j < q.1 + q.1 then 0
    else if j < q.1 + q.1 + q.2.1.length then (bv q.2.2.1.2 : ℤ) + bv q.2.2.1.1
    else (bv q.2.2.1.1 : ℤ) - bv q.2.2.1.2
  simp only [bW, decide_eq_true_eq]
  split_ifs <;> simp [PDDec.val, zw, natW, bv_bitsL, wadd, Complexity.bv_addB]

def nRows (q : BCode) := mOf q.1 q.2.1.length
def rowsMat (q : BCode) : Mat :=
  table (nRows q) (q.1 + 1) fun j i =>
    if decide (i = q.1) then wneg (bW q j) else aW q j i

theorem rep_rowsMat {q : BCode} {s : ℕ} {S : Fin s → Finset (Fin n)} {M : Matching (Fin n)}
    {c U V : ℤ} (ha : PDAgree (toPD2 (expand q)) n s M S c U V) :
    PDDec.Rep (rowsMat q) (aug (sysA c S) (sysB U V)) := by
  have hn : q.1 = n := ha.dim
  have hm : nRows q = mOf n s := pdM_eq ha
  intro j i
  rw [rowsMat, hm, hn, mOf, entry_table _ j.isLt i.isLt]
  refine Fin.lastCases ?_ (fun u => ?_) i
  · simp [aug, val_bW, codeB_eq ha j]
  · simp [aug, val_aW, codeA_eq ha j u, Nat.ne_of_lt u.isLt]

@[fun_prop] theorem poly_nRows {f : α → BCode} (hf : Poly f) : Poly (fun q => nRows (f q)) := by
  unfold nRows mOf; fun_prop

@[fun_prop] theorem poly_aW {f : α → BCode} {j i : α → ℕ} (hf : Poly f) (hj : Poly j) (hi : Poly i) :
    Poly (fun q => aW (f q) (j q) (i q)) := by
  unfold aW
  fun_prop

@[fun_prop] theorem poly_bW {f : α → BCode} {j : α → ℕ} (hf : Poly f) (hj : Poly j) :
    Poly (fun q => bW (f q) (j q)) := by
  unfold bW
  fun_prop

theorem poly_rowsMat : Poly rowsMat := by
  exact poly_table (m := nRows) (n := fun q : BCode => q.1 + 1) (f := fun q j i =>
    if decide (i = q.1) then wneg (bW q j) else aW q j i) (poly_nRows Poly.id) (by fun_prop) (by fun_prop)

end Lemmata.PolyhedralPPAD.PDBin
