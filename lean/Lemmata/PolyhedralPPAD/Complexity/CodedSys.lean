module

public import Lemmata.PolyhedralPPAD.Complexity.PortsE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Row systems on codes, and the padding

A **coded row system** (`CodedSys enc S`) is a family of row systems
`S i` with uniform enumerations of `V`, `R`, `O` and `Poly` maps `var`, `row` on rank codes
that agree with `S i`. The padding and the three-colour construction are written once on
this interface.

* `sizeC`, `degC`: the size of a row and the number of occurrences of a variable, by counting
  in the listing of `O` (`sizeC_rk`, `degC_rk`, `poly_sizeC`, `poly_degC`).
* `portsC`: the port system of the instance of `E` (`PortsE`).
* `padC`: `CodedSys enc S → CodedSys enc (pad ∘ S)` (`Compiler/Pad.lean`), used only by the
  class (1) path: `padPortsC` is the system `(Asm.QE E).toCompilerInput.toCompilable.S`.
-/

namespace Lemmata.PolyhedralPPAD.CodedSys

open Finset Ranked Enum TermE AllowE GraphData Compiler Superstring.BitCode
  Superstring.BitCode.Poly

variable {ι : Type} {enc : ι → List Bool}

/-- **A row system on codes.** -/
structure _root_.Lemmata.PolyhedralPPAD.CodedSys (enc : ι → List Bool) (S : ι → RowSys) where
  eV : UEnum enc (fun i => (S i).V)
  eR : UEnum enc (fun i => (S i).R)
  eO : UEnum enc (fun i => (S i).O)
  varC : List Bool × List ℕ → List ℕ
  rowC : List Bool × List ℕ → List ℕ
  poly_var : Poly varC
  poly_row : Poly rowC
  var_rk : ∀ i (o : (S i).O), varC (enc i, rk o) = rk ((S i).var o)
  row_rk : ∀ i (o : (S i).O), rowC (enc i, rk o) = rk ((S i).row o)

/-! ### Listings and counting -/

lemma _root_.Lemmata.PolyhedralPPAD.TermE.Lists.length {Y : Type} [Ranked Y] {s : Finset Y} {L : List (List ℕ)} (h : Lists s L) :
    L.length = s.card := by
  classical
  rw [← List.toFinset_card_of_nodup h.1]
  have : L.toFinset = s.image rk := by
    ext c; simp [h.2]
  rw [this, card_image_of_injective _ Ranked.inj]

/-- A constant `Fin n`. -/
def finC (n : ℕ) : UEnum enc (fun _ => Fin n) := Enum.fin (fun _ => n) (fun _ => n) (const _) (fun _ => rfl)

variable {S : ι → RowSys} (A : CodedSys enc S)

/-- The size of the row with code `p.2`. -/
def sizeC (p : List Bool × List ℕ) : ℕ :=
  ((A.eO.f p.1).filter fun oc => decide (A.rowC (p.1, oc) = p.2)).length

/-- The number of occurrences of the variable with code `p.2`. -/
def degC (p : List Bool × List ℕ) : ℕ :=
  ((A.eO.f p.1).filter fun oc => decide (A.varC (p.1, oc) = p.2)).length

theorem sizeC_rk (i : ι) (r : (S i).R) : A.sizeC (enc i, rk r) = (S i).size r := by
  have h := (lists_univ A.eO i).filter (fun o => (S i).row o = r)
    (fun oc => decide (A.rowC (enc i, oc) = rk r)) (fun o _ => by
      rw [A.row_rk]; exact decide_eq_decide.2 ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩)
  exact h.length

theorem degC_rk (i : ι) (v : (S i).V) : A.degC (enc i, rk v) = (S i).d v := by
  have h := (lists_univ A.eO i).filter (fun o => (S i).var o = v)
    (fun oc => decide (A.varC (enc i, oc) = rk v)) (fun o _ => by
      rw [A.var_rk]; exact decide_eq_decide.2 ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩)
  rw [degC, h.length, RowSys.d, Fintype.card_subtype]

theorem poly_sizeC : Poly A.sizeC := by
  unfold sizeC
  exact Poly.length.comp (filterFn (p := fun q : (List Bool × List ℕ) × List ℕ =>
    decide (A.rowC (q.1.1, q.2) = q.1.2))
    (eqFn (A.poly_row.comp ((fst.comp fst).pair snd)) (snd.comp fst)) (A.eO.poly.comp fst))

theorem poly_degC : Poly A.degC := by
  unfold degC
  exact Poly.length.comp (filterFn (p := fun q : (List Bool × List ℕ) × List ℕ =>
    decide (A.varC (q.1.1, q.2) = q.1.2))
    (eqFn (A.poly_var.comp ((fst.comp fst).pair snd)) (snd.comp fst)) (A.eO.poly.comp fst))

/-! ### The port system of the instance -/

section Ports

open PortsE

/-- **The port system of the instance of `E`, on codes.** -/
noncomputable def portsC : CodedSys EndOfLine.encode (fun E => Ports.portSys (SA E) (kA E)) where
  eV := enumPV
  eR := enumPR
  eO := enumPO
  varC p := varPC p.1 p.2
  rowC p := rowPC p.2
  poly_var := poly_varPC
  poly_row := poly_rowPC.comp snd
  var_rk E o := varPC_rk E o
  row_rk E o := rowPC_rk E o

end Ports

/-! ### The padding -/

section Pad

open Pad

/-- The table of `spVar`. -/
def spVarL : List ℕ := [0, 1, 0, 1, 2, 0, 1, 3]
/-- The table of `spRow`. -/
def spRowL : List ℕ := [0, 0, 1, 1, 1, 2, 2, 2]

lemma spVarL_eq (j : Fin 8) : AllowE.entry spVarL j.val = (spVar j).val := by
  fin_cases j <;> rfl
lemma spRowL_eq (j : Fin 8) : AllowE.entry spRowL j.val = (spRow j).val := by
  fin_cases j <;> rfl

/-- `var` of the padded system on codes. -/
def padVar (vC : List Bool × List ℕ → List ℕ) (p : List Bool × List ℕ) : List ℕ :=
  if AllowE.entry p.2 0 = 0 then 0 :: vC (p.1, p.2.drop 1)
  else if AllowE.entry p.2 1 = 0 then
    (if AllowE.entry (psnd (p.2.drop 2)) 0 = 0 then [1, 1, 2] else [1, 1, 3])
  else if AllowE.entry p.2 2 = 0 then
    (if AllowE.entry (psnd (p.2.drop 3)) 0 = 0 then 0 :: pfst (p.2.drop 3)
     else if AllowE.entry (psnd (p.2.drop 3)) 0 = 1 then 1 :: 0 :: pfst (p.2.drop 3)
     else [1, 1, 2])
  else [1, 1, AllowE.entry spVarL (AllowE.entry p.2 3)]

/-- `row` of the padded system on codes. -/
def padRow (rC : List Bool × List ℕ → List ℕ) (p : List Bool × List ℕ) : List ℕ :=
  if AllowE.entry p.2 0 = 0 then 0 :: rC (p.1, p.2.drop 1)
  else if AllowE.entry p.2 1 = 0 then 0 :: pfst (p.2.drop 2)
  else if AllowE.entry p.2 2 = 0 then 1 :: 0 :: pfst (p.2.drop 3)
  else [1, 1, AllowE.entry spRowL (AllowE.entry p.2 3)]

attribute [local irreducible] AllowE.entry pfst psnd in
theorem poly_padVar {vC : List Bool × List ℕ → List ℕ} (hv : Poly vC) : Poly (padVar vC) := by
  unfold padVar
  have hd : ∀ n, Poly (fun p : List Bool × List ℕ => p.2.drop n) := fun n =>
    Poly.drop.comp ((const n).pair snd)
  refine iteP (eqFn (LenE.entryFn snd (const 0)) (const 0))
    (TermE.consFn' (const 0) (hv.comp (fst.pair (hd 1)))) ?_
  refine iteP (eqFn (LenE.entryFn snd (const 1)) (const 0))
    (iteP (eqFn (LenE.entryFn (psndFn (hd 2)) (const 0)) (const 0)) (const _) (const _)) ?_
  refine iteP (eqFn (LenE.entryFn snd (const 2)) (const 0))
    (iteP (eqFn (LenE.entryFn (psndFn (hd 3)) (const 0)) (const 0))
      (TermE.consFn' (const 0) (pfstFn (hd 3)))
      (iteP (eqFn (LenE.entryFn (psndFn (hd 3)) (const 0)) (const 1))
        (TermE.consFn' (const 1) (TermE.consFn' (const 0) (pfstFn (hd 3)))) (const _))) ?_
  exact TermE.consFn' (const 1) (TermE.consFn' (const 1)
    (TermE.consFn' (LenE.entryFn (const _) (LenE.entryFn snd (const 3))) (const [])))

attribute [local irreducible] AllowE.entry pfst psnd in
theorem poly_padRow {rC : List Bool × List ℕ → List ℕ} (hr : Poly rC) : Poly (padRow rC) := by
  unfold padRow
  have hd : ∀ n, Poly (fun p : List Bool × List ℕ => p.2.drop n) := fun n =>
    Poly.drop.comp ((const n).pair snd)
  exact iteP (eqFn (LenE.entryFn snd (const 0)) (const 0))
    (TermE.consFn' (const 0) (hr.comp (fst.pair (hd 1))))
    (iteP (eqFn (LenE.entryFn snd (const 1)) (const 0))
      (TermE.consFn' (const 0) (pfstFn (hd 2)))
      (iteP (eqFn (LenE.entryFn snd (const 2)) (const 0))
        (TermE.consFn' (const 1) (TermE.consFn' (const 0) (pfstFn (hd 3))))
        (TermE.consFn' (const 1) (TermE.consFn' (const 1)
          (TermE.consFn' (LenE.entryFn (const _) (LenE.entryFn snd (const 3))) (const []))))))

/-- The slots `Σ r, Fin (3 − size r)`, uniformly. -/
noncomputable def enumSlot : UEnum enc (fun i => Slot (S i)) :=
  Enum.sigma A.eR (RowsE.finF (fun i r => 3 - (S i).size r) (fun p => 3 - A.sizeC p)
    (Poly.sub.comp ((const 3).pair A.poly_sizeC)) (fun i r => by rw [A.sizeC_rk]))

lemma entry_cons_zero (a : ℕ) (l : List ℕ) : AllowE.entry (a :: l) 0 = a := rfl
lemma entry_cons_succ (a : ℕ) (l : List ℕ) (n : ℕ) :
    AllowE.entry (a :: l) (n + 1) = AllowE.entry l n := rfl

/-- **The padded system on codes.** -/
noncomputable def padC : CodedSys enc (fun i => pad (S i)) where
  eV := Enum.sum A.eV (Enum.sum A.eV (finC 4))
  eR := Enum.sum A.eR (Enum.sum A.eV (finC 3))
  eO := Enum.sum A.eO (Enum.sum (enumSlot A) (Enum.sum (Enum.prod A.eV (finC 3)) (finC 8)))
  varC := padVar A.varC
  rowC := padRow A.rowC
  poly_var := poly_padVar A.poly_var
  poly_row := poly_padRow A.poly_row
  var_rk i o := by
    rcases o with o | ⟨r, k⟩ | ⟨v, j⟩ | j
    · show padVar A.varC (enc i, 0 :: rk o) = 0 :: rk ((S i).var o)
      simp only [padVar, entry_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, A.var_rk]
    · show padVar A.varC (enc i, 1 :: 0 :: Enum.pc (rk r) [k.val]) = _
      simp only [padVar, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, psnd_pc, var']
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte]; rfl
      · simp only [hk, ↓reduceIte]; rfl
    · show padVar A.varC (enc i, 1 :: 1 :: 0 :: Enum.pc (rk v) [j.val]) = _
      simp only [padVar, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, psnd_pc, pfst_pc, var']
      fin_cases j <;> rfl
    · show padVar A.varC (enc i, 1 :: 1 :: 1 :: [j.val]) = _
      simp only [padVar, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte, var',
        spVarL_eq]
      rfl
  row_rk i o := by
    rcases o with o | ⟨r, k⟩ | ⟨v, j⟩ | j
    · show padRow A.rowC (enc i, 0 :: rk o) = 0 :: rk ((S i).row o)
      simp only [padRow, entry_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, A.row_rk]
    · show padRow A.rowC (enc i, 1 :: 0 :: Enum.pc (rk r) [k.val]) = _
      simp only [padRow, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, pfst_pc, row']
      rfl
    · show padRow A.rowC (enc i, 1 :: 1 :: 0 :: Enum.pc (rk v) [j.val]) = _
      simp only [padRow, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, pfst_pc, row']
      rfl
    · show padRow A.rowC (enc i, 1 :: 1 :: 1 :: [j.val]) = _
      simp only [padRow, entry_cons_zero, entry_cons_succ, one_ne_zero, ↓reduceIte, row',
        spRowL_eq]
      rfl

end Pad

/-- **The class (1) row system** `pad (portSys S k)` of the instance of `E`, on codes. -/
noncomputable def padPortsC :
    CodedSys EndOfLine.encode (fun E => Pad.pad (Ports.portSys (PortsE.SA E) (PortsE.kA E))) :=
  padC portsC

/-- It is the row system compiled by the class (1) builder. -/
lemma padPorts_eq (E : EndOfLine) :
    (Asm.QE E).toCompilerInput.toCompilable.S = Pad.pad (Ports.portSys (PortsE.SA E) (PortsE.kA E)) :=
  rfl

end Lemmata.PolyhedralPPAD.CodedSys
