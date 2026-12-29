module

public import Lemmata.PolyhedralPPAD.Complexity.KQCost
public import Lemmata.PolyhedralPPAD.Compiler.Full

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The port system of the instance, uniformly

The class (1) and class (2) instances of `E` both start from the port
system `Ports.portSys S k` of `QE E` (`S = Sys (encE E) (progA m)`, `k = kQ`). This file
enumerates its index types from `E.encode` and computes its maps `var'`, `row'` on codes.

* `enumU`: the units `Unit' = Σ (i, j) : V × V, Fin |k i j|`, fibrewise over pairs of
  variables, the fibre size `|kqE l vc wc|` (`kqE_rk`, `poly_kqE`).
* `enumPV`, `enumPR`, `enumPO`: `V' = V ⊕ V ⊕ Unit' ⊕ Unit'`, `R' = R ⊕ V ⊕ Unit' ⊕ Unit'`,
  `O' = O ⊕ (V × 2) ⊕ (Unit' × 2) ⊕ (Unit' × 2)`.
* `varPC`/`rowPC` with `varPC_rk`, `rowPC_rk` (agreement with `Ports.var'`, `Ports.row'`) and
  `poly_varPC`, `poly_rowPC`. The sign test `0 < k i j` of a target port reads `kqE`.
* `sizePC`: the size of a port row from its code (`sizePC_rk`), needed by the padding.

The class (1) path pads this system (`Compiler/Pad.lean`, `PadE.lean`); the class (2) path
uses it unpadded (`Compiler/Full.lean`, `QuadInput.TP`).
-/

namespace Lemmata.PolyhedralPPAD.PortsE

open Finset Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE RowsE RhsE KQE
open Compiler Compiler.Ports GraphData Superstring.BitCode Superstring.BitCode.Poly

/-! ### The instance -/

/-- The row system of the instance of `E`. -/
noncomputable abbrev SA (E : EndOfLine) : RowSys := Sys (encE E) (progA (encE E).m)

/-- Its integer matrix. -/
noncomputable abbrev kA (E : EndOfLine) : (SA E).V → (SA E).V → ℤ :=
  kQ (encE E) (progA (encE E).m) (recip E)

/-- The rank code of the units, as a named instance (synthesis of `Ranked (V' (SA E) k)`
otherwise fails). It is the structural instance. -/
noncomputable instance instRkU (E : EndOfLine) (k : (SA E).V → (SA E).V → ℤ) :
    Ranked (Unit' (SA E) k) := inferInstance

lemma QE_S (E : EndOfLine) : (QE E).S = SA E := rfl
lemma QE_k (E : EndOfLine) : HEq (QE E).k (kA E) := HEq.rfl

/-! ### Units -/

/-- The fibre size `|k i j|` on the code of a pair. -/
noncomputable def kAbs (p : List Bool × List ℕ) : ℕ := (kqE p.1 (pfst p.2) (psnd p.2)).natAbs

theorem poly_kAbs : Poly kAbs := by
  unfold kAbs
  exact Poly.natAbs.comp (Poly.comp (g := fun p : List Bool × List ℕ × List ℕ => kqE p.1 p.2.1 p.2.2)
    poly_kqE (fst.pair ((pfstFn snd).pair (psndFn snd))))

/-- **The units of the port system, uniformly.** -/
noncomputable def enumU : UEnum EndOfLine.encode (fun E => Unit' (SA E) (kA E)) :=
  Enum.sigma (Enum.prod enumVA enumVA)
    (finF (fun E (ij : (SA E).V × (SA E).V) => (kA E ij.1 ij.2).natAbs) kAbs poly_kAbs (fun E ij => by
      show (kqE E.encode (pfst (Enum.pc (rk ij.1) (rk ij.2)))
        (psnd (Enum.pc (rk ij.1) (rk ij.2)))).natAbs = _
      rw [pfst_pc, psnd_pc, kqE_rk]))

/-- `Fin 2`, `Fin 3` and other constant `Fin`. -/
def enumFin (n : ℕ) : UEnum EndOfLine.encode (fun _ => Fin n) :=
  Enum.fin (fun _ => n) (fun _ => n) (const _) (fun _ => rfl)

/-! ### The index types of the port system -/

/-- **`V' = V ⊕ V ⊕ Unit' ⊕ Unit'`, uniformly.** -/
noncomputable def enumPV : UEnum EndOfLine.encode (fun E => V' (SA E) (kA E)) :=
  Enum.sum enumVA (Enum.sum enumVA (Enum.sum enumU enumU))

/-- **`R' = R ⊕ V ⊕ Unit' ⊕ Unit'`, uniformly.** -/
noncomputable def enumPR : UEnum EndOfLine.encode (fun E => R' (SA E) (kA E)) :=
  Enum.sum enumRA (Enum.sum enumVA (Enum.sum enumU enumU))

/-- **`O' = O ⊕ (V × 2) ⊕ (Unit' × 2) ⊕ (Unit' × 2)`, uniformly.** -/
noncomputable def enumPO : UEnum EndOfLine.encode (fun E => O' (SA E) (kA E)) :=
  Enum.sum enumOA (Enum.sum (Enum.prod enumVA (enumFin 2))
    (Enum.sum (Enum.prod enumU (enumFin 2)) (Enum.prod enumU (enumFin 2))))

/-! ### The maps on codes -/

/-- The sign test `0 < k i j` from the code of a unit. -/
noncomputable def posU (l : List Bool) (uc : List ℕ) : Bool :=
  decide (0 < (kqE l (pfst (pfst uc)) (psnd (pfst uc))).toNat)

/-- **`var'` on codes.** -/
noncomputable def varPC (l : List Bool) (c : List ℕ) : List ℕ :=
  if AllowE.entry c 0 = 0 then 0 :: varC l (c.drop 1)
  else if AllowE.entry c 1 = 0 then
    (if AllowE.entry (psnd (c.drop 2)) 0 = 0 then 0 :: pfst (c.drop 2) else 1 :: 0 :: pfst (c.drop 2))
  else if AllowE.entry c 2 = 0 then
    (if AllowE.entry (psnd (c.drop 3)) 0 = 0 then 1 :: 1 :: 0 :: pfst (c.drop 3)
     else if posU l (pfst (c.drop 3)) then 1 :: 0 :: pfst (pfst (pfst (c.drop 3)))
     else 0 :: pfst (pfst (pfst (c.drop 3))))
  else
    (if AllowE.entry (psnd (c.drop 3)) 0 = 0 then 1 :: 1 :: 1 :: pfst (c.drop 3)
     else 1 :: 0 :: psnd (pfst (pfst (c.drop 3))))

/-- **`row'` on codes.** -/
def rowPC (c : List ℕ) : List ℕ :=
  if AllowE.entry c 0 = 0 then 0 :: pfst (c.drop 1)
  else if AllowE.entry c 1 = 0 then 1 :: 0 :: pfst (c.drop 2)
  else if AllowE.entry c 2 = 0 then 1 :: 1 :: 0 :: pfst (c.drop 3)
  else 1 :: 1 :: 1 :: pfst (c.drop 3)

/-- **The size of a port row on codes.** -/
def sizePC (c : List ℕ) : ℕ := if AllowE.entry c 0 = 0 then rowLen (c.drop 1) else 2

section Agree

variable (E : EndOfLine)

lemma posU_rk (u : Unit' (SA E) (kA E)) :
    posU E.encode (rk u) = decide (0 < kA E u.1.1 u.1.2) := by
  obtain ⟨⟨i, j⟩, t⟩ := u
  show decide (0 < (kqE E.encode (pfst (pfst (Enum.pc (Enum.pc (rk i) (rk j)) [t.val])))
    (psnd (pfst (Enum.pc (Enum.pc (rk i) (rk j)) [t.val])))).toNat) = _
  rw [pfst_pc, pfst_pc, psnd_pc, kqE_rk]
  exact decide_eq_decide.2 Int.lt_toNat

lemma fin2_code (j : Fin 2) : AllowE.entry [j.val] 0 = 0 ↔ j = 0 := by
  simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
  constructor
  · intro h; exact Fin.ext h
  · rintro rfl; rfl

/-- **`varPC` computes `var'`.** -/
theorem varPC_rk (o : O' (SA E) (kA E)) :
    varPC E.encode (rk o) = rk (var' (SA E) (kA E) o) := by
  rcases o with o | ⟨v, j⟩ | ⟨u, j⟩ | ⟨u, j⟩
  · show varPC E.encode (0 :: rk o) = 0 :: rk ((SA E).var o)
    simp only [varPC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    exact congrArg (List.cons 0) (varC_rk E nFA o)
  · show varPC E.encode (1 :: 0 :: Enum.pc (rk v) [j.val]) = _
    simp only [varPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, var']
    by_cases hj : j = 0
    · subst hj; rfl
    · have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [this, ↓reduceIte, hj]
      rfl
  · show varPC E.encode (1 :: 1 :: 0 :: Enum.pc (rk u) [j.val]) = _
    simp only [varPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, var']
    by_cases hj : j = 0
    · subst hj; rfl
    · have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [this, ↓reduceIte, hj, posU_rk]
      obtain ⟨⟨a, b⟩, t⟩ := u
      by_cases hk : 0 < kA E a b
      · simp only [hk, decide_true, ↓reduceIte]
        show 1 :: 0 :: pfst (pfst (Enum.pc (Enum.pc (rk a) (rk b)) [t.val])) = _
        rw [pfst_pc, pfst_pc]; rfl
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        show 0 :: pfst (pfst (Enum.pc (Enum.pc (rk a) (rk b)) [t.val])) = _
        rw [pfst_pc, pfst_pc]; rfl
  · show varPC E.encode (1 :: 1 :: 1 :: Enum.pc (rk u) [j.val]) = _
    simp only [varPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, var']
    by_cases hj : j = 0
    · subst hj; rfl
    · have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [this, ↓reduceIte, hj]
      obtain ⟨⟨a, b⟩, t⟩ := u
      show 1 :: 0 :: psnd (pfst (Enum.pc (Enum.pc (rk a) (rk b)) [t.val])) = _
      rw [pfst_pc, psnd_pc]; rfl

/-- **`rowPC` computes `row'`.** -/
theorem rowPC_rk (o : O' (SA E) (kA E)) : rowPC (rk o) = rk (row' (SA E) (kA E) o) := by
  rcases o with ⟨r, t⟩ | ⟨v, j⟩ | ⟨u, j⟩ | ⟨u, j⟩
  · show rowPC (0 :: Enum.pc (rk r) [t.val]) = _
    simp only [rowPC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, pfst_pc]
    rfl
  · show rowPC (1 :: 0 :: Enum.pc (rk v) [j.val]) = _
    simp only [rowPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc]
    rfl
  · show rowPC (1 :: 1 :: 0 :: Enum.pc (rk u) [j.val]) = _
    simp only [rowPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc]
    rfl
  · show rowPC (1 :: 1 :: 1 :: Enum.pc (rk u) [j.val]) = _
    simp only [rowPC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc]
    rfl

/-- The size of the rows of a port system. -/
lemma size_port {S : RowSys} {k : S.V → S.V → ℤ} (r' : R' S k) :
    (portSys S k).size r' = match r' with
      | .inl r => S.size r
      | .inr _ => 2 := by
  rcases r' with r | v | u | u
  · exact size_ext_orig r
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inl v)), 1 = 2
    rw [Ports.sum_comp]
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inl u))), 1 = 2
    rw [Ports.sum_tgt]
  · unfold RowSys.size; rw [card_eq_sum_ones]
    show ∑ o ∈ univ.filter (fun o => row' S k o = .inr (.inr (.inr u))), 1 = 2
    rw [Ports.sum_src]

/-- **`sizePC` computes the size of a port row.** -/
theorem sizePC_rk (r' : R' (SA E) (kA E)) : sizePC (rk r') = (portSys (SA E) (kA E)).size r' := by
  rw [size_port]
  rcases r' with r | v | u | u
  · show sizePC (0 :: rk r) = _
    simp only [sizePC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    exact (rowLen_rk nFA E r).trans (EqSys.size_eq _ r).symm
  all_goals
    show sizePC (1 :: _) = 2
    simp [sizePC, AllowE.entry]

end Agree

/-! ### Cost -/

attribute [local irreducible] kqE pfst psnd AllowE.entry varC in
theorem poly_posU : Poly (fun p : List Bool × List ℕ => posU p.1 p.2) := by
  unfold posU
  have hk : Poly (fun p : List Bool × List ℕ => kqE p.1 (pfst (pfst p.2)) (psnd (pfst p.2))) :=
    Poly.comp (g := fun p : List Bool × List ℕ × List ℕ => kqE p.1 p.2.1 p.2.2) poly_kqE
      (fst.pair ((pfstFn (pfstFn snd)).pair (psndFn (pfstFn snd))))
  exact ltFn (const 0) (Poly.toNat.comp hk)

attribute [local irreducible] kqE pfst psnd AllowE.entry varC posU in
/-- **`var'` on codes is `Poly`.** -/
theorem poly_varPC : Poly (fun p : List Bool × List ℕ => varPC p.1 p.2) := by
  unfold varPC
  have hd : ∀ n, Poly (fun p : List Bool × List ℕ => p.2.drop n) := fun n =>
    Poly.drop.comp ((const n).pair snd)
  have hv : Poly (fun p : List Bool × List ℕ => varC p.1 (p.2.drop 1)) :=
    Poly.comp (g := fun p : List Bool × List ℕ => varC p.1 p.2) poly_varC (fst.pair (hd 1))
  have hpos : Poly (fun p : List Bool × List ℕ => posU p.1 (pfst (p.2.drop 3))) :=
    Poly.comp (g := fun p : List Bool × List ℕ => posU p.1 p.2) poly_posU
      (fst.pair (pfstFn (hd 3)))
  refine iteP (eqFn (LenE.entryFn snd (const 0)) (const 0)) (consFn' (const 0) hv) ?_
  refine iteP (eqFn (LenE.entryFn snd (const 1)) (const 0))
    (iteP (eqFn (LenE.entryFn (psndFn (hd 2)) (const 0)) (const 0))
      (consFn' (const 0) (pfstFn (hd 2)))
      (consFn' (const 1) (consFn' (const 0) (pfstFn (hd 2))))) ?_
  refine iteP (eqFn (LenE.entryFn snd (const 2)) (const 0))
    (iteP (eqFn (LenE.entryFn (psndFn (hd 3)) (const 0)) (const 0))
      (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) (pfstFn (hd 3)))))
      (Poly.ite hpos (consFn' (const 1) (consFn' (const 0) (pfstFn (pfstFn (pfstFn (hd 3))))))
        (consFn' (const 0) (pfstFn (pfstFn (pfstFn (hd 3))))))) ?_
  exact iteP (eqFn (LenE.entryFn (psndFn (hd 3)) (const 0)) (const 0))
    (consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (pfstFn (hd 3)))))
    (consFn' (const 1) (consFn' (const 0) (psndFn (pfstFn (pfstFn (hd 3))))))

attribute [local irreducible] pfst psnd AllowE.entry in
/-- **`row'` on codes is `Poly`.** -/
theorem poly_rowPC : Poly rowPC := by
  unfold rowPC
  have hd : ∀ n, Poly (fun c : List ℕ => c.drop n) := fun n => Poly.drop.comp ((const n).pair Poly.id)
  exact iteP (eqFn (LenE.entryFn Poly.id (const 0)) (const 0)) (consFn' (const 0) (pfstFn (hd 1)))
    (iteP (eqFn (LenE.entryFn Poly.id (const 1)) (const 0))
      (consFn' (const 1) (consFn' (const 0) (pfstFn (hd 2))))
      (iteP (eqFn (LenE.entryFn Poly.id (const 2)) (const 0))
        (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) (pfstFn (hd 3)))))
        (consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (pfstFn (hd 3)))))))

attribute [local irreducible] rowLen AllowE.entry in
/-- **The size of a port row on codes is `Poly`.** -/
theorem poly_sizePC : Poly sizePC := by
  unfold sizePC
  exact iteP (eqFn (LenE.entryFn Poly.id (const 0)) (const 0))
    (Poly.comp (g := rowLen) poly_rowLen (Poly.drop.comp ((const 1).pair Poly.id))) (const 2)

end Lemmata.PolyhedralPPAD.PortsE
