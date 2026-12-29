module

public import Lemmata.PolyhedralPPAD.Complexity.P0E

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integral starting points of both instances on codes

From the supplied point `p0` (`P0E.p0C`):

* `pPC`: the point on the port variables, `decide (Ports.extend (ind p0) v = 1)`, which is
  `CompilerInput.p0` of the instance (`pPC_rk`, `pP_eq`);
* `padPC`: the point on the padded variables, `Pad.CompilerInput.p0'` (`padPC_rk`, `padP_eq`);
* `extC pC`: generic over an occurrence system, the `0/1` value of `OccSystem.ext (ind p)` on
  an edge code is `1` (`extC_rk`): a port edge carries `p` of its variable, an internal edge
  `(i, j)` carries `m1 (i, j)` if `p` holds and `m0 (i, j)` otherwise.

Class (1): `x0 = T.ext (ind p0')` of `Compilable` (`Assemble.x0`), so `pm` on edge codes is
`extC (padPC l)`. Class (2): `xInt` is `T.ext pInt` with `pInt = ind (CompilerInput.p0)`, so
its edge values are `extC (pPC l)`.
-/

namespace Lemmata.PolyhedralPPAD.PointE

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE RowsE RhsE LiftE PortsE
open GraphData P0E ThreeE Compiler Compiler.Ports Gadget
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### The points on codes -/

/-- The point on port variables from a point code `pC` and the sign code `posC` of units. -/
def portGC (pC posC : List ℕ → Bool) (c : List ℕ) : Bool :=
  if AllowE.entry c 0 = 0 then pC (c.drop 1)
  else if AllowE.entry c 1 = 0 then !pC (c.drop 2)
  else if AllowE.entry c 2 = 0 then
    (if posC (c.drop 3) then pC (pfst (pfst (c.drop 3))) else !pC (pfst (pfst (c.drop 3))))
  else pC (psnd (pfst (c.drop 3)))

/-- The point on padded variables from a point code `pC`. -/
def padGC (pC : List ℕ → Bool) (c : List ℕ) : Bool :=
  if AllowE.entry c 0 = 0 then pC (c.drop 1)
  else if AllowE.entry c 1 = 0 then !pC (c.drop 2)
  else decide (AllowE.entry c 2 = 0)

/-- **The point on the port variables of `E`** (`Ports.extend`). -/
noncomputable def pPC (l : List Bool) : List ℕ → Bool := portGC (p0C l) (posU l)

/-- **The point on the padded variables of `E`** (`p0'`). -/
noncomputable def padPC (l : List Bool) : List ℕ → Bool := padGC (pPC l)

/-- **The `0/1` value of `OccSystem.ext (ind p)` on an edge code is `1`.** -/
def extC (pC : List ℕ → Bool) (ec : List ℕ) : Bool :=
  if AllowE.entry ec 0 = 0 then pC (pfst (eOcc ec))
  else if pC (pfst (eOcc ec)) then decide (eJ ec = eI ec ∧ eI ec ≠ 0)
  else decide (eJ ec = (eI ec + 1) % 3)

/-! ### Agreement -/

section Ext

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] [Ranked V]
  (T : OccSystem V R)

lemma z3_val_lt (a : ZMod 3) : a.val < 3 := ZMod.val_lt a

lemma m0N_eq (i j : ZMod 3) : (m0N (i, j) = 1) ↔ j.val = (i.val + 1) % 3 := by
  unfold m0N
  fin_cases i <;> fin_cases j <;> decide

lemma m1N_eq (i j : ZMod 3) : (m1N (i, j) = 1) ↔ (j.val = i.val ∧ i.val ≠ 0) := by
  unfold m1N
  fin_cases i <;> fin_cases j <;> decide

lemma m0N_01 (ij : ZMod 3 × ZMod 3) : m0N ij = 0 ∨ m0N ij = 1 := by
  unfold m0N; split_ifs <;> simp
lemma m1N_01 (ij : ZMod 3 × ZMod 3) : m1N ij = 0 ∨ m1N ij = 1 := by
  unfold m1N; split_ifs <;> simp

/-- **`extC` computes the `0/1` point `T.ext (ind p)` on edge codes.** -/
theorem extC_rk (p : V → Bool) (pC : List ℕ → Bool) (hp : ∀ v, pC (rk v) = p v) (e : T.EH) :
    extC pC (rk e) = decide (T.ext (fun v => if p v then 1 else 0) e = 1) := by
  rcases e with ⟨⟨v, k⟩, c⟩ | ⟨⟨v, k⟩, f, ⟨⟨i, j⟩, hij⟩⟩
  · show extC pC (0 :: Enum.pc (Enum.pc (rk v) [k.val]) [c.val]) = _
    simp only [extC, eOcc, CodedSys.entry_cons_zero, List.drop_succ_cons, List.drop_zero,
      pfst_pc, ↓reduceIte, hp, OccSystem.ext]
    by_cases h : p v <;> simp [h]
  · show extC pC (1 :: Enum.pc (Enum.pc (rk v) [k.val])
      (Enum.pc [f.val] (Enum.pc [i.val] [j.val]))) = _
    simp only [extC, eOcc, eI, eJ, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, hp,
      OccSystem.ext, m0, m1]
    have h1 : AllowE.entry (1 :: Enum.pc (Enum.pc (rk v) [k.val])
        (Enum.pc [f.val] (Enum.pc [i.val] [j.val]))) 0 = 1 := rfl
    rw [h1, if_neg one_ne_zero]
    simp only [AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    by_cases hpv : p v
    · simp only [hpv, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
      exact decide_eq_decide.2 (by rw [← m1N_eq]; rcases m1N_01 (i, j) with h | h <;> simp [h])
    · simp only [hpv, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
      exact decide_eq_decide.2 (by rw [← m0N_eq]; rcases m0N_01 (i, j) with h | h <;> simp [h])

end Ext


/-! ### The points, generically -/

lemma ind_dec (b : Bool) : decide ((if b then (1 : ℝ) else 0) = 1) = b := by cases b <;> simp
lemma ind_dec' (b : Bool) : decide (1 - (if b then (1 : ℝ) else 0) = 1) = !b := by cases b <;> simp

/-- `portGC` computes `QuadInput.toCompilerInput.p0`. -/
theorem portGC_rk (I : QuadInput) (pC posC : List ℕ → Bool) (hp : ∀ v, pC (rk v) = I.p0 v)
    (hk : ∀ u : Unit' I.S I.k, posC (rk u) = decide (0 < I.k u.1.1 u.1.2))
    (v : V' I.S I.k) : portGC pC posC (rk v) = I.toCompilerInput.p0 v := by
  show _ = decide (extend (k := I.k) (fun v => if I.p0 v then 1 else 0) v = 1)
  rcases v with v | v | u | u
  · show portGC pC posC (0 :: rk v) = _
    simp only [portGC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, hp, extend]
    exact (ind_dec _).symm
  · show portGC pC posC (1 :: 0 :: rk v) = _
    simp only [portGC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, hp, extend]
    exact (ind_dec' _).symm
  · obtain ⟨⟨i, j⟩, t⟩ := u
    have hu := hk ⟨(i, j), t⟩
    show portGC pC posC (1 :: 1 :: 0 :: Enum.pc (Enum.pc (rk i) (rk j)) [t.val]) = _
    simp only [portGC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc,
      hp, extend]
    change posC (Enum.pc (Enum.pc (rk i) (rk j)) [t.val]) = _ at hu
    rw [hu]
    by_cases h : 0 < I.k i j
    · simp only [h, decide_true, ↓reduceIte, ind_dec]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ind_dec']
  · obtain ⟨⟨i, j⟩, t⟩ := u
    show portGC pC posC (1 :: 1 :: 1 :: Enum.pc (Enum.pc (rk i) (rk j)) [t.val]) = _
    simp only [portGC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc,
      psnd_pc, hp, extend]
    exact (ind_dec _).symm

/-- `padGC` computes `CompilerInput.p0'`. -/
theorem padGC_rk (I : CompilerInput) (pC : List ℕ → Bool) (hp : ∀ v, pC (rk v) = I.p0 v)
    (v : Pad.V' I.S) : padGC pC (rk v) = I.p0' v := by
  rcases v with v | v | k
  · show padGC pC (0 :: rk v) = _
    simp only [padGC, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, hp]; rfl
  · show padGC pC (1 :: 0 :: rk v) = _
    simp only [padGC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, hp]; rfl
  · show padGC pC (1 :: 1 :: [k.val]) = decide (k = 0)
    simp only [padGC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte]
    exact decide_eq_decide.2 ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩


/-! ### The instance of `E` -/

variable (E : EndOfLine)

/-- **The port point of `E` on codes** (class (2) `CompilerInput.p0`). -/
theorem pPC_rk (v : V' (SA E) (kA E)) :
    pPC E.encode (rk v) = (Asm.QE E).toCompilerInput.p0 v :=
  portGC_rk (Asm.QE E) _ _ (fun v => p0C_rk E v) (fun u => posU_rk E u) v

/-- **The padded point of `E` on codes** (class (1) `p0'`). -/
theorem padPC_rk (v : Pad.V' (Ports.portSys (SA E) (kA E))) :
    padPC E.encode (rk v) = (Asm.QE E).toCompilerInput.p0' v :=
  padGC_rk (Asm.QE E).toCompilerInput (pPC E.encode) (pPC_rk E) v

/-- Class (1) starting point on edge codes, for any `CompilerInput` with a point code. -/
theorem x0G_rk (I : CompilerInput) (pC : List ℕ → Bool) (hp : ∀ v, pC (rk v) = I.p0 v)
    (e : ((Pad.pad I.S).toOcc Pad.covers).EH) :
    letI := MatchE.rkEH (Pad.pad I.S) Pad.covers
    extC (padGC pC) (rk e) = decide (I.toCompilable.x0 e = 1) :=
  extC_rk _ I.p0' (padGC pC) (padGC_rk I pC hp) e

/-- **Class (1): the integral starting point `x0` of the instance of `E` on edge codes.** -/
theorem x01_rk (e : ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH) :
    letI := MatchE.rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    extC (padPC E.encode) (rk e) = decide ((Asm.QE E).toCompilerInput.toCompilable.x0 e = 1) :=
  x0G_rk (Asm.QE E).toCompilerInput (pPC E.encode) (pPC_rk E) e


/-- Class (2) integral point on edge codes, for any `QuadInput` with point and sign codes. -/
theorem xIntG_rk (I : QuadInput) (pC posC : List ℕ → Bool) (hp : ∀ v, pC (rk v) = I.p0 v)
    (hk : ∀ u : Unit' I.S I.k, posC (rk u) = decide (0 < I.k u.1.1 u.1.2))
    (e : ((portSys I.S I.k).toOcc I.ports_covers).EH) :
    letI := MatchE.rkEH (portSys I.S I.k) I.ports_covers
    extC (portGC pC posC) (rk e) = decide (I.TP.ext I.pInt e = 1) :=
  extC_rk _ I.toCompilerInput.p0 (portGC pC posC) (portGC_rk I pC posC hp hk) e

/-- **Class (2): the integral point `T.ext pInt` of the instance of `E` on edge codes**
(`xInt e = 1` iff this holds at `eE.symm e`). -/
theorem x02_rk (e : ((portSys (SA E) (kA E)).toOcc (covers2 E)).EH) :
    letI := MatchE.rkEH (portSys (SA E) (kA E)) (covers2 E)
    extC (pPC E.encode) (rk e) = decide ((Asm.QE E).TP.ext (Asm.QE E).pInt e = 1) :=
  xIntG_rk (Asm.QE E) (p0C E.encode) (posU E.encode) (fun v => p0C_rk E v)
    (fun u => posU_rk E u) e


/-! ### Cost -/

section Cost

attribute [local irreducible] p0C posU pfst psnd AllowE.entry in
theorem poly_pPC : Poly (fun p : List Bool × List ℕ => pPC p.1 p.2) := by
  unfold pPC portGC
  have hp : ∀ {g : List Bool × List ℕ → List ℕ}, Poly g →
      Poly (fun p : List Bool × List ℕ => p0C p.1 (g p)) := fun hg => poly_p0C.comp (fst.pair hg)
  have hd : ∀ k, Poly (fun p : List Bool × List ℕ => p.2.drop k) :=
    fun k => Poly.drop.comp ((const k).pair snd)
  have h1 := hp (hd 1)
  have h2 := hp (hd 2)
  have h3 := hp (pfstFn (pfstFn (hd 3)))
  have h4 := hp (psndFn (pfstFn (hd 3)))
  have hu : Poly (fun p : List Bool × List ℕ => posU p.1 (p.2.drop 3)) :=
    poly_posU.comp (fst.pair (hd 3))
  exact iteP (by fun_prop) h1 (iteP (by fun_prop) (Poly.not.comp h2)
    (iteP (by fun_prop) (iteP (by simpa using hu) h3 (Poly.not.comp h3)) h4))

attribute [local irreducible] pPC AllowE.entry in
theorem poly_padPC : Poly (fun p : List Bool × List ℕ => padPC p.1 p.2) := by
  unfold padPC padGC
  have h1 : Poly (fun p : List Bool × List ℕ => pPC p.1 (p.2.drop 1)) :=
    poly_pPC.comp (fst.pair (Poly.drop.comp ((const 1).pair snd)))
  have h2 : Poly (fun p : List Bool × List ℕ => pPC p.1 (p.2.drop 2)) :=
    poly_pPC.comp (fst.pair (Poly.drop.comp ((const 2).pair snd)))
  exact iteP (by fun_prop) h1 (iteP (by fun_prop) (Poly.not.comp h2) (by fun_prop))

/-- `extC` with a point code that is `Poly` in `(l, c)`. -/
theorem extCFn {pC : List Bool → List ℕ → Bool} (hp : Poly (fun p : List Bool × List ℕ => pC p.1 p.2)) :
    Poly (fun p : List Bool × List ℕ => extC (pC p.1) p.2) := by
  unfold extC eOcc eI eJ
  have hq : Poly (fun p : List Bool × List ℕ => pC p.1 (pfst (pfst (p.2.drop 1)))) :=
    hp.comp (fst.pair (pfstFn (pfstFn (Poly.drop.comp ((const 1).pair snd)))))
  have hI : Poly (fun p : List Bool × List ℕ => AllowE.entry (pfst (psnd (psnd (p.2.drop 1)))) 0) := by
    fun_prop
  have hJ : Poly (fun p : List Bool × List ℕ => AllowE.entry (psnd (psnd (psnd (p.2.drop 1)))) 0) := by
    fun_prop
  have hne : Poly (fun p : List Bool × List ℕ =>
      decide (AllowE.entry (pfst (psnd (psnd (p.2.drop 1)))) 0 ≠ 0)) := by
    have := Poly.not.comp (eqFn hI (const 0))
    convert this using 2 with p
    simp
  exact iteP (by fun_prop) hq (iteP (by simpa using hq) (andP (eqFn hJ hI) hne) (by fun_prop))

/-- **Class (1) starting point on edge codes is `Poly`.** -/
theorem poly_x01 : Poly (fun p : List Bool × List ℕ => extC (padPC p.1) p.2) := extCFn poly_padPC
/-- **Class (2) integral point on edge codes is `Poly`.** -/
theorem poly_x02 : Poly (fun p : List Bool × List ℕ => extC (pPC p.1) p.2) := extCFn poly_pPC

end Cost

end Lemmata.PolyhedralPPAD.PointE
