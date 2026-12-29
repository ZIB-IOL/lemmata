module

public import Lemmata.PolyhedralPPAD.Complexity.LiftE
public import Lemmata.PolyhedralPPAD.Complexity.MatchE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The supplied integral point on codes

The supplied integral point of the instance of `E` is
`p0 = extB (b0 (vs E))` on the variables `XV ⊕ Aux` of the row system `SA E`
(`Assembly.Quad.quad`):

* `b0C`: `b0 (vs E)` on the codes of `XV` (both lookups at `liftBC`, the pin `true`, all else
  `false`); `b0C_rk`.
* `p0C`: `extB` on the codes of `XV ⊕ Aux`: the partial-sum variable `s_k` of equation `e` is
  `∃ j ≤ k, b0 (term e j)` (terms by `TermE.termC`), its complement the negation; `p0C_rk`,
  `p0_eq` (it is `(Asm.QE E).p0`, by `rfl`).
-/

namespace Lemmata.PolyhedralPPAD.P0E

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE RowsE RhsE LiftE PortsE GraphData
open Superstring.BitCode Superstring.BitCode.Poly

/-- **`b0 (vs E)` on the code of a variable of `XV`.** -/
def b0C (l : List Bool) (c : List ℕ) : Bool :=
  if AllowE.entry c 0 = 0 then false
  else if AllowE.entry c 1 = 0 then false
  else if AllowE.entry c 2 = 0 then liftBC l (c.drop 3)
  else if AllowE.entry c 3 = 0 then liftBC l (c.drop 4)
  else true

/-- The partial-sum test `∃ j ≤ k, b0 (term e j)` from the code of `e`. -/
noncomputable def psC (l : List Bool) (ec : List ℕ) (k : ℕ) : Bool :=
  (List.range (k + 1)).any fun j => b0C l (termC l ec j)

/-- **`p0` on the code of a variable of `XV ⊕ Aux`.** -/
noncomputable def p0C (l : List Bool) (c : List ℕ) : Bool :=
  if AllowE.entry c 0 = 0 then b0C l (c.drop 1)
  else if AllowE.entry (psnd (psnd (c.drop 1))) 0 = 1 then
    psC l (pfst (c.drop 1)) (AllowE.entry (pfst (psnd (c.drop 1))) 0)
  else !psC l (pfst (c.drop 1)) (AllowE.entry (pfst (psnd (c.drop 1))) 0)

variable (E : EndOfLine)

/-- **`b0C` computes `b0 (vs E)`.** -/
theorem b0C_rk (x : XV (encE E) (nFA E)) : b0C E.encode (rk x) = b0 (vs E) x := by
  rcases x with z | z | y | y | ⟨⟩
  · show b0C E.encode (0 :: rk z) = false
    simp [b0C, AllowE.entry]
  · show b0C E.encode (1 :: 0 :: rk z) = false
    simp [b0C, AllowE.entry]
  · show b0C E.encode (1 :: 1 :: 0 :: rk y) = _
    simp only [b0C, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    exact liftBC_rk E y
  · show b0C E.encode (1 :: 1 :: 1 :: 0 :: rk y) = _
    simp only [b0C, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    exact liftBC_rk E y
  · show b0C E.encode (1 :: 1 :: 1 :: 1 :: []) = true
    rfl

lemma psC_rk (e : (eqsT (encE E) (nFA E)).E)
    (k : Fin ((eqsT (encE E) (nFA E)).toSys.len e)) :
    psC E.encode (rk e) k.val = decide (∃ j : Fin ((eqsT (encE E) (nFA E)).toSys.len e),
      j.val ≤ k.val ∧ b0 (vs E) ((eqsT (encE E) (nFA E)).toSys.term e j)) := by
  unfold psC
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    have hj' : j < k.val + 1 := List.mem_range.1 hj
    let j' : Fin ((eqsT (encE E) (nFA E)).toSys.len e) := ⟨j, by omega⟩
    refine ⟨j', Nat.lt_succ_iff.1 hj', ?_⟩
    rw [← b0C_rk, ← termC_rk E nFA e j']
    exact h
  · rintro ⟨j, hj, h⟩
    refine ⟨j.val, List.mem_range.2 (Nat.lt_succ_of_le hj), ?_⟩
    rw [termC_rk E nFA e j, b0C_rk]
    exact h

/-- **`p0C` computes `extB (b0 (vs E))`.** -/
theorem p0C_rk (v : (SA E).V) :
    p0C E.encode (rk v) = (eqsT (encE E) (nFA E)).toSys.extB (b0 (vs E)) v := by
  rcases v with x | ⟨e, k, b⟩
  · show p0C E.encode (0 :: rk x) = _
    simp only [p0C, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    exact b0C_rk E x
  · show p0C E.encode (1 :: Enum.pc (rk e) (Enum.pc [k.val] [if b then 1 else 0])) = _
    simp only [p0C, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, one_ne_zero,
      ↓reduceIte, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one]
      exact (congrArg (fun b => !b) (psC_rk E e k)).trans rfl
    · simp only [↓reduceIte]
      exact (psC_rk E e k).trans rfl

/-- The supplied point of the instance (class (2) `QuadInput.p0`), by `rfl`. -/
lemma p0_eq : (Asm.QE E).p0 = (eqsT (encE E) (nFA E)).toSys.extB (b0 (vs E)) := rfl


/-! ### Cost -/

section Cost

attribute [local irreducible] liftBC AllowE.entry in
theorem poly_b0C : Poly (fun p : List Bool × List ℕ => b0C p.1 p.2) := by
  unfold b0C
  have h3 : Poly (fun p : List Bool × List ℕ => liftBC p.1 (p.2.drop 3)) :=
    poly_liftBC.comp (fst.pair (Poly.drop.comp ((const 3).pair snd)))
  have h4 : Poly (fun p : List Bool × List ℕ => liftBC p.1 (p.2.drop 4)) :=
    poly_liftBC.comp (fst.pair (Poly.drop.comp ((const 4).pair snd)))
  exact iteP (by fun_prop) (const _) (iteP (by fun_prop) (const _)
    (iteP (by fun_prop) h3 (iteP (by fun_prop) h4 (const _))))

attribute [local irreducible] b0C termC in
theorem poly_psC : Poly (fun p : (List Bool × List ℕ) × ℕ => psC p.1.1 p.1.2 p.2) := by
  unfold psC
  have hb : Poly (fun q : ((List Bool × List ℕ) × ℕ) × ℕ => b0C q.1.1.1 (termC q.1.1.1 q.1.1.2 q.2)) :=
    poly_b0C.comp (fst.comp (fst.comp fst) |>.pair (termCFn (fst.comp (fst.comp fst))
      (snd.comp (fst.comp fst)) snd))
  exact anyFn hb (Poly.range.comp (Poly.add.comp (snd.pair (const 1))))

attribute [local irreducible] b0C psC pfst psnd AllowE.entry in
/-- **`p0C` is `Poly`.** -/
theorem poly_p0C : Poly (fun p : List Bool × List ℕ => p0C p.1 p.2) := by
  unfold p0C
  have h0 : Poly (fun p : List Bool × List ℕ => b0C p.1 (p.2.drop 1)) :=
    poly_b0C.comp (fst.pair (Poly.drop.comp ((const 1).pair snd)))
  have hs : Poly (fun p : List Bool × List ℕ =>
      psC p.1 (pfst (p.2.drop 1)) (AllowE.entry (pfst (psnd (p.2.drop 1))) 0)) :=
    poly_psC.comp ((fst.pair (show Poly (fun p : List Bool × List ℕ => pfst (p.2.drop 1)) by fun_prop)).pair
      (show Poly (fun p : List Bool × List ℕ => AllowE.entry (pfst (psnd (p.2.drop 1))) 0) by fun_prop))
  exact iteP (by fun_prop) h0 (iteP (by fun_prop) hs (Poly.not.comp hs))

end Cost

end Lemmata.PolyhedralPPAD.P0E
