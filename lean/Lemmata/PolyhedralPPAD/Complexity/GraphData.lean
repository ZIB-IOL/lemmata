module

public import Lemmata.PolyhedralPPAD.Complexity.ParseGates
public import Lemmata.PolyhedralPPAD.Graph.Transcript

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The predicates and rules of the transcript graph from `E.encode`

From the
decoded gate codes (`ParseGates`), explicit programs list, for each stage `s`, the predicates
`(graph E).preds s` and the rules `(graph E).rs s`, `(graph E).rp s`. The predicate count varies
with `s` and is produced by the program.

Codes. Positions are numbered by `pnE` (register bit `j ↦ j`, cell `c` of `S ↦ n + c`, cell `c`
of `P ↦ n + cc_S + c`); this is the numbering `numE` shifted by `L − 1` (`numE_pnE`). A Boolean
function on three bits is coded by its truth table `tbl` on the patterns `pat i`, `i < 8`.
* `pcode pn q = ((pn (q.p 0), pn (q.p 1), pn (q.p 2)), tbl q.ok)`.
* `rcode pn r = ((pn (r.a 0), pn (r.a 1), pn (r.a 2)), pn r.pos, tbl r.val, tbl r.ex)`.

The programs work on *half data* `(n, (C₁ data, offset₁), (C₂ data, offset₂))`; the backward
half swaps the two circuits (`swapD`). Agreement, for every `Half` whose positions are numbered
affinely: `predsH_eq`, `advD_eq`, `retD_eq`; for the instance: `predsE_eq`, `rsE_eq`, `rpE_eq`.
-/

namespace Lemmata.PolyhedralPPAD.GraphData

open LG ParseGates

/-! ### Codes of three-bit functions, predicates and rules -/

/-- The patterns on three bits. -/
def pat (i : ℕ) : Fin 3 → Bool := fun k => i.testBit k.val

/-- The truth table of a three-bit function. -/
def tbl (f : (Fin 3 → Bool) → Bool) : List Bool := (List.range 8).map fun i => f (pat i)

/-- Tagged three-bit functions. -/
def fn : ℕ → (Fin 3 → Bool) → Bool
  | 0, t => t 0
  | 1, t => t 0 && t 1
  | 2, t => t 0 || t 1
  | 3, t => !t 0
  | 4, t => t 0 == t 1
  | 5, _ => true
  | 7, t => t 0 == (t 1 && t 2)
  | 8, t => t 0 == (t 1 || t 2)
  | 9, t => t 0 == !t 1
  | _, _ => false

/-- The truth tables of the tags, as a constant list. -/
def tbls : List (List Bool) := (List.range 10).map fun k => tbl (fn k)

/-- The truth table of a tag. -/
def tblT (k : ℕ) : List Bool := tbls[k]?.getD []

lemma tblT_eq {k : ℕ} (hk : k < 10) : tblT k = tbl (fn k) := by
  simp [tblT, tbls, List.getElem?_range hk]

lemma tbl_congr {f g : (Fin 3 → Bool) → Bool} (h : ∀ t, f t = g t) : tbl f = tbl g := by
  unfold tbl; congr 1; funext i; exact h _

variable {Pos : Type}

/-- The code of a predicate. -/
def pcode (pn : Pos → ℕ) (q : Pred3 Pos) : (ℕ × ℕ × ℕ) × List Bool :=
  ((pn (q.p 0), pn (q.p 1), pn (q.p 2)), tbl q.ok)

/-- The code of a rule. -/
def rcode (pn : Pos → ℕ) (r : Rule Pos) : (ℕ × ℕ × ℕ) × ℕ × List Bool × List Bool :=
  ((pn (r.a 0), pn (r.a 1), pn (r.a 2)), pn r.pos, tbl r.val, tbl r.ex)

/-! ### Local evaluations of cells -/

/-- The code of `gateLoc` from a gate code, wires at offset `off`. -/
def gateD (off : ℕ) (g : ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  if g.1 = 0 then ((off + g.2.1, off + g.2.2, off + g.2.1), 1)
  else if g.1 = 1 then ((off + g.2.1, off + g.2.2, off + g.2.1), 2)
  else ((off + g.2.1, off + g.2.1, off + g.2.1), 3)

/-- Agreement of a code `D` with a local evaluation `L` under a position numbering. -/
def LocAgree (pn : Pos → ℕ) (L : (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool))
    (D : (ℕ × ℕ × ℕ) × ℕ) : Prop :=
  (pn (L.1 0), pn (L.1 1), pn (L.1 2)) = D.1 ∧ ∀ t, L.2 t = fn D.2 t

lemma gateD_agree {m : ℕ} (pn : Pos → ℕ) (g : BooleanGate (Fin m)) (emb : Fin m → Pos)
    (off : ℕ) (he : ∀ w, pn (emb w) = off + w.val) :
    LocAgree pn (gateLoc g emb) (gateD off (gcode g)) := by
  cases g with
  | and a b => exact ⟨by simp [gateLoc, gateD, gcode, he], fun t => rfl⟩
  | or a b => exact ⟨by simp [gateLoc, gateD, gcode, he], fun t => rfl⟩
  | not a => exact ⟨by simp [gateLoc, gateD, gcode, he], fun t => rfl⟩

/-- The code of `cvLoc`: circuit data `d = (gate codes, outputs)`, sources at `sb + j`, cells at
`off + c`. -/
def locD (n : ℕ) (d : List (ℕ × ℕ × ℕ) × List ℕ) (sb off k : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  if k < n then ((sb + k, sb + k, sb + k), 0)
  else if k < n + d.1.length then gateD off (d.1[k - n]?.getD (0, 0, 0))
  else ((off + d.2[k - n - d.1.length]?.getD 0, off + d.2[k - n - d.1.length]?.getD 0,
    off + d.2[k - n - d.1.length]?.getD 0), 0)

lemma gcodes_getD {n : ℕ} (C : BooleanCircuit n) (i : ℕ) (h : i < C.gateCount) :
    (gcodes C)[i]?.getD (0, 0, 0) = gcode (C.gate ⟨i, h⟩) := by
  rw [List.getElem?_eq_getElem (by rw [length_gcodes]; exact h), Option.getD_some, gcodes_get]

lemma outs_getD {n : ℕ} (C : BooleanCircuit n) (j : ℕ) (h : j < n) :
    (outs C)[j]?.getD 0 = (C.output ⟨j, h⟩).val := by
  rw [List.getElem?_eq_getElem (by rw [length_outs]; exact h), Option.getD_some, outs_get]

/-- **`cvLoc` from the decoded data.** -/
theorem locD_agree {n : ℕ} (C : BooleanCircuit n) (pn : Pos → ℕ) (srcPos : Fin n → Pos)
    (e : Fin (cc C) → Pos) (sb off : ℕ) (hs : ∀ j, pn (srcPos j) = sb + j.val)
    (he : ∀ c, pn (e c) = off + c.val) (k : Fin (cc C)) :
    LocAgree pn (cvLoc C srcPos e k) (locD n (gcodes C, outs C) sb off k.val) := by
  unfold cvLoc locD
  simp only [length_gcodes]
  by_cases h1 : k.val < n
  · rw [dif_pos h1, if_pos h1]
    exact ⟨by simp [hs], fun t => rfl⟩
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : k.val < n + C.gateCount
    · rw [dif_pos h2, if_pos h2, gcodes_getD C _ (by omega)]
      exact gateD_agree pn _ _ off (fun w => he _)
    · rw [dif_neg h2, if_neg h2]
      have hk := k.isLt; unfold cc at hk
      rw [outs_getD C _ (by omega)]
      exact ⟨by simp [he, wC], fun t => rfl⟩

/-! ### Predicate codes -/

/-- The code of `cellP p loc` from the code of `loc`. -/
def cellD (p : ℕ) (L : (ℕ × ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × List Bool :=
  ((p, L.1.1, L.1.2.1), tblT (if L.2 = 0 then 4 else if L.2 = 1 then 7 else if L.2 = 2 then 8
    else 9))
def blankD (p : ℕ) : (ℕ × ℕ × ℕ) × List Bool := ((p, p, p), tblT 3)
def eqD (p q : ℕ) : (ℕ × ℕ × ℕ) × List Bool := ((p, q, q), tblT 4)
def trueD (p : ℕ) : (ℕ × ℕ × ℕ) × List Bool := ((p, p, p), tblT 5)

lemma fin3_cases (t : Fin 3 → Bool) : t = ![t 0, t 1, t 2] := by
  funext i; fin_cases i <;> rfl

lemma cellD_eq (pn : Pos → ℕ) (p : Pos) (L : (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool))
    (D : (ℕ × ℕ × ℕ) × ℕ) (hL : LocAgree pn L D) (hD : D.2 ≤ 3) :
    pcode pn (cellP p L) = cellD (pn p) D := by
  obtain ⟨h1, h2⟩ := hL
  unfold pcode cellD cellP
  have e1 : pn (L.1 0) = D.1.1 := congrArg Prod.fst h1
  have e2 : pn (L.1 1) = D.1.2.1 := congrArg (fun x => x.2.1) h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, e1, e2]
  congr 1
  rw [tblT_eq (by split_ifs <;> omega)]
  apply tbl_congr
  intro t
  rw [h2]
  rcases D with ⟨_, k⟩
  simp only at hD ⊢
  interval_cases k <;> simp [fn]

lemma blankD_eq (pn : Pos → ℕ) (p : Pos) : pcode pn (blankP p) = blankD (pn p) := by
  unfold pcode blankD; rw [tblT_eq (by omega)]; rfl

lemma eqD_eq (pn : Pos → ℕ) (p q : Pos) : pcode pn (eqP p q) = eqD (pn p) (pn q) := by
  unfold pcode eqD; rw [tblT_eq (by omega)]; rfl

lemma trueD_eq (pn : Pos → ℕ) (p : Pos) : pcode pn (trueP p) = trueD (pn p) := by
  unfold pcode trueD; rw [tblT_eq (by omega)]; rfl

lemma gateD_tag (off : ℕ) (g : ℕ × ℕ × ℕ) : (gateD off g).2 ≤ 3 := by
  unfold gateD; split_ifs <;> simp

lemma locD_tag (n : ℕ) (d : List (ℕ × ℕ × ℕ) × List ℕ) (sb off k : ℕ) :
    (locD n d sb off k).2 ≤ 3 := by
  unfold locD; split_ifs
  · simp
  · exact gateD_tag _ _
  · simp

/-! ### Half data -/

/-- Half data: `(n, ((gate codes, outputs), offset) of C₁, the same of C₂)`. -/
abbrev HD := ℕ × ((List (ℕ × ℕ × ℕ) × List ℕ) × ℕ) × ((List (ℕ × ℕ × ℕ) × List ℕ) × ℕ)

/-- Cell counts. -/
def cc1 (h : HD) : ℕ := h.1 + h.2.1.1.1.length + h.1
def cc2 (h : HD) : ℕ := h.1 + h.2.2.1.1.length + h.1

/-- The backward half. -/
def swapD (h : HD) : HD := (h.1, h.2.2, h.2.1)

/-- The filling predicates. -/
def fillD (h : HD) (k : ℕ) : List ((ℕ × ℕ × ℕ) × List Bool) :=
  (List.range (cc1 h)).map (fun c => if c < k then
      cellD (h.2.1.2 + c) (locD h.1 h.2.1.1 0 h.2.1.2 c) else blankD (h.2.1.2 + c)) ++
  (List.range (cc2 h)).map (fun c => if cc1 h + c < k then
      cellD (h.2.2.2 + c) (locD h.1 h.2.2.1 (h.2.1.2 + h.1 + h.2.1.1.1.length) h.2.2.2 c)
      else blankD (h.2.2.2 + c)) ++
  (List.range (cc2 h)).map (fun c => if cc1 h + c < k ∧ h.1 + h.2.2.1.1.length ≤ c then
      eqD (h.2.2.2 + c) (c - h.1 - h.2.2.1.1.length) else trueD (h.2.2.2 + c))

/-- The erasure predicates. -/
def eraseD (h : HD) (e : ℕ) : List ((ℕ × ℕ × ℕ) × List Bool) :=
  (List.range (cc1 h)).map (fun c =>
      cellD (h.2.1.2 + c) (locD h.1 h.2.1.1 (h.2.2.2 + h.1 + h.2.2.1.1.length) h.2.1.2 c)) ++
  (List.range (cc2 h)).map (fun c =>
      cellD (h.2.2.2 + c) (locD h.1 h.2.2.1 (h.2.1.2 + h.1 + h.2.1.1.1.length) h.2.2.2 c)) ++
  (List.range h.1).map (fun j => if j < e then blankD j else eqD j (h.2.1.2 + j))

/-- The predicates of a half at step `k`. -/
def predsH (h : HD) (k : ℕ) : List ((ℕ × ℕ × ℕ) × List Bool) :=
  if k ≤ cc1 h + cc2 h then fillD h k else eraseD h (k - (cc1 h + cc2 h))

/-- The half data of a `Half` with affinely numbered positions. -/
structure Numbered {n : ℕ} [DecidableEq Pos] (H : Half n Pos) (pn : Pos → ℕ) (o1 o2 : ℕ) : Prop where
  hR : ∀ j, pn (H.R j) = j.val
  h1 : ∀ c, pn (H.e1 c) = o1 + c.val
  h2 : ∀ c, pn (H.e2 c) = o2 + c.val

/-- The half data of `H`. -/
def hdOf {n : ℕ} [DecidableEq Pos] (H : Half n Pos) (o1 o2 : ℕ) : HD :=
  (n, ((gcodes H.C1, outs H.C1), o1), ((gcodes H.C2, outs H.C2), o2))

lemma map_finRange_code {α β : Type} {m : ℕ} (f : Fin m → α) (h : α → β) (g : ℕ → β)
    (hg : ∀ c : Fin m, h (f c) = g c.val) :
    ((List.finRange m).map f).map h = (List.range m).map g := by
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_finRange] at h1
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp_apply]
  exact hg ⟨i, h1⟩

section Half
variable [DecidableEq Pos] {n : ℕ} (H : Half n Pos) (pn : Pos → ℕ) {o1 o2 : ℕ}
  (hN : Numbered H pn o1 o2)

omit [DecidableEq Pos] in
lemma cc1_hdOf' {n : ℕ} [DecidableEq Pos] (H : Half n Pos) (o1 o2 : ℕ) :
    cc1 (hdOf H o1 o2) = cc H.C1 := by simp [cc1, hdOf, cc, length_gcodes]
omit [DecidableEq Pos] in
lemma cc2_hdOf' {n : ℕ} [DecidableEq Pos] (H : Half n Pos) (o1 o2 : ℕ) :
    cc2 (hdOf H o1 o2) = cc H.C2 := by simp [cc2, hdOf, cc, length_gcodes]

include hN

lemma fillD_eq (k : ℕ) : (H.fillPreds k).map (pcode pn) = fillD (hdOf H o1 o2) k := by
  have c1 := cc1_hdOf' H o1 o2; have c2 := cc2_hdOf' H o1 o2
  unfold Half.fillPreds fillD
  rw [List.map_append, List.map_append, c1, c2]
  congr 1; congr 1
  · apply map_finRange_code
    intro c
    simp only [hdOf]
    split_ifs
    · exact (cellD_eq pn _ _ _ (locD_agree H.C1 pn H.R H.e1 0 o1 (fun j => by simp [hN.hR])
        hN.h1 c) (locD_tag ..)).trans (by rw [hN.h1])
    · rw [blankD_eq, hN.h1]
  · apply map_finRange_code
    intro c
    simp only [hdOf, length_gcodes]
    split_ifs
    · exact (cellD_eq pn _ _ _ (locD_agree H.C2 pn _ H.e2 (o1 + n + H.C1.gateCount) o2
        (fun j => by rw [hN.h1]; simp [ocC]; omega) hN.h2 c) (locD_tag ..)).trans
        (by rw [hN.h2])
    · rw [blankD_eq, hN.h2]
  · apply map_finRange_code
    intro c
    simp only [hdOf, length_gcodes]
    by_cases hc : cc H.C1 + c.val < k ∧ n + H.C2.gateCount ≤ c.val
    · rw [dif_pos hc, if_pos hc, eqD_eq, hN.h2, hN.hR]; rfl
    · rw [dif_neg hc, if_neg hc, trueD_eq, hN.h2]

lemma eraseD_eq (e : ℕ) : (H.erasePreds e).map (pcode pn) = eraseD (hdOf H o1 o2) e := by
  have c1 := cc1_hdOf' H o1 o2; have c2 := cc2_hdOf' H o1 o2
  unfold Half.erasePreds eraseD
  rw [List.map_append, List.map_append, c1, c2]
  congr 1; congr 1
  · apply map_finRange_code
    intro c
    simp only [hdOf, length_gcodes]
    exact (cellD_eq pn _ _ _ (locD_agree H.C1 pn _ H.e1 (o2 + n + H.C2.gateCount) o1
      (fun j => by rw [hN.h2]; simp [ocC]; omega) hN.h1 c) (locD_tag ..)).trans
      (by rw [hN.h1])
  · apply map_finRange_code
    intro c
    simp only [hdOf, length_gcodes]
    exact (cellD_eq pn _ _ _ (locD_agree H.C2 pn _ H.e2 (o1 + n + H.C1.gateCount) o2
      (fun j => by rw [hN.h1]; simp [ocC]; omega) hN.h2 c) (locD_tag ..)).trans
      (by rw [hN.h2])
  · apply map_finRange_code
    intro j
    simp only [hdOf]
    split_ifs
    · rw [blankD_eq, hN.hR]
    · rw [eqD_eq, hN.hR, hN.h1]; rfl

/-- **The predicates of a half from its data.** -/
theorem predsH_eq (k : ℕ) : (H.preds k).map (pcode pn) = predsH (hdOf H o1 o2) k := by
  unfold Half.preds predsH
  rw [cc1_hdOf' H o1 o2, cc2_hdOf' H o1 o2]
  split_ifs
  · exact fillD_eq H pn hN k
  · exact eraseD_eq H pn hN _

lemma numbered_swap : Numbered H.swap pn o2 o1 := ⟨hN.hR, hN.h2, hN.h1⟩

omit hN in
lemma hdOf_swap : hdOf H.swap o2 o1 = swapD (hdOf H o1 o2) := rfl

end Half


/-! ### Rule codes -/

/-- Rule codes: addresses, position, value table, existence table. -/
abbrev RC := (ℕ × ℕ × ℕ) × ℕ × List Bool × List Bool

def clearD (p : ℕ) : RC := ((p, p, p), p, tblT 0, tblT 5)
def dummyD : RC := ((0, 0, 0), 0, tblT 6, tblT 6)
def cellRD (p : ℕ) (L : (ℕ × ℕ × ℕ) × ℕ) : RC := (L.1, p, tblT L.2, tblT 5)

/-- The step forward from `k` of a half. -/
def advD (h : HD) (k : ℕ) : RC :=
  if k < cc1 h then cellRD (h.2.1.2 + k) (locD h.1 h.2.1.1 0 h.2.1.2 k)
  else if k < cc1 h + cc2 h then
    (if h.1 + h.2.2.1.1.length ≤ k - cc1 h then
      ((h.2.2.2 + h.2.2.1.2[k - cc1 h - h.1 - h.2.2.1.1.length]?.getD 0,
        k - cc1 h - h.1 - h.2.2.1.1.length, k - cc1 h - h.1 - h.2.2.1.1.length),
        h.2.2.2 + (k - cc1 h), tblT 0, tblT 4)
    else cellRD (h.2.2.2 + (k - cc1 h))
      (locD h.1 h.2.2.1 (h.2.1.2 + h.1 + h.2.1.1.1.length) h.2.2.2 (k - cc1 h)))
  else if k - (cc1 h + cc2 h) < h.1 then clearD (k - (cc1 h + cc2 h))
  else dummyD

/-- The step back from `k` of a half. -/
def retD (h : HD) (k : ℕ) : RC :=
  if k = 0 then dummyD
  else if k ≤ cc1 h then clearD (h.2.1.2 + (k - 1))
  else if k ≤ cc1 h + cc2 h then clearD (h.2.2.2 + (k - 1 - cc1 h))
  else if k - (cc1 h + cc2 h) ≤ h.1 then
    ((h.2.1.2 + (k - (cc1 h + cc2 h) - 1), h.2.1.2 + (k - (cc1 h + cc2 h) - 1),
      h.2.1.2 + (k - (cc1 h + cc2 h) - 1)), k - (cc1 h + cc2 h) - 1, tblT 0, tblT 5)
  else dummyD

lemma clearD_eq [DecidableEq Pos] (pn : Pos → ℕ) (p : Pos) :
    rcode pn (clearRule p) = clearD (pn p) := by
  unfold rcode clearD; rw [tblT_eq (by omega), tblT_eq (by omega)]; rfl

section Rules
variable [DecidableEq Pos] {n : ℕ} (H : Half n Pos) (pn : Pos → ℕ) {o1 o2 : ℕ}
  (hN : Numbered H pn o1 o2)
include hN

lemma dummyD_eq : rcode pn H.dummy = dummyD := by
  unfold rcode dummyD Half.dummy
  rw [tblT_eq (by omega)]
  simp only [hN.hR]
  rfl

omit hN in
lemma cellRD_eq (p : Pos) (L : (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool))
    (D : (ℕ × ℕ × ℕ) × ℕ) (hL : LocAgree pn L D) (hD : D.2 ≤ 3) :
    rcode pn ⟨L.1, p, L.2, fun _ => true⟩ = cellRD (pn p) D := by
  unfold rcode cellRD
  rw [tblT_eq (by omega), tblT_eq (by omega), hL.1, tbl_congr hL.2]
  rfl

/-- **The step forward of a half from its data.** -/
theorem advD_eq (k : ℕ) : rcode pn (H.advRule k) = advD (hdOf H o1 o2) k := by
  unfold Half.advRule advD
  rw [cc1_hdOf' H o1 o2, cc2_hdOf' H o1 o2, show (hdOf H o1 o2).1 = n from rfl]
  by_cases h1 : k < cc H.C1
  · rw [dif_pos h1, if_pos h1]
    exact (cellRD_eq pn _ _ _ (locD_agree H.C1 pn H.R H.e1 0 o1
      (fun j => by simp [hN.hR]) hN.h1 ⟨k, h1⟩) (locD_tag ..)).trans (by rw [hN.h1]; rfl)
  rw [dif_neg h1, if_neg h1]
  by_cases h2 : k < cc H.C1 + cc H.C2
  · rw [dif_pos h2, if_pos h2]
    unfold Half.c2Rule
    simp only [hdOf, length_gcodes]
    by_cases hoc : n + H.C2.gateCount ≤ k - cc H.C1
    · rw [dif_pos hoc, if_pos hoc]
      have hk : k - cc H.C1 - n - H.C2.gateCount < n := by
        have : cc H.C2 = n + H.C2.gateCount + n := rfl
        omega
      unfold rcode
      rw [tblT_eq (by omega), tblT_eq (by omega)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hN.h2, hN.hR, Half.oj, wC]
      rw [outs_getD H.C2 _ hk]
      rfl
    · rw [dif_neg hoc, if_neg hoc]
      exact (cellRD_eq pn _ _ _ (locD_agree H.C2 pn _ H.e2 (o1 + n + H.C1.gateCount) o2
        (fun j => by rw [hN.h1]; simp [ocC]; omega) hN.h2 ⟨k - cc H.C1, by omega⟩)
        (locD_tag ..)).trans (by rw [hN.h2])
  rw [dif_neg h2, if_neg h2]
  by_cases h3 : k - (cc H.C1 + cc H.C2) < n
  · rw [dif_pos h3, if_pos h3, clearD_eq, hN.hR]
  · rw [dif_neg h3, if_neg h3, dummyD_eq H pn hN]

/-- **The step back of a half from its data.** -/
theorem retD_eq (k : ℕ) : rcode pn (H.retRule k) = retD (hdOf H o1 o2) k := by
  unfold Half.retRule retD
  rw [cc1_hdOf' H o1 o2, cc2_hdOf' H o1 o2, show (hdOf H o1 o2).1 = n from rfl]
  by_cases h0 : k = 0
  · rw [dif_pos h0, if_pos h0, dummyD_eq H pn hN]
  rw [dif_neg h0, if_neg h0]
  by_cases h1 : k ≤ cc H.C1
  · rw [dif_pos h1, if_pos h1, clearD_eq, hN.h1]; rfl
  rw [dif_neg h1, if_neg h1]
  by_cases h2 : k ≤ cc H.C1 + cc H.C2
  · rw [dif_pos h2, if_pos h2, clearD_eq, hN.h2]; rfl
  rw [dif_neg h2, if_neg h2]
  by_cases h3 : k - (cc H.C1 + cc H.C2) ≤ n
  · rw [dif_pos h3, if_pos h3]
    unfold rcode Half.restoreRule
    rw [tblT_eq (by omega), tblT_eq (by omega)]
    simp only [hN.h1, hN.hR, inC, hdOf]
    rfl
  · rw [dif_neg h3, if_neg h3, dummyD_eq H pn hN]

end Rules

/-! ### The glued graph -/

/-- Steps of a half. -/
def TG (h : HD) : ℕ := cc1 h + cc2 h + h.1

/-- The predicates of the glued graph at stage `s`. -/
def predsG (h : HD) (s : ℕ) : List ((ℕ × ℕ × ℕ) × List Bool) :=
  if s ≤ TG h then predsH h s else predsH (swapD h) (2 * TG h - s)

/-- The successor rule of the glued graph at stage `s`. -/
def rsG (h : HD) (s : ℕ) : RC :=
  if s < TG h then advD h s else retD (swapD h) (2 * TG h - s)

/-- The predecessor rule of the glued graph at stage `s`. -/
def rpG (h : HD) (s : ℕ) : RC :=
  if s = 0 then advD (swapD h) 0
  else if s ≤ TG h then retD h s else advD (swapD h) (2 * TG h - s)

section Glue
variable [DecidableEq Pos] [Fintype Pos] {n : ℕ} (H : Half n Pos) (pn : Pos → ℕ) {o1 o2 : ℕ}
  (hN : Numbered H pn o1 o2)
include hN

omit [Fintype Pos] hN in
lemma TG_hdOf : TG (hdOf H o1 o2) = H.T := by
  unfold TG Half.T; rw [cc1_hdOf', cc2_hdOf']; rfl

theorem predsG_eq (s : Fin H.glue.L) :
    (H.glue.preds s).map (pcode pn) = predsG (hdOf H o1 o2) s.val := by
  change ((if s.val ≤ H.T then H.preds s.val else H.swap.preds (2 * H.T - s.val))).map _ = _
  unfold predsG
  rw [TG_hdOf]
  split_ifs
  · exact predsH_eq H pn hN _
  · rw [← hdOf_swap H]; exact predsH_eq H.swap pn (numbered_swap H pn hN) _

theorem rsG_eq (s : Fin H.glue.L) :
    rcode pn (H.glue.rs s) = rsG (hdOf H o1 o2) s.val := by
  change rcode pn (if s.val < H.T then H.advRule s.val else H.swap.retRule (2 * H.T - s.val)) = _
  unfold rsG
  rw [TG_hdOf]
  split_ifs
  · exact advD_eq H pn hN _
  · rw [← hdOf_swap H]; exact retD_eq H.swap pn (numbered_swap H pn hN) _

theorem rpG_eq (s : Fin H.glue.L) :
    rcode pn (H.glue.rp s) = rpG (hdOf H o1 o2) s.val := by
  change rcode pn (if s.val = 0 then H.swap.advRule 0
    else if s.val ≤ H.T then H.retRule s.val else H.swap.advRule (2 * H.T - s.val)) = _
  unfold rpG
  rw [TG_hdOf]
  split_ifs
  · rw [← hdOf_swap H]; exact advD_eq H.swap pn (numbered_swap H pn hN) _
  · exact retD_eq H pn hN _
  · rw [← hdOf_swap H]; exact advD_eq H.swap pn (numbered_swap H pn hN) _

end Glue

/-! ### The instance -/

variable (E : EndOfLine)

/-- The position numbers of the transcript graph. -/
def pnE : TPos E → ℕ
  | Sum.inl j => j.val
  | Sum.inr (Sum.inl c) => E.n + c.val
  | Sum.inr (Sum.inr c) => E.n + (cc E.S + c.val)

/-- `numE` is `pnE` shifted past the stage bits. -/
theorem numE_pnE (p : TPos E) : (Asm.numE E (Sum.inr p)).val = (graph E).L - 1 + pnE E p := by
  rw [Asm.numE_val]; rcases p with j | c | c <;> rfl

lemma numbered_fwd : Numbered (fwd E) (pnE E) E.n (E.n + cc E.S) :=
  ⟨fun _ => rfl, fun _ => rfl, fun c => by simp [pnE]; omega⟩

/-- The forward half data from the encoded instance. -/
def hE (l : List Bool) : HD :=
  ((decE l).1.1, (((decE l).1.2.1, (decE l).1.2.2.1), (decE l).1.1),
    (((decE l).2.2.1, (decE l).2.2.2.1),
      (decE l).1.1 + ((decE l).1.1 + (decE l).1.2.1.length + (decE l).1.1)))

lemma hE_encode : hE E.encode = hdOf (fwd E) E.n (E.n + cc E.S) := by
  unfold hE; rw [decE_encode]; simp [hdOf, cc, length_gcodes]

/-- The predicate codes of stage `s` from the encoded instance. -/
def predsE (l : List Bool) (s : ℕ) : List ((ℕ × ℕ × ℕ) × List Bool) := predsG (hE l) s
/-- The successor rule code of stage `s` from the encoded instance. -/
def rsE (l : List Bool) (s : ℕ) : RC := rsG (hE l) s
/-- The predecessor rule code of stage `s` from the encoded instance. -/
def rpE (l : List Bool) (s : ℕ) : RC := rpG (hE l) s

/-- **The predicates of `graph E` from `E.encode`.** -/
theorem predsE_eq (s : Fin (graph E).L) :
    ((graph E).preds s).map (pcode (pnE E)) = predsE E.encode s.val := by
  unfold predsE; rw [hE_encode]; exact predsG_eq _ _ (numbered_fwd E) s

/-- **The successor rules of `graph E` from `E.encode`.** -/
theorem rsE_eq (s : Fin (graph E).L) : rcode (pnE E) ((graph E).rs s) = rsE E.encode s.val := by
  unfold rsE; rw [hE_encode]; exact rsG_eq _ _ (numbered_fwd E) s

/-- **The predecessor rules of `graph E` from `E.encode`.** -/
theorem rpE_eq (s : Fin (graph E).L) : rcode (pnE E) ((graph E).rp s) = rpE E.encode s.val := by
  unfold rpE; rw [hE_encode]; exact rpG_eq _ _ (numbered_fwd E) s

/-- The predicate count of stage `s`, from the codes. -/
theorem length_predsE (s : Fin (graph E).L) :
    ((graph E).preds s).length = (predsE E.encode s.val).length := by
  rw [← predsE_eq]; exact (List.length_map _).symm

end Lemmata.PolyhedralPPAD.GraphData

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.GraphData

open Superstring.BitCode Superstring.BitCode.Poly ParseGates

@[fun_prop] theorem iteP {α β : Type} [Coded α] [Coded β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : Poly fun a => decide (p a)) (hf : Poly f) (hg : Poly g) :
    Poly fun a => if p a then f a else g a := by
  convert Poly.ite hp hf hg using 2 with a
  by_cases h : p a <;> simp [h]

@[fun_prop] theorem andP {α : Type} [Coded α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly fun a => decide (p a)) (hq : Poly fun a => decide (q a)) :
    Poly fun a => decide (p a ∧ q a) := by
  convert Poly.and.comp (hp.pair hq) using 2 with a
  simp [Bool.decide_and]

theorem poly_tblT : Poly tblT := by
  unfold tblT; fun_prop

@[fun_prop] theorem tblTFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => tblT (f a)) := poly_tblT.comp hf

theorem poly_gateD : Poly (fun p : ℕ × (ℕ × ℕ × ℕ) => gateD p.1 p.2) := by
  unfold gateD; fun_prop

@[fun_prop] theorem gateDFn {α : Type} [Coded α] {f : α → ℕ} {g : α → ℕ × ℕ × ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => gateD (f a) (g a)) := poly_gateD.comp (hf.pair hg)

theorem poly_locD : Poly (fun p : (ℕ × (List (ℕ × ℕ × ℕ) × List ℕ)) × (ℕ × ℕ × ℕ) =>
    locD p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold locD; fun_prop

@[fun_prop] theorem locDFn {α : Type} [Coded α] {n sb off k : α → ℕ}
    {d : α → List (ℕ × ℕ × ℕ) × List ℕ} (hn : Poly n) (hd : Poly d) (hs : Poly sb)
    (ho : Poly off) (hk : Poly k) : Poly (fun a => locD (n a) (d a) (sb a) (off a) (k a)) :=
  poly_locD.comp ((hn.pair hd).pair (hs.pair (ho.pair hk)))

theorem poly_cellD : Poly (fun p : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => cellD p.1 p.2) := by
  unfold cellD; fun_prop

@[fun_prop] theorem cellDFn {α : Type} [Coded α] {f : α → ℕ} {g : α → (ℕ × ℕ × ℕ) × ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => cellD (f a) (g a)) := poly_cellD.comp (hf.pair hg)

@[fun_prop] theorem blankDFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => blankD (f a)) := by unfold blankD; fun_prop
@[fun_prop] theorem trueDFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => trueD (f a)) := by unfold trueD; fun_prop
@[fun_prop] theorem eqDFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => eqD (f a) (g a)) := by unfold eqD; fun_prop

@[fun_prop] theorem cc1Fn {α : Type} [Coded α] {f : α → HD} (hf : Poly f) :
    Poly (fun a => cc1 (f a)) := by unfold cc1; fun_prop
@[fun_prop] theorem cc2Fn {α : Type} [Coded α] {f : α → HD} (hf : Poly f) :
    Poly (fun a => cc2 (f a)) := by unfold cc2; fun_prop

theorem poly_fillD : Poly (fun p : HD × ℕ => fillD p.1 p.2) := by
  unfold fillD
  have m1 := mapFn (f := fun q : (HD × ℕ) × ℕ => if q.2 < q.1.2 then
      cellD (q.1.1.2.1.2 + q.2) (locD q.1.1.1 q.1.1.2.1.1 0 q.1.1.2.1.2 q.2)
      else blankD (q.1.1.2.1.2 + q.2)) (xs := fun p : HD × ℕ => List.range (cc1 p.1))
    (by fun_prop) (by fun_prop)
  have m2 := mapFn (f := fun q : (HD × ℕ) × ℕ => if cc1 q.1.1 + q.2 < q.1.2 then
      cellD (q.1.1.2.2.2 + q.2) (locD q.1.1.1 q.1.1.2.2.1
        (q.1.1.2.1.2 + q.1.1.1 + q.1.1.2.1.1.1.length) q.1.1.2.2.2 q.2)
      else blankD (q.1.1.2.2.2 + q.2)) (xs := fun p : HD × ℕ => List.range (cc2 p.1))
    (by fun_prop) (by fun_prop)
  have m3 := mapFn (f := fun q : (HD × ℕ) × ℕ =>
      if cc1 q.1.1 + q.2 < q.1.2 ∧ q.1.1.1 + q.1.1.2.2.1.1.length ≤ q.2 then
      eqD (q.1.1.2.2.2 + q.2) (q.2 - q.1.1.1 - q.1.1.2.2.1.1.length) else trueD (q.1.1.2.2.2 + q.2))
    (xs := fun p : HD × ℕ => List.range (cc2 p.1)) (by fun_prop) (by fun_prop)
  exact append.comp ((append.comp (m1.pair m2)).pair m3)

theorem poly_eraseD : Poly (fun p : HD × ℕ => eraseD p.1 p.2) := by
  unfold eraseD
  have m1 := mapFn (f := fun q : (HD × ℕ) × ℕ =>
      cellD (q.1.1.2.1.2 + q.2) (locD q.1.1.1 q.1.1.2.1.1
        (q.1.1.2.2.2 + q.1.1.1 + q.1.1.2.2.1.1.length) q.1.1.2.1.2 q.2))
    (xs := fun p : HD × ℕ => List.range (cc1 p.1)) (by fun_prop) (by fun_prop)
  have m2 := mapFn (f := fun q : (HD × ℕ) × ℕ =>
      cellD (q.1.1.2.2.2 + q.2) (locD q.1.1.1 q.1.1.2.2.1
        (q.1.1.2.1.2 + q.1.1.1 + q.1.1.2.1.1.1.length) q.1.1.2.2.2 q.2))
    (xs := fun p : HD × ℕ => List.range (cc2 p.1)) (by fun_prop) (by fun_prop)
  have m3 := mapFn (f := fun q : (HD × ℕ) × ℕ =>
      if q.2 < q.1.2 then blankD q.2 else eqD q.2 (q.1.1.2.1.2 + q.2))
    (xs := fun p : HD × ℕ => List.range p.1.1) (by fun_prop) (by fun_prop)
  exact append.comp ((append.comp (m1.pair m2)).pair m3)

@[fun_prop] theorem fillDFn {α : Type} [Coded α] {f : α → HD} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => fillD (f a) (g a)) := poly_fillD.comp (hf.pair hg)
@[fun_prop] theorem eraseDFn {α : Type} [Coded α] {f : α → HD} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => eraseD (f a) (g a)) := poly_eraseD.comp (hf.pair hg)
@[fun_prop] theorem swapDFn {α : Type} [Coded α] {f : α → HD} (hf : Poly f) :
    Poly (fun a => swapD (f a)) := by unfold swapD; fun_prop
@[fun_prop] theorem TGFn {α : Type} [Coded α] {f : α → HD} (hf : Poly f) :
    Poly (fun a => TG (f a)) := by unfold TG; fun_prop

theorem poly_predsH : Poly (fun p : HD × ℕ => predsH p.1 p.2) := by
  unfold predsH; fun_prop

@[fun_prop] theorem predsHFn {α : Type} [Coded α] {f : α → HD} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => predsH (f a) (g a)) := poly_predsH.comp (hf.pair hg)

@[fun_prop] theorem clearDFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => clearD (f a)) := by unfold clearD; fun_prop
@[fun_prop] theorem cellRDFn {α : Type} [Coded α] {f : α → ℕ} {g : α → (ℕ × ℕ × ℕ) × ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => cellRD (f a) (g a)) := by
  unfold cellRD; fun_prop

theorem poly_advD : Poly (fun p : HD × ℕ => advD p.1 p.2) := by
  unfold advD dummyD; fun_prop

theorem poly_retD : Poly (fun p : HD × ℕ => retD p.1 p.2) := by
  unfold retD dummyD; fun_prop

@[fun_prop] theorem advDFn {α : Type} [Coded α] {f : α → HD} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => advD (f a) (g a)) := poly_advD.comp (hf.pair hg)
@[fun_prop] theorem retDFn {α : Type} [Coded α] {f : α → HD} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => retD (f a) (g a)) := poly_retD.comp (hf.pair hg)

theorem poly_predsG : Poly (fun p : HD × ℕ => predsG p.1 p.2) := by
  unfold predsG; fun_prop
theorem poly_rsG : Poly (fun p : HD × ℕ => rsG p.1 p.2) := by
  unfold rsG; fun_prop
theorem poly_rpG : Poly (fun p : HD × ℕ => rpG p.1 p.2) := by
  unfold rpG; fun_prop

theorem poly_hE : Poly hE := by
  have h : Poly (fun d : (ℕ × List (ℕ × ℕ × ℕ) × List ℕ × List Bool) ×
      (ℕ × List (ℕ × ℕ × ℕ) × List ℕ × List Bool) =>
      ((d.1.1, ((d.1.2.1, d.1.2.2.1), d.1.1),
        ((d.2.2.1, d.2.2.2.1), d.1.1 + (d.1.1 + d.1.2.1.length + d.1.1))) : HD)) := by
    fun_prop
  exact Poly.comp (g := _) h poly_decE

section
attribute [local irreducible] hE predsG rsG rpG

/-- **The predicate codes of a stage from `E.encode` in polynomial time.** -/
theorem poly_predsE : Poly (fun p : List Bool × ℕ => predsE p.1 p.2) := by
  unfold predsE
  exact Poly.comp (g := fun p : HD × ℕ => predsG p.1 p.2) poly_predsG
    ((Poly.comp (g := hE) poly_hE fst).pair snd)
/-- **The successor rule code of a stage from `E.encode` in polynomial time.** -/
theorem poly_rsE : Poly (fun p : List Bool × ℕ => rsE p.1 p.2) := by
  unfold rsE
  exact Poly.comp (g := fun p : HD × ℕ => rsG p.1 p.2) poly_rsG
    ((Poly.comp (g := hE) poly_hE fst).pair snd)
/-- **The predecessor rule code of a stage from `E.encode` in polynomial time.** -/
theorem poly_rpE : Poly (fun p : List Bool × ℕ => rpE p.1 p.2) := by
  unfold rpE
  exact Poly.comp (g := fun p : HD × ℕ => rpG p.1 p.2) poly_rpG
    ((Poly.comp (g := hE) poly_hE fst).pair snd)

end

end Lemmata.PolyhedralPPAD.GraphData
