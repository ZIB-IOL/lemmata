module

public import Lemmata.PolyhedralPPAD.Complexity.ParseEOL
public import Lemmata.PolyhedralPPAD.Graph.Cells

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Decoding the gates of an encoded circuit

Level III, builder: graph data from `E.encode`, first piece. `parseC` reads only the counts of
an encoded circuit and skips its gates. Here the gates and the outputs are decoded, as plain
numeric codes, by an explicit `Poly` program on the bit string.

A gate is coded by `gcode g = (tag, a, b)`: tag `0` (and), `1` (or), `2` (not, `b = 0`), and
the wire indices `a`, `b`. All numerals are read with the capped reader `readNat` of
`ParseEOL`, so on a malformed input every decoded value is at most the budget `B`
(`rdG_le`, `rd_le`), and the decoder stays polynomial on all inputs. The `i`-th gate is read
at the position reached by skipping `i` gates with `skG` (`skG^[i]`); this costs a quadratic
number of skips, and needs no accumulator invariant.

* `rdG_enc`: one gate is decoded to `gcode g` if its wire indices are at most `B`.
* `decC_enc`: `decC (B, C.encode ++ r) = (n, gate codes, output wires, r)` if
  `n + C.gateCount ≤ B`.
* `decE_encode`: both circuits of `E` from `E.encode`, with `B = |E.encode|`.
* Agreement with the semantics: `gEval_gcode` (a gate code evaluates as the gate),
  `wiresD_eq` / `evalD_eq` (the decoded data evaluates every wire and the output as
  `BooleanCircuit.wireValue` / `BooleanCircuit.eval`).
* Cost: `poly_rdG`, `poly_decC`, `poly_decE`.
-/

namespace Lemmata.PolyhedralPPAD.ParseGates

open ParseEOL

/-! ### Gate codes and their semantics -/

/-- The numeric code of a gate: `(tag, a, b)`. -/
def gcode {m : ℕ} : BooleanGate (Fin m) → ℕ × ℕ × ℕ
  | .and a b => (0, a.val, b.val)
  | .or a b => (1, a.val, b.val)
  | .not a => (2, a.val, 0)

/-- Evaluate a gate code against wire values. -/
def gEval (v : ℕ → Bool) (c : ℕ × ℕ × ℕ) : Bool :=
  if c.1 = 0 then v c.2.1 && v c.2.2 else if c.1 = 1 then v c.2.1 || v c.2.2 else !v c.2.1

/-- **A gate code evaluates as the gate.** -/
theorem gEval_gcode {m : ℕ} (g : BooleanGate (Fin m)) (v : ℕ → Bool) :
    gEval v (gcode g) = g.eval (fun w => v w.val) := by
  cases g <;> rfl

/-- A gate code reads only wires below `k`. -/
def gBelow (k : ℕ) (c : ℕ × ℕ × ℕ) : Prop := c.2.1 < k ∧ c.2.2 < k

lemma gBelow_gcode {m : ℕ} (g : BooleanGate (Fin m)) : gBelow m (gcode g) := by
  cases g with
  | and a b => exact ⟨a.isLt, b.isLt⟩
  | or a b => exact ⟨a.isLt, b.isLt⟩
  | not a => exact ⟨a.isLt, by have := a.isLt; simp only [gcode]; omega⟩

/-! ### Reading one gate -/

/-- Decode one gate `encodeNat i ++ g.encode` at the head of the state. -/
def rdG (q : ℕ × List Bool) : ℕ × ℕ × ℕ :=
  if (rd q).2.headD false then (2, (rd (q.1, (rd q).2.drop 2)).1, 0)
  else (if ((rd q).2.drop 1).headD false then 1 else 0, (rd (q.1, (rd q).2.drop 2)).1,
    (rd (q.1, (rd (q.1, (rd q).2.drop 2)).2)).1)

/-- **Decoding one gate.** -/
theorem rdG_enc {m : ℕ} (B i : ℕ) (g : BooleanGate (Fin m)) (hg : ∀ w : Fin m, w.val ≤ B)
    (r : List Bool) : rdG (B, (encodeNat i ++ g.encode) ++ r) = gcode g := by
  unfold rdG
  simp only [rd, List.append_assoc, readNat_enc]
  cases g with
  | and a b =>
      simp [BooleanGate.encode, readNat_enc, gcode, min_eq_left (hg a), min_eq_left (hg b)]
  | or a b =>
      simp [BooleanGate.encode, readNat_enc, gcode, min_eq_left (hg a), min_eq_left (hg b)]
  | not a => simp [BooleanGate.encode, readNat_enc, gcode, min_eq_left (hg a)]

/-! ### Iterated skips over a list -/

lemma iterate_drop {α : Type} (step : ℕ × List Bool → ℕ × List Bool) (f : α → List Bool)
    (B : ℕ) (hs : ∀ x r, step (B, f x ++ r) = (B, r)) :
    ∀ (xs : List α) (i : ℕ), i ≤ xs.length → ∀ r : List Bool,
      step^[i] (B, xs.flatMap f ++ r) = (B, (xs.drop i).flatMap f ++ r)
  | _, 0, _, _ => rfl
  | [], _ + 1, h, _ => by simp at h
  | x :: xs, i + 1, h, r => by
      rw [Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc, hs,
        iterate_drop step f B hs xs i (by simpa using h) r]
      rfl

/-- Reading the `i`-th item of a counted list by skipping `i` items. -/
lemma map_range_iterate {α β : Type} (step : ℕ × List Bool → ℕ × List Bool)
    (f : α → List Bool) (dec : α → β) (rdx : ℕ × List Bool → β) (B : ℕ)
    (hs : ∀ x r, step (B, f x ++ r) = (B, r)) (hd : ∀ x r, rdx (B, f x ++ r) = dec x)
    (xs : List α) (r : List Bool) :
    (List.range xs.length).map (fun i => rdx (step^[i] (B, xs.flatMap f ++ r))) =
      xs.map dec := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range,
    iterate_drop step f B hs xs i h1.le r, List.drop_eq_getElem_cons h1, List.flatMap_cons,
    List.append_assoc, hd]

/-! ### Decoding a circuit -/

/-- The state at the start of the gate list (its count not yet read). -/
def atGates (q : ℕ × List Bool) : ℕ × List Bool := skipL skN (q.1, (rd q).2)

/-- The state at the start of the output list. -/
def atOuts (q : ℕ × List Bool) : ℕ × List Bool := skipL skG (atGates q)

/-- After a count: the budget and the list body. -/
def body (q : ℕ × List Bool) : ℕ × List Bool := (q.1, (rd q).2)

/-- **The decoded circuit**: inputs, gate codes, output wires, rest of the input. -/
def decC (q : ℕ × List Bool) : ℕ × List (ℕ × ℕ × ℕ) × List ℕ × List Bool :=
  ((rd q).1,
    (List.range (rd (atGates q)).1).map (fun i => rdG (skG^[i] (body (atGates q)))),
    (List.range (rd (atOuts q)).1).map (fun j => (rd (skN^[j] (body (atOuts q)))).1),
    (skipL skN (atOuts q)).2)

/-- The gate codes of a circuit. -/
def gcodes {n : ℕ} (C : BooleanCircuit n) : List (ℕ × ℕ × ℕ) :=
  (List.finRange C.gateCount).map fun i => gcode (C.gate i)

/-- The output wires of a circuit. -/
def outs {n : ℕ} (C : BooleanCircuit n) : List ℕ :=
  (List.finRange n).map fun j => (C.output j).val

lemma length_gcodes {n : ℕ} (C : BooleanCircuit n) : (gcodes C).length = C.gateCount := by
  simp [gcodes]

lemma length_outs {n : ℕ} (C : BooleanCircuit n) : (outs C).length = n := by simp [outs]

lemma gcodes_get {n : ℕ} (C : BooleanCircuit n) (i : ℕ) (h : i < C.gateCount) :
    (gcodes C)[i]'(by rw [length_gcodes]; exact h) = gcode (C.gate ⟨i, h⟩) := by
  have e : (List.finRange C.gateCount)[i]'(by simpa using h) = ⟨i, h⟩ := Fin.ext (by simp)
  simp only [gcodes, List.getElem_map]
  rw [e]

lemma outs_get {n : ℕ} (C : BooleanCircuit n) (j : ℕ) (h : j < n) :
    (outs C)[j]'(by rw [length_outs]; exact h) = (C.output ⟨j, h⟩).val := by
  simp [outs]

/-- **Decoding a circuit.** -/
theorem decC_enc {n : ℕ} (C : BooleanCircuit n) (B : ℕ) (hB : n + C.gateCount ≤ B)
    (r : List Bool) : decC (B, C.encode ++ r) = (n, gcodes C, outs C, r) := by
  have hC : C.encode ++ r = encodeNat n ++ (encodeList encodeNat (List.range n) ++
      (encodeList (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
        (List.finRange C.gateCount) ++
        (encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n) ++ r))) := by
    simp only [BooleanCircuit.encode, List.append_assoc]
  have hg : atGates (B, C.encode ++ r) =
      (B, encodeList (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
        (List.finRange C.gateCount) ++
        (encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n) ++ r)) := by
    unfold atGates
    rw [hC, rd_enc, min_eq_left (by omega)]
    exact skipL_enc skN encodeNat B (fun x r => skN_enc B x r) _ (by simp; omega) _
  have ho : atOuts (B, C.encode ++ r) =
      (B, encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n) ++ r) := by
    unfold atOuts
    rw [hg]
    exact skipL_enc skG _ B (fun x r => skG_enc B _ _ r) _ (by simp; omega) _
  unfold decC
  rw [hg, ho, hC, rd_enc, min_eq_left (by omega)]
  simp only [body]
  rw [rd_encList, rd_encList, min_eq_left (by simp; omega), min_eq_left (by simp; omega)]
  rw [skipL_enc skN (fun i : Fin n => encodeNat (C.output i).val) B (fun x r => skN_enc B _ r) _
    (by simp; omega)]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · have := map_range_iterate skG
      (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
      (fun i => gcode (C.gate i)) rdG B (fun x r => skG_enc B _ _ r)
      (fun x r => rdG_enc B _ _ (fun w => by have := w.isLt; have := x.isLt; omega) r)
      (List.finRange C.gateCount)
      (encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n) ++ r)
    simpa [gcodes] using this
  · have := map_range_iterate skN (fun i : Fin n => encodeNat (C.output i).val)
      (fun i => (C.output i).val) (fun q => (rd q).1) B (fun x r => skN_enc B _ r)
      (fun x r => by
        simp only [rd_enc]; exact min_eq_left (by have := (C.output x).isLt; omega))
      (List.finRange n) r
    simpa [outs] using this

/-! ### Both circuits of an instance -/

lemma n_gc_le_circuit {n : ℕ} (C : BooleanCircuit n) : n + C.gateCount ≤ C.encode.length := by
  have h1 := length_flatMap_ge encodeNat length_encodeNat_pos (List.range n)
  have h2 := length_flatMap_ge
    (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
    (fun i => by simp only [List.length_append]; have := length_encodeNat_pos (n + i.val); omega)
    (List.finRange C.gateCount)
  simp only [List.length_range, List.length_finRange] at h1 h2
  simp only [BooleanCircuit.encode, encodeList, List.length_append]; omega

/-- Both decoded circuits from the encoded instance, with budget `|l|`. -/
def decE (l : List Bool) :
    (ℕ × List (ℕ × ℕ × ℕ) × List ℕ × List Bool) × (ℕ × List (ℕ × ℕ × ℕ) × List ℕ × List Bool) :=
  (decC (l.length, l), decC (l.length, (decC (l.length, l)).2.2.2))

/-- **Both circuits of `E` from `E.encode`.** -/
theorem decE_encode (E : EndOfLine) :
    decE E.encode = ((E.n, gcodes E.S, outs E.S, E.P.encode), (E.n, gcodes E.P, outs E.P, [])) := by
  have hS := n_gc_le_circuit E.S
  have hP := n_gc_le_circuit E.P
  have hl : E.encode.length = E.S.encode.length + E.P.encode.length := by
    simp [EndOfLine.encode]
  have h1 : decC (E.encode.length, E.encode) = (E.n, gcodes E.S, outs E.S, E.P.encode) :=
    decC_enc E.S _ (by omega) E.P.encode
  have h2 : decC (E.encode.length, E.P.encode) = (E.n, gcodes E.P, outs E.P, []) := by
    have := decC_enc E.P E.encode.length (by omega) []
    rwa [List.append_nil] at this
  unfold decE
  rw [h1]
  dsimp only
  rw [h2]

/-! ### Semantics of the decoded data -/

/-- One gate step: append the value of the next gate to the wire values. -/
def wStep (w : List Bool) (c : ℕ × ℕ × ℕ) : List Bool := w ++ [gEval (fun k => w.getD k false) c]

/-- All wire values from inputs `x` and gate codes `gs`. -/
def wiresD (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : List Bool := gs.foldl wStep x

/-- The outputs from the decoded data. -/
def evalD (gs : List (ℕ × ℕ × ℕ)) (os : List ℕ) (x : List Bool) : List Bool :=
  os.map fun o => (wiresD gs x).getD o false

lemma length_foldl_wStep (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) :
    (gs.foldl wStep x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [wStep]; omega

lemma getD_foldl_wStep (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (gs.foldl wStep x).getD k false = x.getD k false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih _ (by simp [wStep]; omega)]
      simp [wStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- **The decoded data evaluates every wire as the circuit.** -/
theorem wiresD_eq {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool) (k : ℕ)
    (hk : k < n + C.gateCount) :
    (wiresD (gcodes C) (List.ofFn x)).getD k false = C.wireValue x k := by
  -- strong induction on the number of gates processed
  suffices H : ∀ j ≤ C.gateCount, ∀ k < n + j,
      (((gcodes C).take j).foldl wStep (List.ofFn x)).getD k false = C.wireValue x k by
    have := H C.gateCount le_rfl k hk
    rwa [List.take_of_length_le (by rw [length_gcodes])] at this
  intro j
  induction j with
  | zero =>
      intro _ k hk
      rw [BooleanCircuit.wireValue, dif_pos (show k < n by omega)]
      simp only [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rw [dif_pos (show k < n by omega)]; rfl
  | succ j ih =>
      intro hj k hk
      have hjl : j < (gcodes C).length := by rw [length_gcodes]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hlen : (((gcodes C).take j).foldl wStep (List.ofFn x)).length = n + j := by
        rw [length_foldl_wStep]; simp; omega
      by_cases hkj : k < n + j
      · rw [← ih (by omega) k hkj]
        simp only [wStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      · have hkeq : k = n + j := by omega
        subst hkeq
        simp only [wStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rw [BooleanCircuit.wireValue, dif_neg (by omega), dif_pos (by omega), gcodes_get C j (by omega)]
        have e : (⟨n + j - n, by omega⟩ : Fin C.gateCount) = ⟨j, by omega⟩ := Fin.ext (by simp)
        rw [e, gEval_gcode]
        congr 1
        funext w
        have hw := w.isLt
        rw [← List.getD_eq_getElem?_getD, ih (by omega) w.val (by omega)]

/-- **The decoded data evaluates as the circuit.** -/
theorem evalD_eq {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool) :
    evalD (gcodes C) (outs C) (List.ofFn x) = List.ofFn (C.eval x) := by
  apply List.ext_getElem (by simp [evalD, length_outs])
  intro j h1 h2
  simp only [List.length_ofFn] at h2
  simp only [evalD, List.getElem_map, List.getElem_ofFn, BooleanCircuit.eval]
  rw [outs_get C j h2, wiresD_eq C x _ (C.output _).isLt]

end Lemmata.PolyhedralPPAD.ParseGates

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.ParseGates

open ParseEOL Superstring.BitCode Superstring.BitCode.Poly

lemma rd_fst_le (q : ℕ × List Bool) : (rd q).1 ≤ q.1 := by
  simp only [rd, readNat, binVal]
  have := foldl_capBit_le (((q.2.drop (lead q.2 + 1)).take (lead q.2)).reverse) (q.1, 0)
  simp only at this; omega

lemma rdG_le (q : ℕ × List Bool) : (rdG q).1 ≤ 2 ∧ (rdG q).2.1 ≤ q.1 ∧ (rdG q).2.2 ≤ q.1 := by
  unfold rdG
  have h1 := rd_fst_le (q.1, (rd q).2.drop 2)
  have h2 := rd_fst_le (q.1, (rd (q.1, (rd q).2.drop 2)).2)
  split_ifs <;> simp only at h1 h2 ⊢ <;> omega

section
attribute [local irreducible] rd skG skN skipL

theorem poly_rdG : Poly rdG := by
  have hl : Poly (fun q : ℕ × List Bool => (rd q).2) := snd.comp poly_rd
  have ha : Poly (fun q : ℕ × List Bool => rd (q.1, (rd q).2.drop 2)) :=
    poly_rd.comp (fst.pair (drop.comp ((const 2).pair hl)))
  have hb : Poly (fun q : ℕ × List Bool => (rd (q.1, (rd (q.1, (rd q).2.drop 2)).2)).1) :=
    fst.comp (poly_rd.comp (fst.pair (snd.comp ha)))
  have e : rdG = fun q => if (rd q).2.headD false then (2, (rd (q.1, (rd q).2.drop 2)).1, 0)
      else (if ((rd q).2.drop 1).headD false then 1 else 0, (rd (q.1, (rd q).2.drop 2)).1,
        (rd (q.1, (rd (q.1, (rd q).2.drop 2)).2)).1) := by
    funext q; unfold rdG; rfl
  rw [e]
  exact ite ((headD false).comp hl) ((const 2).pair ((fst.comp ha).pair (const 0)))
    ((ite ((headD false).comp (drop.comp ((const 1).pair hl))) (const 1) (const 0)).pair
      ((fst.comp ha).pair hb))

/-- An iterated skip, with the iteration count as input. -/
theorem poly_iter {step : ℕ × List Bool → ℕ × List Bool} (hs : Poly step)
    (h1 : ∀ q, (step q).1 = q.1) (h2 : ∀ q, (step q).2.length ≤ q.2.length) :
    Poly (fun p : ℕ × (ℕ × List Bool) => step^[p.1] p.2) :=
  hs.iterate (Polynomial.X) (by
    intro n q j _
    obtain ⟨e1, e2⟩ := iterate_shrink h1 h2 j q
    rw [← Prod.eta (step^[j] q)]
    rcases q with ⟨B, l⟩
    simp only at e1 e2
    simp only [bitSize_prod, bitSize_nat, Complexity.bitSize_bools, e1, Polynomial.eval_X]
    omega)

theorem poly_atGates : Poly atGates := by
  have e : atGates = fun q => skipL skN (q.1, (rd q).2) := rfl
  rw [e]
  exact Poly.comp (g := skipL skN) (poly_skipL poly_skN skN_fst length_skN)
    (fst.pair (snd.comp poly_rd))

theorem poly_atOuts : Poly atOuts := by
  have e : atOuts = fun q => skipL skG (atGates q) := rfl
  rw [e]
  exact Poly.comp (g := skipL skG) (poly_skipL poly_skG skG_fst length_skG) poly_atGates

theorem poly_body : Poly body := fst.pair (snd.comp poly_rd)

attribute [local irreducible] atGates atOuts body rdG

theorem poly_decC : Poly decC := by
  have iG := poly_iter poly_skG skG_fst length_skG
  have iN := poly_iter poly_skN skN_fst length_skN
  have fG : Poly (fun p : (ℕ × List Bool) × ℕ => rdG (skG^[p.2] p.1)) :=
    poly_rdG.comp (iG.comp (snd.pair fst))
  have fN : Poly (fun p : (ℕ × List Bool) × ℕ => (rd (skN^[p.2] p.1)).1) :=
    fst.comp (poly_rd.comp (iN.comp (snd.pair fst)))
  have mG : Poly (fun q : ℕ × List Bool =>
      (List.range (rd (atGates q)).1).map (fun i => rdG (skG^[i] (body (atGates q))))) :=
    Poly.comp (g := fun c : (ℕ × List Bool) × ℕ =>
        (List.range c.2).map (fun i => rdG (skG^[i] c.1)))
      (mapFn (fG.comp ((fst.comp fst).pair snd)) (range.comp snd))
      ((poly_body.comp poly_atGates).pair (fst.comp (poly_rd.comp poly_atGates)))
  have mN : Poly (fun q : ℕ × List Bool =>
      (List.range (rd (atOuts q)).1).map (fun j => (rd (skN^[j] (body (atOuts q)))).1)) :=
    Poly.comp (g := fun c : (ℕ × List Bool) × ℕ =>
        (List.range c.2).map (fun i => (rd (skN^[i] c.1)).1))
      (mapFn (fN.comp ((fst.comp fst).pair snd)) (range.comp snd))
      ((poly_body.comp poly_atOuts).pair (fst.comp (poly_rd.comp poly_atOuts)))
  have hr : Poly (fun q : ℕ × List Bool => (skipL skN (atOuts q)).2) :=
    snd.comp (Poly.comp (g := skipL skN) (poly_skipL poly_skN skN_fst length_skN) poly_atOuts)
  exact (fst.comp poly_rd).pair (mG.pair (mN.pair hr))

attribute [local irreducible] decC in
/-- **Both decoded circuits from the encoded instance in polynomial time.** -/
theorem poly_decE : Poly decE := by
  have h1 : Poly (fun l : List Bool => decC (l.length, l)) := poly_decC.comp (length.pair id)
  have h2 : Poly (fun l : List Bool => decC (l.length, (decC (l.length, l)).2.2.2)) :=
    poly_decC.comp (length.pair (snd.comp (snd.comp (snd.comp h1))))
  exact h1.pair h2

end

end Lemmata.PolyhedralPPAD.ParseGates
