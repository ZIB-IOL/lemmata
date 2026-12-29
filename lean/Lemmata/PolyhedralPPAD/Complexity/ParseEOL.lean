module

public import Lemmata.PolyhedralPPAD.Complexity.EncParams
public import Lemmata.PolyhedralPPAD.Assembly.Main

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Reading the size parameters off the encoded End-of-Line instance

The map
`E.encode ↦ |Bits (graph E)|`, in unary, is `Poly`. With `poly_params` it gives the
parameters `(κ, t, modulus)` of the encoding from `E.encode`.

The encoding is self-delimiting: `encodeNat m` is `|bits m|` ones, a zero, then the binary
digits of `m`. Binary numerals are converted to unary *capped* at a budget `B`
(`binVal`), so no intermediate is exponential. With `B = |E.encode|` the cap never binds on
the values that are used: `n` and the gate counts are at most the input length
(`n_le_length`, `gateCount_le_length`). Lists are skipped by iterating a one-item skip a
counted number of times (`skipL`).

* `readNat_enc`: `readNat B (encodeNat m ++ r) = (min m B, r)`.
* `parseC_enc`: `parseC (B, C.encode ++ r) = (n, C.gateCount, r)` if `n, C.gateCount ≤ B`.
* `bitsOf_encode`: `bitsOf E.encode = Fintype.card (Bits (graph E))`.
* `poly_bitsOf`, `poly_paramsOf`: both are `Poly`.
-/

namespace Lemmata.PolyhedralPPAD.ParseEOL

open Params Lookup LG

/-! ### Capped binary numerals -/

/-- One capped binary step `acc ↦ min B (2·acc + b)` (the budget `B` in the state). -/
def capBit (q : ℕ × ℕ) (b : Bool) : ℕ × ℕ := (q.1, min q.1 (2 * q.2 + if b then 1 else 0))

/-- The value of a little-endian numeral, capped at `B`. -/
def binVal (B : ℕ) (bs : List Bool) : ℕ := (bs.reverse.foldl capBit (B, 0)).2

lemma foldl_capBit_fst (bs : List Bool) (q : ℕ × ℕ) : (bs.foldl capBit q).1 = q.1 := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih]; rfl

lemma binVal_cons (B : ℕ) (b : Bool) (bs : List Bool) :
    binVal B (b :: bs) = min B (2 * binVal B bs + if b then 1 else 0) := by
  unfold binVal
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [capBit, foldl_capBit_fst]

lemma binVal_bits (B : ℕ) : ∀ m : ℕ, binVal B m.bits = min m B := by
  intro m
  induction m using Nat.binaryRec' with
  | zero => simp [binVal]
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn, binVal_cons, ih, Nat.bit_val]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
        ↓reduceIte] <;> omega

lemma foldl_capBit_le (bs : List Bool) (q : ℕ × ℕ) :
    (bs.foldl capBit q).2 ≤ Max.max q.2 q.1 := by
  induction bs generalizing q with
  | nil => exact le_max_left _ _
  | cons b bs ih =>
      rw [List.foldl_cons]
      refine le_trans (ih _) ?_
      simp only [capBit]
      exact max_le (le_trans (min_le_left _ _) (le_max_right _ _)) (le_max_right _ _)

/-! ### Reading one numeral -/

/-- The position of the first `false` (the length if there is none). -/
def lead (l : List Bool) : ℕ := leastB (l.length + 1) fun j => !(l[j]?.getD true)

/-- Read `encodeNat m`: its value capped at `B`, and the rest of the input. -/
def readNat (B : ℕ) (l : List Bool) : ℕ × List Bool :=
  (binVal B ((l.drop (lead l + 1)).take (lead l)), (l.drop (lead l + 1)).drop (lead l))

lemma lead_eq (l : List Bool) (k : ℕ) (hk : l[k]? = some false)
    (hj : ∀ j < k, l[j]? = some true) : lead l = k := by
  have hkl : k < l.length := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨h1, h2⟩ := leastB_spec (n := l.length + 1) (p := fun j => !(l[j]?.getD true))
    (k := k) (by omega) (by simp [hk])
  unfold lead
  apply le_antisymm
  · by_contra h
    have := h2 k (by omega)
    simp [hk] at this
  · by_contra h
    push Not at h
    simp [hj _ h] at h1

lemma lead_enc (k : ℕ) (r : List Bool) : lead (List.replicate k true ++ false :: r) = k := by
  apply lead_eq
  · simp [List.getElem?_append_right]
  · intro j hj
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]

/-- **Reading a numeral.** -/
theorem readNat_enc (B m : ℕ) (r : List Bool) :
    readNat B (encodeNat m ++ r) = (min m B, r) := by
  have he : encodeNat m ++ r = List.replicate m.bits.length true ++ false :: (m.bits ++ r) := by
    simp only [encodeNat, List.append_assoc, List.cons_append, List.nil_append]
  unfold readNat
  rw [he, lead_enc]
  have hd : (List.replicate m.bits.length true ++ false :: (m.bits ++ r)).drop
      (m.bits.length + 1) = m.bits ++ r := by
    rw [← List.singleton_append, ← List.append_assoc]
    exact List.drop_left' (by simp)
  rw [hd, List.take_left, List.drop_left, binVal_bits]

lemma length_readNat (B : ℕ) (l : List Bool) : (readNat B l).2.length ≤ l.length := by
  simp only [readNat, List.length_drop]; omega

/-! ### Skipping lists -/

/-- Read the first numeral of the state `(B, l)`. -/
def rd (q : ℕ × List Bool) : ℕ × List Bool := readNat q.1 q.2

/-- Skip one numeral. -/
def skN (q : ℕ × List Bool) : ℕ × List Bool := (q.1, (rd q).2)

/-- Skip one gate `encodeNat (n + i) ++ gate.encode`: the tag `true` marks `not`. -/
def skG (q : ℕ × List Bool) : ℕ × List Bool :=
  if (rd q).2.headD false then skN (q.1, (rd q).2.drop 2) else skN (skN (q.1, (rd q).2.drop 2))

/-- Skip a counted list: read its length, then iterate the one-item skip. -/
def skipL (step : ℕ × List Bool → ℕ × List Bool) (q : ℕ × List Bool) : ℕ × List Bool :=
  step^[(rd q).1] (q.1, (rd q).2)

lemma rd_enc (B m : ℕ) (r : List Bool) : rd (B, encodeNat m ++ r) = (min m B, r) :=
  readNat_enc B m r

lemma rd_encList {α : Type} (f : α → List Bool) (B : ℕ) (xs : List α) (r : List Bool) :
    rd (B, encodeList f xs ++ r) = (min xs.length B, xs.flatMap f ++ r) := by
  rw [encodeList, List.append_assoc, rd_enc]

lemma skN_enc (B m : ℕ) (r : List Bool) : skN (B, encodeNat m ++ r) = (B, r) := by
  simp [skN, rd, readNat_enc]

lemma skG_enc {n : ℕ} (B i : ℕ) (g : BooleanGate (Fin n)) (r : List Bool) :
    skG (B, (encodeNat i ++ g.encode) ++ r) = (B, r) := by
  unfold skG
  simp only [rd, List.append_assoc, readNat_enc]
  cases g with
  | and a b => simp [BooleanGate.encode, skN_enc]
  | or a b => simp [BooleanGate.encode, skN_enc]
  | not a => simp [BooleanGate.encode, skN_enc]

lemma iterate_flatMap {α : Type} (step : ℕ × List Bool → ℕ × List Bool) (f : α → List Bool)
    (B : ℕ) (hs : ∀ x r, step (B, f x ++ r) = (B, r)) :
    ∀ (xs : List α) (r : List Bool), step^[xs.length] (B, xs.flatMap f ++ r) = (B, r)
  | [], _ => rfl
  | x :: xs, r => by
      rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
        hs, iterate_flatMap step f B hs xs r]

/-- **Skipping a counted list.** -/
theorem skipL_enc {α : Type} (step : ℕ × List Bool → ℕ × List Bool) (f : α → List Bool)
    (B : ℕ) (hs : ∀ x r, step (B, f x ++ r) = (B, r)) (xs : List α) (hB : xs.length ≤ B)
    (r : List Bool) : skipL step (B, encodeList f xs ++ r) = (B, r) := by
  unfold skipL
  simp only [rd, encodeList, List.append_assoc, readNat_enc, min_eq_left hB]
  exact iterate_flatMap step f B hs xs r

/-! ### Circuits and instances -/

/-- Parse a circuit: `(inputs, gate count, rest)`. -/
def parseC (q : ℕ × List Bool) : ℕ × ℕ × List Bool :=
  let q2 := skipL skN (q.1, (rd q).2)
  let q3 := skipL skG q2
  ((rd q).1, (rd q2).1, (skipL skN q3).2)

/-- **Parsing a circuit.** -/
theorem parseC_enc {n : ℕ} (C : BooleanCircuit n) (B : ℕ) (hn : n ≤ B) (hg : C.gateCount ≤ B)
    (r : List Bool) : parseC (B, C.encode ++ r) = (n, C.gateCount, r) := by
  have hC : C.encode ++ r = encodeNat n ++ (encodeList encodeNat (List.range n) ++
      (encodeList (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
        (List.finRange C.gateCount) ++
        (encodeList (fun i : Fin n => encodeNat (C.output i).val) (List.finRange n) ++ r))) := by
    simp only [BooleanCircuit.encode, List.append_assoc]
  unfold parseC
  rw [hC, rd_enc, min_eq_left hn]
  dsimp only
  rw [skipL_enc skN encodeNat B (fun x r => skN_enc B x r) _ (by simpa using hn)]
  rw [rd_encList, min_eq_left (by simpa using hg)]
  rw [skipL_enc skG (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode) B
    (fun x r => skG_enc B _ _ r) _ (by simpa using hg)]
  rw [skipL_enc skN (fun i : Fin n => encodeNat (C.output i).val) B (fun x r => skN_enc B _ r) _
    (by simpa using hn)]
  simp

/-- `|Bits (graph E)|` from `(n, g_S, g_P)` (`card_bitsE`, `graph_L`). -/
def bitsOfCounts (n gS gP : ℕ) : ℕ :=
  2 * ((n + gS + n) + (n + gP + n) + n) - 1 + (n + ((n + gS + n) + (n + gP + n)))

/-- `|Bits (graph E)|` from the encoded instance. -/
def bitsOf (l : List Bool) : ℕ :=
  let p := parseC (l.length, l)
  bitsOfCounts p.1 p.2.1 (parseC (l.length, p.2.2)).2.1

lemma length_flatMap_ge {α : Type} (f : α → List Bool) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ xs : List α, xs.length ≤ (xs.flatMap f).length
  | [] => le_rfl
  | x :: xs => by
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hf x; have := length_flatMap_ge f hf xs; omega

lemma length_encodeNat_pos (m : ℕ) : 1 ≤ (encodeNat m).length := by simp [encodeNat]; omega

lemma n_le_circuit {n : ℕ} (C : BooleanCircuit n) : n ≤ C.encode.length := by
  have := length_flatMap_ge encodeNat length_encodeNat_pos (List.range n)
  simp only [List.length_range] at this
  simp only [BooleanCircuit.encode, encodeList, List.length_append]; omega

lemma gateCount_le_circuit {n : ℕ} (C : BooleanCircuit n) : C.gateCount ≤ C.encode.length := by
  have := length_flatMap_ge (fun i : Fin C.gateCount => encodeNat (n + i.val) ++ (C.gate i).encode)
    (fun i => by simp only [List.length_append]; have := length_encodeNat_pos (n + i.val); omega)
    (List.finRange C.gateCount)
  simp only [List.length_finRange] at this
  simp only [BooleanCircuit.encode, encodeList, List.length_append]; omega

/-- **The unary size parameter from the encoded instance.** -/
theorem bitsOf_encode (E : EndOfLine) : bitsOf E.encode = Fintype.card (Bits (graph E)) := by
  have hS := n_le_circuit E.S
  have hP := n_le_circuit E.P
  have gS := gateCount_le_circuit E.S
  have gP := gateCount_le_circuit E.P
  have hl : E.encode.length = E.S.encode.length + E.P.encode.length := by
    simp [EndOfLine.encode]
  have h1 : parseC (E.encode.length, E.encode) = (E.n, E.S.gateCount, E.P.encode) :=
    parseC_enc E.S _ (by omega) (by omega) E.P.encode
  have h2 : parseC (E.encode.length, E.P.encode) = (E.n, E.P.gateCount, []) := by
    have := parseC_enc E.P E.encode.length (by omega) (by omega) []
    rwa [List.append_nil] at this
  unfold bitsOf
  rw [h1]
  dsimp only
  rw [h2, Asm.card_bitsE, LG.graph_L]
  rfl

end Lemmata.PolyhedralPPAD.ParseEOL

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.ParseEOL Lemmata.PolyhedralPPAD.Params

theorem poly_capBit : Poly (fun p : (ℕ × ℕ) × Bool => capBit p.1 p.2) := by
  unfold capBit
  exact (fst.comp fst).pair (min.comp ((fst.comp fst).pair (add.comp
    ((mul.comp ((const 2).pair (snd.comp fst))).pair (ite snd (const 1) (const 0))))))

theorem poly_binVal : Poly (fun p : ℕ × List Bool => binVal p.1 p.2) := by
  have hf := foldl poly_capBit (Polynomial.X + Polynomial.X) (by
    intro xs a j
    rcases a with ⟨B, acc⟩
    have h1 := foldl_capBit_fst (xs.take j) (B, acc)
    have h2 := foldl_capBit_le (xs.take j) (B, acc)
    rw [← Prod.eta ((xs.take j).foldl capBit (B, acc))]
    simp only at h1 h2
    simp only [bitSize_prod, bitSize_nat, h1, Polynomial.eval_add, Polynomial.eval_X]
    have := bitSize_nat B
    omega)
  have h := snd.comp (hf.comp ((reverse.comp snd).pair (fst.pair (const 0))))
  convert h using 1
  funext p; rfl

theorem poly_lead : Poly lead := by
  unfold lead
  exact poly_leastB (p := fun l j => !(l[j]?.getD true)) (succ.comp length)
    (not.comp ((getD true).comp (fst.pair snd)))

theorem poly_readNat : Poly (fun p : ℕ × List Bool => readNat p.1 p.2) := by
  unfold readNat
  have hl : Poly (fun p : ℕ × List Bool => lead p.2) := poly_lead.comp snd
  have hd : Poly (fun p : ℕ × List Bool => p.2.drop (lead p.2 + 1)) :=
    drop.comp ((succ.comp hl).pair snd)
  exact (poly_binVal.comp (fst.pair (take.comp (hl.pair hd)))).pair (drop.comp (hl.pair hd))

theorem poly_rd : Poly rd := poly_readNat

theorem poly_skN : Poly skN := fst.pair (snd.comp poly_rd)

theorem poly_skG : Poly skG := by
  unfold skG
  have hl : Poly (fun q : ℕ × List Bool => (rd q).2) := snd.comp poly_rd
  have hq : Poly (fun q : ℕ × List Bool => (q.1, ((rd q).2).drop 2)) :=
    fst.pair (drop.comp ((const 2).pair hl))
  exact ite ((headD false).comp hl) (poly_skN.comp hq) (poly_skN.comp (poly_skN.comp hq))

lemma skN_fst (q : ℕ × List Bool) : (skN q).1 = q.1 := rfl
lemma length_skN (q : ℕ × List Bool) : (skN q).2.length ≤ q.2.length := length_readNat q.1 q.2

lemma skG_fst (q : ℕ × List Bool) : (skG q).1 = q.1 := by
  unfold skG; split_ifs <;> rfl

lemma length_skG (q : ℕ × List Bool) : (skG q).2.length ≤ q.2.length := by
  have h := length_readNat q.1 q.2
  unfold skG
  split_ifs
  · refine le_trans (length_skN _) ?_
    simp only [List.length_drop]; simp only [rd] at h ⊢; omega
  · refine le_trans (length_skN _) (le_trans (length_skN _) ?_)
    simp only [List.length_drop]; simp only [rd] at h ⊢; omega

lemma iterate_shrink {step : ℕ × List Bool → ℕ × List Bool} (h1 : ∀ q, (step q).1 = q.1)
    (h2 : ∀ q, (step q).2.length ≤ q.2.length) :
    ∀ j q, (step^[j] q).1 = q.1 ∧ (step^[j] q).2.length ≤ q.2.length
  | 0, _ => ⟨rfl, le_rfl⟩
  | j + 1, q => by
      rw [Function.iterate_succ_apply']
      obtain ⟨e1, e2⟩ := iterate_shrink h1 h2 j q
      exact ⟨(h1 _).trans e1, (h2 _).trans e2⟩

theorem poly_skipL {step : ℕ × List Bool → ℕ × List Bool} (hs : Poly step)
    (h1 : ∀ q, (step q).1 = q.1) (h2 : ∀ q, (step q).2.length ≤ q.2.length) :
    Poly (skipL step) := by
  have hi := hs.iterate (Polynomial.X) (by
    intro n q j _
    obtain ⟨e1, e2⟩ := iterate_shrink h1 h2 j q
    rw [← Prod.eta (step^[j] q)]
    rcases q with ⟨B, l⟩
    simp only at e1 e2
    simp only [bitSize_prod, bitSize_nat, Complexity.bitSize_bools, e1, Polynomial.eval_X]
    omega)
  unfold skipL
  exact hi.comp ((fst.comp poly_rd).pair (fst.pair (snd.comp poly_rd)))

lemma length_rd_le (q : ℕ × List Bool) : (rd q).2.length ≤ q.2.length := length_readNat _ _

section
attribute [local irreducible] skipL skG skN rd

theorem poly_parseC : Poly parseC := by
  have hN := poly_skipL poly_skN skN_fst length_skN
  have hG := poly_skipL poly_skG skG_fst length_skG
  have hq2 : Poly (fun q : ℕ × List Bool => skipL skN (q.1, (rd q).2)) :=
    hN.comp (fst.pair (snd.comp poly_rd))
  have hq3 : Poly (fun q : ℕ × List Bool => skipL skG (skipL skN (q.1, (rd q).2))) :=
    Poly.comp (g := skipL skG) hG hq2
  have a1 : Poly (fun q : ℕ × List Bool => (rd q).1) := fst.comp poly_rd
  have b2 : Poly (fun q : ℕ × List Bool => rd (skipL skN (q.1, (rd q).2))) :=
    Poly.comp (g := rd) poly_rd hq2
  have a2 : Poly (fun q : ℕ × List Bool => (rd (skipL skN (q.1, (rd q).2))).1) :=
    Poly.comp (g := Prod.fst) fst b2
  have a3 : Poly (fun q : ℕ × List Bool =>
      (skipL skN (skipL skG (skipL skN (q.1, (rd q).2)))).2) :=
    Poly.comp (g := Prod.snd) snd (Poly.comp (g := skipL skN) hN hq3)
  have h := a1.pair (a2.pair a3)
  have e : parseC = fun q : ℕ × List Bool => ((rd q).1, (rd (skipL skN (q.1, (rd q).2))).1,
      (skipL skN (skipL skG (skipL skN (q.1, (rd q).2)))).2) := by
    funext q; unfold parseC; rfl
  rw [e]; exact h

end

theorem poly_bitsOfCounts : Poly (fun p : ℕ × ℕ × ℕ => bitsOfCounts p.1 p.2.1 p.2.2) := by
  unfold bitsOfCounts
  fun_prop

attribute [local irreducible] parseC in
/-- **`E.encode ↦ |Bits (graph E)|` (unary) is `Poly`.** -/
theorem poly_bitsOf : Poly bitsOf := by
  have hp : Poly (fun l : List Bool => parseC (l.length, l)) := poly_parseC.comp (length.pair id)
  have hp2 : Poly (fun l : List Bool => parseC (l.length, (parseC (l.length, l)).2.2)) :=
    poly_parseC.comp (length.pair (snd.comp (snd.comp hp)))
  have a1 : Poly (fun l : List Bool => (parseC (l.length, l)).1) := fst.comp hp
  have a2 : Poly (fun l : List Bool => (parseC (l.length, l)).2.1) := fst.comp (snd.comp hp)
  have a3 : Poly (fun l : List Bool => (parseC (l.length, (parseC (l.length, l)).2.2)).2.1) :=
    fst.comp (snd.comp hp2)
  have h := Poly.comp (g := fun p : ℕ × ℕ × ℕ => bitsOfCounts p.1 p.2.1 p.2.2)
    poly_bitsOfCounts (a1.pair (a2.pair a3))
  have e : bitsOf = fun l : List Bool => bitsOfCounts (parseC (l.length, l)).1
      (parseC (l.length, l)).2.1 (parseC (l.length, (parseC (l.length, l)).2.2)).2.1 := by
    funext l; unfold bitsOf; rfl
  rw [e]; exact h

/-- **`(κ, t, modulus)` of the encoding from the encoded instance in polynomial time**
(`bitsOf_encode`, `params_eq`). -/
theorem poly_paramsOf : Poly (fun l : List Bool => params (bitsOf l)) := poly_params.comp poly_bitsOf

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
