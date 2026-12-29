module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPF

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door instance: the exact `EndOfLine` bytes

* `encN` (`encodeNat` on a unary number): **`encodeNat_eq`**, `encNFn`.
* `gEnc` (the bytes of a gate code; a NOT gate drops its second input): `encode_mkGate`.
* `circEnc m cs outs` (the bytes of a circuit from its gate codes and output wires):
  **`toCircuit_encode`** for any `Circ.Rep G Fin.val Fin.val R`, `poly_circEnc`.
* `doorEnc`, `eolEnc`: **`doorEOL_encode`** (`(doorEOL …).encode = eolEnc n nb Rc` for any
  colour circuit with code `Rc`), **`poly_eolEnc`**.
* `qDec n nb bs` (unshift and read the `q` fields): **`poly_qDec`**, **`qDec_encW`**,
  **`doorEOL_qDec`** (every solution: the binary base coordinates of its node, values `x.q`).
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakEOL WeakBits Circ

/-! ### Numbers -/

lemma bv_bits (k : ℕ) : Complexity.bv k.bits = k := by
  induction k using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, Complexity.bv_cons, ih, Nat.bit_val]
    cases b <;> simp; omega

lemma bits_eq (k : ℕ) : k.bits = bitsL (Nat.size k) k := by
  have h := bitsL_bv k.bits
  rw [bv_bits, Nat.size_eq_bits_len] at h
  exact h.symm

/-- `encodeNat`, from a unary number. -/
def encN (k : ℕ) : BitString :=
  (List.range (Nat.size k)).map (fun _ => true) ++ [false] ++ bitsL (Nat.size k) k

lemma encodeNat_eq (k : ℕ) : encodeNat k = encN k := by
  rw [encodeNat, encN, bits_eq]
  congr 2
  simp [List.map_const', bitsL]

theorem poly_encN : Poly encN := by
  unfold encN
  have h : Poly (fun k : ℕ => (List.range (Nat.size k)).map (fun _ => true)) :=
    mapFn (f := fun _ : ℕ × ℕ => true) (const true) (by fun_prop)
  fun_prop

@[fun_prop] theorem encNFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => encN (f a)) := poly_encN.comp hf

/-! ### Gates and circuits -/

/-- The bytes of a gate code (`BooleanGate.encode` of `mkGate`). -/
def gEnc (c : Code) : BitString :=
  if c.1 = 0 then [false, false] ++ encN c.2.1 ++ encN c.2.2
  else if c.1 = 1 then [false, true] ++ encN c.2.1 ++ encN c.2.2
  else [true, false] ++ encN c.2.1

lemma encode_mkGate {k : ℕ} (hk : 0 < k) {c : Code} (h : ParseGates.gBelow k c) :
    (mkGate k hk c).encode = gEnc c := by
  obtain ⟨t, a, b⟩ := c
  simp only [ParseGates.gBelow] at h
  have ha : min a (k - 1) = a := min_eq_left (by omega)
  have hb : min b (k - 1) = b := min_eq_left (by omega)
  unfold mkGate gEnc
  split_ifs <;> simp [BooleanGate.encode, ha, hb, encodeNat_eq]

theorem poly_gEnc : Poly gEnc := by
  unfold gEnc
  refine poly_iteD (by fun_prop) (by fun_prop) (poly_iteD (by fun_prop) (by fun_prop) (by fun_prop))

/-- The bytes of a circuit on `m` wires with gate codes `cs` and output wires `outs`. -/
def circEnc (m : ℕ) (cs : List Code) (outs : List ℕ) : BitString :=
  encN m ++ (encN m ++ ((List.range m).map encN).flatten) ++
    (encN cs.length ++
      ((List.range cs.length).map fun i => encN (m + i) ++ gEnc (cs.getD i (0, 0, 0))).flatten) ++
    (encN outs.length ++ (outs.map encN).flatten)

theorem poly_circEnc : Poly (fun p : ℕ × List Code × List ℕ => circEnc p.1 p.2.1 p.2.2) := by
  unfold circEnc
  have h1 : Poly (fun p : ℕ × List Code × List ℕ => (List.range p.1).map encN) :=
    mapFn (f := fun q : (ℕ × List Code × List ℕ) × ℕ => encN q.2) (by fun_prop) (by fun_prop)
  have hg : Poly gEnc := poly_gEnc
  have h2 : Poly (fun p : ℕ × List Code × List ℕ => (List.range p.2.1.length).map
      fun i => encN (p.1 + i) ++ gEnc (p.2.1.getD i (0, 0, 0))) :=
    mapFn (f := fun q : (ℕ × List Code × List ℕ) × ℕ => encN (q.1.1 + q.2) ++
      gEnc (q.1.2.1.getD q.2 (0, 0, 0))) (by fun_prop) (by fun_prop)
  have h3 : Poly (fun p : ℕ × List Code × List ℕ => p.2.2.map encN) :=
    mapFn (f := fun q : (ℕ × List Code × List ℕ) × ℕ => encN q.2) (by fun_prop) (by fun_prop)
  fun_prop

lemma flatMap_finRange {β : Type} (K : ℕ) (g : ℕ → List β) :
    (List.finRange K).flatMap (fun i => g i.val) = ((List.range K).map g).flatten := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_def]; rfl

/-- **The bytes of the circuit of a gadget, from a code of the gadget.** -/
theorem toCircuit_encode {m : ℕ} (hm : 0 < m) {f : (Fin m → Bool) → Fin m → Bool}
    {G : Gad (Fin m) (Fin m) f} {R : RC} (h : Circ.Rep G Fin.val Fin.val R) :
    (toCircuit hm G).encode =
      circEnc m (rcode R m (List.range m)) ((List.range m).map (rout R m (List.range m))) := by
  rw [← h.code_range]
  have hwf := G.wf m Fin.val hm (fun i => i.isLt)
  have hgate : ∀ i : Fin (toCircuit hm G).gateCount,
      encodeNat (m + i.val) ++ ((toCircuit hm G).gate i).encode =
        (fun j => encN (m + j) ++ gEnc ((G.code m Fin.val).getD j (0, 0, 0))) i.val := by
    intro i
    have hi : i.val < (G.code m Fin.val).length := by rw [G.len]; exact i.isLt
    show encodeNat (m + i.val) ++ (mkGate (m + i.val) (by omega) ((G.code m Fin.val).getD i.val (0, 0, 0))).encode = _
    rw [encode_mkGate, encodeNat_eq]
    rw [List.getD_eq_getElem _ _ hi]
    exact WF_get hwf i.val hi
  have hout : ∀ i : Fin m, encodeNat ((toCircuit hm G).output i).val =
      (fun j => encN (rout R m (List.range m) j)) i.val := by
    intro i
    show encodeNat (G.out m Fin.val i) = _
    rw [encodeNat_eq, h.out_range]
  unfold BooleanCircuit.encode encodeList
  simp only [hgate, hout]
  rw [flatMap_finRange (g := fun j => encN (m + j) ++ gEnc ((G.code m Fin.val).getD j (0, 0, 0))),
    flatMap_finRange (g := fun j => encN (rout R m (List.range m) j))]
  simp only [List.length_finRange, List.length_range, List.length_map,
    List.flatMap_def, List.map_map, gateCount_toCircuit, G.len, circEnc,
    show encodeNat = encN from funext encodeNat_eq, Function.comp_def]

/-! ### The door instance -/

/-- The bytes of the door circuit with sign bit `sb`. -/
def doorEnc (n : ℕ) (nb : List Bool) (Rc : RC) (sb : Bool) : BitString :=
  circEnc (width n (NB nb)) (rcode (doorR n (NB nb) Rc sb) (width n (NB nb)) (List.range (width n (NB nb))))
    ((List.range (width n (NB nb))).map
      (rout (doorR n (NB nb) Rc sb) (width n (NB nb)) (List.range (width n (NB nb)))))

/-- **The bytes of the door `EndOfLine` instance**, from unary `n`, the binary digits `nb` of `N`
and the colour code `Rc`. -/
def eolEnc (n : ℕ) (nb : List Bool) (Rc : RC) : BitString :=
  doorEnc n nb Rc true ++ doorEnc n nb Rc false

lemma doorCirc_encode {n N : ℕ} {col : (Fin n → ℕ) → ℕ} (hn : 0 < n) (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) (s : ℤˣ)
    {nb : List Bool} (hNb : NB nb = N) :
    (doorCirc hn C s).encode = doorEnc n nb Rc (decide (s = -1)) := by
  subst hNb
  exact toCircuit_encode (width_pos hn) (rep_doorG C hC s)

/-- **The door instance is serialised by `eolEnc`**, for any colour circuit `C` with code `Rc`
and any binary digits `nb` of `N`. -/
theorem doorEOL_encode {n N : ℕ} {col : (Fin n → ℕ) → ℕ} (hc : Colouring n N col) (hN : 0 < N)
    (hn : 0 < n) (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc)
    {nb : List Bool} (hNb : Complexity.bv nb = N) :
    (doorEOL hc hN hn C).encode = eolEnc n nb Rc := by
  have hNb' : NB nb = N := (NB_eq nb).trans hNb
  show (doorCirc hn C (-1)).encode ++ (doorCirc hn C 1).encode = _
  rw [doorCirc_encode hn C hC _ hNb', doorCirc_encode hn C hC _ hNb', eolEnc]
  congr 2

theorem circEncFn {α : Type} [Coded α] {m : α → ℕ} {cs : α → List Code}
    {outs : α → List ℕ} (hm : Poly m) (hc : Poly cs) (ho : Poly outs) :
    Poly (fun a => circEnc (m a) (cs a) (outs a)) := by
  have := poly_circEnc.comp (hm.pair (hc.pair ho))
  simp only [Function.comp_def] at this
  exact this

theorem doorEncFn {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool} {Rc : α → RC}
    {sb : α → Bool} (hn : Poly n) (hb : Poly nb) (hR : Poly Rc) (hs : Poly sb) :
    Poly (fun a => doorEnc (n a) (nb a) (Rc a) (sb a)) := by
  have hD : Poly (fun a => doorR (n a) (NB (nb a)) (Rc a) (sb a)) := doorRFn hn hb hR hs
  have hw : Poly (fun a => width (n a) (NB (nb a))) := widthFn hn hb
  have hL : Poly (fun a => List.range (width (n a) (NB (nb a)))) := by
    have := Poly.range.comp hw; simp only [Function.comp_def] at this; exact this
  have hc : Poly (fun a => rcode (doorR (n a) (NB (nb a)) (Rc a) (sb a)) (width (n a) (NB (nb a)))
      (List.range (width (n a) (NB (nb a))))) := by
    have := poly_rcode.comp (hD.pair (hw.pair hL)); simp only [Function.comp_def] at this
    exact this
  have ho : Poly (fun a => (List.range (width (n a) (NB (nb a)))).map
      (rout (doorR (n a) (NB (nb a)) (Rc a) (sb a)) (width (n a) (NB (nb a)))
        (List.range (width (n a) (NB (nb a)))))) :=
    mapFn (f := fun q : α × ℕ => rout (doorR (n q.1) (NB (nb q.1)) (Rc q.1) (sb q.1))
      (width (n q.1) (NB (nb q.1))) (List.range (width (n q.1) (NB (nb q.1)))) q.2)
      (by have := poly_rout.comp (((hD.pair (hw.pair hL)).comp fst).pair snd)
          simp only [Function.comp_def] at this; exact this) hL
  have := circEncFn hw hc ho
  unfold doorEnc; exact this

/-- **The bytes of the door instance are computed in polynomial time.** -/
theorem poly_eolEnc : Poly (fun p : ℕ × List Bool × RC => eolEnc p.1 p.2.1 p.2.2) := by
  simp only [eolEnc]
  have h1 : Poly (fun p : ℕ × List Bool × RC => doorEnc p.1 p.2.1 p.2.2 true) :=
    doorEncFn fst (fst.comp snd) (snd.comp snd) (const true)
  have h2 : Poly (fun p : ℕ × List Bool × RC => doorEnc p.1 p.2.1 p.2.2 false) :=
    doorEncFn fst (fst.comp snd) (snd.comp snd) (const false)
  have := Poly.append.comp (h1.pair h2)
  simp only [Function.comp_def] at this
  exact this

/-! ### Decoding the base coordinates of a solution -/

/-- **The base coordinates of the node encoded by the word `bs`**: for each `i < n`, the `|N|` bits
of `q i`, read from the `q` field (`posE`) and unshifted by the shift word `cwBit`. -/
def qDec (n : ℕ) (nb : List Bool) (bs : List Bool) : List (List Bool) :=
  (List.range n).map fun i => (List.range (normB nb).length).map fun t =>
    xor (bs.getD (Nat.size n + (t + (normB nb).length * i)) false)
      (cwBit n (normB nb).length (normB nb) (Nat.size n + (t + (normB nb).length * i)))

theorem poly_qDec : Poly (fun p : ℕ × List Bool × List Bool => qDec p.1 p.2.1 p.2.2) := by
  unfold qDec
  have hn : Poly (fun p : ℕ × List Bool × List Bool => normB p.2.1) := poly_normB.comp (fst.comp snd)
  have hin : Poly (fun q : (ℕ × List Bool × List Bool) × ℕ =>
      (List.range (normB q.1.2.1).length).map fun t =>
        xor (q.1.2.2.getD (Nat.size q.1.1 + (t + (normB q.1.2.1).length * q.2)) false)
          (cwBit q.1.1 (normB q.1.2.1).length (normB q.1.2.1)
            (Nat.size q.1.1 + (t + (normB q.1.2.1).length * q.2)))) := by
    have hm : Poly (fun q : (ℕ × List Bool × List Bool) × ℕ => normB q.1.2.1) := hn.comp fst
    refine mapFn (f := fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ =>
      xor (r.1.1.2.2.getD (Nat.size r.1.1.1 + (r.2 + (normB r.1.1.2.1).length * r.1.2)) false)
        (cwBit r.1.1.1 (normB r.1.1.2.1).length (normB r.1.1.2.1)
          (Nat.size r.1.1.1 + (r.2 + (normB r.1.1.2.1).length * r.1.2)))) ?_ (by fun_prop)
    have hm' : Poly (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ => normB r.1.1.2.1) := hm.comp fst
    simp only [List.getD_eq_getElem?_getD]
    fun_prop
  exact mapFn hin (by fun_prop)

lemma xor_xor_cancel (a c : Bool) : xor (xor a c) c = a := by cases a <;> cases c <;> rfl

/-- **`qDec` reads the base coordinates of any encoded node.** -/
theorem qDec_encW {n : ℕ} (nb : List Bool) (x : Node n) :
    qDec n nb (List.ofFn (encW (N := NB nb) x)) =
      List.ofFn (fun i => bitsL (Nat.size (NB nb)) (x.q i)) := by
  apply List.ext_getElem (by simp [qDec])
  intro i h1 h2
  simp only [List.length_ofFn] at h2
  simp only [qDec, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [bitsL, size_NB])
  intro t t1 t2
  simp only [List.length_map, List.length_range] at t1
  have tL : t < Nat.size (NB nb) := by rw [size_NB]; exact t1
  simp only [List.getElem_map, List.getElem_range, bitsL, List.getElem_ofFn]
  have hj := posE_iQ (n := n) (N := NB nb) ⟨i, h2⟩ ⟨t, tL⟩
  simp only [eQW, size_NB] at hj
  rw [← hj, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have key : ∀ j : Fin (width n (NB nb)),
      cW n (NB nb) j = cwBit n (normB nb).length (normB nb) j.val := fun j => by
    rw [cW_eq, bitsL_NB, size_NB]
  rw [← key]
  simp only [Fin.eta, encW, layout_symm_posE, iQ, rawEnc, Sum.elim_inr, Sum.elim_inl]
  exact xor_xor_cancel _ _

/-- **Exact decoding of every endpoint**: for every solution `b` of the door instance (any
colour circuit), `qDec` returns the binary base coordinates of the node `x` that `b` encodes, and
their values are `x.q`. -/
theorem doorEOL_qDec {n N : ℕ} {col : (Fin n → ℕ) → ℕ} (hc : Colouring n N col) (hN : 0 < N)
    (hn : 0 < n) (C : ColCirc n N col) {nb : List Bool} (hNb : Complexity.bv nb = N)
    (b : Word (width n N)) (hb : (doorEOL hc hN hn C).IsSolution b) :
    ∃ x, (nodeCode n N).dec b = some x ∧ Valid N x ∧ x ≠ F0 N ∧ x.e = n ∧ FC col x ∧
      qDec n nb (List.ofFn b) = List.ofFn (fun i => bitsL (Nat.size N) (x.q i)) ∧
      (qDec n nb (List.ofFn b)).map Complexity.bv = List.ofFn x.q := by
  obtain ⟨x, hd, hv, he, hne, hen, hfc⟩ := doorEOL_solution hc hN hn C b hb
  have hNb' : NB nb = N := (NB_eq nb).trans hNb
  subst hNb'
  have hq : qDec n nb (List.ofFn b) = List.ofFn (fun i => bitsL (Nat.size (NB nb)) (x.q i)) := by
    rw [← he, ← encW_eq]; exact qDec_encW nb x
  refine ⟨x, hd, hv, hne, hen, hfc, hq, ?_⟩
  rw [hq, List.map_ofFn]
  congr 1; funext i
  simp only [Function.comp_apply, bv_bitsL]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (hv.q_le i) (Nat.lt_size_self _))

end WeakCirc
end Lemmata.PolyhedralPPAD
