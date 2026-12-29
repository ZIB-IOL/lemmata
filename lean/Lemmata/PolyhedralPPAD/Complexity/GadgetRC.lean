module

public import Lemmata.PolyhedralPPAD.Complexity.Gadget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable gate codes for gadgets

A gadget `Gad ι κ f` generates its gate list from an offset `o` and a function `ins : ι → ℕ`;
neither is data on the bit-stack machine. A **relocatable code** `R : RC` is first-order data: a
list of gates whose wire references are tagged

* `(0, k)`: the `k`-th input wire,
* `(1, t)`: the wire of local gate `t`, i.e. wire `o + t`,
* `(c, k)` with `c ≥ 2`: the absolute wire `k` (wire `0` is used for constants),

and a list of output references. `rcode R o L` and `rout R o L` instantiate it at offset `o` with
input wires `L : List ℕ`. **`Rep G ei eo R`** says that `G` is `R`, with inputs numbered by
`ei : ι → ℕ` and outputs by `eo : κ → ℕ`: for every offset and every input list the gadget's gate
list and output wires are the instantiation of `R`.

* Instantiation and the combinators `seqR`, `parR`, `wireR` on codes; `Rep` for `seq`, `par`,
  `wire`, `map`, `pre`, `cast`, the primitive gates, `falseG`, `constG`, `nilG`.
* `Poly` (bit-stack machine, unary `ℕ`) for instantiation (`poly_rcode`, `poly_rout`) and for the
  combinators (`poly_seqR`, `poly_parR`).
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

/-- A wire reference: `(0, k)` input `k`, `(1, t)` local gate `t`, otherwise absolute wire. -/
abbrev Ref := ℕ × ℕ
/-- A relocatable gate: tag and two references. -/
abbrev RGate := ℕ × Ref × Ref
/-- A relocatable code: gates and output references. -/
abbrev RC := List RGate × List Ref

/-- The default (out-of-range) reference: the absolute wire `0`. -/
abbrev ref0 : Ref := (2, 0)

/-- The wire of a reference at offset `o` with input wires `L`. -/
def rref (o : ℕ) (L : List ℕ) (r : Ref) : ℕ :=
  if r.1 = 0 then L.getD r.2 0 else if r.1 = 1 then o + r.2 else r.2

def rgate (o : ℕ) (L : List ℕ) (g : RGate) : Code := (g.1, rref o L g.2.1, rref o L g.2.2)

/-- The gate list of `R` at offset `o` with input wires `L`. -/
def rcode (R : RC) (o : ℕ) (L : List ℕ) : List Code := R.1.map (rgate o L)

/-- The `k`-th output wire of `R` at offset `o` with input wires `L`. -/
def rout (R : RC) (o : ℕ) (L : List ℕ) (k : ℕ) : ℕ := rref o L (R.2.getD k ref0)

@[simp] lemma rref_ref0 (o : ℕ) (L : List ℕ) : rref o L ref0 = 0 := rfl
@[simp] lemma rref_in (o : ℕ) (L : List ℕ) (k : ℕ) : rref o L (0, k) = L.getD k 0 := rfl
@[simp] lemma rref_loc (o : ℕ) (L : List ℕ) (t : ℕ) : rref o L (1, t) = o + t := rfl
@[simp] lemma length_rcode (R : RC) (o : ℕ) (L : List ℕ) : (rcode R o L).length = R.1.length := by
  simp [rcode]

lemma getD_map_rref (P : List Ref) (o : ℕ) (L : List ℕ) (k : ℕ) :
    (P.map (rref o L)).getD k 0 = rref o L (P.getD k ref0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[k]? <;> rfl

/-- `G` is the relocatable code `R`, inputs numbered by `ei`, outputs by `eo`. -/
structure Rep {ι κ : Type} {f : (ι → Bool) → κ → Bool} (G : Gad ι κ f) (ei : ι → ℕ) (eo : κ → ℕ)
    (R : RC) : Prop where
  code : ∀ o L, G.code o (fun i => L.getD (ei i) 0) = rcode R o L
  out : ∀ o L j, G.out o (fun i => L.getD (ei i) 0) j = rout R o L (eo j)
  out_lt : ∀ j, eo j < R.2.length

variable {ι κ μ : Type} {f : (ι → Bool) → κ → Bool}

lemma Rep.size {G : Gad ι κ f} {ei : ι → ℕ} {eo : κ → ℕ} {R : RC} (h : Rep G ei eo R) :
    G.size = R.1.length := by
  rw [← G.len 0 (fun i => ([] : List ℕ).getD (ei i) 0), h.code, length_rcode]

/-! ### Combinators on codes -/

/-- Substitute input `k` by `P[k]` and shift local gates by `s`. -/
def rsub (P : List Ref) (s : ℕ) (r : Ref) : Ref :=
  if r.1 = 0 then P.getD r.2 ref0 else if r.1 = 1 then (1, s + r.2) else r

def rgsub (P : List Ref) (s : ℕ) (g : RGate) : RGate := (g.1, rsub P s g.2.1, rsub P s g.2.2)

lemma rref_rsub (P : List Ref) (s o : ℕ) (L : List ℕ) (r : Ref) :
    rref o L (rsub P s r) = rref (o + s) (P.map (rref o L)) r := by
  unfold rsub
  by_cases h0 : r.1 = 0
  · simp only [h0, ite_true, rref, getD_map_rref]
  · by_cases h1 : r.1 = 1
    · simp [h1, rref, Nat.add_assoc]
    · simp [h0, h1, rref]

lemma rgate_rgsub (P : List Ref) (s o : ℕ) (L : List ℕ) (g : RGate) :
    rgate o L (rgsub P s g) = rgate (o + s) (P.map (rref o L)) g := by
  simp [rgate, rgsub, rref_rsub]

/-- Shift local gates by `s` (inputs kept). -/
def rsh (s : ℕ) (r : Ref) : Ref := if r.1 = 1 then (1, s + r.2) else r

def rgsh (s : ℕ) (g : RGate) : RGate := (g.1, rsh s g.2.1, rsh s g.2.2)

lemma rref_rsh (s o : ℕ) (L : List ℕ) (r : Ref) : rref o L (rsh s r) = rref (o + s) L r := by
  unfold rsh
  by_cases h1 : r.1 = 1
  · simp [h1, rref, Nat.add_assoc]
  · simp only [h1, ite_false, rref]

lemma rgate_rgsh (s o : ℕ) (L : List ℕ) (g : RGate) :
    rgate o L (rgsh s g) = rgate (o + s) L g := by
  simp [rgate, rgsh, rref_rsh]

/-- Composition: the outputs of `R₁` are the inputs of `R₂`. -/
def seqR (R₁ R₂ : RC) : RC :=
  (R₁.1 ++ R₂.1.map (rgsub R₁.2 R₁.1.length), R₂.2.map (rsub R₁.2 R₁.1.length))

/-- Side by side on the same inputs; the outputs of `R₂` follow those of `R₁`. -/
def parR (R₁ R₂ : RC) : RC :=
  (R₁.1 ++ R₂.1.map (rgsh R₁.1.length), R₁.2 ++ R₂.2.map (rsh R₁.1.length))

/-- Rewiring: output `k` is input `m[k]`. -/
def wireR (m : List ℕ) : RC := ([], m.map (fun k => (0, k)))

@[simp] lemma length_seqR_1 (R₁ R₂ : RC) : (seqR R₁ R₂).1.length = R₁.1.length + R₂.1.length := by
  simp [seqR]
@[simp] lemma length_seqR_2 (R₁ R₂ : RC) : (seqR R₁ R₂).2.length = R₂.2.length := by simp [seqR]
@[simp] lemma length_parR_1 (R₁ R₂ : RC) : (parR R₁ R₂).1.length = R₁.1.length + R₂.1.length := by
  simp [parR]
@[simp] lemma length_parR_2 (R₁ R₂ : RC) : (parR R₁ R₂).2.length = R₁.2.length + R₂.2.length := by
  simp [parR]

lemma rcode_seqR (R₁ R₂ : RC) (o : ℕ) (L : List ℕ) :
    rcode (seqR R₁ R₂) o L = rcode R₁ o L ++ rcode R₂ (o + R₁.1.length) (R₁.2.map (rref o L)) := by
  simp [rcode, seqR, Function.comp_def, rgate_rgsub]

lemma rout_seqR (R₁ R₂ : RC) (o : ℕ) (L : List ℕ) (k : ℕ) :
    rout (seqR R₁ R₂) o L k = rout R₂ (o + R₁.1.length) (R₁.2.map (rref o L)) k := by
  have : (R₂.2.map (rsub R₁.2 R₁.1.length)).getD k ref0 = rsub R₁.2 R₁.1.length (R₂.2.getD k ref0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases R₂.2[k]? <;> rfl
  simp only [rout, seqR, this, rref_rsub]

lemma rcode_parR (R₁ R₂ : RC) (o : ℕ) (L : List ℕ) :
    rcode (parR R₁ R₂) o L = rcode R₁ o L ++ rcode R₂ (o + R₁.1.length) L := by
  simp [rcode, parR, Function.comp_def, rgate_rgsh]

lemma rout_parR_left (R₁ R₂ : RC) (o : ℕ) (L : List ℕ) {k : ℕ} (hk : k < R₁.2.length) :
    rout (parR R₁ R₂) o L k = rout R₁ o L k := by
  simp only [rout, parR, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma rout_parR_right (R₁ R₂ : RC) (o : ℕ) (L : List ℕ) (k : ℕ) :
    rout (parR R₁ R₂) o L (R₁.2.length + k) = rout R₂ (o + R₁.1.length) L k := by
  have : (R₂.2.map (rsh R₁.1.length)).getD k ref0 = rsh R₁.1.length (R₂.2.getD k ref0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases R₂.2[k]? <;> rfl
  simp only [rout, parR, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← List.getD_eq_getElem?_getD, this, rref_rsh, List.getD_eq_getElem?_getD]

/-! ### Representations of the combinators -/

namespace Rep

variable {ei : ι → ℕ} {eκ : κ → ℕ} {eμ : μ → ℕ}

theorem seq {G₁ : Gad ι κ f} {g : (κ → Bool) → μ → Bool} {G₂ : Gad κ μ g} {R₁ R₂ : RC}
    (h₁ : Rep G₁ ei eκ R₁) (h₂ : Rep G₂ eκ eμ R₂) : Rep (G₁.seq G₂) ei eμ (seqR R₁ R₂) where
  code o L := by
    have hi : G₁.out o (fun i => L.getD (ei i) 0) = fun k => (R₁.2.map (rref o L)).getD (eκ k) 0 := by
      funext k; rw [h₁.out, getD_map_rref]; rfl
    show G₁.code o _ ++ G₂.code (o + G₁.size) (G₁.out o _) = _
    rw [hi, h₁.code, h₂.code, h₁.size, rcode_seqR]
  out o L j := by
    have hi : G₁.out o (fun i => L.getD (ei i) 0) = fun k => (R₁.2.map (rref o L)).getD (eκ k) 0 := by
      funext k; rw [h₁.out, getD_map_rref]; rfl
    show G₂.out (o + G₁.size) (G₁.out o _) j = _
    rw [hi, h₂.out, h₁.size, rout_seqR]
  out_lt j := by simpa using h₂.out_lt j

theorem par {G₁ : Gad ι κ f} {g : (ι → Bool) → μ → Bool} {G₂ : Gad ι μ g} {R₁ R₂ : RC}
    (h₁ : Rep G₁ ei eκ R₁) (h₂ : Rep G₂ ei eμ R₂) :
    Rep (G₁.par G₂) ei (Sum.elim eκ (fun j => R₁.2.length + eμ j)) (parR R₁ R₂) where
  code o L := by
    show G₁.code o _ ++ G₂.code (o + G₁.size) _ = _
    rw [h₁.code, h₂.code, h₁.size, rcode_parR]
  out o L j := by
    cases j with
    | inl j =>
      show G₁.out o _ j = _
      rw [h₁.out, Sum.elim_inl, rout_parR_left _ _ _ _ (h₁.out_lt j)]
    | inr j =>
      show G₂.out (o + G₁.size) _ j = _
      rw [h₂.out, Sum.elim_inr, rout_parR_right, h₁.size]
  out_lt j := by
    cases j with
    | inl j => have := h₁.out_lt j; simp; omega
    | inr j => have := h₂.out_lt j; simp; omega

theorem wire {r : κ → ι} {m : List ℕ} (hm : ∀ j, m[eκ j]? = some (ei (r j))) :
    Rep (Circ.wire r) ei eκ (wireR m) where
  code _ _ := rfl
  out o L j := by
    show L.getD (ei (r j)) 0 = rref o L ((m.map (fun k => (0, k))).getD (eκ j) ref0)
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, hm j]
  out_lt j := by
    have := hm j
    rw [List.getElem?_eq_some_iff] at this
    simpa [wireR] using this.1

theorem map {G : Gad ι κ f} {R : RC} (h : Rep G ei eκ R) {r : μ → κ} {m : List ℕ}
    (hm : ∀ j, m[eμ j]? = some (eκ (r j))) : Rep (G.map r) ei eμ (seqR R (wireR m)) :=
  h.seq (Rep.wire hm)

theorem pre {g' : (κ → Bool) → μ → Bool} {G : Gad κ μ g'} {R : RC} (h : Rep G eκ eμ R)
    {r : κ → ι} {m : List ℕ} (hm : ∀ k, m[eκ k]? = some (ei (r k))) :
    Rep (G.pre r) ei eμ (seqR (wireR m) R) :=
  (Rep.wire hm).seq h

theorem cast {G : Gad ι κ f} {R : RC} {eo : κ → ℕ} (h : Rep G ei eo R) {g : (ι → Bool) → κ → Bool}
    (hfg : f = g) : Rep (G.cast hfg) ei eo R :=
  ⟨h.code, h.out, h.out_lt⟩

/-- Changing the representation along equalities. -/
theorem congr {G : Gad ι κ f} {eo eo' : κ → ℕ} {R R' : RC} (h : Rep G ei eo R) (he : eo = eo')
    (hR : R = R') : Rep G ei eo' R' := he ▸ hR ▸ h

/-- Relabelling outputs costs no code: renumber them instead. -/
theorem mapI {G : Gad ι κ f} {R : RC} (h : Rep G ei eκ R) (r : μ → κ) :
    Rep (G.map r) ei (eκ ∘ r) R where
  code o L := by
    show G.code o _ ++ [] = _
    rw [List.append_nil, h.code]
  out o L j := h.out o L (r j)
  out_lt j := h.out_lt (r j)

end Rep

/-! ### Primitive gates and constants -/

/-- One gate reading inputs `a` and `b`. -/
def gateR (t a b : ℕ) : RC := ([(t, (0, a), (0, b))], [(1, 0)])

theorem rep_gate1 (t : ℕ) (a b : ι) (ei : ι → ℕ) :
    Rep (gate1 t a b) ei (fun _ => 0) (gateR t (ei a) (ei b)) where
  code _ _ := rfl
  out o L _ := by simp [gate1, rout, gateR]
  out_lt _ := by simp [gateR]

theorem rep_andG (a b : ι) (ei : ι → ℕ) :
    Rep (andG a b) ei (fun _ => 0) (gateR 0 (ei a) (ei b)) := (rep_gate1 0 a b ei).cast _
theorem rep_orG (a b : ι) (ei : ι → ℕ) :
    Rep (orG a b) ei (fun _ => 0) (gateR 1 (ei a) (ei b)) := (rep_gate1 1 a b ei).cast _
theorem rep_notG (a : ι) (ei : ι → ℕ) :
    Rep (notG a) ei (fun _ => 0) (gateR 2 (ei a) (ei a)) := (rep_gate1 2 a a ei).cast _

/-- The constant `false` on wire `0`. -/
def falseR : RC := ([(2, ref0, ref0), (0, ref0, (1, 0))], [(1, 1)])

theorem rep_falseG (ei : ι → ℕ) : Rep (falseG (ι := ι)) ei (fun _ => 0) falseR where
  code o L := by simp [falseG, rcode, falseR, rgate, rref]
  out o L _ := by simp [falseG, rout, falseR]
  out_lt _ := by simp [falseR]

/-- A constant. -/
def constR (b : Bool) : RC := if b then seqR falseR (gateR 2 0 0) else falseR

theorem rep_constG (b : Bool) (ei : ι → ℕ) : Rep (constG (ι := ι) b) ei (fun _ => 0) (constR b) := by
  cases b
  · exact (rep_falseG ei).cast (by funext _ _; simp)
  · exact ((rep_falseG ei).seq (rep_notG () (fun _ => 0))).cast (by funext _ _; simp)

theorem rep_nilG (f : (ι → Bool) → κ → Bool) (hκ : IsEmpty κ) (ei : ι → ℕ) (eo : κ → ℕ) :
    Rep (nilG f hκ) ei eo ([], []) where
  code _ _ := rfl
  out _ _ j := hκ.elim j
  out_lt j := hκ.elim j


/-! ### Families -/

/-- Codes side by side. -/
def parL : List RC → RC
  | [] => ([], [])
  | R :: Rs => parR R (parL Rs)

@[simp] lemma length_parL_2 : ∀ Rs : List RC, (parL Rs).2.length = (Rs.map (·.2.length)).sum
  | [] => rfl
  | R :: Rs => by simp [parL, length_parL_2 Rs]

/-- **`vec K G` is the codes of its members side by side**, output `(i, j)` numbered
`i · c + eκ j` when every member has `c` outputs. -/
theorem Rep.vec {ei : ι → ℕ} {eκ : κ → ℕ} (c : ℕ) :
    ∀ (K : ℕ) {f : Fin K → (ι → Bool) → κ → Bool} (G : (i : Fin K) → Gad ι κ (f i))
      (R : Fin K → RC), (∀ i, Rep (G i) ei eκ (R i)) → (∀ i, (R i).2.length = c) →
      Rep (Circ.vec K G) ei (fun p => p.1.val * c + eκ p.2) (parL (List.ofFn R))
  | 0, _, G, R, _, _ => rep_nilG _ _ _ _
  | K + 1, f, G, R, hG, hc => by
    have ih := Rep.vec c K (fun i => G i.succ) (fun i => R i.succ) (fun i => hG i.succ)
      (fun i => hc i.succ)
    have hp := ((hG 0).par ih).mapI
      (fun p : Fin (K + 1) × κ => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1)
    rw [Circ.vec]
    apply Rep.cast
    refine hp.congr ?_ (by rw [List.ofFn_succ]; rfl)
    funext p
    obtain ⟨i, j⟩ := p
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp only [Function.comp_apply, Fin.cases_succ, Sum.elim_inr, hc 0, Fin.val_succ]; ring

/-- Keep only the first output reference. -/
def trim1 (R : RC) : RC := (R.1, [R.2.getD 0 ref0])

@[simp] lemma length_trim1_2 (R : RC) : (trim1 R).2.length = 1 := rfl
@[simp] lemma length_trim1_1 (R : RC) : (trim1 R).1.length = R.1.length := rfl

theorem Rep.trim1 {ι : Type} {f : (ι → Bool) → Unit → Bool} {G : Gad ι Unit f} {ei : ι → ℕ}
    {R : RC} (h : Rep G ei (fun _ => 0) R) : Rep G ei (fun _ => 0) (Circ.trim1 R) where
  code o L := h.code o L
  out o L j := by rw [h.out]; rfl
  out_lt _ := by simp

/-! ### Cost on the bit-stack machine -/

section Cost

open Superstring.BitCode Superstring.BitCode.Poly

theorem poly_iteD {α β : Type} [Coded α] [Coded β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : Poly fun a => decide (p a)) (hf : Poly f) (hg : Poly g) :
    Poly fun a => if p a then f a else g a := by
  convert Poly.ite hp hf hg using 2 with a
  by_cases h : p a <;> simp [h]

theorem poly_getD {α : Type} [Coded α] (d : α) :
    Poly (fun p : List α × ℕ => p.1.getD p.2 d) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.getD d

theorem poly_rref : Poly (fun p : (ℕ × List ℕ) × Ref => rref p.1.1 p.1.2 p.2) := by
  unfold rref
  refine poly_iteD (by fun_prop) ((poly_getD 0).comp ((snd.comp fst).pair (snd.comp snd))) ?_
  exact poly_iteD (by fun_prop) (by fun_prop) (by fun_prop)

theorem poly_rgate : Poly (fun p : (ℕ × List ℕ) × RGate => rgate p.1.1 p.1.2 p.2) := by
  unfold rgate
  have h1 : Poly (fun p : (ℕ × List ℕ) × RGate => rref p.1.1 p.1.2 p.2.2.1) :=
    poly_rref.comp (fst.pair (fst.comp (snd.comp snd)))
  have h2 : Poly (fun p : (ℕ × List ℕ) × RGate => rref p.1.1 p.1.2 p.2.2.2) :=
    poly_rref.comp (fst.pair (snd.comp (snd.comp snd)))
  exact (fst.comp snd).pair (h1.pair h2)

/-- **Instantiation is polynomial** in the code, the offset and the input wires. -/
theorem poly_rcode : Poly (fun p : RC × ℕ × List ℕ => rcode p.1 p.2.1 p.2.2) := by
  unfold rcode
  exact mapFn (f := fun q : (RC × ℕ × List ℕ) × RGate => rgate q.1.2.1 q.1.2.2 q.2)
    (poly_rgate.comp ((snd.comp fst).pair snd)) (fst.comp fst)

theorem poly_rout : Poly (fun p : (RC × ℕ × List ℕ) × ℕ => rout p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold rout
  exact poly_rref.comp (((fst.comp (snd.comp fst)).pair (snd.comp (snd.comp fst))).pair
    ((poly_getD ref0).comp ((snd.comp (fst.comp fst)).pair snd)))

theorem poly_rsub : Poly (fun p : (List Ref × ℕ) × Ref => rsub p.1.1 p.1.2 p.2) := by
  unfold rsub
  refine poly_iteD (by fun_prop) ((poly_getD ref0).comp ((fst.comp fst).pair (snd.comp snd))) ?_
  exact poly_iteD (by fun_prop) (by fun_prop) snd

theorem poly_rgsub : Poly (fun p : (List Ref × ℕ) × RGate => rgsub p.1.1 p.1.2 p.2) := by
  unfold rgsub
  exact (fst.comp snd).pair ((poly_rsub.comp (fst.pair (fst.comp (snd.comp snd)))).pair
    (poly_rsub.comp (fst.pair (snd.comp (snd.comp snd)))))

theorem poly_rsh : Poly (fun p : ℕ × Ref => rsh p.1 p.2) := by
  unfold rsh
  exact poly_iteD (by fun_prop) (by fun_prop) snd

theorem poly_rgsh : Poly (fun p : ℕ × RGate => rgsh p.1 p.2) := by
  unfold rgsh
  exact (fst.comp snd).pair ((poly_rsh.comp (fst.pair (fst.comp (snd.comp snd)))).pair
    (poly_rsh.comp (fst.pair (snd.comp (snd.comp snd)))))

theorem poly_seqR : Poly (fun p : RC × RC => seqR p.1 p.2) := by
  unfold seqR
  have hP : Poly (fun p : RC × RC => (p.1.2, p.1.1.length)) :=
    (snd.comp fst).pair (Poly.length.comp (fst.comp fst))
  have hg := mapFn (f := fun q : (RC × RC) × RGate => rgsub q.1.1.2 q.1.1.1.length q.2)
    (poly_rgsub.comp ((hP.comp fst).pair snd)) (fst.comp snd)
  have ho := mapFn (f := fun q : (RC × RC) × Ref => rsub q.1.1.2 q.1.1.1.length q.2)
    (poly_rsub.comp ((hP.comp fst).pair snd)) (snd.comp snd)
  exact (Poly.append.comp ((fst.comp fst).pair hg)).pair ho

theorem poly_parR : Poly (fun p : RC × RC => parR p.1 p.2) := by
  unfold parR
  have hs : Poly (fun p : RC × RC => p.1.1.length) := Poly.length.comp (fst.comp fst)
  have hg := mapFn (f := fun q : (RC × RC) × RGate => rgsh q.1.1.1.length q.2)
    (poly_rgsh.comp ((hs.comp fst).pair snd)) (fst.comp snd)
  have ho := mapFn (f := fun q : (RC × RC) × Ref => rsh q.1.1.1.length q.2)
    (poly_rsh.comp ((hs.comp fst).pair snd)) (snd.comp snd)
  exact (Poly.append.comp ((fst.comp fst).pair hg)).pair
    (Poly.append.comp ((snd.comp fst).pair ho))

theorem poly_wireR : Poly wireR := by
  unfold wireR
  exact (const []).pair (mapFn (f := fun q : List ℕ × ℕ => ((0 : ℕ), q.2)) (by fun_prop) Poly.id)

theorem poly_gateR : Poly (fun p : ℕ × ℕ × ℕ => gateR p.1 p.2.1 p.2.2) := by
  unfold gateR
  fun_prop

@[fun_prop] theorem poly_seqRFn {α : Type} [Coded α] {f g : α → RC} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => seqR (f a) (g a)) := poly_seqR.comp (hf.pair hg)
@[fun_prop] theorem poly_parRFn {α : Type} [Coded α] {f g : α → RC} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => parR (f a) (g a)) := poly_parR.comp (hf.pair hg)
@[fun_prop] theorem poly_wireRFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => wireR (f a)) := poly_wireR.comp hf

/-! #### Size bounds -/

/-- A reference with tag at most `2` and index at most `B`. -/
def refB (B : ℕ) (r : Ref) : Prop := r.1 ≤ 2 ∧ r.2 ≤ B
/-- A gate with tag at most `2` and references bounded by `B`. -/
def gateB (B : ℕ) (g : RGate) : Prop := g.1 ≤ 2 ∧ refB B g.2.1 ∧ refB B g.2.2
/-- All tags at most `2`, all indices at most `B`. -/
def RCB (B : ℕ) (R : RC) : Prop := (∀ g ∈ R.1, gateB B g) ∧ ∀ r ∈ R.2, refB B r

theorem bitSize_list_le {α : Type} [Coded α] {c : ℕ} :
    ∀ xs : List α, (∀ x ∈ xs, bitSize x ≤ c) → bitSize xs ≤ xs.length * (c + 1) + 1
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := bitSize_list_le xs (fun y hy => h y (by simp [hy]))
    simp only [bitSize_cons, List.length_cons]
    nlinarith

theorem bitSize_RC {B : ℕ} {R : RC} (h : RCB B R) :
    bitSize R ≤ R.1.length * (2 * B + 12) + R.2.length * (B + 5) + 2 := by
  have h1 := bitSize_list_le (c := 2 * B + 11) R.1 fun g hg => by
    obtain ⟨ht, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := h.1 g hg
    rcases g with ⟨t, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [bitSize_prod, bitSize_nat] at ht ha1 ha2 hb1 hb2 ⊢; omega
  have h2 := bitSize_list_le (c := B + 4) R.2 fun r hr => by
    obtain ⟨ha1, ha2⟩ := h.2 r hr
    rcases r with ⟨a1, a2⟩
    simp only [bitSize_prod, bitSize_nat] at ha1 ha2 ⊢; omega
  rw [show 2 * B + 11 + 1 = 2 * B + 12 by omega] at h1
  rw [show B + 4 + 1 = B + 5 by omega] at h2
  have : bitSize R = bitSize R.1 + bitSize R.2 := bitSize_prod R.1 R.2
  omega

theorem RCB.mono {B B' : ℕ} {R : RC} (h : RCB B R) (hB : B ≤ B') : RCB B' R :=
  ⟨fun g hg => let ⟨a, ⟨b, c⟩, ⟨d, e⟩⟩ := h.1 g hg; ⟨a, ⟨b, by omega⟩, ⟨d, by omega⟩⟩,
   fun r hr => let ⟨a, b⟩ := h.2 r hr; ⟨a, by omega⟩⟩

lemma refB_rsub {B₁ B₂ : ℕ} {P : List Ref} (hP : ∀ r ∈ P, refB B₁ r) (s : ℕ) {r : Ref}
    (hr : refB B₂ r) : refB (max B₁ (s + B₂)) (rsub P s r) := by
  unfold rsub
  split_ifs with h0 h1
  · rw [List.getD_eq_getElem?_getD]
    cases hk : P[r.2]? with
    | none => exact ⟨by decide, Nat.zero_le _⟩
    | some q =>
      have := hP q (List.mem_of_getElem? hk)
      exact ⟨this.1, le_max_of_le_left this.2⟩
  · exact ⟨by simp, le_max_of_le_right (by have := hr.2; simp; omega)⟩
  · exact ⟨hr.1, le_max_of_le_right (by have := hr.2; omega)⟩

lemma refB_rsh {B : ℕ} (s : ℕ) {r : Ref} (hr : refB B r) : refB (s + B) (rsh s r) := by
  unfold rsh
  split_ifs
  · exact ⟨by simp, by have := hr.2; simp; omega⟩
  · exact ⟨hr.1, by have := hr.2; omega⟩

lemma refB_max_right {B s B₁ : ℕ} {r : Ref} (h : refB (s + B) r) : refB (max B₁ (s + B)) r :=
  ⟨h.1, le_max_of_le_right h.2⟩

theorem RCB.seqR {B₁ B₂ : ℕ} {R₁ R₂ : RC} (h₁ : RCB B₁ R₁) (h₂ : RCB B₂ R₂) :
    RCB (max B₁ (R₁.1.length + B₂)) (seqR R₁ R₂) := by
  refine ⟨fun g hg => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact (h₁.mono (le_max_left _ _)).1 g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨ht, ha, hb⟩ := h₂.1 g' hg'
      exact ⟨ht, refB_rsub h₁.2 _ ha, refB_rsub h₁.2 _ hb⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact refB_rsub h₁.2 _ (h₂.2 r' hr')

theorem RCB.parR {B₁ B₂ : ℕ} {R₁ R₂ : RC} (h₁ : RCB B₁ R₁) (h₂ : RCB B₂ R₂) :
    RCB (max B₁ (R₁.1.length + B₂)) (parR R₁ R₂) := by
  refine ⟨fun g hg => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact (h₁.mono (le_max_left _ _)).1 g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨ht, ha, hb⟩ := h₂.1 g' hg'
      exact ⟨ht, refB_max_right (refB_rsh _ ha), refB_max_right (refB_rsh _ hb)⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (h₁.mono (le_max_left _ _)).2 r hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact refB_max_right (refB_rsh _ (h₂.2 r' hr'))

theorem RCB.wireR {B : ℕ} {m : List ℕ} (hm : ∀ k ∈ m, k ≤ B) : RCB B (wireR m) :=
  ⟨fun g hg => by simp [Circ.wireR] at hg, fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨by simp, hm k hk⟩⟩

theorem RCB.gateR {B t a b : ℕ} (ht : t ≤ 2) (ha : a ≤ B) (hb : b ≤ B) : RCB B (gateR t a b) :=
  ⟨fun g hg => by
    simp only [Circ.gateR, List.mem_singleton] at hg
    subst hg; exact ⟨ht, ⟨by simp, ha⟩, ⟨by simp, hb⟩⟩,
   fun r hr => by
    simp only [Circ.gateR, List.mem_singleton] at hr
    subst hr; exact ⟨by simp, Nat.zero_le _⟩⟩

theorem RCB.nil (B : ℕ) : RCB B ([], []) := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! #### Families defined by recursion -/

/-- **A family defined by a `Poly` recursion with polynomially bounded members is `Poly`**:
`F (w + 1) = s (w, F w)`, and a `Poly` cap `B n` bounds `bitSize (F j) + j + 1` for `j ≤ n`. The
evaluation is a capped iteration of `(w, F w) ↦ (w + 1, F (w + 1))` with unary counter `n`. -/
theorem poly_of_iter {α : Type} [Coded α] {F : ℕ → α} {s : ℕ × α → α} (hs : Poly s)
    (hF : ∀ w, F (w + 1) = s (w, F w)) {B : ℕ → ℕ} (hB : Poly B)
    (hb : ∀ n j, j ≤ n → bitSize (F j) + j + 1 ≤ B n) : Poly F := by
  let step : ℕ × α → ℕ × α := fun p => (p.1 + 1, s p)
  have hstep : Poly step := (succ.comp fst).pair hs
  have hit : ∀ j, step^[j] (0, F 0) = (j, F j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hF]
  have hc := (cappedIterate hstep).comp (Poly.id.pair (hB.pair (const (0, F 0))))
  convert snd.comp hc using 1
  funext n
  simp only [Function.comp_apply, _root_.id]
  rw [iterate_cappedStep_eq step n (B n) (0, F 0) fun j _ hj => by
    rw [hit, bitSize_prod, bitSize_nat]; have := hb n j hj; omega, hit]

/-- `poly_of_iter` for codes: it suffices that `F j` has indices at most `c (j + 1)` and at most
`c (j + 1)` gates and outputs. -/
theorem poly_of_iterRC {F : ℕ → RC} {s : ℕ × RC → RC} (hs : Poly s)
    (hF : ∀ w, F (w + 1) = s (w, F w)) (c : ℕ) (hB : ∀ j, RCB (c * (j + 1)) (F j))
    (hl : ∀ j, (F j).1.length + (F j).2.length ≤ c * (j + 1)) : Poly F := by
  refine poly_of_iter hs hF (B := fun n => c * (n + 1) * (2 * (c * (n + 1)) + 12) + n + 3)
    (by fun_prop) fun n j hj => ?_
  have hb := bitSize_RC (hB j)
  have hl := hl j
  have h1 : c * (j + 1) ≤ c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (F j).1.length * (2 * (c * (j + 1)) + 12) + (F j).2.length * (c * (j + 1) + 5) ≤
      c * (j + 1) * (2 * (c * (j + 1)) + 12) := by nlinarith
  have h3 : c * (j + 1) * (2 * (c * (j + 1)) + 12) ≤ c * (n + 1) * (2 * (c * (n + 1)) + 12) :=
    Nat.mul_le_mul h1 (by omega)
  omega

/-! #### Codes side by side -/

lemma rsh_zero : rsh 0 = _root_.id := by
  funext r; unfold rsh; split_ifs with h
  · rw [Nat.zero_add]; exact (Prod.ext h.symm rfl)
  · rfl

lemma rgsh_zero : rgsh 0 = _root_.id := by
  funext g; simp [rgsh, rsh_zero]

lemma rsh_rsh (a b : ℕ) : rsh a ∘ rsh b = rsh (a + b) := by
  funext r; unfold rsh
  by_cases h : r.1 = 1 <;> simp [h, Nat.add_assoc]

lemma rgsh_rgsh (a b : ℕ) : rgsh a ∘ rgsh b = rgsh (a + b) := by
  funext g; simp only [Function.comp_apply, rgsh, ← rsh_rsh a b]

lemma parR_assoc (A B C : RC) : parR (parR A B) C = parR A (parR B C) := by
  simp only [parR, List.map_append, List.map_map, rgsh_rgsh, rsh_rsh, List.append_assoc,
    List.length_append, List.length_map]

@[simp] lemma parR_nil_left (R : RC) : parR ([], []) R = R := by
  simp [parR, rgsh_zero, rsh_zero]

@[simp] lemma parR_nil_right (R : RC) : parR R ([], []) = R := by simp [parR]

lemma foldl_parR : ∀ (Rs : List RC) (A : RC), Rs.foldl parR A = parR A (parL Rs)
  | [], A => by simp [parL]
  | R :: Rs, A => by rw [List.foldl_cons, foldl_parR Rs, parR_assoc]; rfl

lemma parL_eq_foldl (Rs : List RC) : parL Rs = Rs.foldl parR ([], []) := by
  rw [foldl_parR, parR_nil_left]

lemma bitSize_map_le {α : Type} [Coded α] {g : α → α} {c : ℕ} (hg : ∀ x, bitSize (g x) ≤ bitSize x + c) :
    ∀ xs : List α, bitSize (xs.map g) ≤ bitSize xs + xs.length * c
  | [] => by simp
  | x :: xs => by
    have h1 := hg x
    have h2 := bitSize_map_le hg xs
    simp only [List.map_cons, bitSize_cons, List.length_cons]
    nlinarith

lemma bitSize_rsh (s : ℕ) (r : Ref) : bitSize (rsh s r) ≤ bitSize r + s := by
  unfold rsh
  split_ifs with h
  · rcases r with ⟨a, b⟩
    simp only at h; subst h
    simp only [bitSize_prod, bitSize_nat]; omega
  · omega

lemma bitSize_rgsh (s : ℕ) (g : RGate) : bitSize (rgsh s g) ≤ bitSize g + 2 * s := by
  rcases g with ⟨t, a, b⟩
  have h1 := bitSize_rsh s a
  have h2 := bitSize_rsh s b
  simp only [rgsh, bitSize_prod] at h1 h2 ⊢
  omega

lemma length_le_bitSize' {α : Type} [Coded α] (xs : List α) : xs.length ≤ bitSize xs := by
  have := length_le_bitSize xs; omega

lemma bitSize_parR (A B : RC) : bitSize (parR A B) ≤ bitSize A + bitSize B * (1 + 2 * A.1.length) := by
  have e : ∀ R : RC, bitSize R = bitSize R.1 + bitSize R.2 := fun R => bitSize_prod R.1 R.2
  have h1 := bitSize_map_le (bitSize_rgsh A.1.length) B.1
  have h2 := bitSize_map_le (bitSize_rsh A.1.length) B.2
  have a1 := bitSize_append A.1 (B.1.map (rgsh A.1.length))
  have a2 := bitSize_append A.2 (B.2.map (rsh A.1.length))
  have l1 := length_le_bitSize' B.1
  have l2 := length_le_bitSize' B.2
  have m1 : B.1.length * (2 * A.1.length) ≤ bitSize B.1 * (2 * A.1.length) := Nat.mul_le_mul_right _ l1
  have m2 : B.2.length * A.1.length ≤ bitSize B.2 * (2 * A.1.length) := by nlinarith
  rw [e (parR A B), e A, e B]
  simp only [parR]
  nlinarith

lemma bitSize_foldl_parR (L : ℕ) : ∀ (ys : List RC) (A : RC), A.1.length + bitSize ys ≤ L →
    bitSize (ys.foldl parR A) ≤ bitSize A + bitSize ys * (1 + 2 * L)
  | [], A, _ => by simp
  | y :: ys, A, hL => by
    have ey : bitSize y = bitSize y.1 + bitSize y.2 := bitSize_prod y.1 y.2
    have ly := length_le_bitSize' y.1
    have hc := bitSize_cons y ys
    have ih := bitSize_foldl_parR L ys (parR A y) (by simp only [length_parR_1]; omega)
    have hp := bitSize_parR A y
    have m : bitSize y * (1 + 2 * A.1.length) ≤ bitSize y * (1 + 2 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [List.foldl_cons]
    nlinarith

/-- **Codes side by side are computed in polynomial time.** -/
theorem poly_parL : Poly parL := by
  have hf := Poly.foldl (f := parR) poly_parR (2 * Polynomial.X + 2 * Polynomial.X * Polynomial.X)
    (fun xs A j => by
      have hs := bitSize_sublist (List.take_sublist j xs)
      have hl := length_le_bitSize' A.1
      have eA : bitSize A = bitSize A.1 + bitSize A.2 := bitSize_prod A.1 A.2
      have h := bitSize_foldl_parR (bitSize (xs, A)) (xs.take j) A (by
        simp only [bitSize_prod]; omega)
      have : bitSize (xs.take j) * (1 + 2 * bitSize (xs, A)) ≤
          bitSize (xs, A) * (1 + 2 * bitSize (xs, A)) :=
        Nat.mul_le_mul_right _ (by simp only [bitSize_prod]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      have : bitSize A ≤ bitSize (xs, A) := by simp only [bitSize_prod]; omega
      nlinarith)
  convert hf.comp (Poly.id.pair (const ([], []))) using 1
  funext Rs
  simp [parL_eq_foldl]

@[fun_prop] theorem poly_parLFn {α : Type} [Coded α] {f : α → List RC} (hf : Poly f) :
    Poly (fun a => parL (f a)) := poly_parL.comp hf

end Cost

end Circ
end Lemmata.PolyhedralPPAD
