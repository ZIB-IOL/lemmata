module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCAdd

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sums of shifted input words

Inputs are `D` words of `wb` bits, `Fin D × Fin wb`, numbered `wpos wb (j, t) = j · wb + t`.
A **term** `q = (k, s) : ℕ × ℕ` is the constant `1` (`k = 0`) or the input word `k − 1`, shifted
left by `s` (a multiplication by `2^s` that costs no adder); its value is `tval x q`. A sum of a
list of terms is a chain of ripple-carry adders: stage `j` adds term `j` to the partial sum
computed once by the previous stage, so no partial sum is duplicated.

* `ofBits_shift` (shifted words), `ofBits_ext_zero` (zero extension).
* `termG D wb W q` (two constants and wires), **`ofBits_tbit`**: its value is `tval x q` if
  `s + wb ≤ W`; `termR`, **`rep_termG`**, `poly_termR`.
* `sumG D wb W ts j` (the first `j` terms of `ts`), **`ofBits_sumF`**: the value of the whole
  list is `(∑ tval) % 2^W` when every term fits; `sumR`, **`rep_sumG`**, **`poly_sumR`**.
* `poly_of_iterP`: `poly_of_iter` with a parameter.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Families defined by recursion with a parameter -/

/-- **`poly_of_iter` with a parameter**: `F p (w + 1) = s ((p, w), F p w)`, `F p 0 = z p`, and
a `Poly` cap bounds the members `F p j`, `j ≤ n`. -/
theorem poly_of_iterP {P α : Type} [Coded P] [Coded α] {F : P → ℕ → α} {z : P → α}
    {s : (P × ℕ) × α → α} (hz : Poly z) (hs : Poly s) (h0 : ∀ p, F p 0 = z p)
    (hF : ∀ p w, F p (w + 1) = s ((p, w), F p w)) {B : P × ℕ → ℕ} (hB : Poly B)
    (hb : ∀ p n j, j ≤ n → bitSize (F p j) ≤ B (p, n)) :
    Poly (fun q : P × ℕ => F q.1 q.2) := by
  let step : (P × ℕ) × α → (P × ℕ) × α := fun q => ((q.1.1, q.1.2 + 1), s q)
  have hstep : Poly step := ((fst.comp fst).pair (succ.comp (snd.comp fst))).pair hs
  have hit : ∀ p j, step^[j] ((p, 0), F p 0) = ((p, j), F p j) := by
    intro p j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp only [step, hF]
  have hcap : Poly (fun q : P × ℕ => bitSize q.1 + (q.2 + 1 + B q)) := by
    have := size.comp (fst (α := P) (β := ℕ))
    fun_prop
  have hinit : Poly (fun q : P × ℕ => ((q.1, 0), z q.1)) :=
    (fst.pair (const 0)).pair (hz.comp fst)
  have hc := (cappedIterate hstep).comp (snd.pair (hcap.pair hinit))
  simp only [Function.comp_def] at hc
  convert snd.comp hc using 1
  funext q
  rcases q with ⟨p, n⟩
  simp only [Function.comp_apply]
  rw [← h0, iterate_cappedStep_eq step n _ ((p, 0), F p 0) fun j _ hj => by
    rw [hit, bitSize_prod, bitSize_prod, bitSize_nat]; have := hb p n j hj; omega, hit]

/-! ### Values of shifted words -/

lemma ofBits_const_false : ∀ w : ℕ, ofBits (fun _ : Fin w => false) = 0
  | 0 => ofBits_zero _
  | w + 1 => by rw [ofBits_succ]; simp [ofBits_const_false w]

/-- Zero extension. -/
lemma ofBits_ext_zero : ∀ (wb W : ℕ) (g : ℕ → Bool), wb ≤ W → (∀ t, wb ≤ t → g t = false) →
    ofBits (fun t : Fin W => g t.val) = ofBits (fun t : Fin wb => g t.val)
  | 0, W, g, _, hg => by
    rw [ofBits_zero]
    have : (fun t : Fin W => g t.val) = fun _ => false := funext fun t => hg t (Nat.zero_le _)
    rw [this, ofBits_const_false]
  | wb + 1, 0, g, h, _ => absurd h (by omega)
  | wb + 1, W + 1, g, h, hg => by
    rw [ofBits_succ, ofBits_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [ofBits_ext_zero wb W (fun t => g (t + 1)) (by omega) (fun t ht => hg _ (by omega))]

/-- **A word shifted left by `s`** has value `2^s` times its value. -/
lemma ofBits_shift (g : ℕ → Bool) (wb : ℕ) (hg : ∀ t, wb ≤ t → g t = false) :
    ∀ (s W : ℕ), s + wb ≤ W →
      ofBits (fun t : Fin W => if s ≤ t.val then g (t.val - s) else false) =
        ofBits (fun t : Fin wb => g t.val) * 2 ^ s
  | 0, W, h => by
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, pow_zero, mul_one]
    exact ofBits_ext_zero wb W g (by omega) hg
  | s + 1, 0, h => absurd h (by omega)
  | s + 1, W + 1, h => by
    rw [ofBits_succ]
    have e : (fun i : Fin W => (fun t : Fin (W + 1) =>
        if s + 1 ≤ t.val then g (t.val - (s + 1)) else false) i.succ) =
        fun i : Fin W => if s ≤ i.val then g (i.val - s) else false := by
      funext i
      simp only [Fin.val_succ]
      by_cases hi : s ≤ i.val
      · rw [if_pos (by omega), if_pos hi]; congr 1; omega
      · rw [if_neg (by omega), if_neg hi]
    rw [e, ofBits_shift g wb hg s W (by omega)]
    simp [pow_succ]
    ring

/-! ### Terms -/

/-- A term `(k, s)`: the constant `1` (`k = 0`) or the input word `k − 1`, shifted by `s`. -/
abbrev Term := ℕ × ℕ

/-- The input numbering of words: bit `t` of word `j` is input `j · wb + t`. -/
def wpos (wb : ℕ) {D : ℕ} (p : Fin D × Fin wb) : ℕ := p.1.val * wb + p.2.val

lemma wpos_lt {D wb : ℕ} (p : Fin D × Fin wb) : wpos wb p < D * wb := by
  unfold wpos
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have : p.1.val * wb + wb ≤ D * wb := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

variable {D wb : ℕ}

/-- The source of output bit `t` of term `q`: the constant `false`, the constant `true`, or an
input bit. -/
def tsrc (D wb : ℕ) (q : Term) (t : ℕ) : Unit ⊕ (Unit ⊕ (Fin D × Fin wb)) :=
  if q.1 = 0 then (if t = q.2 then .inr (.inl ()) else .inl ())
  else if h : q.1 - 1 < D ∧ q.2 ≤ t ∧ t - q.2 < wb then
    .inr (.inr (⟨q.1 - 1, h.1⟩, ⟨t - q.2, h.2.2⟩))
  else .inl ()

/-- Bit `t` of the shifted term `q`. -/
def tbit (x : Fin D × Fin wb → Bool) (q : Term) (t : ℕ) : Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) x) (tsrc D wb q t)

/-- The value of input word `j` (`0` out of range). -/
def wval (x : Fin D × Fin wb → Bool) (j : ℕ) : ℕ :=
  if h : j < D then ofBits (fun t => x (⟨j, h⟩, t)) else 0

/-- **The value of a term.** -/
def tval (x : Fin D × Fin wb → Bool) (q : Term) : ℕ :=
  (if q.1 = 0 then 1 else wval x (q.1 - 1)) * 2 ^ q.2

/-- **A term that fits has its value.** -/
theorem ofBits_tbit (x : Fin D × Fin wb → Bool) (q : Term) {W : ℕ} (hw : 1 ≤ wb)
    (h : q.2 + wb ≤ W) : ofBits (fun t : Fin W => tbit x q t.val) = tval x q := by
  let g : ℕ → Bool := fun t => if q.1 = 0 then decide (t = 0)
    else if h : q.1 - 1 < D ∧ t < wb then x (⟨q.1 - 1, h.1⟩, ⟨t, h.2⟩) else false
  have hg : ∀ t, wb ≤ t → g t = false := by
    intro t ht
    simp only [g]
    split_ifs with h0 h1
    · simp; omega
    · omega
    · rfl
  have e : (fun t : Fin W => tbit x q t.val) =
      fun t => if q.2 ≤ t.val then g (t.val - q.2) else false := by
    funext t
    simp only [tbit, tsrc, g]
    by_cases h0 : q.1 = 0
    · simp only [h0, ite_true]
      by_cases ht : t.val = q.2
      · simp [ht]
      · by_cases hs : q.2 ≤ t.val
        · simp [ht, hs]; omega
        · simp [ht, hs]
    · simp only [h0, ite_false]
      by_cases hs : q.2 ≤ t.val
      · simp only [hs, ite_true, true_and]
        by_cases hj : q.1 - 1 < D ∧ t.val - q.2 < wb
        · rw [dif_pos hj, dif_pos hj]; rfl
        · rw [dif_neg hj, dif_neg hj]; rfl
      · simp only [hs, ite_false, false_and, and_false, dif_neg, not_false_eq_true]
        rfl
  rw [e, ofBits_shift g wb hg q.2 W h, tval]
  congr 1
  by_cases h0 : q.1 = 0
  · simp only [g, h0, ite_true]
    obtain ⟨w', rfl⟩ : ∃ w', wb = w' + 1 := ⟨wb - 1, by omega⟩
    rw [ofBits_succ]
    simp [ofBits_const_false]
  · simp only [g, h0, ite_false, wval]
    by_cases hj : q.1 - 1 < D
    · rw [dif_pos hj]
      congr 1
      funext t
      rw [dif_pos ⟨hj, t.isLt⟩]
    · rw [dif_neg hj]
      have : (fun t : Fin wb => if h : q.1 - 1 < D ∧ t.val < wb then
          x (⟨q.1 - 1, h.1⟩, ⟨t.val, h.2⟩) else false) = fun _ => false :=
        funext fun t => dif_neg (fun h => hj h.1)
      rw [this, ofBits_const_false]

/-- **The term gadget**: two constants and wires. -/
def termG (D wb W : ℕ) (q : Term) : Gad (Fin D × Fin wb) (Fin W) (fun x t => tbit x q t.val) :=
  ((falseG.par ((constG true).par (wire (id : Fin D × Fin wb → Fin D × Fin wb)))).seq
    (wire (fun t : Fin W => tsrc D wb q t.val))).cast (by funext x t; rfl)

/-- The position of output bit `t` of term `q` among `false`, `true`, the inputs. -/
def tpos (D wb : ℕ) (q : Term) (t : ℕ) : ℕ :=
  if q.1 = 0 then (if t = q.2 then 1 else 0)
  else if q.1 - 1 < D then (if q.2 ≤ t then (if t - q.2 < wb then
    2 + ((q.1 - 1) * wb + (t - q.2)) else 0) else 0) else 0

/-- **The code of a term.** -/
def termR (D wb W : ℕ) (q : Term) : RC :=
  seqR (parR falseR (parR (constR true) (wireR (List.range (D * wb)))))
    (wireR ((List.range W).map (tpos D wb q)))

lemma length_falseR_2 : falseR.2.length = 1 := rfl
lemma length_constR_2 (b : Bool) : (constR b).2.length = 1 := by
  cases b <;> rfl

theorem rep_termG (D wb W : ℕ) (q : Term) :
    Rep (termG D wb W q) (wpos wb) Fin.val (termR D wb W q) := by
  have h1 := (rep_falseG (ι := Fin D × Fin wb) (wpos wb)).par
    ((rep_constG true (wpos wb)).par (Rep.wire (eκ := wpos wb) (r := id)
      (m := List.range (D * wb)) (fun j => by simp [List.getElem?_range (wpos_lt j)])))
  unfold termG
  apply Rep.cast
  refine h1.seq (Rep.wire (fun t => ?_))
  simp only [List.getElem?_map, List.getElem?_range t.isLt, Option.map_some, tpos, tsrc,
    length_falseR_2, length_constR_2]
  by_cases h0 : q.1 = 0
  · by_cases ht : t.val = q.2 <;> simp [h0, ht]
  · simp only [h0, ite_false]
    by_cases hj : q.1 - 1 < D ∧ q.2 ≤ t.val ∧ t.val - q.2 < wb
    · rw [dif_pos hj]; simp [wpos, hj.1, hj.2.1, hj.2.2]; omega
    · rw [dif_neg hj]
      by_cases h1 : q.1 - 1 < D
      · by_cases h2 : q.2 ≤ t.val
        · have h3 : ¬ t.val - q.2 < wb := fun h3 => hj ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]

lemma length_termR_1 (D wb W : ℕ) (q : Term) : (termR D wb W q).1.length = 5 := by
  simp [termR, falseR, constR, seqR, parR, gateR, wireR]

lemma length_termR_2 (D wb W : ℕ) (q : Term) : (termR D wb W q).2.length = W := by
  simp [termR, seqR, wireR]

lemma tpos_le (D wb : ℕ) (q : Term) (t : ℕ) : tpos D wb q t ≤ D * wb + 2 := by
  unfold tpos
  split_ifs with h0 h1 h2 h3 h4
  all_goals try omega
  have : (q.1 - 1) * wb + wb ≤ D * wb := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
  omega

lemma RCB_termR (D wb W : ℕ) (q : Term) : RCB (D * wb + 10) (termR D wb W q) := by
  have hf : RCB 1 falseR := by unfold RCB gateB refB; decide
  have hc : RCB 3 (constR true) := by unfold RCB gateB refB; decide
  have hw : RCB (D * wb) (wireR (List.range (D * wb))) :=
    RCB.wireR fun k hk => by simp only [List.mem_range] at hk; omega
  have hp := hf.parR (hc.parR hw)
  have hs : RCB (D * wb + 2) (wireR ((List.range W).map (tpos D wb q))) :=
    RCB.wireR fun k hk => by
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨t, -, rfl⟩ := hk
      exact tpos_le D wb q t
  refine (hp.seqR hs).mono ?_
  simp [falseR, constR, seqR, parR, gateR, wireR]
  omega

theorem poly_tpos : Poly (fun p : ((ℕ × ℕ) × Term) × ℕ => tpos p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  unfold tpos
  exact poly_iteD (by fun_prop) (poly_iteD (by fun_prop) (by fun_prop) (by fun_prop))
    (poly_iteD (by fun_prop) (poly_iteD (by fun_prop) (poly_iteD (by fun_prop) (by fun_prop)
      (by fun_prop)) (by fun_prop)) (by fun_prop))

theorem poly_termR : Poly (fun p : (ℕ × ℕ × ℕ) × Term => termR p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold termR
  have h1 : Poly (fun p : (ℕ × ℕ × ℕ) × Term => (List.range p.1.2.2).map
      (tpos p.1.1 p.1.2.1 p.2)) :=
    mapFn (f := fun q : ((ℕ × ℕ × ℕ) × Term) × ℕ => tpos q.1.1.1 q.1.1.2.1 q.1.2 q.2)
      (poly_tpos.comp ((((fst.comp (fst.comp fst)).pair (fst.comp (snd.comp (fst.comp fst)))).pair
        (snd.comp fst)).pair snd)) (Poly.range.comp (snd.comp (snd.comp fst)))
  have h2 : Poly (fun p : (ℕ × ℕ × ℕ) × Term => List.range (p.1.1 * p.1.2.1)) :=
    Poly.range.comp (by fun_prop)
  have h3 : Poly (fun _ : (ℕ × ℕ × ℕ) × Term => falseR) := const _
  have h4 : Poly (fun _ : (ℕ × ℕ × ℕ) × Term => constR true) := const _
  fun_prop

/-! ### Sums of terms -/

/-- The bits of the sum of the first `j` terms of `ts`. -/
def sumF (W : ℕ) (ts : List Term) (x : Fin D × Fin wb → Bool) : ℕ → Fin W → Bool
  | 0 => fun _ => false
  | j + 1 => addF false (sumF W ts x j) (fun t => tbit x (ts.getD j (0, 0)) t.val)

/-- **The value of a sum of terms**, every term fitting in `W` bits. -/
theorem ofBits_sumF (x : Fin D × Fin wb → Bool) {W : ℕ} {ts : List Term} (hw : 1 ≤ wb)
    (hts : ∀ q ∈ ts, q.2 + wb ≤ W) :
    ∀ j, j ≤ ts.length → ofBits (sumF W ts x j) = ((ts.take j).map (tval x)).sum % 2 ^ W
  | 0, _ => by simp [sumF, ofBits_const_false]
  | j + 1, hj => by
    have hjl : j < ts.length := by omega
    have hmem : ts.getD j (0, 0) ∈ ts := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
    rw [sumF, ofBits_addF, ofBits_sumF x hw hts j (by omega),
      ofBits_tbit x _ hw (hts _ hmem), List.take_add_one, List.getElem?_eq_getElem hjl]
    simp only [Bool.toNat_false, add_zero, List.map_append, List.sum_append, Option.toList_some,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [List.getD_eq_getElem _ _ hjl, Nat.mod_add_mod]

/-- **The sum gadget**: the first `j` terms of `ts`, one adder per term. -/
def sumG (D wb W : ℕ) (ts : List Term) :
    (j : ℕ) → Gad (Fin D × Fin wb) (Fin W) (fun x => sumF W ts x j)
  | 0 => (falseG.map (fun _ : Fin W => ())).cast rfl
  | j + 1 => ((falseG.par ((sumG D wb W ts j).par (termG D wb W (ts.getD j (0, 0))))).seq
      (addG W)).cast rfl

/-- **The code of the sum gadget.** -/
def sumR (D wb W : ℕ) (ts : List Term) : ℕ → RC
  | 0 => seqR falseR (wireR ((List.range W).map fun _ => 0))
  | j + 1 => seqR (parR falseR (parR (sumR D wb W ts j) (termR D wb W (ts.getD j (0, 0)))))
      (addR W)

lemma length_sumR_2 (D wb W : ℕ) (ts : List Term) : ∀ j, (sumR D wb W ts j).2.length = W
  | 0 => by simp [sumR, seqR, wireR]
  | j + 1 => by simp [sumR, length_addR_2]

lemma length_sumR_1 (D wb W : ℕ) (ts : List Term) :
    ∀ j, (sumR D wb W ts j).1.length = 2 + j * (15 * W + 7)
  | 0 => by simp [sumR, falseR, seqR, wireR]
  | j + 1 => by
    simp only [sumR, length_seqR_1, length_parR_1, length_sumR_1 D wb W ts j, length_termR_1,
      length_addR_1]
    simp [falseR]
    ring

theorem rep_sumG (D wb W : ℕ) (ts : List Term) :
    ∀ j, Rep (sumG D wb W ts j) (wpos wb) Fin.val (sumR D wb W ts j)
  | 0 => by
    unfold sumG sumR
    apply Rep.cast
    exact (rep_falseG (wpos wb)).map (fun t => by simp)
  | j + 1 => by
    unfold sumG sumR
    apply Rep.cast
    have hp := ((rep_falseG (wpos wb)).par ((rep_sumG D wb W ts j).par
      (rep_termG D wb W (ts.getD j (0, 0))))).congr (eo' := ltcI W) (by
        funext z
        rcases z with _ | i | i <;> simp [ltcI, length_falseR_2, length_sumR_2] <;> omega) rfl
    exact hp.seq (rep_addG W)

/-! ### Cost of the sum code -/

lemma RCB_falseR : RCB 1 falseR := by unfold RCB gateB refB; decide

lemma RCB_sumR (D wb W : ℕ) (ts : List Term) :
    ∀ j, RCB ((D * wb + 60 * W + 60) * (j + 1)) (sumR D wb W ts j)
  | 0 => by
    have hw : RCB 0 (wireR ((List.range W).map fun _ => 0)) :=
      RCB.wireR fun k hk => by simp only [List.mem_map] at hk; omega
    refine (RCB_falseR.seqR hw).mono ?_
    simp [falseR]
  | j + 1 => by
    have ih := RCB_sumR D wb W ts j
    have hl := length_sumR_1 D wb W ts j
    have hA := RCB_addR W
    have h := (RCB_falseR.parR (ih.parR (RCB_termR D wb W (ts.getD j (0, 0))))).seqR hA
    refine h.mono ?_
    simp only [length_parR_1, hl, length_termR_1]
    have e1 : falseR.1.length = 2 := rfl
    rw [e1]
    have hk : (15 * W + 7) * j ≤ (D * wb + 60 * W + 60) * j :=
      Nat.mul_le_mul_right _ (by omega)
    have : (D * wb + 60 * W + 60) * (j + 1 + 1) =
        (D * wb + 60 * W + 60) * j + 2 * (D * wb + 60 * W + 60) := by ring
    have : (D * wb + 60 * W + 60) * (j + 1) =
        (D * wb + 60 * W + 60) * j + (D * wb + 60 * W + 60) := by ring
    have : j * (15 * W + 7) = (15 * W + 7) * j := by ring
    simp only [max_le_iff]
    omega

/-- **The sum code is computed in polynomial time** in `(D, wb, W, ts)` and unary `j`. -/
theorem poly_sumR : Poly (fun q : (ℕ × ℕ × ℕ × List Term) × ℕ =>
    sumR q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  have hz : Poly (fun p : ℕ × ℕ × ℕ × List Term => seqR falseR
      (wireR ((List.range p.2.2.1).map fun _ => 0))) := by
    have : Poly (fun p : ℕ × ℕ × ℕ × List Term => (List.range p.2.2.1).map fun _ => 0) :=
      mapFn (f := fun _ : (ℕ × ℕ × ℕ × List Term) × ℕ => 0) (const 0)
        (Poly.range.comp (fst.comp (snd.comp snd)))
    have h3 : Poly (fun _ : ℕ × ℕ × ℕ × List Term => falseR) := const _
    fun_prop
  have hs : Poly (fun q : ((ℕ × ℕ × ℕ × List Term) × ℕ) × RC =>
      seqR (parR falseR (parR q.2 (termR q.1.1.1 q.1.1.2.1 q.1.1.2.2.1
        (q.1.1.2.2.2.getD q.1.2 (0, 0))))) (addR q.1.1.2.2.1)) := by
    have ht := poly_termR.comp (((fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp
      (fst.comp fst))).pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))))).pair
      ((poly_getD (0, 0)).comp ((snd.comp (snd.comp (snd.comp (fst.comp fst)))).pair
        (snd.comp fst))) : Poly (fun q : ((ℕ × ℕ × ℕ × List Term) × ℕ) × RC =>
          ((q.1.1.1, q.1.1.2.1, q.1.1.2.2.1), q.1.1.2.2.2.getD q.1.2 (0, 0))))
    have ha := poly_addR.comp (fst.comp (snd.comp (snd.comp (fst.comp
      (fst (α := (ℕ × ℕ × ℕ × List Term) × ℕ) (β := RC))))))
    have h3 : Poly (fun _ : ((ℕ × ℕ × ℕ × List Term) × ℕ) × RC => falseR) := const _
    fun_prop
  refine poly_of_iterP (F := fun p j => sumR p.1 p.2.1 p.2.2.1 p.2.2.2 j) hz hs
    (fun _ => rfl) (fun _ _ => rfl)
    (B := fun q => (2 + (bitSize q.1 + q.2 + 1) * (15 * (bitSize q.1 + q.2 + 1) + 7)) *
      (2 * (((bitSize q.1 + q.2 + 1) * (bitSize q.1 + q.2 + 1) + 60 * (bitSize q.1 + q.2 + 1)
        + 60) * (bitSize q.1 + q.2 + 1)) + 12) + (bitSize q.1 + q.2 + 1) *
      ((((bitSize q.1 + q.2 + 1) * (bitSize q.1 + q.2 + 1) + 60 * (bitSize q.1 + q.2 + 1)
        + 60) * (bitSize q.1 + q.2 + 1)) + 5) + 2)
    (by have := size.comp (fst (α := ℕ × ℕ × ℕ × List Term) (β := ℕ)); fun_prop) ?_
  intro p n j hj
  rcases p with ⟨D, wb, W, ts⟩
  have hb := bitSize_RC (RCB_sumR D wb W ts j)
  rw [length_sumR_1, length_sumR_2] at hb
  simp only [bitSize_prod, bitSize_nat]
  set a := D + 1 + (wb + 1 + (W + 1 + bitSize ts)) + n + 1
  have hD : D ≤ a := by omega
  have hwb : wb ≤ a := by omega
  have hW : W ≤ a := by omega
  have hj' : j + 1 ≤ a := by omega
  have hDw : D * wb ≤ a * a := Nat.mul_le_mul hD hwb
  have hK : (D * wb + 60 * W + 60) * (j + 1) ≤ (a * a + 60 * a + 60) * a :=
    Nat.mul_le_mul (by omega) hj'
  have hL : 2 + j * (15 * W + 7) ≤ 2 + a * (15 * a + 7) := by
    have := Nat.mul_le_mul (show j ≤ a by omega) (show 15 * W + 7 ≤ 15 * a + 7 by omega)
    omega
  calc bitSize (sumR D wb W ts j)
      ≤ (2 + j * (15 * W + 7)) * (2 * ((D * wb + 60 * W + 60) * (j + 1)) + 12) +
          W * ((D * wb + 60 * W + 60) * (j + 1) + 5) + 2 := hb
    _ ≤ (2 + a * (15 * a + 7)) * (2 * ((a * a + 60 * a + 60) * a) + 12) +
          a * ((a * a + 60 * a + 60) * a + 5) + 2 := by gcongr

end Circ
end Lemmata.PolyhedralPPAD
