module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircRC

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the door circuit: the colour stage

* `trimN k R` (normalise a word code to `k` output references), `Rep.trimN`; `bitsL w v`, the
  bits of a constant.
* Field bits enter through numberings `eQ i t`, `eP i t` (natural-number functions of the field
  indices), so the codes are functions of `n`, `|N|` and natural numbers only.
* **`rep_tG`**, **`rep_vertW`**, **`rep_colW`** (for a colour code `Rc` with
  `Rep C.G (fun p => p.1 * |N| + p.2) Fin.val Rc`), and **`rep_colStage`**: field bit `z` at
  `posE n N z`, colour bit `(j, t)` at `width n N + (j (|n| + 1) + t)`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

/-- Normalise a code to `k` output references. -/
def trimN (k : ℕ) (R : RC) : RC := (R.1, (List.range k).map fun i => R.2.getD i ref0)

@[simp] lemma length_trimN_2 (k : ℕ) (R : RC) : (trimN k R).2.length = k := by simp [trimN]
@[simp] lemma length_trimN_1 (k : ℕ) (R : RC) : (trimN k R).1.length = R.1.length := rfl

theorem Rep.trimN {ι : Type} {k : ℕ} {f : (ι → Bool) → Fin k → Bool} {G : Gad ι (Fin k) f}
    {ei : ι → ℕ} {R : RC} (h : Rep G ei Fin.val R) : Rep G ei Fin.val (Circ.trimN k R) where
  code o L := h.code o L
  out o L j := by
    rw [h.out]
    simp [rout, Circ.trimN, List.getD_eq_getElem?_getD]
  out_lt j := by simp

/-- The bits of a constant. -/
def bitsL (w v : ℕ) : List Bool := List.ofFn (toBits w v)

lemma bitsL_getD (w v : ℕ) (t : Fin w) : (bitsL w v).getD t false = toBits w v t := by
  simp [bitsL, List.getD_eq_getElem?_getD]

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ} {ι : Type} (F : FI n N → ι) {ei : ι → ℕ} {M : ℕ}
  {eQ eP : ℕ → ℕ → ℕ}

/-- The code of `tG F j i`: field bit `iP p t` numbered `eP p t`. -/
def tGR (n M j i : ℕ) (eP : ℕ → ℕ → ℕ) : RC :=
  seqR (famR fun p : Fin n => if p.val < j then
      eqCGR M (Nat.size n) (List.ofFn fun t : Fin (Nat.size n) => eP p.val t.val)
        (bitsL (Nat.size n) i) true
    else constR false) (foldR (gateR 1 0 1) (constR false) n)

theorem rep_tG (hM : ∀ x, ei x < M) (hP : ∀ i t, ei (F (iP i t)) = eP i.val t.val) (j : ℕ)
    (i : Fin n) : Circ.Rep (tG F j i) ei (fun _ => 0) (tGR n M j i.val eP) := by
  unfold tG tGR; apply Rep.cast
  refine rep_anyV fun p => ?_
  have he := rep_eqCG (M := M) (a := fun t => F (iP p t)) (v := i.val) hM
    (bitsL_getD (Nat.size n) i.val)
    (decide_eq_true (lt_trans i.isLt (Nat.lt_size_self n))).symm
  have hl : List.ofFn (ei ∘ fun t => F (iP p t)) =
      List.ofFn fun t : Fin (Nat.size n) => eP p.val t.val := by
    congr 1; funext t; exact hP p t
  rw [hl] at he
  exact rep_gIte _ he (rep_constG false ei)

/-- The code of `vertW F j i`: field bit `iQ i t` numbered `eQ i t`. -/
def vertWR (n N M j i : ℕ) (eQ eP : ℕ → ℕ → ℕ) : RC :=
  seqR (parR (trim1 (tGR n M j i eP)) (wireR (List.ofFn fun t : Fin (Nat.size N) => eQ i t.val)))
    (incR (Nat.size N))

@[simp] lemma length_vertWR_2 (n N M j i : ℕ) (eQ eP : ℕ → ℕ → ℕ) :
    (vertWR n N M j i eQ eP).2.length = Nat.size N := by simp [vertWR, length_incR_2]

theorem rep_vertW (hM : ∀ x, ei x < M) (hQ : ∀ i t, ei (F (iQ i t)) = eQ i.val t.val)
    (hP : ∀ i t, ei (F (iP i t)) = eP i.val t.val) (j : ℕ) (i : Fin n) :
    Circ.Rep (vertW F j i) ei Fin.val (vertWR n N M j i.val eQ eP) := by
  unfold vertW vertWR; apply Rep.cast
  have hw : Circ.Rep (wire (fun t => F (iQ i t))) ei Fin.val
      (wireR (List.ofFn fun t : Fin (Nat.size N) => eQ i.val t.val)) :=
    Rep.wire fun t => by simp [hQ]
  have hp : Circ.Rep _ ei (incI (Nat.size N)) _ := (((rep_tG F hM hP j i).trim1).par hw).congr
    (by funext z; rcases z with _ | t <;> simp [incI, Nat.add_comm]) rfl
  exact hp.seq (rep_incG _)

/-- The code of `colW F C j`, for a colour code `Rc`. -/
def colWR (n N M j : ℕ) (eQ eP : ℕ → ℕ → ℕ) (Rc : RC) : RC :=
  seqR (parL (List.ofFn fun i : Fin n => vertWR n N M j i.val eQ eP)) Rc

theorem rep_colW (hM : ∀ x, ei x < M) (hQ : ∀ i t, ei (F (iQ i t)) = eQ i.val t.val)
    (hP : ∀ i t, ei (F (iP i t)) = eP i.val t.val) (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) (j : ℕ) :
    Circ.Rep (colW F C j) ei Fin.val (colWR n N M j eQ eP Rc) := by
  unfold colW colWR; apply Rep.cast
  exact (Rep.vec (Nat.size N) n _ _ (fun i => rep_vertW F hM hQ hP j i)
    (fun _ => length_vertWR_2 ..)).seq hC

/-- Numbering of the field bits `iQ i t` in the word (`posE`). -/
def eQW (n N : ℕ) (i t : ℕ) : ℕ := Nat.size n + (t + Nat.size N * i)
/-- Numbering of the field bits `iP i t` in the word (`posE`). -/
def ePW (n N : ℕ) (i t : ℕ) : ℕ := Nat.size n + (n * Nat.size N + (t + Nat.size n * i))

lemma posE_iQ (i : Fin n) (t : Fin (Nat.size N)) : (posE n N (iQ i t)).val = eQW n N i t := by
  rfl

lemma posE_iP (i : Fin n) (t : Fin (Nat.size n)) : (posE n N (iP i t)).val = ePW n N i t := by
  rfl

/-- The code of the colour stage. -/
def colStageR (n N : ℕ) (Rc : RC) : RC :=
  parR (wireR (List.range (width n N))) (parL (List.ofFn fun j : Fin (n + 1) =>
    trimN (Nat.size n + 1) (colWR n N (width n N) j.val (eQW n N) (ePW n N) Rc)))

/-- Output numbering of the colour stage. -/
def eW1 (n N : ℕ) : W1 n N → ℕ :=
  Sum.elim (fun z => (posE n N z).val) (fun p => width n N + (p.1.val * (Nat.size n + 1) + p.2.val))

/-- **The colour stage is `colStageR`**: fields at `posE`, then the colour words. -/
theorem rep_colStage (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) :
    Circ.Rep (colStage C) (fun z => (posE n N z).val) (eW1 n N) (colStageR n N Rc) := by
  unfold colStage colStageR
  have hv := Rep.vec (Nat.size n + 1) (n + 1) _ _
    (fun j => (rep_colW id (fun z => (posE n N z).isLt) posE_iQ posE_iP C hC j.val).trimN)
    (fun _ => length_trimN_2 ..)
  exact rep_keep hv _ (fun z => (posE n N z).isLt)
