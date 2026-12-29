module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircRCD

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the door circuit: selection, output and the whole circuit

* `chainR` (**`rep_chainG`**), `selStageR` (**`rep_selStage`**), `outStageR`
  (**`rep_outStage`**).
* **`rep_doorG`**: for a colour code `Rc` with `Rep C.G (fun p => p.1 |N| + p.2) Fin.val Rc`,
  `doorG C s` is `doorR n N Rc (decide (s = -1))`, word bits numbered `Fin.val` on both sides.
* **`doorG_code`**, **`doorG_out`**: the gate list and outputs of the door circuit on
  `width n N` wires are `rcode`/`rout` of `doorR` at offset `width n N` with inputs
  `List.range (width n N)`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

/-- A gadget on `Fin m` inputs numbered `Fin.val`: inputs read as `List.range m`. -/
theorem Rep.code_range {m : ℕ} {κ : Type} {f : (Fin m → Bool) → κ → Bool} {G : Gad (Fin m) κ f}
    {eo : κ → ℕ} {R : RC} (h : Rep G Fin.val eo R) (o : ℕ) :
    G.code o Fin.val = rcode R o (List.range m) := by
  rw [← h.code]; congr 1; funext i; simp [List.getD_eq_getElem?_getD]

theorem Rep.out_range {m : ℕ} {κ : Type} {f : (Fin m → Bool) → κ → Bool} {G : Gad (Fin m) κ f}
    {eo : κ → ℕ} {R : RC} (h : Rep G Fin.val eo R) (o : ℕ) (j : κ) :
    G.out o Fin.val j = rout R o (List.range m) (eo j) := by
  rw [← h.out]; congr 1; funext i; simp [List.getD_eq_getElem?_getD]

end Circ

namespace WeakCirc

open WeakEOL WeakBits Circ

variable {n N : ℕ} {col : (Fin n → ℕ) → ℕ}

/-! ### Selection -/

/-- The code of the selection chain over the candidates `l`. -/
def chainR (n N : ℕ) : List ℕ → RC
  | [] => wireR (List.range (width n N))
  | k :: l => seqR (parR (wireR [M1 n N + k % (n + 2)])
      (parR (seqR (wireR (List.range (width n N))) (RGR n N k)) (chainR n N l)))
      (muxWR (width n N) 1 (RGR n N k).2.length)

lemma eW2_wF2 (z : FI n N) : eW2 n N (wF2 z) = eF n N z := rfl

theorem rep_chainG : ∀ l : List ℕ,
    Circ.Rep (chainG wK2 wF2 (fun k => RG (n := n) (N := N) k) l) (eW2 n N) (eF n N) (chainR n N l)
  | [] => by
    rw [chainG]; apply Rep.cast
    exact Rep.wire fun z => by simp [eW2_wF2, eF]
  | k :: l => by
    rw [chainG]; apply Rep.cast
    have hS : Circ.Rep (inG (wK2 (n := n) (N := N) k)) (eW2 n N) (fun _ => 0)
        (wireR [M1 n N + k % (n + 2)]) := rep_inG _ _
    have hA : Circ.Rep ((RG (n := n) (N := N) k).pre wF2) (eW2 n N) (eF n N)
        (seqR (wireR (List.range (width n N))) (RGR n N k)) :=
      (rep_RG k).pre fun z => by simp [eW2_wF2, eF]
    refine (rep_muxE (posE n N) hS hA (rep_chainG l)).congr rfl ?_
    rw [muxER_posE]; simp [chainR, wireR]

/-- The code of the selection stage. -/
def selStageR (n N : ℕ) : RC :=
  seqR (parR (wireR [M1 n N + (n + 2)]) (parR (chainR n N (List.range (n + 2)))
      (wireR (List.range (width n N)))))
    (muxWR (width n N) 1 (chainR n N (List.range (n + 2))).2.length)

/-- **The selection stage is `selStageR`.** -/
theorem rep_selStage : Circ.Rep (selStage (n := n) (N := N)) (eW2 n N) (eF n N) (selStageR n N) := by
  unfold selStage
  have hS : Circ.Rep (inG (wA2 (n := n) (N := N))) (eW2 n N) (fun _ => 0)
      (wireR [M1 n N + (n + 2)]) := rep_inG _ _
  have hB : Circ.Rep (wire (wF2 (n := n) (N := N))) (eW2 n N) (eF n N)
      (wireR (List.range (width n N))) := Rep.wire fun z => by simp [eW2_wF2, eF]
  refine (rep_muxE (posE n N) hS (rep_chainG _) hB).congr rfl ?_
  rw [muxER_posE]; simp [selStageR, wireR]

/-! ### Output -/

/-- The code of the output stage. -/
def outStageR (n N : ℕ) : RC := famR fun j : Fin (width n N) => bitCR j.val (cW n N j)

theorem rep_outStage : Circ.Rep (outStage n N) (eF n N) Fin.val (outStageR n N) := by
  unfold outStage outStageR
  refine (rep_wordV fun j => rep_bitC _ _ (eF n N)).congr rfl ?_
  simp [eF]

/-! ### The door circuit -/

/-- **The code of the door circuit** for sign `sb = decide (s = -1)` and colour code `Rc`. -/
def doorR (n N : ℕ) (Rc : RC) (sb : Bool) : RC :=
  seqR (famR fun t : Fin (width n N) => bitCR t.val (cW n N t))
    (seqR (colStageR n N Rc) (seqR (candStageR n N sb) (seqR (selStageR n N) (outStageR n N))))

/-- **The door circuit is `doorR`.** -/
theorem rep_doorG (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) (s : ℤˣ) :
    Circ.Rep (doorG C s) Fin.val Fin.val (doorR n N Rc (decide (s = -1))) := by
  unfold doorG doorR
  exact (rep_unshG n N).seq ((rep_colStage C hC).seq ((rep_candStage s).seq
    (rep_selStage.seq rep_outStage)))

/-- **The gates of the door circuit** on `width n N` wires, from `doorR`. -/
theorem doorG_code (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) (s : ℤˣ) (o : ℕ) :
    (doorG C s).code o Fin.val = rcode (doorR n N Rc (decide (s = -1))) o (List.range (width n N)) :=
  (rep_doorG C hC s).code_range o

/-- **The outputs of the door circuit**, from `doorR`. -/
theorem doorG_out (C : ColCirc n N col) {Rc : RC}
    (hC : Circ.Rep C.G (fun p => p.1.val * Nat.size N + p.2.val) Fin.val Rc) (s : ℤˣ) (o : ℕ)
    (j : Fin (width n N)) :
    (doorG C s).out o Fin.val j = rout (doorR n N Rc (decide (s = -1))) o (List.range (width n N)) j :=
  (rep_doorG C hC s).out_range o j

end WeakCirc
end Lemmata.PolyhedralPPAD
