module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRC
public import Lemmata.PolyhedralPPAD.Complexity.GadgetNum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Relocatable codes of the numeric gadgets

* `xorR`: `Rep (xorG a b)`.
* `incR w`: the relocatable code of the incrementer `incG w`, inputs numbered `incI w` (carry `0`,
  word bit `i` at `i + 1`) and outputs by `Fin.val`: **`rep_incG`**. It is defined by the same
  recursion as `incG`, and **`poly_incR`** says it is computed in time polynomial in `w`
  (unary `w`), by `poly_of_iter` with the size bound `RCB (6 w + 6)`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

variable {ι : Type}

/-- The code of `xorG`: `(a ∨ b) ∧ ¬(a ∧ b)`. -/
def xorR (a b : ℕ) : RC :=
  seqR (parR (gateR 1 a b) (gateR 0 a b)) (seqR (parR (wireR [0]) (gateR 2 1 1)) (gateR 0 0 1))

theorem rep_xorG (a b : ι) (ei : ι → ℕ) : Rep (xorG a b) ei (fun _ => 0) (xorR (ei a) (ei b)) := by
  unfold xorG
  apply Rep.cast
  exact ((rep_orG a b ei).par (rep_andG a b ei)).seq
    (((Rep.wire (eκ := fun _ : Unit => 0) (r := fun _ : Unit => (Sum.inl () : Unit ⊕ Unit))
      (m := [0]) (fun _ => rfl)).par (rep_notG (Sum.inr ()) _)).seq
      (rep_andG (Sum.inl ()) (Sum.inr ()) _))

/-! ### The incrementer -/

/-- Input numbering of `incG w`: carry `0`, bit `i` at `i + 1`. -/
def incI (w : ℕ) : Unit ⊕ Fin w → ℕ := Sum.elim (fun _ => 0) (fun i => i.val + 1)

/-- Output numbering of the first ripple stage: sum bit `0`, carry `1`, bit `i + 1` at `i + 2`. -/
def incE1 (w : ℕ) : Unit ⊕ (Unit ⊕ Fin w) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun i => i.val + 2))

/-- The first stage of a ripple step: sum bit, carry, the remaining bits. -/
def incA (w : ℕ) : RC := parR (xorR 1 0) (parR (gateR 0 1 0) (wireR ((List.range w).map (· + 2))))

/-- One ripple step with first stage `A` around the code `R` of the shorter word gadget. -/
def ripS (A : RC) (w : ℕ) (R : RC) : RC :=
  seqR (seqR A (parR (wireR [0]) (seqR (wireR ((List.range (w + 1)).map (· + 1))) R)))
    (wireR (List.range (w + 1)))

/-- One ripple step around the code `R` of the shorter incrementer. -/
def incS (w : ℕ) (R : RC) : RC := ripS (incA w) w R

/-- The relocatable code of `incG w`. -/
def incR : ℕ → RC
  | 0 => ([], [])
  | w + 1 => incS w (incR w)

/-- **`incG w` is `incR w`.** -/
theorem rep_incG : ∀ w, Rep (incG w) (incI w) Fin.val (incR w)
  | 0 => rep_nilG _ _ _ _
  | w + 1 => by
    have hA : Rep _ (incI (w + 1)) (incE1 w) (incA w) := ((rep_xorG (Sum.inr 0) (Sum.inl ()) (incI (w + 1))).par
      ((rep_andG (Sum.inr 0) (Sum.inl ()) (incI (w + 1))).par
        (Rep.wire (eκ := Fin.val) (r := fun i : Fin w => (Sum.inr i.succ : Unit ⊕ Fin (w + 1)))
          (m := (List.range w).map (· + 2)) (fun i => by simp [incI])))).congr
      (by funext j; rcases j with _ | _ | i <;> simp [incE1, xorR, seqR, gateR, parR]; omega) rfl
    have hB : Rep _ (incE1 w) _ _ := (Rep.wire (eκ := fun _ : Unit => 0)
        (r := fun _ : Unit => (Sum.inl () : Unit ⊕ (Unit ⊕ Fin w))) (m := [0]) (fun _ => rfl)).par
      ((rep_incG w).pre (r := fun z : Unit ⊕ Fin w => (Sum.inr z : Unit ⊕ (Unit ⊕ Fin w)))
        (m := (List.range (w + 1)).map (· + 1)) (fun k => by
          rcases k with _ | i
          · simp [incI, incE1]
          · simp [incI, incE1]))
    rw [incG]
    apply Rep.cast
    exact (hA.seq hB).map (m := List.range (w + 1)) (fun i => by
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp [wireR]; omega)

lemma length_incR_2 : ∀ w, (incR w).2.length = w
  | 0 => rfl
  | w + 1 => by simp [incR, incS, ripS, wireR]

lemma length_incR_1 (w : ℕ) : (incR w).1.length = 5 * w := by
  rw [← (rep_incG w).size, size_incG]

lemma RCB_xorR : RCB 4 (xorR 1 0) := by
  unfold RCB gateB refB; decide

lemma RCB_incR : ∀ w, RCB (6 * w + 6) (incR w)
  | 0 => RCB.nil _
  | w + 1 => by
    have hA : RCB (w + 6) (incA w) := by
      refine (RCB_xorR.parR ((RCB.gateR (B := w + 1) (by decide) (by omega) (by omega)).parR
        (RCB.wireR (B := w + 1) fun k hk => ?_))).mono ?_
      · simp only [List.mem_map, List.mem_range] at hk
        omega
      · simp [xorR, seqR, parR, gateR, wireR]; omega
    have hm : RCB (w + 1) (wireR ((List.range (w + 1)).map (· + 1))) :=
      RCB.wireR fun k hk => by simp only [List.mem_map, List.mem_range] at hk; omega
    have h0 : RCB 0 (wireR [0]) := RCB.wireR fun k hk => by simp at hk; omega
    have hr : RCB w (wireR (List.range (w + 1))) :=
      RCB.wireR fun k hk => by simp only [List.mem_range] at hk; omega
    have hla : (incA w).1.length = 5 := by simp [incA, xorR, seqR, parR, gateR, wireR]
    have h := (hA.seqR (h0.parR (hm.seqR (RCB_incR w)))).seqR hr
    refine h.mono ?_
    simp only [length_seqR_1, length_parR_1, hla, wireR, List.length_nil, length_incR_1]
    omega

open Superstring.BitCode Superstring.BitCode.Poly in
theorem poly_rangeMap (k : ℕ) : Poly (fun w : ℕ => (List.range w).map (· + k)) :=
  mapFn (f := fun q : ℕ × ℕ => q.2 + k) (by fun_prop) Poly.range

open Superstring.BitCode Superstring.BitCode.Poly in
/-- **The incrementer's code is computed in polynomial time** (unary `w`). -/
theorem poly_incR : Poly incR := by
  have hs : Poly (fun p : ℕ × RC => incS p.1 p.2) := by
    unfold incS ripS incA
    have h2 := (poly_rangeMap 2).comp (fst (α := ℕ) (β := RC))
    have h1 := (poly_rangeMap 1).comp (succ.comp (fst (α := ℕ) (β := RC)))
    have h0 := Poly.range.comp (succ.comp (fst (α := ℕ) (β := RC)))
    fun_prop
  refine poly_of_iter hs (fun w => rfl) (B := fun n => 100 * (n + 1) * (n + 1)) (by fun_prop) ?_
  intro n j hj
  have hb := bitSize_RC (RCB_incR j)
  rw [length_incR_1, length_incR_2] at hb
  have : j * j ≤ n * n := Nat.mul_le_mul hj hj
  nlinarith

end Circ
end Lemmata.PolyhedralPPAD
