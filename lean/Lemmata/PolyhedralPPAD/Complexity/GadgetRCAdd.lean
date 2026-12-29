module

public import Lemmata.PolyhedralPPAD.Complexity.GadgetRCWord

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A fixed-width ripple-carry adder with a carry wire

Words are little-endian `Fin w → Bool` with value `ofBits`.

* `majB` (the carry of a full adder), `addF c a b` (full adders from the least significant bit):
  **`ofBits_addF`**: `ofBits (addF c a b) = (ofBits a + ofBits b + c) % 2^w`, and
  `ofBits_addF_of_lt` without overflow.
* `addG w`: the gadget on input `Unit ⊕ (Fin w ⊕ Fin w)` (carry, `a`, `b`); `size_addG`
  (`15 w` gates).
* `addR w`: its relocatable code, inputs numbered `ltcI w` (carry `0`, `a_i` at `i + 1`, `b_i` at
  `w + 1 + i`), outputs `Fin.val`: **`rep_addG`**; **`poly_addR`** (unary `w`).
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

/-! ### Values -/

/-- The carry of a full adder. -/
def majB (a b c : Bool) : Bool := (a && b) || (c && xor a b)

/-- `a + b + c`: full adders from the least significant bit. -/
def addF : {w : ℕ} → Bool → (Fin w → Bool) → (Fin w → Bool) → Fin w → Bool
  | 0, _, _, _ => Fin.elim0
  | _ + 1, c, a, b => Fin.cases (xor (xor (a 0) (b 0)) c)
      (addF (majB (a 0) (b 0) c) (fun i => a i.succ) (fun i => b i.succ))

lemma bit_add_mod {s y K : ℕ} (hs : s ≤ 1) (hK : 0 < K) :
    (s + 2 * y) % (2 * K) = s + 2 * (y % K) := by
  have hy := Nat.div_add_mod y K
  have hm := Nat.mod_lt y hK
  have e : s + 2 * y = (s + 2 * (y % K)) + 2 * K * (y / K) := by
    conv_lhs => rw [← hy]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **The adder's value**: `a + b + c` modulo `2^w`. -/
theorem ofBits_addF : {w : ℕ} → (c : Bool) → (a b : Fin w → Bool) →
    ofBits (addF c a b) = (ofBits a + ofBits b + c.toNat) % 2 ^ w
  | 0, c, a, b => by simp [ofBits_zero, Nat.mod_one]
  | w + 1, c, a, b => by
    have e1 : (fun i => addF c a b i.succ) =
        addF (majB (a 0) (b 0) c) (fun i => a i.succ) (fun i => b i.succ) := funext fun _ => rfl
    have e0 : addF c a b 0 = xor (xor (a 0) (b 0)) c := rfl
    rw [ofBits_succ (addF c a b), e1, e0, ofBits_addF, ofBits_succ a, ofBits_succ b]
    have hb : (a 0).toNat + (b 0).toNat + c.toNat =
        (xor (xor (a 0) (b 0)) c).toNat + 2 * (majB (a 0) (b 0) c).toNat := by
      cases a 0 <;> cases b 0 <;> cases c <;> rfl
    have e : (a 0).toNat + 2 * ofBits (fun i => a i.succ) +
        ((b 0).toNat + 2 * ofBits (fun i => b i.succ)) + c.toNat =
        (xor (xor (a 0) (b 0)) c).toNat + 2 * (ofBits (fun i => a i.succ) +
          ofBits (fun i => b i.succ) + (majB (a 0) (b 0) c).toNat) := by omega
    rw [e, pow_succ, mul_comm (2 ^ w) 2, bit_add_mod (toNat_le_one _) (by positivity)]

theorem ofBits_addF_of_lt {w : ℕ} (c : Bool) (a b : Fin w → Bool)
    (h : ofBits a + ofBits b + c.toNat < 2 ^ w) :
    ofBits (addF c a b) = ofBits a + ofBits b + c.toNat := by
  rw [ofBits_addF, Nat.mod_eq_of_lt h]

/-! ### The gadget -/

variable {ι : Type}

/-- The sum bit `a ⊕ b ⊕ c`. -/
def sumBG (a b c : ι) : Gad ι Unit (fun x _ => xor (xor (x a) (x b)) (x c)) :=
  xorB (xorG a b) (inG c)

/-- The carry bit `maj (a, b, c)`. -/
def carryBG (a b c : ι) : Gad ι Unit (fun x _ => majB (x a) (x b) (x c)) :=
  (orB (andG a b) (andB (inG c) (xorG a b))).cast rfl

@[simp] lemma size_sumBG (a b c : ι) : (sumBG a b c).size = 8 := rfl
@[simp] lemma size_carryBG (a b c : ι) : (carryBG a b c).size = 7 := rfl

/-- **The ripple-carry adder** on input `Unit ⊕ (Fin w ⊕ Fin w)` (carry, `a`, `b`). -/
def addG : (w : ℕ) → Gad (Unit ⊕ (Fin w ⊕ Fin w)) (Fin w)
    (fun x => addF (x (.inl ())) (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i))))
  | 0 => nilG _ ⟨fun i => i.elim0⟩
  | w + 1 =>
    ((((sumBG (.inr (.inl 0)) (.inr (.inr 0)) (.inl ())).par
        ((carryBG (.inr (.inl 0)) (.inr (.inr 0)) (.inl ())).par
          (wire (fun z : Fin w ⊕ Fin w => (Sum.elim (fun i => .inr (.inl i.succ))
            (fun i => .inr (.inr i.succ)) z : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1))))))).seq
      ((wire (fun _ : Unit => (.inl () : Unit ⊕ (Unit ⊕ (Fin w ⊕ Fin w))))).par
        ((addG w).pre (fun z : Unit ⊕ (Fin w ⊕ Fin w) =>
          (.inr z : Unit ⊕ (Unit ⊕ (Fin w ⊕ Fin w))))))).map
      (fun i : Fin (w + 1) => Fin.cases (.inl ()) (fun j => .inr j) i)).cast (by
        funext x i
        cases i using Fin.cases <;> rfl)

lemma size_addG : (w : ℕ) → (addG w).size = 15 * w
  | 0 => rfl
  | w + 1 => by
    have := size_addG w
    simp only [addG, Gad.size_cast, Gad.size_map, Gad.size_seq, Gad.size_par, size_sumBG,
      size_carryBG, size_wire, Gad.size_pre]
    omega

/-! ### The relocatable code -/

/-- The code of `sumBG`. -/
def sumBR (a b c : ℕ) : RC := xorBR (xorR a b) (wireR [c])

/-- The code of `carryBG`. -/
def carryBR (a b c : ℕ) : RC := orBR (gateR 0 a b) (andBR (wireR [c]) (xorR a b))

theorem rep_sumBG (a b c : ι) (ei : ι → ℕ) :
    Rep (sumBG a b c) ei (fun _ => 0) (sumBR (ei a) (ei b) (ei c)) :=
  rep_xorB (rep_xorG a b ei) (rep_inG c ei)

theorem rep_carryBG (a b c : ι) (ei : ι → ℕ) :
    Rep (carryBG a b c) ei (fun _ => 0) (carryBR (ei a) (ei b) (ei c)) :=
  (rep_orB (rep_andG a b ei) (rep_andB (rep_inG c ei) (rep_xorG a b ei))).cast rfl

/-- The first stage of an adder step: sum bit, carry, the remaining bits of `a` and `b`. -/
def addA (w : ℕ) : RC := parR (sumBR 1 (w + 2) 0) (parR (carryBR 1 (w + 2) 0) (ltcW w))

/-- One adder step around the code `R` of the shorter adder. -/
def addS (w : ℕ) (R : RC) : RC :=
  seqR (seqR (addA w) (parR (wireR [0]) (seqR (wireR ((List.range (2 * w + 1)).map (· + 1))) R)))
    (wireR (List.range (w + 1)))

/-- **The relocatable code of `addG w`.** -/
def addR : ℕ → RC
  | 0 => ([], [])
  | w + 1 => addS w (addR w)

lemma length_sumBR_2 (a b c : ℕ) : (sumBR a b c).2.length = 1 := by
  simp [sumBR, xorBR, xorR, seqR, gateR]

lemma length_carryBR_2 (a b c : ℕ) : (carryBR a b c).2.length = 1 := by
  simp [carryBR, orBR, gateR, seqR]

/-- **`addG w` is `addR w`.** -/
theorem rep_addG : ∀ w, Rep (addG w) (ltcI w) Fin.val (addR w)
  | 0 => rep_nilG _ _ _ _
  | w + 1 => by
    have hW : Rep (wire (fun z : Fin w ⊕ Fin w => (Sum.elim (fun i => Sum.inr (Sum.inl i.succ))
        (fun i => Sum.inr (Sum.inr i.succ)) z : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1)))))
        (ltcI (w + 1)) (Sum.elim Fin.val (fun i => w + i.val)) (ltcW w) :=
      Rep.wire fun z => by
        rcases z with i | i
        · simp [ltcI, List.getElem?_append_left
            (by simp : i.val < ((List.range w).map (· + 2)).length)]
        · simp [ltcI]; omega
    have hA : Rep _ (ltcI (w + 1))
        (Sum.elim (fun _ : Unit => 0) (Sum.elim (fun _ : Unit => 1)
          (Sum.elim (fun i : Fin w => i.val + 2) (fun i : Fin w => w + 2 + i.val)))) (addA w) :=
      ((rep_sumBG (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) (Sum.inl ()) (ltcI (w + 1))).par
        ((rep_carryBG (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) (Sum.inl ())
          (ltcI (w + 1))).par hW)).congr
        (by
          funext j
          rcases j with _ | _ | i | i <;> simp [length_sumBR_2, length_carryBR_2] <;> omega)
        (by simp [addA, ltcI])
    have hB : Rep _ (Sum.elim (fun _ : Unit => 0) (Sum.elim (fun _ : Unit => 1) (Sum.elim
        (fun i : Fin w => i.val + 2) (fun i : Fin w => w + 2 + i.val)))) _ _ :=
      (Rep.wire (eκ := fun _ : Unit => 0)
        (r := fun _ : Unit => (Sum.inl () : Unit ⊕ (Unit ⊕ (Fin w ⊕ Fin w)))) (m := [0])
        (fun _ => rfl)).par
      ((rep_addG w).pre (r := fun z : Unit ⊕ (Fin w ⊕ Fin w) =>
          (Sum.inr z : Unit ⊕ (Unit ⊕ (Fin w ⊕ Fin w))))
        (m := (List.range (2 * w + 1)).map (· + 1)) (fun k => by
          rcases k with _ | i | i
          · simp [ltcI]
          · simp [ltcI, List.getElem?_range (show i.val + 1 < 2 * w + 1 by omega)]
          · simp [ltcI, List.getElem?_range (show w + 1 + i.val < 2 * w + 1 by omega)]; omega))
    rw [addG]
    apply Rep.cast
    exact (hA.seq hB).map (m := List.range (w + 1)) (fun i => by
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp [wireR]; omega)

lemma length_addR_2 : ∀ w, (addR w).2.length = w
  | 0 => rfl
  | w + 1 => by simp [addR, addS, wireR]

lemma length_addR_1 (w : ℕ) : (addR w).1.length = 15 * w := by
  rw [← (rep_addG w).size, size_addG]

/-! ### Cost -/

open Superstring.BitCode Superstring.BitCode.Poly

lemma length_addA_1 (w : ℕ) : (addA w).1.length = 15 := by
  simp [addA, sumBR, carryBR, xorBR, orBR, andBR, xorR, seqR, parR, gateR, wireR, ltcW]

@[simp] lemma length_xorR_2 (a b : ℕ) : (xorR a b).2.length = 1 := by
  simp [xorR, seqR, parR, gateR, wireR]

@[simp] lemma length_xorR_1 (a b : ℕ) : (xorR a b).1.length = 4 := by
  simp [xorR, seqR, parR, gateR, wireR]

@[simp] lemma length_gateR_2 (t a b : ℕ) : (gateR t a b).2.length = 1 := rfl
@[simp] lemma length_gateR_1 (t a b : ℕ) : (gateR t a b).1.length = 1 := rfl
@[simp] lemma length_wireR_2 (l : List ℕ) : (wireR l).2.length = l.length := by simp [wireR]
@[simp] lemma length_wireR_1 (l : List ℕ) : (wireR l).1.length = 0 := rfl

lemma RCB_xorR' {B a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) : RCB (B + 6) (xorR a b) := by
  unfold xorR
  have h1 : RCB (B + 1) (parR (gateR 1 a b) (gateR 0 a b)) :=
    ((RCB.gateR (B := B) (by omega) ha hb).parR
      (RCB.gateR (B := B) (by omega) ha hb)).mono (by simp; omega)
  have h2 : RCB 4 (seqR (parR (wireR [0]) (gateR 2 1 1)) (gateR 0 0 1)) := by
    unfold RCB gateB refB; decide
  exact (h1.seqR h2).mono (by simp)

lemma RCB_addA (w : ℕ) : RCB (2 * w + 40) (addA w) := by
  have hx : RCB (w + 8) (xorR 1 (w + 2)) := (RCB_xorR' (B := w + 2) (by omega) le_rfl)
  have hc : RCB 0 (wireR [0]) := RCB.wireR fun k hk => by simp at hk; omega
  have hs : RCB (w + 16) (sumBR 1 (w + 2) 0) := by
    unfold sumBR xorBR
    refine ((hx.parR hc).seqR (RCB_xorR' (B := 1) (by omega) (by simp))).mono ?_
    simp
  have hg : RCB (w + 2) (gateR 0 1 (w + 2)) := RCB.gateR (by omega) (by omega) le_rfl
  have hcar : RCB (w + 20) (carryBR 1 (w + 2) 0) := by
    unfold carryBR orBR andBR
    refine ((hg.parR ((hc.parR hx).seqR (RCB.gateR (B := 1) (by omega) (by omega)
      (by simp)))).seqR (RCB.gateR (B := 1) (by omega) (by omega)
        (by simp))).mono ?_
    simp; omega
  have hW : RCB (2 * w + 3) (ltcW w) := RCB.wireR fun x hx => by
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx; omega
  refine (hs.parR (hcar.parR hW)).mono ?_
  simp [sumBR, carryBR, xorBR, orBR, andBR, seqR, parR]; omega

theorem poly_xorR : Poly (fun p : ℕ × ℕ => xorR p.1 p.2) := by
  unfold xorR
  have hg : ∀ t : ℕ, Poly (fun q : ℕ × ℕ => gateR t q.1 q.2) := fun t =>
    poly_gateR.comp ((const t).pair Poly.id)
  have h1 := hg 1
  have h0 := hg 0
  fun_prop

lemma RCB_addR : ∀ w, RCB (40 * (w + 1)) (addR w)
  | 0 => RCB.nil _
  | w + 1 => by
    have hm : RCB (2 * w + 1) (wireR ((List.range (2 * w + 1)).map (· + 1))) :=
      RCB.wireR fun x hx => by simp only [List.mem_map, List.mem_range] at hx; omega
    have h0 : RCB 0 (wireR [0]) := RCB.wireR fun x hx => by simp at hx; omega
    have hr : RCB w (wireR (List.range (w + 1))) :=
      RCB.wireR fun x hx => by simp only [List.mem_range] at hx; omega
    show RCB _ (addS w (addR w))
    refine (((RCB_addA w).seqR (h0.parR (hm.seqR (RCB_addR w)))).seqR hr).mono ?_
    simp only [length_seqR_1, length_parR_1, length_addA_1, wireR, List.length_nil,
      length_addR_1]
    omega

/-- **The adder's code is computed in polynomial time** (unary `w`). -/
theorem poly_addR : Poly addR := by
  refine poly_of_iterRC (s := fun p => addS p.1 p.2) ?_ (fun _ => rfl) 40 RCB_addR
    fun j => by rw [length_addR_1, length_addR_2]; omega
  unfold addS addA sumBR carryBR ltcW xorBR orBR andBR
  simp only [length_xorR_2, length_gateR_2, length_wireR_2, List.length_cons, List.length_nil]
  have hx := poly_xorR.comp ((const 1).pair (Poly.add.comp (fst.pair (const 2))) :
    Poly (fun p : ℕ × RC => ((1 : ℕ), p.1 + 2)))
  have hx0 : Poly (fun _ : ℕ × RC => xorR 0 (0 + 1)) := const _
  have hg := poly_gateR.comp ((const 0).pair ((const 1).pair (Poly.add.comp (fst.pair (const 2)))) :
    Poly (fun p : ℕ × RC => ((0 : ℕ), (1 : ℕ), p.1 + 2)))
  have hg1 : Poly (fun _ : ℕ × RC => gateR 0 0 (0 + 1)) := const _
  have hg2 : Poly (fun _ : ℕ × RC => gateR 1 0 (0 + 1)) := const _
  have hw0 : Poly (fun _ : ℕ × RC => wireR [0]) := const _
  have h2 := (poly_rangeMap 2).comp (fst (α := ℕ) (β := RC))
  have h3 : Poly (fun p : ℕ × RC => (List.range p.1).map (· + (p.1 + 3))) :=
    mapFn (f := fun q : (ℕ × RC) × ℕ => q.2 + (q.1.1 + 3)) (by fun_prop) (Poly.range.comp fst)
  have h4 : Poly (fun p : ℕ × RC => (List.range (2 * p.1 + 1)).map (· + 1)) :=
    (poly_rangeMap 1).comp (by fun_prop)
  have h5 := Poly.range.comp (succ.comp (fst (α := ℕ) (β := RC)))
  fun_prop

end Circ
end Lemmata.PolyhedralPPAD
