module

public import Lemmata.PolyhedralPPAD.Complexity.Gadget
public import Lemmata.PolyhedralPPAD.Complexity.WeakBits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binary arithmetic gadgets

Fixed-width little-endian words `Fin w → Bool` with value `ofBits` (`WeakBits`). Each operation
is a recursive Boolean function with a value lemma, and a gadget computing it:

* `incF c a` (add a bit): `ofBits (incF c a) = ofBits a + c` without overflow (`ofBits_incF`); `incG`.
* `decF c a` (subtract a bit): `= ofBits a − c` if `c ≤ ofBits a` (`ofBits_decF`); `decG`.
* `ltcF c a b` (compare with carry): `= decide (ofBits a < ofBits b + c)` (`ltcF_eq`); `ltcG`.
  Derived: `ltG`, `eqG` (`a = b ⇔ ¬ a < b ∧ ¬ b < a`).
* `constW w v`: the constant word `toBits w v`; `muxW`: bitwise multiplexer.
* `ofBits_succ`, `ofBits_eq_sum` (the value is `∑ (f i) 2^i`).

Sizes: `size_incG` (`5w`), `size_decG` (`6w`), `size_ltcG` (`6w`), bounds for the derived ones.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open WeakBits

/-! ### Values -/

lemma ofBits_eq_sum {w : ℕ} (f : Fin w → Bool) : ofBits f = ∑ i, (f i).toNat * 2 ^ i.val := by
  unfold ofBits bE
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
    finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((finTwoEquiv.symm (f i) : Fin 2) : ℕ) * _ = _
  cases f i <;> rfl

lemma ofBits_zero (f : Fin 0 → Bool) : ofBits f = 0 := by simp [ofBits_eq_sum]

lemma ofBits_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    ofBits f = (f 0).toNat + 2 * ofBits (fun i => f i.succ) := by
  rw [ofBits_eq_sum, ofBits_eq_sum, Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, pow_succ]
    ring

lemma toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

/-! ### Increment -/

/-- Add the bit `c`: half adders. -/
def incF : {w : ℕ} → Bool → (Fin w → Bool) → Fin w → Bool
  | 0, _, _ => Fin.elim0
  | _ + 1, c, a => Fin.cases (xor (a 0) c) (incF (a 0 && c) (fun i => a i.succ))

theorem ofBits_incF : {w : ℕ} → (c : Bool) → (a : Fin w → Bool) → ofBits a + c.toNat < 2 ^ w →
    ofBits (incF c a) = ofBits a + c.toNat
  | 0, c, a, h => by cases c <;> simp_all [ofBits_zero]
  | w + 1, c, a, h => by
    have e1 : (fun i => incF c a i.succ) = incF (a 0 && c) (fun i => a i.succ) := funext fun _ => rfl
    have e0 : incF c a 0 = xor (a 0) c := rfl
    rw [ofBits_succ a] at h
    rw [ofBits_succ (incF c a), ofBits_succ a, e1, e0, pow_succ] at *
    have hlt := ofBits_lt (fun i => a i.succ)
    cases h0 : a 0 <;> cases c <;> simp only [h0] at h <;> simp at h ⊢
    all_goals (rw [ofBits_incF _ _ (by simp; omega)]; simp; try omega)

/-! ### Decrement -/

/-- Subtract the bit `c`: half subtractors. -/
def decF : {w : ℕ} → Bool → (Fin w → Bool) → Fin w → Bool
  | 0, _, _ => Fin.elim0
  | _ + 1, c, a => Fin.cases (xor (a 0) c) (decF (!a 0 && c) (fun i => a i.succ))

theorem ofBits_decF : {w : ℕ} → (c : Bool) → (a : Fin w → Bool) → c.toNat ≤ ofBits a →
    ofBits (decF c a) = ofBits a - c.toNat
  | 0, c, a, h => by simp [ofBits_zero] at h ⊢
  | w + 1, c, a, h => by
    have e1 : (fun i => decF c a i.succ) = decF (!a 0 && c) (fun i => a i.succ) :=
      funext fun _ => rfl
    have e0 : decF c a 0 = xor (a 0) c := rfl
    rw [ofBits_succ a] at h
    rw [ofBits_succ (decF c a), ofBits_succ a, e1, e0]
    cases h0 : a 0 <;> cases c <;> simp only [h0] at h <;> simp at h ⊢
    · rw [ofBits_decF false _ (by simp)]; simp
    · rw [ofBits_decF true _ (by simp; omega)]; simp; omega
    · rw [ofBits_decF false _ (by simp)]; simp
    · rw [ofBits_decF false _ (by simp)]; simp

/-! ### Comparison -/

/-- `a < b + c`, from the least significant bit (`c` the carry). -/
def ltcF : {w : ℕ} → Bool → (Fin w → Bool) → (Fin w → Bool) → Bool
  | 0, c, _, _ => c
  | _ + 1, c, a, b =>
    ltcF (if a 0 then b 0 && c else b 0 || c) (fun i => a i.succ) (fun i => b i.succ)

theorem ltcF_eq : {w : ℕ} → (c : Bool) → (a b : Fin w → Bool) →
    ltcF c a b = decide (ofBits a < ofBits b + c.toNat)
  | 0, c, a, b => by cases c <;> simp [ltcF, ofBits_zero]
  | w + 1, c, a, b => by
    rw [ltcF, ltcF_eq, ofBits_succ a, ofBits_succ b]
    have h1 := toNat_le_one (if a 0 then b 0 && c else b 0 || c)
    cases a 0 <;> cases b 0 <;> cases c <;> simp <;> omega

/-! ### Gadgets -/

variable {ι : Type}

/-- Incrementer on input `Unit ⊕ Fin w` (carry, word). -/
def incG : (w : ℕ) → Gad (Unit ⊕ Fin w) (Fin w) (fun x => incF (x (.inl ())) (fun i => x (.inr i)))
  | 0 => nilG _ ⟨fun i => i.elim0⟩
  | w + 1 =>
    ((((xorG (.inr 0) (.inl ())).par
        ((andG (.inr 0) (.inl ())).par (wire (fun i : Fin w => (.inr i.succ : Unit ⊕ Fin (w + 1)))))).seq
      ((wire (fun _ : Unit => (.inl () : Unit ⊕ (Unit ⊕ Fin w)))).par
        ((incG w).pre (fun z : Unit ⊕ Fin w => (.inr z : Unit ⊕ (Unit ⊕ Fin w)))))).map
      (fun i : Fin (w + 1) => Fin.cases (.inl ()) (fun j => .inr j) i)).cast (by
        funext x i
        cases i using Fin.cases <;> rfl)

lemma size_incG : (w : ℕ) → (incG w).size = 5 * w
  | 0 => rfl
  | w + 1 => by
    have := size_incG w
    simp only [incG, Gad.size_cast, Gad.size_map, Gad.size_seq, Gad.size_par, size_xorG, size_andG,
      size_wire, Gad.size_pre]
    omega

/-- Decrementer on input `Unit ⊕ Fin w` (borrow, word). -/
def decG : (w : ℕ) → Gad (Unit ⊕ Fin w) (Fin w) (fun x => decF (x (.inl ())) (fun i => x (.inr i)))
  | 0 => nilG _ ⟨fun i => i.elim0⟩
  | w + 1 =>
    ((((xorG (.inr 0) (.inl ())).par
        ((((notG (.inr 0)).par (wire (fun _ : Unit => (.inl () : Unit ⊕ Fin (w + 1))))).seq
          (andG (.inl ()) (.inr ()))).par
          (wire (fun i : Fin w => (.inr i.succ : Unit ⊕ Fin (w + 1)))))).seq
      ((wire (fun _ : Unit => (.inl () : Unit ⊕ (Unit ⊕ Fin w)))).par
        ((decG w).pre (fun z : Unit ⊕ Fin w => (.inr z : Unit ⊕ (Unit ⊕ Fin w)))))).map
      (fun i : Fin (w + 1) => Fin.cases (.inl ()) (fun j => .inr j) i)).cast (by
        funext x i
        cases i using Fin.cases <;> rfl)

lemma size_decG : (w : ℕ) → (decG w).size = 6 * w
  | 0 => rfl
  | w + 1 => by
    have := size_decG w
    simp only [decG, Gad.size_cast, Gad.size_map, Gad.size_seq, Gad.size_par, size_xorG, size_andG,
      size_notG, size_wire, Gad.size_pre]
    omega

/-- Comparator with carry on input `Unit ⊕ (Fin w ⊕ Fin w)` (carry, `a`, `b`). -/
def ltcG : (w : ℕ) → Gad (Unit ⊕ (Fin w ⊕ Fin w)) Unit
    (fun x _ => ltcF (x (.inl ())) (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i))))
  | 0 => (wire (fun _ => .inl ())).cast rfl
  | w + 1 =>
    (((((andG (.inr (.inr 0)) (.inl ())).par (orG (.inr (.inr 0)) (.inl ()))).par
        (wire (fun _ : Unit => (.inr (.inl 0) : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1)))))).seq
      (muxG (.inr ()) (.inl (.inl ())) (.inl (.inr ())))).par
      (wire (fun z : Fin w ⊕ Fin w => (Sum.elim (fun i => .inr (.inl i.succ))
        (fun i => .inr (.inr i.succ)) z : Unit ⊕ (Fin (w + 1) ⊕ Fin (w + 1)))))).seq
      (ltcG w) |>.cast (by
        funext x _
        simp only [ltcF, Sum.elim_inl, Sum.elim_inr]
        congr 1)

lemma size_ltcG : (w : ℕ) → (ltcG w).size = 6 * w
  | 0 => rfl
  | w + 1 => by
    have := size_ltcG w
    simp only [ltcG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_andG, size_orG, size_muxG,
      size_wire]
    omega

/-- `ofBits a < ofBits b` for words at `a b : Fin w → ι`. -/
def ltG (w : ℕ) (a b : Fin w → ι) :
    Gad ι Unit (fun x _ => decide (ofBits (fun i => x (a i)) < ofBits (fun i => x (b i)))) :=
  ((((constG false).par (wire (Sum.elim a b))).seq (ltcG w)).cast (by
    funext x _
    rw [ltcF_eq]
    simp))

@[simp] lemma size_ltG_le (w : ℕ) (a b : Fin w → ι) : (ltG w a b).size ≤ 6 * w + 3 := by
  have := size_constG_le (ι := ι) false
  simp only [ltG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_wire, size_ltcG]
  omega

/-- `ofBits a = ofBits b`. -/
def eqG (w : ℕ) (a b : Fin w → ι) :
    Gad ι Unit (fun x _ => decide (ofBits (fun i => x (a i)) = ofBits (fun i => x (b i)))) :=
  (((ltG w a b).par (ltG w b a)).seq
    ((orG (.inl ()) (.inr ())).seq (notG ()))).cast (by
      funext x _
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases lt_trichotomy (ofBits (fun i => x (a i))) (ofBits (fun i => x (b i))) with h | h | h
      · simp [h, h.ne, lt_asymm h]
      · simp [h]
      · simp [h, h.ne', lt_asymm h])

lemma size_eqG_le (w : ℕ) (a b : Fin w → ι) : (eqG w a b).size ≤ 12 * w + 8 := by
  have h1 := size_ltG_le w a b
  have h2 := size_ltG_le w b a
  simp only [eqG, Gad.size_cast, Gad.size_seq, Gad.size_par, size_orG, size_notG]
  omega

/-- The constant word `toBits w v`. -/
def constW (w v : ℕ) : Gad ι (Fin w) (fun _ i => toBits w v i) :=
  ((vec w (fun i => constG (ι := ι) (toBits w v i))).map (fun i => (i, ()))).cast rfl

lemma size_constW_le (w v : ℕ) : (constW (ι := ι) w v).size ≤ 3 * w := by
  simp only [constW, Gad.size_cast, Gad.size_map, size_vec]
  calc ∑ i : Fin w, (constG (ι := ι) (toBits w v i)).size ≤ ∑ _i : Fin w, 3 :=
        Finset.sum_le_sum fun i _ => size_constG_le _
    _ = 3 * w := by simp [mul_comm]

/-- Bitwise multiplexer of the words at `a`, `b` by the bit at `s`. -/
def muxW (w : ℕ) (s : ι) (a b : Fin w → ι) :
    Gad ι (Fin w) (fun x i => if x s then x (a i) else x (b i)) :=
  ((vec w (fun i => muxG s (a i) (b i))).map (fun i => (i, ()))).cast rfl

lemma size_muxW (w : ℕ) (s : ι) (a b : Fin w → ι) : (muxW w s a b).size = 4 * w := by
  simp [muxW, size_vec, mul_comm]

end Circ
end Lemmata.PolyhedralPPAD
