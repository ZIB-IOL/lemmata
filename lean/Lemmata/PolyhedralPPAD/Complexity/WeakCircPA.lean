module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircRCE
public import Lemmata.PolyhedralPPAD.Complexity.Binary
public import Lemmata.PolyhedralPPAD.Complexity.Digits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: binary arithmetic

The generator of the door circuit reads `n` in unary and `N` in binary (`Nb : List Bool`,
little-endian, value `bv Nb`). Every list is accepted: `normB` strips high zero digits.

* `normB`: **`bv_normB`**, **`length_normB`** (`= Nat.size (bv xs)`), `poly_normB`.
* `bitsL w v` (the `w` low bits of `v`): `bitsL_succ`, `bv_bitsL`, **`bitsL_bv`**
  (`bitsL |xs| (bv xs) = xs`), **`poly_bitsL`** (unary `w`, `v`), `getD_bitsL`.
* **`poly_size`**: `Nat.size` of a unary number.
* `decB`, binary decrement: **`bitsL_bv_sub_one`**, `poly_decB`.
* `NB nb = bv (normB nb)`, the value of the normalised word, with `size_NB`, `bitsL_NB`,
  `bitsL_NB_sub_one`, `lt_NB`.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open Superstring.BitCode Superstring.BitCode.Poly WeakBits Complexity

/-! ### Normalisation -/

/-- One step of normalisation, read from the top digit down. -/
def normStep (acc : List Bool) (b : Bool) : List Bool := if acc.isEmpty && !b then [] else b :: acc

/-- Strip the high zero digits. -/
def normB (xs : List Bool) : List Bool := xs.reverse.foldl normStep []

@[simp] lemma normB_nil : normB [] = [] := rfl

lemma normB_cons (b : Bool) (bs : List Bool) : normB (b :: bs) = normStep (normB bs) b := by
  simp [normB, List.foldl_append]

theorem bv_normB : ∀ xs : List Bool, bv (normB xs) = bv xs
  | [] => rfl
  | b :: bs => by
    rw [normB_cons, normStep]
    have ih := bv_normB bs
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      rw [h.1] at ih; simp [h.2, ← ih]
    · simp [ih]

theorem length_normB : ∀ xs : List Bool, (normB xs).length = Nat.size (bv xs)
  | [] => rfl
  | b :: bs => by
    rw [normB_cons, normStep]
    have ih := length_normB bs
    have hv := bv_normB bs
    have hb : bv (b :: bs) = Nat.bit b (bv bs) := by
      cases b <;> simp [Nat.bit]; omega
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      rw [h.1] at hv; simp [h.2, ← hv]
    · rw [hb, Nat.size_bit, List.length_cons, ih]
      rw [← hb]
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true,
        not_and] at h
      cases b
      · have hne := h
        simp only at hne
        have : 0 < Nat.size (bv bs) := by
          rw [← ih]; exact List.length_pos_iff.2 (by simpa using hne)
        have := Nat.size_pos.1 this
        simp; omega
      · simp

theorem poly_normB : Poly normB := by
  have hs : Poly (fun p : List Bool × Bool => normStep p.1 p.2) := by
    unfold normStep; fun_prop
  have hf := (foldl_additive hs (Polynomial.C 2) (fun a x => by
    unfold normStep; split_ifs <;> simp [bitSize_bools, bitSize])).comp
    (Poly.reverse.pair (const ([] : List Bool)))
  exact hf

/-! ### Bits of a constant -/

lemma mod_pow_div_mod (v : ℕ) {w j : ℕ} (h : j < w) : v % 2 ^ w / 2 ^ j % 2 = v / 2 ^ j % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, w = j + (d + 1) := ⟨w - j - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

lemma toBits_eq (w v : ℕ) (j : Fin w) : toBits w v j = decide (v / 2 ^ j.val % 2 = 1) := by
  rw [toBits_apply, mod_pow_div_mod v j.isLt]

lemma bitsL_succ (w v : ℕ) : bitsL (w + 1) v = decide (v % 2 = 1) :: bitsL w (v / 2) := by
  unfold bitsL
  rw [List.ofFn_succ]
  congr 1
  · rw [toBits_eq]; simp
  · congr 1; funext i
    rw [toBits_eq, toBits_eq]
    simp [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

@[simp] lemma bitsL_zero (v : ℕ) : bitsL 0 v = [] := rfl

@[simp] lemma length_bitsL (w v : ℕ) : (bitsL w v).length = w := by simp [bitsL]

theorem bv_bitsL : ∀ w v : ℕ, bv (bitsL w v) = v % 2 ^ w
  | 0, v => by simp [Nat.mod_one]
  | w + 1, v => by
    rw [bitsL_succ, bv_cons, bv_bitsL w, pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
    have h2 := Nat.mod_lt v (show 0 < 2 by omega)
    by_cases hv : v % 2 = 1 <;> simp [hv]; omega

theorem bitsL_bv : ∀ xs : List Bool, bitsL xs.length (bv xs) = xs
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, bitsL_succ, bv_cons]
    cases b <;> simp [Nat.add_mul_div_left, bitsL_bv bs]

theorem bv_lt : ∀ xs : List Bool, bv xs < 2 ^ xs.length
  | [] => by simp
  | b :: bs => by
    have := bv_lt bs
    rw [bv_cons, List.length_cons, pow_succ]; split_ifs <;> omega

lemma bitsL_digitsL : ∀ w v : ℕ,
    bitsL w v = ((Lookup.digitsL 2 w v).reverse).map (fun d => decide (d = 1))
  | 0, v => rfl
  | w + 1, v => by
    rw [bitsL_succ, bitsL_digitsL w, Lookup.digitsL]
    simp

/-- **The bits of a constant are `Poly`** in unary `w`, `v`. -/
theorem poly_bitsL : Poly (fun p : ℕ × ℕ => bitsL p.1 p.2) := by
  have e : (fun p : ℕ × ℕ => bitsL p.1 p.2) =
      fun p => ((Lookup.digitsL 2 p.1 p.2).reverse).map (fun d => decide (d = 1)) :=
    funext fun p => bitsL_digitsL _ _
  rw [e]
  have h := Poly.poly_digitsL.comp (((const 2).pair fst).pair snd :
    Poly (fun p : ℕ × ℕ => ((2, p.1), p.2)))
  have hr := Poly.reverse.comp h
  exact mapFn (f := fun q : (ℕ × ℕ) × ℕ => decide (q.2 = 1)) (by fun_prop) hr

@[fun_prop] theorem poly_bitsLFn {α : Type} [Coded α] {w v : α → ℕ} (hw : Poly w) (hv : Poly v) :
    Poly (fun a => bitsL (w a) (v a)) := poly_bitsL.comp (hw.pair hv)

/-- **`Nat.size` of a unary number is `Poly`.** -/
theorem poly_size : Poly Nat.size := by
  have e : ∀ n, Nat.size n = (normB (bitsL n n)).length := fun n => by
    rw [length_normB, bv_bitsL, Nat.mod_eq_of_lt n.lt_two_pow_self]
  rw [show Nat.size = fun n => (normB (bitsL n n)).length from funext e]
  exact Poly.length.comp (poly_normB.comp (poly_bitsLFn Poly.id Poly.id))

@[fun_prop] theorem poly_sizeFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => Nat.size (f a)) := poly_size.comp hf

/-! ### Binary decrement -/

/-- Binary decrement: bit `j` of `v - 1` flips iff the bits below `j` are zero. -/
def decB (xs : List Bool) : List Bool :=
  (List.range xs.length).map fun j => xor (xs.getD j false) (!(xs.take j).any _root_.id)

lemma map_getD_range (xs : List Bool) :
    (List.range xs.length).map (fun j => xs[j]?.getD false) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem h2, Option.getD_some]

lemma decB_cons (b : Bool) (bs : List Bool) :
    decB (b :: bs) = (!b) :: (if b then bs else decB bs) := by
  unfold decB
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  cases b
  · simp [Function.comp_def]
  · simpa [Function.comp_def] using map_getD_range bs

theorem bitsL_bv_sub_one : ∀ xs : List Bool, 0 < bv xs → bitsL xs.length (bv xs - 1) = decB xs
  | [] => by simp
  | b :: bs => fun h => by
    rw [decB_cons, List.length_cons, bitsL_succ]
    cases b
    · simp only [bv_cons, Bool.false_eq_true, ite_false, zero_add] at h ⊢
      have hp : 0 < bv bs := by omega
      have e1 : (2 * bv bs - 1) % 2 = 1 := by omega
      have e2 : (2 * bv bs - 1) / 2 = bv bs - 1 := by omega
      rw [e1, e2, bitsL_bv_sub_one bs hp]; simp
    · simp only [bv_cons, ite_true]
      have e1 : (1 + 2 * bv bs - 1) % 2 = 0 := by omega
      have e2 : (1 + 2 * bv bs - 1) / 2 = bv bs := by omega
      rw [e1, e2, bitsL_bv bs]; simp

theorem poly_decB : Poly decB := by
  unfold decB
  refine mapFn (f := fun q : List Bool × ℕ => xor (q.1.getD q.2 false) (!(q.1.take q.2).any _root_.id))
    ?_ (Poly.range.comp Poly.length)
  have h1 : Poly (fun q : List Bool × ℕ => (q.1.take q.2).any _root_.id) :=
    Poly.anyB.comp (Poly.take.comp (snd.pair fst))
  simp only [List.getD_eq_getElem?_getD]
  fun_prop

/-! ### The value of a normalised word -/

/-- The value of a binary word, read through its normalisation. -/
def NB (nb : List Bool) : ℕ := bv (normB nb)

lemma NB_eq (nb : List Bool) : NB nb = bv nb := bv_normB nb

lemma size_NB (nb : List Bool) : Nat.size (NB nb) = (normB nb).length := by
  rw [NB, bv_normB, length_normB]

lemma bitsL_NB (nb : List Bool) : bitsL (Nat.size (NB nb)) (NB nb) = normB nb := by
  rw [size_NB]; exact bitsL_bv (normB nb)

lemma lt_NB (nb : List Bool) : decide (NB nb < 2 ^ Nat.size (NB nb)) = true := by
  simpa using Nat.lt_size_self (NB nb)

lemma lt_NB_sub_one (nb : List Bool) : decide (NB nb - 1 < 2 ^ Nat.size (NB nb)) = true := by
  have := Nat.lt_size_self (NB nb); simp; omega

lemma bitsL_NB_sub_one (nb : List Bool) :
    bitsL (Nat.size (NB nb)) (NB nb - 1) = decB (normB nb) := by
  rw [size_NB]
  by_cases h : 0 < NB nb
  · exact bitsL_bv_sub_one (normB nb) h
  · have h0 : NB nb = 0 := by omega
    have hl : (normB nb).length = 0 := by rw [← size_NB, h0]; rfl
    rw [List.length_eq_zero_iff.1 hl]; rfl

end Circ
end Lemmata.PolyhedralPPAD
