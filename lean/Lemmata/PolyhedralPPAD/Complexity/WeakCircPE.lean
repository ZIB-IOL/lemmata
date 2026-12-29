module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPD

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: the shift word, unshift and output stages are `Poly`

The shift word `cW n N` (the raw word of `F₀ = ⟨0, fun _ => N, 1⟩`) has an explicit bit formula
`cwBit n |N| (bits of N) t`: zeros on the `e` field, the bits of `N` on every `q` row, the bits of
`i` on row `i` of the `π` field.

* `cwBit`, **`cW_eq`**: `cW n N t = cwBit n (size N) (bitsL (size N) N) t`.
* `outStageR_eq`; `doorR_eq` (the unshift family of `doorR` is `outStageR`).
* `cwBitFn`, **`outStageRFn`**: the output (and unshift) code is `Poly` in unary `n`, binary `N`.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakEOL WeakBits Circ

/-- Bit `t` of the shift word, from `n`, `L = |N|` and the bits `nb` of `N`. -/
def cwBit (n L : ℕ) (nb : List Bool) (t : ℕ) : Bool :=
  if t < Nat.size n then false
  else if t - Nat.size n < n * L then nb.getD ((t - Nat.size n) % L) false
  else (bitsL (Nat.size n) ((t - Nat.size n - n * L) / Nat.size n)).getD
    ((t - Nat.size n - n * L) % Nat.size n) false

variable {n N : ℕ}

/-- **The shift word bit by bit.** -/
theorem cW_eq (t : Fin (width n N)) :
    cW n N t = cwBit n (Nat.size N) (bitsL (Nat.size N) N) t.val := by
  obtain ⟨z, rfl⟩ := (posE n N).surjective t
  unfold cW
  rw [layout_symm_posE]
  rcases z with t | ⟨i, t⟩ | ⟨i, t⟩
  · have hv : (posE n N (Sum.inl t)).val = t.val := rfl
    rw [hv, cwBit, if_pos t.isLt]
    simp [rawEnc, F0, toBits_eq]
  · have hv : (posE n N (Sum.inr (Sum.inl (i, t)))).val = eQW n N i t := rfl
    have ht := t.isLt; have hi := i.isLt
    have h1 : t.val + Nat.size N * i.val < n * Nat.size N := by
      calc t.val + Nat.size N * i.val < Nat.size N + Nat.size N * i.val := by omega
        _ = Nat.size N * (i.val + 1) := by ring
        _ ≤ Nat.size N * n := Nat.mul_le_mul_left _ hi
        _ = n * Nat.size N := Nat.mul_comm _ _
    rw [hv, eQW, cwBit, if_neg (by omega), Nat.add_sub_cancel_left, if_pos h1,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, bitsL_getD]
    rfl
  · have hv : (posE n N (Sum.inr (Sum.inr (i, t)))).val = ePW n N i t := rfl
    have ht := t.isLt
    have hS : 0 < Nat.size n := Fin.pos t
    rw [hv, ePW, cwBit, if_neg (by omega), Nat.add_sub_cancel_left, if_neg (by omega),
      Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
      Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt ht, zero_add, bitsL_getD]
    simp [rawEnc, F0]

lemma outStageR_eq (n N : ℕ) : outStageR n N =
    famR fun t : Fin (width n N) => bitCR t.val (cwBit n (Nat.size N) (bitsL (Nat.size N) N) t.val) := by
  unfold outStageR; congr 1; funext t; rw [cW_eq]

/-- The unshift family of `doorR` is the output code. -/
lemma doorR_eq (n N : ℕ) (Rc : RC) (sb : Bool) : doorR n N Rc sb =
    seqR (outStageR n N) (seqR (colStageR n N Rc) (seqR (candStageR n N sb)
      (seqR (selStageR n N) (outStageR n N)))) := rfl

variable {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool}

@[fun_prop] theorem cwBitFn {L t : α → ℕ} {l : α → List Bool} (hn : Poly n) (hL : Poly L)
    (hl : Poly l) (ht : Poly t) : Poly (fun a => cwBit (n a) (L a) (l a) (t a)) := by
  unfold cwBit; fun_prop

/-- **The output (and unshift) code is `Poly`** in unary `n`, binary `N`. -/
@[fun_prop] theorem outStageRFn (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => outStageR (n a) (NB (nb a))) := by
  simp only [outStageR_eq, bitsL_NB]
  have hg : Poly (fun q : α × ℕ => bitCR q.2 (cwBit (n q.1) (Nat.size (NB (nb q.1)))
      (normB (nb q.1)) q.2)) := by fun_prop
  exact famRFn (K := fun a => width (n a) (NB (nb a)))
    (g := fun (a : α) (t : ℕ) => bitCR t (cwBit (n a) (Nat.size (NB (nb a))) (normB (nb a)) t))
    hg (by fun_prop)

end WeakCirc
end Lemmata.PolyhedralPPAD
