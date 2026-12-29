module

public import Lemmata.PolyhedralPPAD.Complexity.Digits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Integer helpers for the bit-stack machine

Integers are coded by `codedInt` (a tag bit and a unary magnitude), so
`|z| + 1 ≤ bitSize z ≤ |z| + 2` (`bitSize_int`). This file adds:

* `mulInt`: the product of two integers;
* `sumInt`: the sum of a list of integers (a fold of `addInt`, size additive), and `sumMapFn`,
  the sum of `f (c, i)` over `i < n c`;
* `gcd`: `Nat.gcd` by Euclid's step `(a, b) ↦ (b, a % b)`, iterated `b` times (sizes do not grow);
* `edivNat`: `z / (n : ℤ)` for a natural `n`.
-/

namespace Lemmata.PolyhedralPPAD.IntPoly

open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Sizes -/

theorem bitSize_ofNat (n : ℕ) : bitSize (Int.ofNat n) = n + 2 := by
  change (false :: natCode n).length = n + 2
  simp [length_natCode]

theorem bitSize_negSucc (n : ℕ) : bitSize (Int.negSucc n) = n + 2 := by
  change (true :: natCode n).length = n + 2
  simp [length_natCode]

theorem bitSize_int (z : ℤ) : z.natAbs + 1 ≤ bitSize z ∧ bitSize z ≤ z.natAbs + 2 := by
  cases z with
  | ofNat n => rw [bitSize_ofNat]; simp
  | negSucc n => rw [bitSize_negSucc]; simp

/-! ### Products -/

theorem negB : Poly (fun z : ℤ => decide (z < 0)) := by
  convert intCases (const false) (const true) using 1
  funext z; cases z <;> simp [Int.negSucc_lt_zero]

@[fun_prop] theorem negBFn {α : Type} [Coded α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun a => decide (f a < 0)) := negB.comp hf

theorem mul_eq_abs (a b : ℤ) : a * b =
    if decide (a < 0) then (if decide (b < 0) then ((a.natAbs * b.natAbs : ℕ) : ℤ)
      else -((a.natAbs * b.natAbs : ℕ) : ℤ))
    else (if decide (b < 0) then -((a.natAbs * b.natAbs : ℕ) : ℤ)
      else ((a.natAbs * b.natAbs : ℕ) : ℤ)) := by
  push_cast
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb <;>
    simp [ha, hb, abs_of_neg, abs_of_nonneg, not_lt.2]

/-- **The product of two integers.** -/
theorem mulInt : Poly (fun q : ℤ × ℤ => q.1 * q.2) := by
  have hm : Poly (fun q : ℤ × ℤ => ((q.1.natAbs * q.2.natAbs : ℕ) : ℤ)) := by fun_prop
  have hn : Poly (fun q : ℤ × ℤ => -((q.1.natAbs * q.2.natAbs : ℕ) : ℤ)) := negInt.comp hm
  convert Poly.ite (negBFn fst) (Poly.ite (negBFn snd) hm hn) (Poly.ite (negBFn snd) hn hm)
    using 1
  funext q; exact mul_eq_abs q.1 q.2

@[fun_prop] theorem mulIntFn {α : Type} [Coded α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) := mulInt.comp (hf.pair hg)

@[fun_prop] theorem addIntFn {α : Type} [Coded α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) := addInt.comp (hf.pair hg)

@[fun_prop] theorem subIntFn {α : Type} [Coded α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a - g a) := subInt.comp (hf.pair hg)

@[fun_prop] theorem natCastIntFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => (f a : ℤ)) := natCastInt.comp hf

/-! ### Sums -/

theorem foldl_add (l : List ℤ) (a : ℤ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

/-- **The sum of a list of integers.** -/
theorem sumInt : Poly (List.sum : List ℤ → ℤ) := by
  have hf := foldl_additive (f := fun a x : ℤ => a + x) addInt Polynomial.X (by
    intro a x
    have h1 := bitSize_int (a + x)
    have h2 := bitSize_int a
    have h3 := bitSize_int x
    have h4 := Int.natAbs_add_le a x
    simp only [Polynomial.eval_X]
    omega)
  convert hf.comp (id.pair (const (0 : ℤ))) using 1
  funext l
  simp only [Function.comp_apply, id_eq, foldl_add, zero_add]

/-- **`Σ_{i < n c} f (c, i)`.** -/
@[fun_prop] theorem sumMapFn {γ : Type} [Coded γ] {f : γ × ℕ → ℤ} {n : γ → ℕ} (hf : Poly f)
    (hn : Poly n) : Poly (fun c => ((List.range (n c)).map (fun i => f (c, i))).sum) :=
  sumInt.comp (mapFn hf (Poly.range.comp hn))

/-! ### Greatest common divisor -/

/-- One step of Euclid's algorithm. -/
def gcdStep (q : ℕ × ℕ) : ℕ × ℕ := if q.2 = 0 then q else (q.2, q.1 % q.2)

theorem gcdStep_size (q : ℕ × ℕ) : (gcdStep q).1 + (gcdStep q).2 ≤ q.1 + q.2 := by
  rcases q with ⟨a, b⟩
  unfold gcdStep
  split_ifs with hb
  · exact le_rfl
  · simp only
    have h1 := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have h2 := Nat.mod_le a b
    omega

theorem iterate_gcdStep_size (n : ℕ) (q : ℕ × ℕ) :
    (gcdStep^[n] q).1 + (gcdStep^[n] q).2 ≤ q.1 + q.2 := by
  induction n generalizing q with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (gcdStep_size q)

theorem iterate_gcdStep (b : ℕ) : ∀ (a n : ℕ), b ≤ n → gcdStep^[n] (a, b) = (Nat.gcd a b, 0) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a n hn
    by_cases hb : b = 0
    · subst hb
      rw [Nat.gcd_zero_right]
      exact Function.iterate_fixed (by simp [gcdStep]) n
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have hs : gcdStep (a, b) = (b, a % b) := by simp [gcdStep, hb]
      have hl := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rw [hs, ih (a % b) hl b n (by omega), Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-- **`Nat.gcd`.** -/
@[fun_prop] theorem gcd : Poly (fun q : ℕ × ℕ => Nat.gcd q.1 q.2) := by
  have hs : Poly gcdStep := by
    convert Poly.ite (isZero.comp snd) id (snd.pair (mod.comp (fst.pair snd))) using 1
    funext q; simp [gcdStep]
  have hi := hs.iterate Polynomial.X (by
    intro n q j _
    rcases q with ⟨a, b⟩
    have hh := iterate_gcdStep_size j (a, b)
    rw [← Prod.eta (gcdStep^[j] (a, b))]
    simp only [bitSize_prod, bitSize_nat, Polynomial.eval_X]
    omega)
  convert fst.comp (hi.comp (snd.pair id)) using 1
  funext q
  rcases q with ⟨a, b⟩
  simp only [Function.comp_apply, id_eq, iterate_gcdStep b a b le_rfl]

@[fun_prop] theorem gcdFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => Nat.gcd (f a) (g a)) := gcd.comp (hf.pair hg)

/-! ### Division by a natural -/

theorem ediv_eq (z : ℤ) (n : ℕ) : z / (n : ℤ) = match z with
    | .ofNat a => Int.ofNat (a / n)
    | .negSucc a => if n = 0 then 0 else Int.negSucc (a / n) := by
  cases z with
  | ofNat a => rfl
  | negSucc a => cases n <;> rfl

/-- **`z / n` for a natural `n`** (Lean's `Int.ediv`; `0` if `n = 0`). -/
theorem edivNat : Poly (fun q : ℤ × ℕ => q.1 / (q.2 : ℤ)) := by
  have hf : Poly (fun q : ℕ × ℕ => Int.ofNat (q.1 / q.2)) := ofNat.comp div
  have hg : Poly (fun q : ℕ × ℕ => if q.2 = 0 then (0 : ℤ) else Int.negSucc (q.1 / q.2)) := by
    convert Poly.ite (isZero.comp snd) (const (0 : ℤ)) (negSucc.comp div) using 1
    funext q; simp
  convert intCasesWith hf hg using 1
  funext q
  rcases q with ⟨z, n⟩
  rw [ediv_eq]
  cases z <;> rfl

@[fun_prop] theorem edivNatFn {α : Type} [Coded α] {f : α → ℤ} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => f a / (g a : ℤ)) := edivNat.comp (hf.pair hg)

end Lemmata.PolyhedralPPAD.IntPoly
