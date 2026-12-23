module

public import Lemmata.TspBounds.TspKit.FiniteCheck
public import Lemmata.TspBounds.TspKit.ProductLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! A table of monomials with nonnegative integer multiplicities.
An edge between two tables records the effect of deleting one
uniformly chosen position. The local balance condition is executable. -/
noncomputable section
namespace TspKit.Bernstein
open Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000

structure Level (k n B : ℕ) where
  code : ℕ → ℕ
  mult : ℕ → ℕ

structure Edge (k n m d : ℕ) where
  next : ℕ → ℕ → ℕ
  prev : ℕ → ℕ → ℕ

variable {k n m d B : ℕ}
def Level.w (X : Level k n B) (p : Law (Fin k)) (x : Fin n) :=
  X.mult x.val * DigitWord.mon B (X.code x.val) p.p

lemma Level.w_nn (X : Level k n B) (p x) : 0 ≤ X.w p x :=
  mul_nonneg (Nat.cast_nonneg _) (DigitWord.mon_nn (Law.nn _) _ _)

namespace Edge
variable [NeZero k] [NeZero n] [NeZero m] (e : Edge k n m d)
def up (x i : ℕ) := Nat.mod (e.next x i) m
def lower (y j : ℕ) := Nat.mod (Nat.shiftRight (e.prev y j) 4) n
def letter (y j : ℕ) := Nat.mod (Nat.land (e.prev y j) 15) k
def dest (x : Fin n) (i : Fin k) : Fin m :=
  ⟨e.up x i,Nat.mod_lt _ (NeZero.pos _)⟩
def atRow (y : Fin m) (j : Fin d) : Fin n :=
  ⟨e.lower y j,Nat.mod_lt _ (NeZero.pos _)⟩
def atLetter (y : Fin m) (j : Fin d) : Fin k :=
  ⟨e.letter y j,Nat.mod_lt _ (NeZero.pos _)⟩
def freq (x i y : ℕ) :=
  FiniteCheck.add d fun j =>
    bif Nat.beq (e.lower y j) x && Nat.beq (e.letter y j) i then 1 else 0
def back :=
  FiniteCheck.every m fun y => FiniteCheck.every d fun j =>
    Nat.beq (e.up (e.lower y j) (e.letter y j)) y
def advance (X : Level k n B) (Y : Level k m B) :=
  FiniteCheck.every n fun x => FiniteCheck.every k fun i =>
    let y := e.up x i
    Nat.beq (Nat.mul (Y.mult y) (e.freq x i y)) (Nat.mul d (X.mult x)) &&
    FiniteCheck.every k fun t =>
      Nat.beq (digit B t (Y.code y))
        (Nat.add (digit B t (X.code x)) (bif Nat.beq i t then 1 else 0))

structure Good (X : Level k n B) (Y : Level k m B) : Prop where
  rev : e.back = true
  step : e.advance X Y = true
variable {e} {X : Level k n B} {Y : Level k m B}

theorem Good.dest_eq (h : e.Good X Y) (y : Fin m) (j : Fin d) :
    e.dest (e.atRow y j) (e.atLetter y j) = y := by
  have he := FiniteCheck.atFin (FiniteCheck.atFin h.rev y) j
  exact Fin.ext (Nat.beq_eq.mp he)

omit [NeZero k] [NeZero n] in
lemma Good.mult (h : e.Good X Y) (x : Fin n) (i : Fin k) :
    Y.mult (e.dest x i).val * e.freq x i (e.dest x i) = d * X.mult x := by
  have he := FiniteCheck.atFin (FiniteCheck.atFin h.step x) i
  exact Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp he).1

omit [NeZero k] [NeZero n] in
lemma Good.mon (h : e.Good X Y) (x : Fin n) (i : Fin k) (p : Law (Fin k)) :
    DigitWord.mon B (Y.code (e.dest x i).val) p.p =
    DigitWord.mon B (X.code x.val) p.p * p.p i := by
  have he := FiniteCheck.atFin (FiniteCheck.atFin h.step x) i
  have hh (t : Fin k) :
      digit B t.val (Y.code (e.dest x i).val) =
        digit B t.val (X.code x.val) + if i = t then 1 else 0 := by
    have hc := Nat.beq_eq.mp (FiniteCheck.atFin (Bool.and_eq_true _ _ |>.mp he).2 t)
    change _ = _ + (bif Nat.beq i.val t.val then 1 else 0) at hc
    by_cases hi : i = t
    · subst t
      simp only [Nat.beq_refl,Bool.cond_true,ite_true] at hc ⊢
      exact hc
    have hne : Nat.beq i.val t.val = false := Bool.eq_false_iff.mpr fun ht =>
      hi (Fin.ext (Nat.beq_eq.mp ht))
    simp only [hne,Bool.cond_false,hi,ite_false] at hc ⊢
    exact hc
  have ht (t : Fin k) : p.p t ^ (if i = t then 1 else 0 : ℕ) =
      if i = t then p.p t else 1 := by split <;> simp
  simp only [DigitWord.mon,hh,pow_add,ht,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true]

end Edge
end TspKit.Bernstein
