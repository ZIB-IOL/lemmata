module

public import Lemmata.TspBounds.TspKit.BernsteinTable

@[expose] public section

namespace Lemmata.TspBounds

/-! Local balance gives the expectation identity for one deletion.
Functions on the lower table may also use the deleted letter. -/
noncomputable section
namespace TspKit.Bernstein.Edge
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {k n m d B : ℕ} [NeZero k] [NeZero n] [NeZero m]
  {e : Edge k n m d} {X : Level k n B} {Y : Level k m B}

omit [NeZero m] in
lemma freq_eq (e : Edge k n m d) (x : Fin n) (i : Fin k) (y : Fin m) :
    e.freq x i y = ∑ j : Fin d, if e.atRow y j = x ∧ e.atLetter y j = i then 1 else 0 := by
  rw [freq,FiniteCheck.add_eq]
  refine sum_congr rfl fun j _ => ?_
  have he : (Nat.beq (e.lower y j) x.val && Nat.beq (e.letter y j) i.val) = true ↔
      e.atRow y j = x ∧ e.atLetter y j = i := by
    rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,Fin.ext_iff,Fin.ext_iff]
    rfl
  cases h : (Nat.beq (e.lower y j) x.val && Nat.beq (e.letter y j) i.val)
  · rw [ite_eq_right (fun ht => Bool.noConfusion (h.symm.trans (he.mpr ht)))]
    rfl
  rw [ite_eq_left (he.mp h)]
  rfl

omit [NeZero m] in
lemma freq_sum (e : Edge k n m d) (y : Fin m) (g : Fin n → Fin k → ℝ) :
    ∑ j : Fin d, g (e.atRow y j) (e.atLetter y j) =
    ∑ x : Fin n, ∑ i : Fin k, e.freq x i y * g x i := by
  have he (x : Fin n) (i : Fin k) (j : Fin d) :
      (((if e.atRow y j = x ∧ e.atLetter y j = i then 1 else 0 : ℕ):ℝ) * g x i) =
      if e.atRow y j = x then (if e.atLetter y j = i then g x i else 0) else 0 := by
    by_cases h : e.atRow y j = x <;> by_cases ht : e.atLetter y j = i <;> simp [h,ht]
  simp only [freq_eq,Nat.cast_sum,sum_mul,he]
  conv_rhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]

lemma Good.no_hit (h : e.Good X Y) {y x i} (hn : e.dest x i ≠ y) :
    e.freq x i y = 0 := by
  rw [freq_eq]
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  rintro ⟨rfl,rfl⟩
  exact hn (h.dest_eq _ _)

omit [NeZero k] [NeZero n] in
lemma Good.hit (h : e.Good X Y) (p x i) :
    Y.w p (e.dest x i) * e.freq x i (e.dest x i) =
      (d:ℝ) * X.w p x * p.p i := by
  have hh := Nat.cast_inj (R := ℝ) |>.mpr (h.mult x i)
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  rw [Level.w,Level.w,h.mon]
  linear_combination DigitWord.mon B (X.code x.val) p.p * p.p i * hh

theorem Good.deletion (h : e.Good X Y) (p : Law (Fin k)) (g : Fin n → Fin k → ℝ) :
    (∑ y, Y.w p y * ∑ j, g (e.atRow y j) (e.atLetter y j)) =
      (d:ℝ) * ∑ x, X.w p x * ∑ i, p.p i * g x i := by
  simp only [freq_sum e _ g,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (e.dest x i)]
  · rw [h.hit]
  · intro y _ hne
    rw [h.no_hit (Ne.symm hne)]
    simp
  simp

end TspKit.Bernstein.Edge
