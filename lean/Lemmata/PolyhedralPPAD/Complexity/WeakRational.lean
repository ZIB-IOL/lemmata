module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCompile
public import Lemmata.PolyhedralPPAD.Complexity.PDUniform

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact rational evaluation and least-coordinate colouring

A rational vector uses the same signed numerator and positive denominator
convention as the membership and witness decoders. No arithmetic on reals
occurs in the Boolean test.
-/

noncomputable section

namespace Lemmata.PolyhedralPPAD.WeakCompiler

open Superstring.BitCode Superstring.BitCode.Poly Circ

open Complexity WeakBits WeakFP WeakEOL WeakCirc

variable {α : Type} [Coded α] {n : ℕ}

def Point (xs : List QEnt) (x : Fin n → ℝ) : Prop :=
  xs.length = n ∧ (∀ r ∈ xs, 0 < bv r.2) ∧ Asm.ptOf xs n = x

def Evaluates (f : α × List QEnt → List QEnt) (a : α)
    (T : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ xs x, Point xs x → x ∈ cube (Fin n) → Point (f (a,xs)) (T x)

lemma Point.at_index {xs : List QEnt} {x : Fin n → ℝ} (h : Point xs x) (i : Fin n) :
    0 < bv (entry xs i.val).2 ∧ (qval (entry xs i.val) : ℝ) = x i := by
  refine ⟨h.2.1 _ ?_, congrFun h.2.2 i⟩
  have hi : i.val < xs.length := by rw [h.1]; exact i.isLt
  simp [entry, hi]

def frac (u d : List Bool) : QEnt := ((false,u),d)

lemma frac_real (u d : List Bool) : (qval (frac u d) : ℝ) = (bv u : ℝ) / bv d := by
  simp [qval, frac]

def badBit (u d : List Bool) (r : QEnt) : Bool :=
  (!gtB u []) || (!r.1.1 && gtB (mulB r.1.2 d) (mulB u r.2))

theorem badBit_iff (u d : List Bool) (r : QEnt) (hd : 0 < bv d) (hr : 0 < bv r.2) :
    badBit u d r = true ↔
      (bv u : ℝ) / bv d = 0 ∨ (bv u : ℝ) / bv d < (qval r : ℝ) := by
  have hd' : (0 : ℝ) < bv d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < bv r.2 := by exact_mod_cast hr
  have hz : (bv u : ℝ) / bv d = 0 ↔ bv u = 0 := by simp [div_eq_zero_iff, hd.ne']
  rw [hz]
  have hz' : (!gtB u []) = true ↔ bv u = 0 := by
    rw [gtB_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact Nat.le_zero
  rw [badBit, Bool.or_eq_true, hz', Bool.and_eq_true, Bool.not_eq_true', gtB_eq,
    bv_mulB, bv_mulB, decide_eq_true_eq]
  apply or_congr_right
  cases he : r.1.1
  · simp [qval, he, div_lt_div_iff₀ hd' hr']
    norm_cast
  · have hn : (qval r : ℝ) ≤ 0 := by
      simp only [qval, he, ite_true, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) hr'.le
    simp [not_lt.mpr (hn.trans (div_nonneg (Nat.cast_nonneg _) hd'.le))]

@[fun_prop] theorem badBitFn {u d : α → List Bool} {r : α → QEnt}
    (hu : Poly u) (hd : Poly d) (hr : Poly r) :
    Poly (fun x => badBit (u x) (d x) (r x)) := by
  unfold badBit
  fun_prop

def first (n : ℕ) (p : ℕ → Bool) : ℕ :=
  (((List.range n).filter p).map (· + 1)).headD 0

theorem first_colour {T : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} {p : ℕ → Bool}
    (hp : ∀ i : Fin n, p i.val = true ↔ Bad T x i) :
    first n p = colour T x := by
  have hm (i : Fin n) : i.val ∈ (List.range n).filter p ↔ Bad T x i := by
    simp [hp]
  unfold first
  cases h : (List.range n).filter p with
  | nil =>
    apply Eq.symm
    apply colour_eq_zero_iff.mpr
    intro i hi
    have := (hm i).mpr hi
    simp [h] at this
  | cons j js =>
    have hj : j ∈ (List.range n).filter p := by simp [h]
    let i : Fin n := ⟨j, List.mem_range.mp (List.mem_filter.mp hj).1⟩
    have hi : Bad T x i := (hm i).mp hj
    have hc : 0 < colour T x := Nat.pos_of_ne_zero fun he => colour_eq_zero_iff.mp he i hi
    obtain ⟨k,hk⟩ := exists_of_colour_pos hc
    have hk' := (hm k).mpr (bad_of_colour hk)
    have hle : j ≤ k.val := by
      have hs : ((List.range n).filter p).Pairwise (· < ·) := List.pairwise_lt_range.filter _
      rw [h] at hk' hs
      rcases List.mem_cons.mp hk' with he|he
      · exact he.ge
      · exact ((List.pairwise_cons.mp hs).1 _ he).le
    have hge : k ≤ i := le_of_not_gt fun hlt => not_bad_of_lt_colour hk hlt hi
    change j+1 = _
    rw [hk, show j = k.val from le_antisymm hle hge]

theorem firstFn {p : α × ℕ → Bool} {n : α → ℕ} (hn : Poly n) (hp : Poly p) :
    Poly (fun a => first (n a) (fun j => p (a,j))) :=
  headDWith.comp (((Superstring.BitCode.Poly.map (f := fun j : ℕ => j+1)
    (by fun_prop)).comp (filterFn hp (Poly.range.comp hn))).pair (const _))

def row (v : List Bool) (w i : ℕ) := (v.drop (i*w)).take w

def grid (n : ℕ) (d v : List Bool) : List QEnt :=
  (List.range n).map fun i => frac (row v (normB d).length i) d

def pick (n : ℕ) (d v : List Bool) (ys : List QEnt) :=
  first n (fun i => badBit (row v (normB d).length i) d (entry ys i))

abbrev Data (α : Type) := α × ℕ × List Bool

def evaluate (f : α × List QEnt → List QEnt) (q : Data α × List Bool) : List Bool :=
  let n := q.1.2.1
  let d := q.1.2.2
  bitsL (Nat.size n + 1) (pick n d q.2 (f (q.1.1, grid n d q.2)))

theorem poly_grid : Poly (fun q : ℕ × List Bool × List Bool => grid q.1 q.2.1 q.2.2) := by
    unfold grid row frac
    fun_prop

theorem poly_pick : Poly (fun q : ℕ × List Bool × List Bool × List QEnt =>
      pick q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    refine firstFn (α := ℕ × List Bool × List Bool × List QEnt) (n := Prod.fst)
      (p := fun u => badBit (row u.1.2.2.1 (normB u.1.2.1).length u.2)
      u.1.2.1 (entry u.1.2.2.2 u.2)) fst ?_
    unfold row
    fun_prop

theorem poly_evaluate {f : α × List QEnt → List QEnt} (hf : Poly f) : Poly (evaluate f) := by
  have ha := fst.comp (fst (α := Data α) (β := List Bool))
  have hn := fst.comp (snd.comp (fst (α := Data α) (β := List Bool)))
  have hd := snd.comp (snd.comp (fst (α := Data α) (β := List Bool)))
  have hy := hf.comp (ha.pair (poly_grid.comp (hn.pair (hd.pair snd))))
  have H := poly_bitsLFn (Poly.succ.comp (poly_sizeFn hn))
    (poly_pick.comp (hn.pair (hd.pair (snd.pair hy))))
  simp only [Function.comp_def] at H
  exact H

end Lemmata.PolyhedralPPAD.WeakCompiler
