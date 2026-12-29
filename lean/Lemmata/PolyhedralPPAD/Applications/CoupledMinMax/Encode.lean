module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncRows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: the encoded LR-LocalMinMax-JC instances and end-to-end soundness

Manuscript: `thm:minmax` (numerical example `γ = 1/q`, `δ = a`, `ε = 4a²`, `G = 2`, `L = 2`) and
`thm:bounded` (`B = G = 1`, `L = 2`, `δ = a`, `ε = 2a²`), composed with `thm:core`.

**The scale.** `qU d = #{k < d : k² < d} = ⌈√d⌉` (**`qU_eq`**), in binary `qbOf d`
(**`bv_qbOf`**, **`poly_qbOf`**).

**Encoded instances.** `MMInst = (d, f, ∇f, g, ε, δ, G, L, B)`: the dimension, the payoff
circuit, the `2d` gradient circuits, the affine rows of `g`, and the rational parameters.
Semantics: `MMInst.pay` (value of the payoff circuit), `MMInst.con` (`gE` of the rows),
`MMInst.Sol` (an `(ε, δ)`-local min–max equilibrium of the circuit payoff on `{g ≤ 0}`).
From the codes of `thm:core` (`OutE.build1`, `PDBin.hardB`) and the band width `a`:
`mmE1 a`, `mmE2 a` (`thm:minmax` example), `mmB1 a`, `mmB2 a` (`thm:bounded`).

End-to-end soundness (`minmax_encoded`) is in `EncSound`; the exact semantics of the data
(`payG_val`, `bpayG_val`, `gE_rows1`, ...) in `Circuit`, `CircuitB`, `EncRows`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB)
open Superstring.BitCode Superstring.BitCode.Poly
open PDDec (Word val zw natW intW wneg)
open Asm OutF OutE PDBin

/-! ### `q = ⌈√d⌉` in binary -/

/-- `⌈√d⌉` in unary: the number of `k < d` with `k² < d`. -/
def qU (d : ℕ) : ℕ := ((List.range d).filter fun k => decide (k * k < d)).length

lemma ceil_sqrt_le (d : ℕ) : ⌈Real.sqrt d⌉₊ ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · apply Nat.ceil_le.2
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 h1
    calc Real.sqrt d ≤ Real.sqrt d * Real.sqrt d := le_mul_of_one_le_right (Real.sqrt_nonneg _) h2
      _ = d := Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem qU_eq (d : ℕ) : qU d = ⌈Real.sqrt d⌉₊ := by
  have key : ∀ k : ℕ, k * k < d ↔ k < ⌈Real.sqrt d⌉₊ := by
    intro k
    rw [Nat.lt_ceil, Real.lt_sqrt (Nat.cast_nonneg _)]
    norm_cast; rw [pow_two]
  have hl : qU d = ((Finset.range d).filter fun k => k * k < d).card := by
    unfold qU
    rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
      Multiset.coe_card]
  rw [hl]
  have : (Finset.range d).filter (fun k => k * k < d) = Finset.range ⌈Real.sqrt d⌉₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, key]
    have := ceil_sqrt_le d
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [this, Finset.card_range]

/-- **`⌈√d⌉` in binary.** -/
def qbOf (d : ℕ) : List Bool := Circ.bitsL (qU d) (qU d)

theorem bv_qbOf (d : ℕ) : bv (qbOf d) = ⌈Real.sqrt d⌉₊ := by
  rw [qbOf, Circ.bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self, qU_eq]

theorem poly_qbOf : Poly qbOf := by
  have hq : Poly qU := by
    unfold qU
    exact Superstring.BitCode.Poly.length.comp
      (filterFn (ltFn (Superstring.BitCode.Poly.mul.comp (snd.pair snd)) fst)
        Superstring.BitCode.Poly.range)
  unfold qbOf; fun_prop

lemma ceil_sqrt_pos {d : ℕ} (hd : 0 < d) : 0 < ⌈Real.sqrt d⌉₊ := by
  apply Nat.lt_ceil.2
  simp only [Nat.cast_zero]
  exact Real.sqrt_pos.2 (by exact_mod_cast hd)

/-! ### Rational constants -/

/-- A fixed rational as a witness entry. -/
def qOfRat (r : ℚ) : QEnt :=
  ((decide (r < 0), Circ.bitsL r.num.natAbs r.num.natAbs), Circ.bitsL r.den r.den)

lemma bv_bitsL_self (k : ℕ) : bv (Circ.bitsL k k) = k := by
  rw [Circ.bv_bitsL, Nat.mod_eq_of_lt Nat.lt_two_pow_self]

@[simp] lemma qval_qOfRat (r : ℚ) : qval (qOfRat r) = r := by
  simp only [qOfRat, qval, bv_bitsL_self]
  by_cases h : r < 0
  · have : (r.num.natAbs : ℚ) = -r.num := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast Rat.num_neg.2 h)]
    simp only [h, decide_true, if_true, this, neg_neg]
    exact Rat.num_div_den r
  · have : (r.num.natAbs : ℚ) = r.num := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.2 (le_of_not_gt h))]
    simp only [h, decide_false, Bool.false_eq_true, if_false, this]
    exact Rat.num_div_den r

/-- A fixed rational as a word numerator and binary denominator. -/
def wnOf (r : ℚ) : Word := intW r.num
def wdOf (r : ℚ) : List Bool := Circ.bitsL r.den r.den

lemma wq_of (r : ℚ) : ((val (wnOf r) : ℝ) / bv (wdOf r)) = r := by
  simp only [wnOf, wdOf, PDDec.val_intW, bv_bitsL_self]
  rw [show ((r.num : ℝ) / (r.den : ℝ)) = ((r.num / r.den : ℚ) : ℝ) by push_cast; rfl, Rat.num_div_den]

lemma wdOf_ne (r : ℚ) : bv (wdOf r) ≠ 0 := by simp [wdOf, bv_bitsL_self, r.den_nz]

/-- `1/q` and `d/(2q)`. -/
def invE (qb : List Bool) : QEnt := ((false, [true]), qb)
def bndE (d : ℕ) (qb : List Bool) : QEnt := ((false, Circ.bitsL d d), mulB [false, true] qb)

@[simp] lemma qval_invE (qb : List Bool) : (qval (invE qb) : ℝ) = 1 / bv qb := by simp [invE, qval]

/-! ### Encoded instances -/

/-- **An encoded LR-LocalMinMax-JC instance** `(d, f, ∇f, g, ε, δ, G, L, B)`. -/
abbrev MMInst := ℕ × List Gate × List (List Gate) × List AffE × QEnt × QEnt × QEnt × QEnt × QEnt

namespace MMInst

variable (I : MMInst)

/-- The value of the payoff circuit. -/
noncomputable def pay {m : ℕ} (x y : Fin m → ℝ) : ℝ := (rsem (extV x) (extV y)).val I.2.1

/-- Coordinate `k` of the gradient circuits. -/
noncomputable def grad {m : ℕ} (x y : Fin m → ℝ) (k : ℕ) : ℝ :=
  (rsem (extV x) (extV y)).val (I.2.2.1.getD k [])

/-- The constraint function. -/
noncomputable def con {m : ℕ} (x y : Fin m → ℝ) : ℝ := gE I.2.2.2.1 x y

def eps : ℚ := qval I.2.2.2.2.1
def del : ℚ := qval I.2.2.2.2.2.1
def lipG : ℚ := qval I.2.2.2.2.2.2.1
def smL : ℚ := qval I.2.2.2.2.2.2.2.1
def bndB : ℚ := qval I.2.2.2.2.2.2.2.2

/-- **A solution**: an `(ε, δ)`-local min–max equilibrium of the circuit payoff on `{g ≤ 0}`. -/
def Sol (m : ℕ) (x y : Fin m → ℝ) : Prop :=
  IsLocalMinMax (fun u v => I.pay u v) {p | I.con p.1 p.2 ≤ 0} (I.eps : ℝ) (I.del : ℝ) x y

end MMInst

/-- Instance data from a dimension `d`, a source list, rows of `P`, the band width `a`. -/
def mmE (a : ℚ) (d : ℕ) (src : List ℕ) (R : List PRowE) : MMInst :=
  (d, payG (invE (qbOf d)) src, gradG (invE (qbOf d)) src, bandE d R (wnOf a) (wdOf a) [true],
    qOfRat (4 * a ^ 2), qOfRat a, qOfRat 2, qOfRat 2, bndE d (qbOf d))

def mmB (a : ℚ) (d : ℕ) (src : List ℕ) (R : List PRowE) : MMInst :=
  (d, bpayG (qbOf d) src, bgradG (qbOf d) src, bandE d R (wnOf a) (wdOf a) (qbOf d),
    qOfRat (2 * a ^ 2), qOfRat a, qOfRat 1, qOfRat 2, qOfRat 1)

/-- **`thm:minmax` instances of class (1)**, from the code of `thm:core`. -/
noncomputable def mmE1 (a : ℚ) (l : List Bool) : MMInst :=
  mmE a (build1 l).2.1 (build1 l).2.2.2.2.1 (rows1 (build1 l))
/-- **`thm:bounded` instances of class (1).** -/
noncomputable def mmB1 (a : ℚ) (l : List Bool) : MMInst :=
  mmB a (build1 l).2.1 (build1 l).2.2.2.2.1 (rows1 (build1 l))
/-- **`thm:minmax` instances of class (2)**, from the binary code of `thm:core`. -/
noncomputable def mmE2 (a : ℚ) (l : List Bool) : MMInst :=
  mmE a (hardB l).1 (hardB l).2.2.2.1 (rows2 (hardB l))
/-- **`thm:bounded` instances of class (2).** -/
noncomputable def mmB2 (a : ℚ) (l : List Bool) : MMInst :=
  mmB a (hardB l).1 (hardB l).2.2.2.1 (rows2 (hardB l))

theorem poly_mmE (a : ℚ) :
    Poly (fun p : ℕ × List ℕ × List PRowE => mmE a p.1 p.2.1 p.2.2) := by
  have hq := poly_qbOf
  have hp := poly_payG
  have hg := poly_gradG
  have hb := poly_bandE
  unfold mmE invE bndE; fun_prop

theorem poly_mmB (a : ℚ) :
    Poly (fun p : ℕ × List ℕ × List PRowE => mmB a p.1 p.2.1 p.2.2) := by
  have hq := poly_qbOf
  have hp := poly_bpayG
  have hg := poly_bgradG
  have hb := poly_bandE
  unfold mmB; fun_prop

attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 in
theorem poly_mmE1 (a : ℚ) : Poly (mmE1 a) := by
  unfold mmE1
  have hc := poly_build1
  have h := (poly_mmE a).comp (((fst.comp snd).comp hc).pair
    (((fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp hc).pair (poly_rows1.comp hc)))
  exact h
attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 in
theorem poly_mmB1 (a : ℚ) : Poly (mmB1 a) := by
  unfold mmB1
  have hc := poly_build1
  have h := (poly_mmB a).comp (((fst.comp snd).comp hc).pair
    (((fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp hc).pair (poly_rows1.comp hc)))
  exact h
attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 in
theorem poly_mmE2 (a : ℚ) : Poly (mmE2 a) := by
  unfold mmE2
  have hc := poly_hardB
  have h := (poly_mmE a).comp ((fst.comp hc).pair
    (((fst.comp (snd.comp (snd.comp snd))).comp hc).pair (poly_rows2.comp hc)))
  exact h
attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 in
theorem poly_mmB2 (a : ℚ) : Poly (mmB2 a) := by
  unfold mmB2
  have hc := poly_hardB
  have h := (poly_mmB a).comp ((fst.comp hc).pair
    (((fst.comp (snd.comp (snd.comp snd))).comp hc).pair (poly_rows2.comp hc)))
  exact h

end Lemmata.PolyhedralPPAD.MinMax
