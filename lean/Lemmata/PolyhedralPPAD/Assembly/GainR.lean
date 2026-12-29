module

public import Lemmata.PolyhedralPPAD.Assembly.Quad
public import Lemmata.PolyhedralPPAD.Lookup.RowsR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The comparisons read from the output variables, and the gain with an approximate pin

Manuscript: proof of `thm:core`, part 2: the logical point is read from the representatives
and the lookup outputs from the output variables, which `lem:lookup` with tolerance controls.

`Ov a b` are the outputs carried by the output variables of lookup `b`. With them the slot
forms evaluate to the field inputs at every assignment (`inU_valV`, `inS_valV`), and the
comparison identities of `Gain.lean` hold without the lookup equations (`lgain_lk0V`,
`lgain_lk1V`, `lgain_freeV`, `lgain_stateV`).

`gain_eqV` is `eq:gainlift` without the pin: the bilinear gain is
`2K·(lgain + (p₀ − 1)·∑_r w_r (q_r − p_r) d_r)`, where `d_r` is the constant of `D_r`, and
`pin_err` bounds the extra term by `m·bnd/2` when `p, q ∈ [0,1]`.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field
open Lemmata.PolyhedralPPAD (ndot dot)

variable {Γ : LocalGraph} {𝔈 : Enc Γ} {nF : ℕ}

/-- The outputs carried by the output variables of lookup `b`. -/
noncomputable def Ov (a : XV 𝔈 nF → ℝ) (b : Bool) : LkOut 𝔈.m := Enc.outV (a ∘ lk 𝔈 nF b)

lemma Ob_cbV (a : XV 𝔈 nF → ℝ) (b : Bool) (k : Fin 3) (i : Fin 𝔈.m) : (oF b k i).val a =
    (if k = 0 then (Ov a b).cb i else if k = 1 then (Ov a b).cp i else (Ov a b).cm i) := by
  rw [oF, LF.val_atom]
  fin_cases k <;> simp [Ov, Enc.outV] <;> ring

lemma Ob_fV (a : XV 𝔈 nF → ℝ) (b s : Bool) :
    (fF b s).val a = (if s then (Ov a b).fp else (Ov a b).fm) := by
  rw [fF, LF.val_atom]
  cases s <;> simp [Ov, Enc.outV]

variable {vs : Γ.Label} (H : Γ.Recip vs)

theorem inU_valV (a : XV 𝔈 nF → ℝ) :
    (fun s i => (Su nF (cvs H) (cws H) s i).val a) =
      inU (𝔈.toCode H) (Ov a false) (Ov a true) (Xst a) := by
  have hs : ∀ v i, (𝔈.toCode H).c v i = 1 ∨ (𝔈.toCode H).c v i = -1 :=
    (𝔈.toCode H).sign
  funext s i
  fin_cases s
  · simp [Su, inU, Xst, LF.val_atom]; ring
  · simp [Su, inU, Xst, LF.val_atom]; ring
  · simpa [Su, inU] using Ob_cbV a false 0 i
  · simpa [Su, inU] using Ob_cbV a false 1 i
  · simpa [Su, inU] using Ob_cbV a false 2 i
  · simpa [Su, inU] using Ob_cbV a true 0 i
  · simpa [Su, inU] using Ob_cbV a true 1 i
  · simpa [Su, inU] using Ob_cbV a true 2 i
  · change (LF.cst (sq (cvs H i)) : LF (XV 𝔈 nF)).val a = cvs H i
    rw [LF.val_cst]; exact sq_cast (hs _ i)
  · change (LF.cst (sq (cws H i)) : LF (XV 𝔈 nF)).val a = cws H i
    rw [LF.val_cst]; exact sq_cast (hs _ i)

omit H in
theorem inS_valV (a : XV 𝔈 nF → ℝ) :
    (fun k => (Ts 𝔈 nF k).val a) = inS (Ov a false) (Ov a true) (Xst a) := by
  funext k
  fin_cases k
  · simpa [Ts, inS] using Ob_fV a false true
  · simpa [Ts, inS] using Ob_fV a false false
  · simpa [Ts, inS] using Ob_fV a true true
  · simpa [Ts, inS] using Ob_fV a true false
  · simp [Ts, inS, Xst, LF.val_atom]; ring

variable (𝔈) (P : Prog 𝔈.m NIN NSC 3)

/-- The input of free slot `j`, read from the output variables. -/
noncomputable def LjV (a : XV 𝔈 P.nF → ℝ) (j : Fin P.nF) : Fin 𝔈.m → ℝ :=
  P.L (inU (𝔈.toCode H) (Ov a false) (Ov a true) (Xst a)) (inS (Ov a false) (Ov a true) (Xst a))
    (Uv a) j

lemma Llin_evalV (a : XV 𝔈 P.nF → ℝ) (j : Fin P.nF) (i : Fin 𝔈.m) :
    (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i).val a = LjV 𝔈 H P a j i := by
  unfold Sl LjV
  rw [Llin_val, inU_valV H, inS_valV, SU_val]

lemma outLin_evalV (a : XV 𝔈 P.nF → ℝ) (k : Fin 3) (i : Fin 𝔈.m) :
    (outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) k i).val a =
      P.output (inU (𝔈.toCode H) (Ov a false) (Ov a true) (Xst a))
        (inS (Ov a false) (Ov a true) (Xst a)) (Uv a) k i := by
  unfold Sl
  rw [outLin_val, inU_valV H, inS_valV, SU_val]

variable {a : XV 𝔈 P.nF → ℝ}

/-- **Lookup comparison** (first lookup replaced by the lift of `v`). -/
theorem lgain_lk0V (v : Γ.Label) :
    lgain 𝔈 P H a (blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v y)) (lP true a) (a gp)) =
      𝔈.m / 4 * ndot (Xst a).x (𝔈.sgn (Enc.bitsOf v) - (Ov a false).cb) := by
  rw [lgain_blk]
  simp only [sP, uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [lk_sum]
  simp only [Bool.false_eq_true, if_false]
  have e : ∀ i, (EqSys.ind (𝔈.liftB v (Enc.vO (Sum.inl (0, i)) true)) -
      a (lk 𝔈 P.nF false (Enc.vO (Sum.inl (0, i)) true))) * (2 * a (xv i) - 1) =
      1 / 4 * ((Xst a).x i * (𝔈.sgn (Enc.bitsOf v) - (Ov a false).cb) i) := by
    intro i
    have hc := Enc.lift_cb (𝔈 := 𝔈) v i
    simp only [Xst, mk_x, Pi.sub_apply, Ov, Enc.outV, Function.comp]
    rw [← hc]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring

/-- **Lookup comparison** (second lookup replaced by the lift of `v`). -/
theorem lgain_lk1V (v : Γ.Label) :
    lgain 𝔈 P H a (blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v y)) (a gp)) =
      𝔈.m / 4 * ndot (Xst a).y (𝔈.sgn (Enc.bitsOf v) - (Ov a true).cb) := by
  rw [lgain_blk]
  simp only [sP, uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [lk_sum]
  simp only [if_true]
  have e : ∀ i, (EqSys.ind (𝔈.liftB v (Enc.vO (Sum.inl (0, i)) true)) -
      a (lk 𝔈 P.nF true (Enc.vO (Sum.inl (0, i)) true))) * (2 * a (yv i) - 1) =
      1 / 4 * ((Xst a).y i * (𝔈.sgn (Enc.bitsOf v) - (Ov a true).cb) i) := by
    intro i
    have hc := Enc.lift_cb (𝔈 := 𝔈) v i
    simp only [Xst, mk_y, Pi.sub_apply, Ov, Enc.outV, Function.comp]
    rw [← hc]; ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring

/-- **Free-block comparison.** -/
theorem lgain_freeV (j : Fin P.nF) :
    lgain 𝔈 P H a (blk (sP a)
        (fun z => if z.1 = j then (clip (LjV 𝔈 H P a j z.2) + 1) / 2 else a (uv z.1 z.2))
        (lP false a) (lP true a) (a gp)) =
      𝔈.m / 2 * ndot ((fun i => clip (LjV 𝔈 H P a j i)) - Uv a j) (LjV 𝔈 H P a j - Uv a j) := by
  rw [lgain_blk]
  simp only [sP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, zero_add,
    add_zero]
  rw [Fintype.sum_prod_type, sum_eq_single j]
  · have e : ∀ i, ((if j = j then (clip (LjV 𝔈 H P a j i) + 1) / 2 else a (uv j i)) -
        a (Sum.inr (Sum.inl (j, i)))) * (D 𝔈 P H (Sum.inr (Sum.inl (j, i)))).val a =
        1 / 2 * (((fun i => clip (LjV 𝔈 H P a j i)) - Uv a j) i * (LjV 𝔈 H P a j - Uv a j) i) := by
      intro i
      simp only [if_true, D, LF.val_sub, Llin_evalV 𝔈 H P, Pi.sub_apply]
      have hU : (SU 𝔈 j i : LF (XV 𝔈 P.nF)).val a = Uv a j i := congrFun (congrFun (SU_val a) j) i
      rw [hU]
      simp only [Uv, uv]; ring
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, ndot_eq]; ring
  · intro j' _ hj'
    refine sum_eq_zero fun i _ => ?_
    simp [hj', uv]
  · simp

/-- **State comparison.** -/
theorem lgain_stateV (X' : St 𝔈.m) :
    lgain 𝔈 P H a (blk (Sum.elim (fun i => X'.x i / 4 + 1 / 2)
        (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2))
        (uP a) (lP false a) (lP true a) (a gp)) =
      𝔈.m / 4 * inner ℝ (X' - Xst a)
        (stateDir P (inU (𝔈.toCode H) (Ov a false) (Ov a true) (Xst a))
          (inS (Ov a false) (Ov a true) (Xst a)) (Uv a)) := by
  rw [lgain_blk]
  simp only [uP, lP, Function.comp, sub_self, mul_zero, zero_mul, sum_const_zero, add_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, D, wt, Rat.cast_one, one_mul, Fintype.univ_unit,
    sum_singleton, outLin_evalV 𝔈 H P, LF.val_smul, LF.val_sum]
  rw [inner_def]
  simp only [sub_x, sub_y, sub_t, stateDir, mk_x, mk_y, mk_t]
  generalize P.output (inU (𝔈.toCode H) (Ov a false) (Ov a true) (Xst a))
    (inS (Ov a false) (Ov a true) (Xst a)) (Uv a) = O
  simp only [Xst, mk_x, mk_y, mk_t]
  have hm : (𝔈.m : ℝ) ≠ 0 := by exact_mod_cast 𝔈.m_pos.ne'
  have ex : ∀ i, (X'.x i / 4 + 1 / 2 - a (Sum.inl (Sum.inl i))) * O 0 i =
      1 / 4 * ((X'.x - fun i => 4 * a (xv i) - 2) i * O 0 i) := by
    intro i; simp only [Pi.sub_apply, xv]; ring
  have ey : ∀ i, (X'.y i / 4 + 1 / 2 - a (Sum.inl (Sum.inr (Sum.inl i)))) * O 1 i =
      1 / 4 * ((X'.y - fun i => 4 * a (yv i) - 2) i * O 1 i) := by
    intro i; simp only [Pi.sub_apply, yv]; ring
  rw [sum_congr rfl fun i _ => ex i, sum_congr rfl fun i _ => ey i, ← mul_sum, ← mul_sum,
    ndot_eq, ndot_eq]
  unfold Logical.avg
  simp only [tv]
  push_cast
  field_simp
  ring

/-! ### The gain with an approximate pin -/

lemma Rq_sumV (r : XV 𝔈 P.nF) (a : XV 𝔈 P.nF → ℝ) :
    ∑ x, (Rq 𝔈 P H r x : ℝ) * a x =
      2 * wt r * ((D 𝔈 P H r).val a + ((D 𝔈 P H r).2 : ℝ) * (a gp - 1)) := by
  have e : ∀ x, (Rq 𝔈 P H r x : ℝ) = 2 * wt r * ((D 𝔈 P H r).1 x : ℝ) +
      if x = gp then 2 * wt r * ((D 𝔈 P H r).2 : ℝ) else 0 := by
    intro x; unfold Rq; split_ifs <;> push_cast <;> ring
  simp only [e, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  unfold LF.val
  have : ∑ x, 2 * (wt r : ℝ) * ((D 𝔈 P H r).1 x : ℝ) * a x =
      2 * wt r * ∑ x, ((D 𝔈 P H r).1 x : ℝ) * a x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [this]; ring

/-- **The gain identity without the pin.** -/
theorem gain_eqV (p q : (Sys 𝔈 P).V → ℝ) :
    bilinGain (kQ 𝔈 P H) p q = 2 * Kc 𝔈 P H * (lgain 𝔈 P H (p ∘ Sum.inl) (q ∘ Sum.inl) +
      (p (Sum.inl gp) - 1) * ∑ r, (wt r : ℝ) * (q (Sum.inl r) - p (Sum.inl r)) *
        ((D 𝔈 P H r).2 : ℝ)) := by
  unfold bilinGain
  rw [Fintype.sum_sum_type]
  simp only [kQ, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  unfold lgain
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Int.cast_zero, zero_mul, sum_const_zero, add_zero, kX_cast]
  have h := Rq_sumV 𝔈 H P r (p ∘ Sum.inl)
  simp only [Function.comp] at h ⊢
  have : ∑ x, (Kc 𝔈 P H : ℝ) * (Rq 𝔈 P H r x : ℝ) * (q (Sum.inl r) - p (Sum.inl r)) *
      p (Sum.inl x) = (Kc 𝔈 P H : ℝ) * (q (Sum.inl r) - p (Sum.inl r)) *
        ∑ x, (Rq 𝔈 P H r x : ℝ) * p (Sum.inl x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [this, h]; ring

/-- The extra term of the pin. -/
theorem pin_err {p q : XV 𝔈 P.nF → ℝ} (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (hq : ∀ r, 0 ≤ q r ∧ q r ≤ 1) :
    |∑ r, (wt r : ℝ) * (q r - p r) * ((D 𝔈 P H r).2 : ℝ)| ≤ 𝔈.m * P.bnd / 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ r, |(wt r : ℝ) * (q r - p r) * ((D 𝔈 P H r).2 : ℝ)| ≤
      (wt r : ℝ) * (D 𝔈 P H r).n1 := by
    intro r
    have hw : (0 : ℝ) ≤ wt r := le_trans zero_le_one (wt_ge r)
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    have h1 : |q r - p r| ≤ 1 := abs_le.2 ⟨by linarith [(hq r).1, (hp r).2],
      by linarith [(hq r).2, (hp r).1]⟩
    have h2 : |((D 𝔈 P H r).2 : ℝ)| ≤ (D 𝔈 P H r).n1 := by
      unfold LF.n1
      have : 0 ≤ ∑ x, |((D 𝔈 P H r).1 x : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have := abs_nonneg (q r - p r)
    have := abs_nonneg ((D 𝔈 P H r).2 : ℝ)
    calc (wt r : ℝ) * |q r - p r| * |((D 𝔈 P H r).2 : ℝ)| ≤ (wt r : ℝ) * 1 * (D 𝔈 P H r).n1 := by
          gcongr
      _ = _ := by ring
  refine (sum_le_sum fun r _ => hb r).trans ?_
  have := mass_le 𝔈 P H
  have e : ∑ r, (wt r : ℝ) * (D 𝔈 P H r).n1 = (∑ r, 2 * (wt r : ℝ) * (D 𝔈 P H r).n1) / 2 := by
    rw [sum_div]; exact sum_congr rfl fun r _ => by ring
  rw [e]; linarith

end Lemmata.PolyhedralPPAD.Asm
