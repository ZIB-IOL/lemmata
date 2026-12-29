module

public import Lemmata.PolyhedralPPAD.Assembly.Gain

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The assembled `QuadInput` and its size

Manuscript: Section 8, `eq:C2` and the proof of `thm:core` ("The dimension satisfies
`n ≤ C₃ K m`").

* `mass_le`: the coefficient mass `∑_r 2 wt_r ‖D_r‖₁` of the directions is at most
  `m · P.bnd`.
* `units_le`: the number of port units is at most `K · m · P.bnd`.
* `quad 𝔈 P H`: the row system of the two lookups and the pin, with the matrix `kQ`. The
  supplied integral solution is the zero-one extension of the deterministic lifts of the source
  `v_*` in both lookups, zero state and free variables, and the pin at one.
* `card_le`: `n ≤ 19 (23 + 18 P.bnd) · K · m`.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label}
  (H : Γ.Recip vs)

/-! ### Masses of the slot forms -/

lemma Su_n1 (s : Fin NIN) (i : Fin 𝔈.m) : (Su P.nF (cvs H) (cws H) s i).n1 ≤ 6 := by
  have hsq : ∀ c : ℝ, |((Asm.sq c : ℚ) : ℝ)| ≤ 1 := fun c => by
    unfold Asm.sq; split_ifs <;> norm_num
  fin_cases s <;> simp [Su, oF, LF.n1_atom, LF.n1_cst]
  all_goals first | exact (hsq _).trans (by norm_num) | norm_num

lemma SU_n1 (j : Fin P.nF) (i : Fin 𝔈.m) : (SU 𝔈 j i : LF (XV 𝔈 P.nF)).n1 ≤ 3 := by
  simp only [SU, LF.n1_atom]; norm_num

lemma Ts_n1 (k : Fin NSC) : (Ts 𝔈 P.nF k).n1 ≤ 6 := by
  fin_cases k <;> simp [Ts, fF, LF.n1_atom]
  all_goals norm_num

lemma Sl_n1 (s : Fin (NIN + P.nF)) (i : Fin 𝔈.m) : (Sl 𝔈 P H s i).n1 ≤ 6 := by
  unfold Sl slotsF
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s
  · rw [Fin.append_left]; exact Su_n1 𝔈 P H s i
  · rw [Fin.append_right]; exact (SU_n1 𝔈 P s i).trans (by norm_num)

lemma lkD_n1 {nF : ℕ} (b : Bool) (y : 𝔈.LkV) :
    (lkD b y : LF (XV 𝔈 nF)).n1 ≤ ∑ i, if y = Enc.vO (Sum.inl (0, i)) true then 3 else 0 := by
  unfold lkD
  refine (LF.n1_sum _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hy : y = Enc.vO (Sum.inl (0, i)) true
  · rw [if_pos hy, if_pos hy, LF.n1_atom]; norm_num
  · rw [if_neg hy, if_neg hy, LF.n1_zero]

/-! ### The coefficient mass -/

lemma sum_XV {nF : ℕ} (f : XV 𝔈 nF → ℝ) :
    ∑ r, f r = (∑ i, f (xv i)) + (∑ i, f (yv i)) + f tv +
      (∑ z : Fin nF × Fin 𝔈.m, f (Sum.inr (Sum.inl z))) +
      (∑ y : 𝔈.LkV, f (Sum.inr (Sum.inr (Sum.inl y)))) +
      (∑ y : 𝔈.LkV, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) + f gp := by
  simp only [Fintype.sum_sum_type, Fintype.univ_unit, sum_singleton, gp, xv, yv, tv]
  ring

/-- `∑_r 2 wt_r ‖D_r‖₁ ≤ m · bnd`. -/
theorem mass_le : ∑ r, 2 * (wt r : ℝ) * (D 𝔈 P H r).n1 ≤ 𝔈.m * P.bnd := by
  have hm := 𝔈.m_pos
  have hm' : (0 : ℝ) < 𝔈.m := by exact_mod_cast hm
  have hS := Sl_n1 𝔈 P H
  have hT := Ts_n1 𝔈 P
  have ho : ∀ k, ∑ i, (outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) k i).n1 ≤ 𝔈.m * (P.out k).nrm :=
    fun k => lin_n1_sum hm _ _ _ hS hT
  have hi : ∀ j, ∑ i, (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i).n1 ≤ 𝔈.m * (P.inp j).nrm :=
    fun j => lin_n1_sum hm _ _ _ (fun s i => hS _ i) hT
  have hlk : ∀ b, ∑ y : 𝔈.LkV, (lkD b y : LF (XV 𝔈 P.nF)).n1 ≤ 3 * 𝔈.m := by
    intro b
    refine (sum_le_sum fun y _ => lkD_n1 𝔈 b y).trans (le_of_eq ?_)
    rw [sum_comm]
    simp [sum_ite_eq', mul_comm]
  have ht : (2 * (𝔈.m : ℝ)) * ((((𝔈.m : ℚ))⁻¹ • ∑ i, outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 2 i) :
      LF (XV 𝔈 P.nF)).n1 ≤ 2 * (𝔈.m * (P.out 2).nrm) := by
    rw [LF.n1_smul]
    have := (LF.n1_sum univ fun i => outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 2 i).trans (ho 2)
    push_cast
    rw [abs_of_pos (inv_pos.2 hm')]
    have e : 2 * (𝔈.m : ℝ) * ((𝔈.m : ℝ)⁻¹ * (∑ i, outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 2 i).n1) =
        2 * (∑ i, outLin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) 2 i).n1 := by field_simp
    rw [e]; linarith
  have hu : ∑ z : Fin P.nF × Fin 𝔈.m,
      2 * (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) z.1 z.2 - SU 𝔈 z.1 z.2).n1 ≤
        2 * ∑ j, (𝔈.m * (P.inp j).nrm + 3 * 𝔈.m) := by
    rw [← mul_sum, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
    have : ∑ i, (Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i - SU 𝔈 j i).n1 ≤
        ∑ i, ((Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i).n1 + 3) :=
      sum_le_sum fun i _ => (LF.n1_sub _ _).trans (add_le_add le_rfl (SU_n1 𝔈 P j i))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith [hi j]
  rw [sum_XV]
  simp only [D, wt, xv, yv, tv, gp, Rat.cast_one, mul_one, LF.n1_zero, mul_zero, add_zero]
  push_cast
  have h0 := ho 0
  have h1 := ho 1
  have hlk0 := hlk false
  have hlk1 := hlk true
  rw [← mul_sum] at hu ⊢
  rw [← mul_sum, ← mul_sum, ← mul_sum]
  unfold Prog.bnd
  rw [Fin.sum_univ_three]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hu ⊢
  nlinarith

/-! ### Port units -/

lemma Rq_abs_sum (r : XV 𝔈 P.nF) :
    ∑ x, |(Rq 𝔈 P H r x : ℝ)| ≤ 2 * (wt r : ℝ) * (D 𝔈 P H r).n1 := by
  have hw : (0 : ℝ) ≤ wt r := le_trans zero_le_one (wt_ge r)
  have e : ∀ x, |(Rq 𝔈 P H r x : ℝ)| ≤ 2 * wt r * (|((D 𝔈 P H r).1 x : ℝ)| +
      if x = gp then |((D 𝔈 P H r).2 : ℝ)| else 0) := by
    intro x
    unfold Rq
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · push_cast; exact abs_add_le _ _
    · simp
  refine (sum_le_sum fun x _ => e x).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_ite_eq']
  simp [LF.n1]

/-- The number of port units. -/
theorem units_le : (Ports.units (kQ 𝔈 P H) : ℝ) ≤ Kc 𝔈 P H * (𝔈.m * P.bnd) := by
  have e : ∀ r : XV 𝔈 P.nF, ∑ b : (Sys 𝔈 P).V, ((kQ 𝔈 P H (Sum.inl r) b).natAbs : ℝ) =
      Kc 𝔈 P H * ∑ x, |(Rq 𝔈 P H r x : ℝ)| := by
    intro r
    rw [Fintype.sum_sum_type, mul_sum]
    simp only [kQ, Int.natAbs_zero, Nat.cast_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs, kX_cast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have e2 : ∀ z : (eqsT 𝔈 P.nF).toSys.Aux, ∑ b : (Sys 𝔈 P).V,
      ((kQ 𝔈 P H (Sum.inr z) b).natAbs : ℝ) = 0 := by
    intro z; simp [kQ]
  unfold Ports.units
  push_cast
  rw [Fintype.sum_sum_type]
  simp only [e, e2, sum_const_zero, add_zero, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (sum_le_sum fun r _ => Rq_abs_sum 𝔈 P H r).trans (mass_le 𝔈 P H)

/-! ### The `QuadInput` -/

variable {𝔈} in
/-- The supplied integral point: both lookups at the lift of `v_*`, the pin at one. -/
noncomputable def b0 {nF : ℕ} (v : Γ.Label) : XV 𝔈 nF → Bool
  | Sum.inr (Sum.inr (Sum.inl y)) => 𝔈.liftB v y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) => 𝔈.liftB v y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => true
  | _ => false

include H in
lemma b0_holds {nF : ℕ} : (eqsT 𝔈 nF).Holds fun r => EqSys.ind (b0 vs r) := by
  rw [holds_eqsT]
  refine ⟨?_, ?_, rfl⟩
  · have : ((fun r => EqSys.ind (b0 (𝔈 := 𝔈) (nF := nF) vs r)) ∘ lk 𝔈 nF false) =
        fun y => EqSys.ind (𝔈.liftB vs y) := by
      funext y; simp only [Function.comp, lk_false]; rfl
    rw [this]; exact Enc.lift_holds H.vs_valid
  · have : ((fun r => EqSys.ind (b0 (𝔈 := 𝔈) (nF := nF) vs r)) ∘ lk 𝔈 nF true) =
        fun y => EqSys.ind (𝔈.liftB vs y) := by
      funext y; simp only [Function.comp, lk_true]; rfl
    rw [this]; exact Enc.lift_holds H.vs_valid

lemma ind_mem (b : Bool) : 0 ≤ EqSys.ind b ∧ EqSys.ind b ≤ 1 := by
  cases b <;> simp [EqSys.ind]

/-- **The assembled instance.** -/
noncomputable def quad : QuadInput where
  S := Sys 𝔈 P
  k := kQ 𝔈 P H
  size_pos := EqSys.size_pos _
  size_le := EqSys.size_le _
  p0 := (eqsT 𝔈 P.nF).toSys.extB (b0 vs)
  p0_sol := by
    have hh : (eqsT 𝔈 P.nF).toSys.Holds fun r => EqSys.ind (b0 vs r) :=
      (EqFam.holds_toSys _ _).2 (b0_holds 𝔈 H)
    have e := EqSys.extB_ind hh
    show (Sys 𝔈 P).Sol fun v => EqSys.ind ((eqsT 𝔈 P.nF).toSys.extB (b0 vs) v)
    rw [e]
    exact EqSys.ext_sol (fun r => ind_mem _) hh

lemma Kc_ge : Fintype.card (Sys 𝔈 P).O + Fintype.card (Sys 𝔈 P).V + 1 ≤ Kc 𝔈 P H :=
  Nat.le_mul_of_pos_right _ (Lc_pos 𝔈 P H)

/-- **Size**: `n ≤ 19 (23 + 18 bnd) · K · m`. -/
theorem card_le : ((quad 𝔈 P H).build.H.ne : ℝ) ≤
    19 * (23 + 18 * P.bnd) * (Kc 𝔈 P H * 𝔈.m) := by
  have h := (quad 𝔈 P H).build_card
  have hu := units_le 𝔈 P H
  have hK := Kc_ge 𝔈 P H
  have hm : (1 : ℝ) ≤ 𝔈.m := by exact_mod_cast 𝔈.m_pos
  have hO : (Fintype.card (Sys 𝔈 P).O : ℝ) ≤ Kc 𝔈 P H := by exact_mod_cast (by omega)
  have hV : (Fintype.card (Sys 𝔈 P).V : ℝ) ≤ Kc 𝔈 P H := by exact_mod_cast (by omega)
  have h1 : (1 : ℝ) ≤ Kc 𝔈 P H := by exact_mod_cast (by omega)
  have h' : ((quad 𝔈 P H).build.H.ne : ℝ) ≤ 19 * (3 * Fintype.card (Sys 𝔈 P).O +
      12 * Fintype.card (Sys 𝔈 P).V + 18 * Ports.units (kQ 𝔈 P H) + 8) := by exact_mod_cast h
  have hK0 : (0 : ℝ) ≤ Kc 𝔈 P H := by positivity
  have hKm : (Kc 𝔈 P H : ℝ) ≤ Kc 𝔈 P H * 𝔈.m := by nlinarith
  nlinarith

end Lemmata.PolyhedralPPAD.Asm
