module

public import Lemmata.PolyhedralPPAD.Complexity.GainE
public import Lemmata.PolyhedralPPAD.Complexity.KNorm

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integers `N(r,x)` by the kind of `r`

`N(r,x) = Rq r x · d · m` (`NQ`, `Complexity/KNorm.lean`). This file writes it
as an explicit sum over the slots and scalars of the field program, for each kind of the
variable `r` (`NQ_xv`, `NQ_yv`, `NQ_tv`, `NQ_uv`, `NQ_lk`, `NQ_gp`):

* `entQ A i x = m · ((A.lin Sl Ts i).1 x + [x = gp] (A.lin Sl Ts i).2)`, a sum of the program
  coefficients `pt, av, sc, cst` against the slot data `vS, cS, kS` and `vT, cT, kT`
  (`coefQ_eq`, `cstQ_eq`); there is no division (the average `m⁻¹ Σ_i'` is absorbed by the
  factor `m`).
* `xv i`, `yv i`: `N = 2 d · entQ (out 0/1) i x`; `tv`: `N = 2 d · Σ_i entQ (out 2) i x` (the weight
  `w_t = m` cancels the `m⁻¹` of the direction); `uv j i`: `N = 2 d · entQ (inp j) i x` minus
  `2 d m` times the slot `SU j i`; `lk b y`: `N = 2 d m Σ_i [y = vO (0,i) true] (2[x = xv/yv i] −
  [x = gp])`; `gp`: `N = 0`.

With `d · pt`, `d · av`, `d · sc`, `d · cst` integers (`Prog.DenDvd`), every term is an integer.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.GainE

open Lookup Coding LG Logical Compiler Asm
open _root_.Lemmata.PolyhedralPPAD.Field

/-! ### Coefficients of `Aff.lin` of slot data, times `m` -/

section Coef

variable {X : Type} [Fintype X] [DecidableEq X] {m N nSc : ℕ}

/-- `m` times the coefficient of `x` in `A.lin` of slots with data `v, c` and scalars `vt, ct`. -/
def coefQ (A : Aff m N nSc) (v : Fin N → Fin m → Option X) (c : Fin N → ℚ)
    (vt : Fin nSc → X) (ct : Fin nSc → ℚ) (i : Fin m) (x : X) : ℚ :=
  m * ∑ s, A.pt s * (if v s i = some x then c s else 0) +
    ∑ s, A.av s * ∑ i', (if v s i' = some x then c s else 0) +
    m * ∑ k, A.sc k * (if some (vt k) = some x then ct k else 0)

/-- `m` times the constant of `A.lin` of slots with constants `kk` and scalars `kt`. -/
def cstQ (A : Aff m N nSc) (kk : Fin N → Fin m → ℚ) (kt : Fin nSc → ℚ) (i : Fin m) : ℚ :=
  m * ∑ s, A.pt s * kk s i + ∑ s, A.av s * ∑ i', kk s i' + m * ∑ k, A.sc k * kt k + m * A.cst i

variable (A : Aff m N nSc) (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X)

theorem coefQ_eq (hm : 0 < m) (v : Fin N → Fin m → Option X) (c : Fin N → ℚ)
    (vt : Fin nSc → X) (ct : Fin nSc → ℚ)
    (hS : ∀ s i x, (S s i).1 x = if v s i = some x then c s else 0)
    (hT : ∀ k x, (T k).1 x = if some (vt k) = some x then ct k else 0) (i : Fin m) (x : X) :
    coefQ A v c vt ct i x = m * (A.lin S T i).1 x := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [lin_fst]
  simp only [coefQ, hS, hT]
  rw [mul_add, mul_add]
  congr 1
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  field_simp

theorem cstQ_eq (hm : 0 < m) (kk : Fin N → Fin m → ℚ) (kt : Fin nSc → ℚ)
    (hS : ∀ s i, (S s i).2 = kk s i) (hT : ∀ k, (T k).2 = kt k) (i : Fin m) :
    cstQ A kk kt i = m * (A.lin S T i).2 := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [lin_snd]
  simp only [cstQ, hS, hT]
  rw [mul_add, mul_add, mul_add]
  congr 2
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  field_simp

end Coef

/-! ### The entries of the field program -/

section Entries

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label}
  (H : Γ.Recip vs)

/-- `m` times the coefficient of `x` (plus the constant at `gp`) in `A.lin` of the first `N`
slots of the field program. -/
noncomputable def entQ {N : ℕ} (hN : N ≤ NIN + P.nF) (A : Aff 𝔈.m N NSC) (i : Fin 𝔈.m)
    (x : XV 𝔈 P.nF) : ℚ :=
  coefQ A (fun s i => vS (Fin.castLE hN s) i) (fun s => cS s) (vT 𝔈 P.nF) cT i x +
    if x = gp then cstQ A (fun s i => kS 𝔈 (cvs H) (cws H) s i) kT i else 0

theorem entQ_eq {N : ℕ} (hN : N ≤ NIN + P.nF) (A : Aff 𝔈.m N NSC) (i : Fin 𝔈.m)
    (x : XV 𝔈 P.nF) :
    entQ 𝔈 P H hN A i x = 𝔈.m * ((A.lin (fun s => Sl 𝔈 P H (Fin.castLE hN s)) (Ts 𝔈 P.nF) i).1 x +
      if x = gp then (A.lin (fun s => Sl 𝔈 P H (Fin.castLE hN s)) (Ts 𝔈 P.nF) i).2 else 0) := by
  have hm := 𝔈.m_pos
  unfold entQ
  rw [coefQ_eq A (fun s => Sl 𝔈 P H (Fin.castLE hN s)) (Ts 𝔈 P.nF) hm
    (fun s i => vS (Fin.castLE hN s) i) (fun s => cS s) (vT 𝔈 P.nF) cT
    (fun s i x => Sl_fst 𝔈 P H _ i x) (fun k x => Ts_fst k x)]
  rw [mul_add]
  congr 1
  split_ifs
  · exact cstQ_eq A (fun s => Sl 𝔈 P H (Fin.castLE hN s)) (Ts 𝔈 P.nF) hm _ _
      (fun s i => Sl_snd 𝔈 P H _ i) (fun k => Ts_snd k) i
  · simp

variable {d : ℕ} (hP : P.DenDvd d)
include hP

private lemma NQ_rq (r x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d r x : ℚ) = 2 * wt r * ((D 𝔈 P H r).1 x + if x = gp then (D 𝔈 P H r).2 else 0) *
      (d * 𝔈.m) := by
  rw [NQ_cast 𝔈 P H hP]; push_cast; rfl

theorem NQ_xv (i : Fin 𝔈.m) (x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d (xv i) x : ℚ) = 2 * d * entQ 𝔈 P H le_rfl (P.out 0) i x := by
  rw [NQ_rq 𝔈 P H hP, entQ_eq]
  have hD : D 𝔈 P H (xv i) = (P.out 0).lin (Sl 𝔈 P H) (Ts 𝔈 P.nF) i := rfl
  have hw : wt (xv i : XV 𝔈 P.nF) = 1 := rfl
  rw [hD, hw]
  simp only [Fin.castLE_refl]
  ring

theorem NQ_yv (i : Fin 𝔈.m) (x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d (yv i) x : ℚ) = 2 * d * entQ 𝔈 P H le_rfl (P.out 1) i x := by
  rw [NQ_rq 𝔈 P H hP, entQ_eq]
  have hD : D 𝔈 P H (yv i) = (P.out 1).lin (Sl 𝔈 P H) (Ts 𝔈 P.nF) i := rfl
  have hw : wt (yv i : XV 𝔈 P.nF) = 1 := rfl
  rw [hD, hw]
  simp only [Fin.castLE_refl]
  ring

theorem NQ_tv (x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d tv x : ℚ) = 2 * d * ∑ i, entQ 𝔈 P H le_rfl (P.out 2) i x := by
  have hm : (𝔈.m : ℚ) ≠ 0 := by exact_mod_cast 𝔈.m_pos.ne'
  rw [NQ_rq 𝔈 P H hP]
  simp only [entQ_eq, Fin.castLE_refl]
  have hD : D 𝔈 P H tv = ((𝔈.m : ℚ))⁻¹ • ∑ i, (P.out 2).lin (Sl 𝔈 P H) (Ts 𝔈 P.nF) i := rfl
  have hw : wt (tv : XV 𝔈 P.nF) = 𝔈.m := rfl
  rw [hD, hw]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, fst_sum, snd_sum]
  split_ifs
  · rw [← mul_sum, sum_add_distrib]; field_simp
  · simp only [add_zero]; rw [← mul_sum]; field_simp

theorem NQ_uv (j : Fin P.nF) (i : Fin 𝔈.m) (x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d (uv j i) x : ℚ) =
      2 * d * entQ 𝔈 P H (by have := j.isLt; omega) (P.inp j) i x -
        2 * d * 𝔈.m * ((if x = uv j i then 2 else 0) + if x = gp then -1 else 0) := by
  rw [NQ_rq 𝔈 P H hP, entQ_eq]
  have hD : D 𝔈 P H (uv j i) = Llin P (Sl 𝔈 P H) (Ts 𝔈 P.nF) j i - SU 𝔈 j i := rfl
  have hw : wt (uv j i : XV 𝔈 P.nF) = 1 := rfl
  rw [hD, hw]
  unfold Llin SU
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, LF.atom]
  split_ifs <;> ring

theorem NQ_lk (b : Bool) (y : 𝔈.LkV) (x : XV 𝔈 P.nF) :
    (NQ 𝔈 P H d (lk 𝔈 P.nF b y) x : ℚ) = 2 * d * 𝔈.m * ∑ i,
      if y = Enc.vO (Sum.inl (0, i)) true then
        (if x = (if b then yv i else xv i) then 2 else 0) + (if x = gp then -1 else 0)
      else 0 := by
  rw [NQ_rq 𝔈 P H hP]
  have hD : D 𝔈 P H (lk 𝔈 P.nF b y) = lkD b y := by cases b <;> rfl
  have hw : wt (lk 𝔈 P.nF b y) = 1 := by cases b <;> rfl
  rw [hD, hw]
  unfold lkD
  rw [fst_sum, snd_sum]
  by_cases hx : x = gp
  · simp only [hx, ite_true]
    simp only [← sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all [LF.atom] <;> ring
  · simp only [hx, ite_false, add_zero]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all [LF.atom] <;> ring

theorem NQ_gp (x : XV 𝔈 P.nF) : NQ 𝔈 P H d gp x = 0 := by
  have := NQ_rq 𝔈 P H hP gp x
  have hD : D 𝔈 P H gp = 0 := rfl
  rw [hD] at this
  simp at this
  exact_mod_cast this

end Entries

end Lemmata.PolyhedralPPAD.GainE
