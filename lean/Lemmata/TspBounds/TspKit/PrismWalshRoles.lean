module

public import Lemmata.TspBounds.TspKit.PrismWalshRatio

@[expose] public section

namespace Lemmata.TspBounds

/-! Each noncentral role contributes an even power in the mixed
Parseval term. Every nonzero such power is bounded by the square. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def point (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) : Role → ℝ :=
  Sum.elim (fun j => if i = j then 1 else U (y j)) B
def energy (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (f : Role → Bool) :=
  ∏ r, pick (point i y B r ^ 2) (f r)
def shape (i : Fin 6) (y : Core ℝ) (B : Rim ℝ) (s : Signs) :=
  ∏ r, pick (point i y B r) (active s r)

lemma Z_sq (v : ℝ) : Z v ^ 2 = 1 - Warp.X v ^ 2 := by
  unfold Z Warp.X TspKit.LogChord.inside
  field_simp
  ring
lemma U_sq (v : ℝ) : U v ^ 2 = (1-Warp.X v^2)/(factor v)^2 := by
  rw [U,div_pow,Z_sq]
lemma U_abs {v : ℝ} (hv : allowed v) : |U v| ≤ 1 := by
  have he : 1 ≤ factor v := factor_ge (y := fun _ => v) (fun _ => hv) 0
  have hf : 0 < factor v := zero_lt_one.trans_le he
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,U_sq,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (Warp.X v),he]
lemma point_abs {y : Core ℝ} {B : Rim ℝ} (hy : ∀ j, allowed (y j))
    (hb : ∀ j, bounded (B j)) (i r) : |point i y B r| ≤ 1 := by
  cases r
  · simp only [point,Sum.elim_inl]
    split
    · simp
    exact U_abs (hy _)
  exact abs_le.mpr (hb _)

lemma shape_eq (i y B s) : shape i y B s = basis i y B s := by
  rw [shape,Fintype.prod_sum_type,basis]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) rfl
  change pick (if i = j then 1 else U (y j)) (cross j s) = _
  split
  · simp [pick]
  rfl

lemma shape_sq (i y B s) : basis i y B s ^ 2 = energy i y B (active s) := by
  rw [← shape_eq,shape,← prod_pow,energy]
  exact prod_congr rfl fun r _ => by cases active s r <;> simp [pick]

lemma parity (s t r) : active (shift s t) r = (active s r ^^ active t r) := by
  cases r with
  | inl j =>
    simp only [active,Sum.elim_inl,shift]
    cases s (leg j false) <;> cases s (leg j true) <;> cases t (leg j false) <;>
      cases t (leg j true) <;> rfl
  | inr j => rfl

lemma partner_parity (i s j r) : (active s r ^^ active (endpoint i j) r ^^
    active (partner i s) r) = active (endpoint i (!j)) r := by
  rw [partner,parity,parity]
  cases j <;> simp only [Bool.not_true,Bool.not_false] <;> cases active s r <;> cases active (endpoint i false) r <;>
    cases active (endpoint i true) r <;> rfl

lemma slot_bound {x : ℝ} (hx : |x| ≤ 1) (a b c d : Bool) (he : (a ^^ b ^^ c) = d) :
    |pick x a| * |pick x b| * |pick x c| * |pick x d| ≤ pick (x^2) (a || b || c) := by
  subst d
  have hh : |x|^2 ≤ 1 := by nlinarith only [hx,abs_nonneg x]
  have hw := mul_le_mul_of_nonneg_left hh (sq_nonneg |x|)
  cases a <;> cases b <;> cases c <;> simp [pick,← sq,sq_abs]
  nlinarith [sq_abs x]

variable {y : Core ℝ} {B : Rim ℝ} (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j))
include hy hb

lemma four (i s t u v) (he : ∀ r, (active s r ^^ active t r ^^ active u r) = active v r) :
    |basis i y B s| * |basis i y B t| * |basis i y B u| * |basis i y B v| ≤
      energy i y B (fun r => active s r || active t r || active u r) := by
  simp only [← shape_eq,shape,abs_prod,← prod_mul_distrib,energy]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun r _ => slot_bound (point_abs hy hb i r)
    _ _ _ _ (he r))

lemma three_bound (i s j) :
    |basis i y B s| * |basis i y B (endpoint i j)| * |basis i y B (partner i s)| *
      |basis i y B (endpoint i (!j))| ≤ energy i y B (triple i s (endpoint i j)) :=
  four hy hb _ _ _ _ _ (partner_parity i s j)

lemma two_bound (i s t) :
    |basis i y B s|^2 * basis i y B t ^ 2 ≤ energy i y B (join s t) := by
  have he := four hy hb i s t s t (by intro r;cases active s r <;> cases active t r <;> rfl)
  have hh : (fun r => active s r || active t r || active s r) = join s t := by
    funext r
    unfold join
    cases active s r <;> cases active t r <;> rfl
  rw [hh] at he
  simpa only [← mul_assoc,← sq_abs (basis i y B t)] using
    (show |basis i y B s| ^ 2 * |basis i y B t|^2 ≤ energy i y B (join s t) from
      le_trans (le_of_eq (by ring)) he)

end Prism.Strata.Walsh
