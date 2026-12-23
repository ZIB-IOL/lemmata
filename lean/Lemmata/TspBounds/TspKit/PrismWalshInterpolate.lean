module

public import Lemmata.TspBounds.TspKit.PrismWalshCorners
public import Lemmata.TspBounds.TspKit.PrismWalshFactors

@[expose] public section

namespace Lemmata.TspBounds

/-! A positive mixture of the Boolean corners simultaneously interpolates
the Fourier values and their nonconstant denominators. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def factor (y : ℝ) := 1+0.13*Warp.X y
def U (y : ℝ) := Z y / factor y
def normal (i : Fin 6) (y : Core ℝ) := ∏ j, if i = j then 1 else factor (y j)
def mono (i : Fin 6) (y : Core ℝ) (s : Signs) :=
  ∏ j, if i = j then 1 else pick (U (y j)) (cross j s)
def mid (i : Fin 6) (s : Signs) (y : Core ℝ) :=
  Function.update y i (if cross i s then 0 else 1)
def tilt (i : Fin 6) (s : Signs) (y : Core ℝ) (j : Fin 6) (b : Bool) : ℝ :=
  if i = j ∨ cross j s then (if b then 0 else 1)
  else (if b then Warp.X (y j) else 1-Warp.X (y j))/factor (y j)
def wt (i : Fin 6) (s : Signs) (y : Core ℝ) (h : Word) :=
  ∏ j, tilt i s y j (h j)
def slot (i : Fin 6) (s : Signs) (j : Fin 6) (b : Bool) :=
  if cross j s then false else if i = j then true else b
def charge (i : Fin 6) (s : Signs) (j : Fin 6) (b : Bool) : ℝ :=
  if j = i then 1 else if slot i s j b then 1.13 else 1
def turn (i : Fin 6) (s : Signs) (q : Word) (j : Fin 6) (b : Bool) : ℝ :=
  if !(q j) || slot i s j b then 1 else 0

variable {y : Core ℝ} (hy : ∀ j, allowed (y j))
include hy

lemma factor_ge (j) : 1 ≤ factor (y j) := by
  unfold factor
  linarith only [(Warp.X_range (hy j)).1]
lemma normal_ge (i) : 1 ≤ normal i y :=
  one_le_prod₀ (fun j _ => by split;exact le_rfl;exact factor_ge hy j)
lemma wt_nn (i s h) : 0 ≤ wt i s y h := by
  refine prod_nonneg fun j _ => ?_
  unfold tilt
  split
  · split <;> norm_num
  apply div_nonneg _ (le_trans zero_le_one (factor_ge hy j))
  split
  · exact (Warp.X_range (hy j)).1
  exact sub_nonneg.mpr (Warp.X_range (hy j)).2

lemma charge_eq (i s j) : ∑ b, tilt i s y j b * charge i s j b = 1 := by
  have hn := show 0 < factor (y j) from lt_of_lt_of_le zero_lt_one (factor_ge hy j)
  by_cases h : i = j
  · subst j;simp [tilt,charge]
  cases hx : cross j s
  · simp [tilt,h,charge,slot,hx,Ne.symm h]
    field_simp
    unfold factor
    ring
  simp [tilt,h,charge,slot,hx,Ne.symm h]

lemma wt_mass (i s) : ∑ h, wt i s y h * mass i (corner i s h) = 1 := by
  have hm (h : Word) : mass i (corner i s h) = ∏ j, charge i s j (h j) := by
    have hc (j) : (denomAt i (corner i s h) j:ℝ) = 100 * charge i s j (h j) := by
      unfold denomAt charge corner slot
      split_ifs <;> norm_num
    unfold mass denominator
    push_cast
    simp only [hc,Tensor.prod6]
    ring
  simp only [hm,wt,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => tilt i s y j b * charge i s j b)]
  simp only [charge_eq hy,prod_const_one]

lemma turn_eq (i s q j) :
    side (mid i s y j) (cross j s) (q j) =
    (if i = j then 1 else factor (y j)) *
    (if i = j then 1 else pick (U (y j)) (cross j s)) *
    ∑ b, tilt i s y j b * turn i s q j b := by
  by_cases h : i = j
  · subst j
    cases hx : cross i s <;> cases hq : q i <;>
      norm_num [mid,side,tilt,turn,slot,hx,hq,pick,Z,Warp.X,TspKit.LogChord.inside]
  have hn := show 0 < factor (y j) from lt_of_lt_of_le zero_lt_one (factor_ge hy j)
  cases hx : cross j s <;> cases hq : q j <;>
    simp [mid,side,tilt,turn,slot,hx,hq,pick,U,h,Ne.symm h] <;> field_simp
  ring



omit hy in
lemma turn_prod (i s q h) :
    ∏ j, turn i s q j (h j) = if below q (corner i s h) then 1 else 0 := by
  have he (a b : Bool) : (if a then 1 else 0:ℝ) * (if b then 1 else 0) =
      if a && b then 1 else 0 := by cases a <;> cases b <;> norm_num
  rw [Tensor.prod6]
  simp only [turn,he]
  rfl

lemma core_mid (i s q) :
    core (mid i s y) s q = normal i y * mono i y s *
      ∑ h : Word, wt i s y h * (if below q (corner i s h) then 1 else 0) := by
  simp only [core,turn_eq hy,prod_mul_distrib,normal,mono]
  rw [Fintype.prod_sum (fun j b => tilt i s y j b * turn i s q j b)]
  simp only [prod_mul_distrib,turn_prod,wt]

end Prism.Strata.Walsh
