module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Lemmata.PolyhedralPPAD.Coding.Uncertainty
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/Lookup.lean` (namespace `SparseCCE` renamed to `Lemmata.PolyhedralPPAD.Coding`).
The statements are unchanged. -/
/-! The line-law step of core/lookup.tex. No joint distribution of line words
is assumed. The distance hypothesis is the only use of coding theory. -/
open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Coding

variable {W A J : Type*} [Fintype W] [Fintype A] [Fintype J]

lemma prob_le_one {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (a : A) :
    p a ≤ 1 := (single_le_sum (f := p) (fun i _ => hp i) (mem_univ a)).trans hs.le

lemma unc_pos {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : 0 ≤ unc p := by
  apply sub_nonneg.mpr
  rw [← hs]
  apply sum_le_sum
  intro i _
  nlinarith [hp i, prob_le_one hp hs i]

lemma unc_close {p q : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    unc p ≤ unc q + 2 * ∑ i, |p i - q i| := by
  have h (i : A) : q i ^ 2 - p i ^ 2 ≤ 2 * |p i - q i| := by
    have h₁ := prob_le_one hp sp i
    have h₂ := prob_le_one hq sq i
    rw [sq_sub_sq, abs_sub_comm (p i)]
    rw [mul_comm (q i + p i), mul_comm 2]
    exact mul_le_mul (le_abs_self _) (by linarith) (by linarith [hp i,hq i]) (abs_nonneg _)
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum] at he
  unfold unc
  linarith

lemma mode_exists {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ a, 1 - unc p ≤ p a := by
  have ne : (univ : Finset A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    norm_num at hs
  obtain ⟨i, _, hi⟩ := exists_max_image univ p ne
  refine ⟨i, ?_⟩
  have hh (j : A) : p j ^ 2 ≤ p j * p i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (hp j)
  have h := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [← sum_mul, hs] at h
  unfold unc
  linarith

variable [DecidableEq A]

def diff {X : Type*} [DecidableEq X] (a b : X) : ℝ := if a = b then 0 else 1
def imageProb (p : W → ℝ) (f : W → A) (a : A) : ℝ :=
  ∑ w, if f w = a then p w else 0

lemma image_prob (p : W → ℝ) (f : W → A) (hs : ∑ i, p i = 1) :
    ∑ a, imageProb p f a = 1 := by
  unfold imageProb
  rw [sum_comm]
  simpa using hs

omit [Fintype A] in
lemma image_nn {p : W → ℝ} (hp : ∀ i, 0 ≤ p i) (f : W → A) (a : A) :
    0 ≤ imageProb p f a := by
  apply sum_nonneg
  intro i _
  split <;> simp [hp]

lemma image_unc (p : W → ℝ) (hs : ∑ i, p i = 1) (f : W → A) :
    unc (imageProb p f) = ∑ i, ∑ j, p i * p j * diff (f i) (f j) := by
  have row (i : W) : ∑ j, p i * p j * diff (f i) (f j) =
      p i * (1-imageProb p f (f i)) := by
    have point (j : W) : p i*p j*diff (f i) (f j) =
        p i*(p j-(if f j = f i then p j else 0)) := by
      by_cases h : f i = f j <;> simp [diff, h, Ne.symm]
    simp_rw [point, ← mul_sum, sum_sub_distrib, hs]
    rfl
  have col (a : A) : imageProb p f a ^ 2 =
      ∑ i, if f i = a then p i * imageProb p f a else 0 := by
    rw [sq]
    conv_lhs => lhs; unfold imageProb
    simp [sum_mul, ite_mul]
  have h : ∑ a, imageProb p f a ^ 2 = ∑ i, p i*imageProb p f (f i) := by
    simp_rw [col]
    rw [sum_comm]
    simp
  unfold unc
  simp_rw [row, mul_sub, mul_one, sum_sub_distrib, hs, h]

variable [DecidableEq W]

lemma unc_double (p : W → ℝ) (hs : ∑ i, p i = 1) :
    unc p = ∑ i, ∑ j, p i * p j * diff i j := by
  have e : imageProb p id = p := by ext i; simp [imageProb]
  simpa only [e,id_eq] using image_unc p hs (id : W → W)

lemma line_upper (p : W → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (f : W → A) :
    unc (imageProb p f) ≤ unc p := by
  rw [image_unc p hs, unc_double p hs]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (hp j))
  by_cases h : i = j <;> simp [diff,h]
  split <;> norm_num

lemma line_lower (p : W → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f : J → W → A) (μ : J → ℝ) (d : ℝ)
    (distance : ∀ i j, d * diff i j ≤ ∑ l, μ l * diff (f l i) (f l j)) :
    d * unc p ≤ ∑ l, μ l * unc (imageProb p (f l)) := by
  have ht (i j : W) : d*(p i*p j*diff i j) ≤
      ∑ l, μ l * (p i*p j*diff (f l i) (f l j)) := by
    have h := mul_le_mul_of_nonneg_left (distance i j) (mul_nonneg (hp i) (hp j))
    rw [mul_sum] at h
    convert h using 1
    · ring
    · apply sum_congr rfl
      intro _ _
      ring
  rw [unc_double p hs]
  simp_rw [image_unc p hs, mul_sum]
  apply le_trans (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => ht i j)))
  apply le_of_eq
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]


/-- The probability tolerance enters before taking the distance bound.
We prove the stronger error term 4δ on the d-multiplied form. -/
theorem line_step (p : W → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f : J → W → A) (μ : J → ℝ) (hμ : ∀ l, 0 ≤ μ l) (sμ : ∑ l, μ l = 1)
    (d δ : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (hδ : 0 ≤ δ)
    (distance : ∀ i j, d * diff i j ≤ ∑ l, μ l * diff (f l i) (f l j))
    (q : J → A → ℝ) (hq : ∀ l a, 0 ≤ q l a) (sq : ∀ l, ∑ a, q l a = 1)
    (tol : ∀ l, ∑ a, |q l a - imageProb p (f l) a| ≤ δ) (k : J) :
    d * unc (q k) ≤ (∑ l, μ l * unc (q l)) + 4*δ := by
  have up : unc (q k) ≤ unc p + 2*δ := by
    have h := unc_close (hq k) (image_nn hp (f k)) (sq k) (image_prob p (f k) hs)
    linarith [tol k,line_upper p hp hs (f k)]
  have row (l : J) : μ l*unc (imageProb p (f l)) ≤ μ l*(unc (q l) + 2*δ) := by
    apply mul_le_mul_of_nonneg_left _ (hμ l)
    have h := unc_close (image_nn hp (f l)) (hq l) (image_prob p (f l) hs) (sq l)
    simp_rw [abs_sub_comm (imageProb p (f l) _) (q l _)] at h
    linarith [tol l]
  have h := sum_le_sum (s := univ) (fun l _ => row l)
  simp_rw [mul_add, sum_add_distrib, ← sum_mul (a := 2*δ), sμ] at h
  have lo := line_lower p hp hs f μ d distance
  linarith [mul_le_mul_of_nonneg_left up hd, mul_le_mul_of_nonneg_right hd' hδ]

/-- At stage j, u j is the average with the first j axes varying.
The last average is the global one. -/
theorem propagate {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ e)
    (u : ℕ → ℝ) (k : ℕ)
    (hstep : ∀ j, j < k → d*u j ≤ u (j+1) + e) :
    d^k*u 0 ≤ u k + k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => hstep j (by omega))
    have mult := mul_le_mul_of_nonneg_left prev hd
    have small := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (k:ℝ)*e by positivity)
    rw [pow_succ, Nat.cast_succ]
    linarith [hstep k (by omega)]

end Lemmata.PolyhedralPPAD.Coding
