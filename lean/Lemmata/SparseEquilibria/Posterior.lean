module

public import Lemmata.PolyhedralPPAD.Basic.ProjectionScore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/Posterior.lean` (namespace `SparseCCE` renamed to `Lemmata.SparseEquilibria.Score`).
The statements are unchanged. -/
/-! Finite-sum proof of the posterior step in core/posterior.tex.
No conditional independence of the two random strategies is assumed. -/

open Finset
open scoped RealInnerProductSpace
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Score
open Lemmata.PolyhedralPPAD.Score

variable {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype A] [Fintype B]

/-- Equations needed at one transcript prefix. The address prefix has probability s.
The probabilities p are joint weights of the two strategies. The two posterior
equations are undivided, so no regular conditional probability is needed. -/
structure Visit (A B E : Type*) [Fintype A] [Fintype B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  p : A → B → ℝ
  a : A → ℝ
  b : B → ℝ
  s : ℝ
  nn : ∀ i j, 0 ≤ s * p i j * a i * b j
  x : A → E
  y : B → E
  xp : B → E
  yp : A → E
  meanX : ∀ j, (∑ i, (p i j * a i) • x i) = (∑ i, p i j * a i) • xp j
  meanY : ∀ i, (∑ j, (p i j * b j) • y j) = (∑ j, p i j * b j) • yp i
  u : A → E
  h : A → ℝ
  t : B → E
  g : B → ℝ
  y₀ : E
  z₀ : E
  z : A → E
  r : E
  invertible : ∀ i, ‖y₀ - yp i‖ ≤ 2 * ‖z i - z₀‖
  proj : ∀ i, ⟪x i - r, z₀ - r⟫ ≤ 0
  supportX : ∀ i, ⟪x i, u i⟫ ≤ h i
  supportR : ∀ i, ⟪r, u i⟫ ≤ h i
  supportY : ∀ j, ⟪xp j, t j⟫ ≤ g j

namespace Visit
variable (v : Visit A B E)

def wt (i : A) (j : B) : ℝ := v.s * v.p i j * v.a i * v.b j
def mass : ℝ := ∑ i, ∑ j, v.wt i j
def err (i : A) : ℝ := ‖v.z i - v.z₀‖ ^ 2
def losses (i : A) (j : B) : ℝ :=
  loss (v.x i) (v.u i) (v.h i) (v.z i) + loss (v.y j) (v.t j) (v.g j) (v.xp j)
def info : ℝ := ∑ i, ∑ j, v.wt i j * v.err i
def cost : ℝ := ∑ i, ∑ j, v.wt i j * v.losses i j
def fluct (i : A) (j : B) : E := (v.x i - v.xp j) + (v.y j - v.yp i)

lemma centered : ∑ i, ∑ j, v.wt i j • v.fluct i j = (0 : E) := by
  have hx (j : B) : ∑ i, v.wt i j • (v.x i - v.xp j) = (0 : E) := by
    have e (i : A) : v.wt i j = v.s * v.b j * (v.p i j * v.a i) := by
      unfold wt
      ring
    simp_rw [e, mul_smul (v.s * v.b j)]
    rw [← smul_sum]
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, v.meanX, sub_self, smul_zero]
  have hy (i : A) : ∑ j, v.wt i j • (v.y j - v.yp i) = (0 : E) := by
    have e (j : B) : v.wt i j = v.s * v.a i * (v.p i j * v.b j) := by
      unfold wt
      ring
    simp_rw [e, mul_smul (v.s * v.a i)]
    rw [← smul_sum]
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, v.meanY, sub_self, smul_zero]
  simp_rw [fluct, smul_add, sum_add_distrib, hy, sum_const_zero, add_zero]
  rw [sum_comm]
  simp_rw [hx, sum_const_zero]

lemma local_bound (i : A) (j : B) :
    ‖(v.y₀ - v.r) + v.fluct i j‖ ^ 2 ≤ 6 * v.losses i j + 18 * v.err i := by
  have e : v.y₀ - v.r + v.fluct i j =
      (v.y₀ - v.yp i) + (v.y j - v.xp j) + (v.x i - v.r) := by
    unfold fluct
    abel
  rw [e]
  apply le_trans (triple_bound _ _ _)
  have he := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (v.invertible i)
  have hx := loss_lower (v.supportR i) (v.proj i)
  have hc := loss_change (v.z i) v.z₀ (v.supportX i)
  have hy := loss_lower (x := v.y j) (z := v.xp j) (v.supportY j) (by simp)
  unfold losses err
  linarith [sq_nonneg ‖v.y j - v.xp j‖]

theorem energy :
    v.mass * ‖v.y₀ - v.r‖ ^ 2 ≤ 6 * v.cost + 18 * v.info := by
  let u := v.y₀ - v.r
  have hc : ∑ i, ∑ j, v.wt i j * ⟪u, v.fluct i j⟫ = 0 := by
    simp_rw [← real_inner_smul_right, ← inner_sum]
    rw [v.centered, inner_zero_right]
  have h (i : A) (j : B) :
      v.wt i j * ‖u‖ ^ 2 + 2 * (v.wt i j * ⟪u, v.fluct i j⟫) ≤
      6 * (v.wt i j * v.losses i j) + 18 * (v.wt i j * v.err i) := by
    have he := v.local_bound i j
    rw [norm_add_sq_real] at he
    have hw : 0 ≤ v.wt i j := v.nn i j
    have hu := mul_le_mul_of_nonneg_left he hw
    unfold u
    linarith [mul_nonneg hw (sq_nonneg ‖v.fluct i j‖)]
  have hs := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => h i j))
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  rw [hc, mul_zero, add_zero] at hs
  unfold info
  simp_rw [← sum_mul]
  exact hs

/-- The budget and the mass H of the visit measure force a good column prior. -/
theorem exists_good {V : Type*} [Fintype V] (f : V → Visit A B E) {C L H ρ : ℝ}
    (hρ : 0 < ρ) (hs : ∑ v, (f v).mass = H)
    (hc : ∑ v, (f v).cost ≤ C) (hi : ∑ v, (f v).info ≤ 128 * L)
    (hH : 9 * (6 * C + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ v, ‖(f v).y₀ - (f v).r‖ ≤ ρ/3 := by
  by_contra! h
  have ha (v : V) : (f v).mass * (ρ/3) ^ 2 ≤ 6 * (f v).cost + 18 * (f v).info := by
    refine le_trans ?_ (f v).energy
    apply mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (h v).le)
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => (f v).nn i j
  have hh := sum_le_sum (s := univ) (fun v _ => ha v)
  rw [← sum_mul, hs, sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  linarith

end Visit
end Lemmata.SparseEquilibria.Score
