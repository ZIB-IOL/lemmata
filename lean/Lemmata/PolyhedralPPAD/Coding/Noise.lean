module

public import Lemmata.PolyhedralPPAD.Coding.Uncertainty
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Stability through averages

Manuscript: Lemma `lem:noise`.

* `noise_chain`: if `u ≤ a_j K_j u + e_j 𝟙` for stochastic `K_j` and `a_j ≥ 0`, then
  `u ≤ (∏ a_j) K_1⋯K_κ u + ∑_j e_j ∏_{l<j} a_l`. The kernels are given as a list.
* `noise_sup`: if moreover every row of `K_1⋯K_κ` is at most `Bμ`, then
  `‖u‖_∞ ≤ B (∏ a_j) E_μ u + ∑_j e_j ∏_{l<j} a_l`.
* `unc_lipschitz`: `p ↦ 1 − ∑ p(a)²` is `2`-Lipschitz in `ℓ₁` on probability vectors.
* `line_hypothesis` (second assertion): if the marginals `p̃` of a law on line words lie in a
  set `Q` with distance constant `Δ` (`thm:mfd`) and are within `ξ` of the site laws `p` in
  `ℓ₁`, then `u_i(p) ≤ a · avg u(p) + 2(1 + a)ξ` with `a = 1/Δ`.
-/

open Finset Matrix

namespace Lemmata.PolyhedralPPAD.Coding

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A stochastic matrix: nonnegative entries, rows summing to one. -/
def Stochastic (K : Matrix I I ℝ) : Prop := (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1

lemma Stochastic.mulVec_mono {K : Matrix I I ℝ} (hK : Stochastic K) {u v : I → ℝ}
    (h : ∀ i, u i ≤ v i) (i : I) : (K *ᵥ u) i ≤ (K *ᵥ v) i := by
  simp only [mulVec, dotProduct]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hK.1 i j)

lemma Stochastic.mulVec_add_const {K : Matrix I I ℝ} (hK : Stochastic K) (u : I → ℝ) (c : ℝ)
    (i : I) : (K *ᵥ fun j => u j + c) i = (K *ᵥ u) i + c := by
  simp only [mulVec, dotProduct, mul_add, sum_add_distrib, ← sum_mul, hK.2 i, one_mul]

lemma Stochastic.mulVec_smul (K : Matrix I I ℝ) (a : ℝ) (u : I → ℝ) (i : I) :
    (K *ᵥ fun j => a * u j) i = a * (K *ᵥ u) i := by
  simp only [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- `∏ a_j` along a list of `(K_j, a_j, e_j)`. -/
def chainA : List (Matrix I I ℝ × ℝ × ℝ) → ℝ
  | [] => 1
  | (_, a, _) :: rest => a * chainA rest

/-- `∑_j e_j ∏_{l<j} a_l`. -/
def chainE : List (Matrix I I ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (_, a, e) :: rest => e + a * chainE rest

/-- `K_1 ⋯ K_κ`. -/
def chainK : List (Matrix I I ℝ × ℝ × ℝ) → Matrix I I ℝ
  | [] => 1
  | (K, _, _) :: rest => K * chainK rest

/-- `lem:noise`, substitution step. -/
theorem noise_chain (Ks : List (Matrix I I ℝ × ℝ × ℝ))
    (hK : ∀ x ∈ Ks, Stochastic x.1 ∧ 0 ≤ x.2.1)
    {u : I → ℝ} (hu : ∀ x ∈ Ks, ∀ i, u i ≤ x.2.1 * (x.1 *ᵥ u) i + x.2.2) :
    ∀ i, u i ≤ chainA Ks * (chainK Ks *ᵥ u) i + chainE Ks := by
  induction Ks with
  | nil => intro i; simp [chainA, chainK, chainE]
  | cons x rest ih =>
    obtain ⟨K, a, e⟩ := x
    have hKa := hK (K, a, e) (List.mem_cons_self ..)
    have ih' := ih (fun y hy => hK y (List.mem_cons_of_mem _ hy))
      (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    intro i
    have h1 := hu (K, a, e) (List.mem_cons_self ..) i
    simp only at h1 hKa
    have h2 : (K *ᵥ u) i ≤
        (K *ᵥ fun j => chainA rest * (chainK rest *ᵥ u) j + chainE rest) i :=
      hKa.1.mulVec_mono ih' i
    rw [hKa.1.mulVec_add_const, Stochastic.mulVec_smul, mulVec_mulVec] at h2
    simp only [chainA, chainK, chainE]
    nlinarith [hKa.2]

/-- `lem:noise`, first assertion. -/
theorem noise_sup (Ks : List (Matrix I I ℝ × ℝ × ℝ))
    (hK : ∀ x ∈ Ks, Stochastic x.1 ∧ 0 ≤ x.2.1)
    {u : I → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ x ∈ Ks, ∀ i, u i ≤ x.2.1 * (x.1 *ᵥ u) i + x.2.2)
    {μ : I → ℝ} {B : ℝ} (hrow : ∀ i j, chainK Ks i j ≤ B * μ j) :
    ∀ i, u i ≤ B * chainA Ks * avg μ u + chainE Ks := by
  have hA : 0 ≤ chainA Ks := by
    clear hrow hu
    induction Ks with
    | nil => simp [chainA]
    | cons x rest ih =>
      obtain ⟨K, a, e⟩ := x
      simp only [chainA]
      exact mul_nonneg (hK _ (List.mem_cons_self ..)).2
        (ih fun y hy => hK y (List.mem_cons_of_mem _ hy))
  intro i
  have h := noise_chain Ks hK hu i
  have hr : (chainK Ks *ᵥ u) i ≤ B * avg μ u := by
    simp only [mulVec, dotProduct, avg, mul_sum]
    exact sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_right (hrow i j) (hu0 j); linarith
  nlinarith

section Lipschitz

variable {S : Type} [Fintype S]

/-- `u` is `2`-Lipschitz in `ℓ₁` on probability vectors. -/
lemma unc_lipschitz {q q' : S → ℝ} (hq : IsProb q) (hq' : IsProb q') :
    |unc q - unc q'| ≤ 2 * ∑ a, |q a - q' a| := by
  unfold unc
  have e : (1 - ∑ a, q a ^ 2) - (1 - ∑ a, q' a ^ 2) = ∑ a, (q' a - q a) * (q' a + q a) := by
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_sub_comm]
  have h1 : |q' a + q a| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hq.1 a, hq'.1 a, hq.le_one a, hq'.le_one a]
  have := abs_nonneg (q a - q' a)
  nlinarith

end Lipschitz

section Line

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- `lem:noise`, second assertion. -/
theorem line_hypothesis {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : DistConst μ Q Δ)
    {pt : Fam I S} (hpt : pt ∈ Q) {p : Fam I S} (hp : ∀ i, IsProb (p i)) {ξ : ℝ}
    (hξ : ∀ i, ∑ a, |pt i a - p i a| ≤ ξ) (i : I) :
    unc (p i) ≤ (1 / Δ) * avg μ (fun j => unc (p j)) + 2 * (1 + 1 / Δ) * ξ := by
  have hpt' := hQ.fam pt hpt
  have hmfd := (mfd_forward hQ hΔ).1 pt hpt i
  have hlip : ∀ j, |unc (pt j) - unc (p j)| ≤ 2 * ξ := fun j =>
    (unc_lipschitz (hpt' j) (hp j)).trans (by linarith [hξ j])
  have havg : avg μ (fun j => unc (pt j)) ≤ avg μ (fun j => unc (p j)) + 2 * ξ := by
    unfold avg
    have : ∑ j, μ j * unc (pt j) ≤ ∑ j, μ j * (unc (p j) + 2 * ξ) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (hlip j)).2]) (hμ j)
    simp only [mul_add, sum_add_distrib, ← sum_mul, hμ1, one_mul] at this
    linarith
  have h1 : unc (pt i) ≤ (1 / Δ) * avg μ (fun j => unc (pt j)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hΔ0]; linarith
  have h2 := (abs_le.mp (hlip i)).1
  have hΔi : 0 < 1 / Δ := by positivity
  have := mul_le_mul_of_nonneg_left havg hΔi.le
  nlinarith

end Line

end Lemmata.PolyhedralPPAD.Coding
