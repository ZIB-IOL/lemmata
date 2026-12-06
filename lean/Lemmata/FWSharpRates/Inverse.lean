module

public import Lemmata.FWCurvatureLB.Main
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe Set

/-- Inward normal at a prescribed point of the power sphere. -/
noncomputable def inward {d : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => -(Real.sign (v i) * |v i|^(p-1)))

/-- A boundary atom is the unique oracle response to its inward normal. -/
theorem inverse_atom {d : ℕ} {p : ℝ} (hp : 1 < p)
    (v : EuclideanSpace ℝ (Fin d)) (mass : ∑ i, |v i|^p = 1) :
    lmoVertex p (inward p v) = v ∧ v ∈ lpBall p d ∧
    (∀ w ∈ lpBall p d, inner ℝ (inward p v) v ≤ inner ℝ (inward p v) w) := by
  let g := inward p v
  have gi (i : Fin d) : g i = -(Real.sign (v i) * |v i|^(p-1)) := rfl
  have hpq : (p-1)*conj p = p := (holder_conj hp).sub_one_mul_conj
  have weight (i : Fin d) : |g i|^conj p = |v i|^p := by
    rw [gi,abs_neg,abs_sign_mul_rpow _ _ (by linarith),← Real.rpow_mul (abs_nonneg _),hpq]
  have unit : ∑ i, |g i|^conj p = 1 := by simpa only [weight] using mass
  have nz : g ≠ 0 := by
    intro eqz
    have hq : conj p ≠ 0 := ne_of_gt (lt_trans zero_lt_one (conj_gt_one hp))
    simp [eqz, Real.zero_rpow hq] at unit
  have prod (i : Fin d) : g i * v i = -(|v i|^p) := by
    rw [gi]
    calc
      _ = -((Real.sign (v i)*v i)*|v i|^(p-1)) := by ring
      _ = _ := by rw [sign_mul_self_eq_abs, abs_mul_rpow_sub_one _ _ hp]
  have attained : inner ℝ g v = -1 := by
    rw [inner_eq_sum]
    simp only [prod, Finset.sum_neg_distrib, mass]
  obtain ⟨_,opt,least,unique⟩ := lmo_closed_form d p hp g nz
  rw [unit,Real.one_rpow] at opt
  have mem : v ∈ lpBall p d := mass.le
  have id := unique v mem (le_of_eq (attained.trans opt.symm))
  refine ⟨id.symm,mem,?_⟩
  rw [← id] at least
  exact least

/-- The interpolation construction can prescribe gradients by positive normal scaling.
The hypotheses express its derivative knots and affine coordinate update. This theorem
deduces the oracle inequalities and upstream Frank--Wolfe run predicate. -/
theorem inverse_prescribed_run {d : ℕ} {p : ℝ} (hp : 1 < p)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin d))
    (γ scale : ℕ → ℝ) (init : x 0 ∈ lpBall p d)
    (mass : ∀ t, ∑ i, |v t i|^p = 1) (hscale : ∀ t, 0 < scale t)
    (knots : ∀ t w, fderiv ℝ f (x t) w = scale t * inner ℝ (inward p (v t)) w)
    (step : ∀ t, γ t ∈ Icc (0:ℝ) 1)
    (update : ∀ t, x (t+1) = x t + γ t • (v t - x t)) :
    IsFWRun (lpBall p d) (fderiv ℝ f) x v γ := by
  refine ⟨init, fun t => ?_⟩
  obtain ⟨_,hv,hmin⟩ := inverse_atom hp (v t) (mass t)
  refine ⟨hv, fun w hw => ?_, step t, update t⟩
  rw [knots,knots]
  exact mul_le_mul_of_nonneg_left (hmin w hw) (hscale t).le

end Lemmata.FWSharpRates
