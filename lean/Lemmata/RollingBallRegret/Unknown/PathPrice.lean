module

public import Lemmata.RollingBallRegret.Unknown.Decay
public import Lemmata.RollingBallRegret.Unknown.ReplyBound
public import Mathlib.Tactic

/-! Payment by the paths' tag coefficients and summation over windows.
The input to the scalar argument is the motion bound after pairing with
each nonnegative window vector. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Windows
open Real Finset
open scoped RealInnerProductSpace
variable {ι : Type} {h k J ω δ σ : ℝ}

noncomputable def tagProduct (ω J k H Δ : ℝ) :=
  √(ω / k) * √(J / k * ψ (k * H)) * √(Δ / (J * H))

theorem tagProduct_eq (hω : 0 ≤ ω) (hj : 0 < J) (hk : 0 < k) (hh : 0 < h) :
    tagProduct ω J k h δ = γ ω (k * h) * √(δ / k) := by
  have := ψ_pos (mul_pos hk hh)
  unfold tagProduct γ
  rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- The nonnegative increments can be indexed by any path suffix.
Their sum in the application telescopes to h minus the old height. -/
theorem path_payment (s : Finset ι) (H Δ : ι → ℝ)
    (hω : 0 ≤ ω) (hj : 0 < J) (hk : 0 < k)
    (hh : ∀ i ∈ s, 0 < H i ∧ H i ≤ h) (hd : ∀ i ∈ s, 0 ≤ Δ i) :
    γ ω (k * h) * √((∑ i ∈ s, Δ i) / k) ≤ ∑ i ∈ s, tagProduct ω J k (H i) (Δ i) := by
  have hs : √((∑ i ∈ s, Δ i) / k) ≤ ∑ i ∈ s, √(Δ i / k) := by
    refine sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => sqrt_nonneg _, ?_⟩
    rw [sum_div]
    refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg (s := s)
      (f := fun i => √(Δ i / k)) (fun _ _ => sqrt_nonneg _))
    exact sum_le_sum fun i hi => (sq_sqrt (div_nonneg (hd i hi) hk.le)).ge
  apply (mul_le_mul_of_nonneg_left hs (by unfold γ; positivity : 0 ≤ γ ω (k * h))).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [tagProduct_eq hω hj hk (hh i hi).1]
  exact mul_le_mul_of_nonneg_right
    (gamma_anti hω (mul_pos hk (hh i hi).1) (mul_le_mul_of_nonneg_left (hh i hi).2 hk.le))
    (sqrt_nonneg _)

theorem one_window {q : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (hk : 0 < k)
    (hh : 0 < h) (hd : δ ≤ h)
    (motion : q ≤ (6 - γ ω (k * h)) * √(δ / k) + σ / 8) :
    ω * q ≤ 32 * h * ψ (k * h) + σ / 8 * ω := by
  have hb := mul_le_mul_of_nonneg_left motion hω.1
  have hp := ψ_pos (mul_pos hk hh)
  have he : √(k * h) * √(h / k) = h := by
    rw [← sqrt_mul (by positivity), show k * h * (h / k) = h ^ 2 by field_simp, sqrt_sq hh.le]
  have hw := (mul_le_mul_of_nonneg_right (remainder hω (mul_pos hk hh))
    (sqrt_nonneg (δ / k))).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right hd hk.le))
      (by positivity))
  linarith only [hb, hw, congrArg (· * ψ (k * h)) he]

theorem paid_motion {q : ℝ} (s : Finset ι) (H Δ : ι → ℝ)
    (hω : ω ∈ Set.Icc (0 : ℝ) 1) (hj : 0 < J) (hk : 0 < k) (hh : 0 < h)
    (hp : ∀ i ∈ s, 0 < H i ∧ H i ≤ h) (hd : ∀ i ∈ s, 0 ≤ Δ i)
    (hs : ∑ i ∈ s, Δ i ≤ h)
    (motion : q ≤ 4 * √(2 * (∑ i ∈ s, Δ i) / k) -
      (∑ i ∈ s, tagProduct ω J k (H i) (Δ i)) + σ / 8) :
    ω * q ≤ 32 * h * ψ (k * h) + σ / 8 * ω := by
  apply one_window hω hk hh hs
  rw [mul_div_assoc, sqrt_mul (by norm_num)] at motion
  have h2 : √2 ≤ 3 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [motion, path_payment s H Δ hω.1 hj hk hp hd,
    mul_le_mul_of_nonneg_right h2 (sqrt_nonneg ((∑ i ∈ s, Δ i) / k))]

/-- Passing from one window to the aggregate costs at most 352h. -/
theorem aggregate (s : Finset ℕ) (w q : ℕ → ℝ) (hh : 0 < h)
    (paid : ∀ i ∈ s, w i * q i ≤ 32 * h * ψ (2 ^ i * h) + σ / 8 * w i) :
    ∑ i ∈ s, w i * q i ≤ 352 * h + σ / 8 * ∑ i ∈ s, w i := by
  apply (sum_le_sum paid).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (dyadic_sum s hh) hh.le]

/-- The per-window estimates bound precisely the normal used in the loss
inequality, allowing a different tag vector at every level. -/
theorem transverse {n : ℕ} [Fintype ι] {F : WindowLoss n ι} (p : F.Prices)
    (level : ι → ℕ) (inj : Function.Injective level) (W : ι → Space n)
    (sum : p.W = ∑ i, p.ω i • W i) (y : Space n) (hh : 0 < h)
    (paid : ∀ i, p.ω i * ⟪F.S i + W i, y⟫ ≤
      32 * h * ψ (2 ^ level i * h) + F.σ / 8 * p.ω i) :
    ⟪p.R, y⟫ ≤ 352 * h + F.σ / 8 * p.mass := by
  have he : p.R = ∑ i, p.ω i • (F.S i + W i) := by
    simp only [WindowLoss.Prices.R, sum, smul_add, sum_add_distrib]
  rw [he, sum_inner]
  simp only [real_inner_smul_left]
  refine (sum_le_sum (fun i _ => paid i)).trans ?_
  have hψ := dyadic_sum (univ.image level) hh
  rw [sum_image inj.injOn] at hψ
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, WindowLoss.Prices.mass]
  linarith only [mul_le_mul_of_nonneg_left hψ hh.le]

end Lemmata.RollingBallRegret.Unknown.Windows
