module

public import Lemmata.RiemannianOptimism.Proof.Composite

@[expose] public section

/-!
# Finite stopping for the composite updates

The adaptive tests observe a candidate played point after each composite step. Bounds in
terms of the gradient at the starting point give finite sufficient budgets for these tests.
They do not require a global gradient bound or the distance to the saddle point.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

private theorem riod_threshold_le {η L κ D G H : ℝ} (hη : 0 < η) (hL : 0 < L) (hκ : κ ≤ 0)
    (hG : 0 ≤ G) (hGH : G ≤ H) (t : ℕ) :
    riodCompositeThreshold η L κ D G t ≤ riodCompositeThreshold η L κ D H t := by
  unfold riodCompositeThreshold
  have hm : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * η ^ 2 * L ^ 2 + 2 * η ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk : 0 ≤ -κ := neg_nonneg.mpr hκ
  apply Real.log_le_log (by positivity)
  gcongr

/-- A bound at the starting point suffices for the stopping test of RIOD. -/
theorem riod_composite_stopping_aux : RIODCompositeStopping := by
  intro M _ T _ _ _ X gh η L κ D x z t hη hL hκ hx hD hlip hrun
  dsimp only
  let θ : ℝ := min (1 / (4 * L * η)) (1 / 2)
  let B := riodCompositeThreshold η L κ D (‖gh x‖ + L * D) t
  have hθ : 0 < θ := by dsimp [θ]; positivity
  constructor
  · obtain ⟨τ, hτ⟩ := exists_nat_ge (B / θ)
    refine ⟨τ, ?_⟩
    change B ≤ θ * (τ : ℝ)
    rw [mul_comm θ]
    exact (div_le_iff₀ hθ).mp hτ
  · intro τ hτ
    have hb := norm_grad_le_of_lipschitz hlip hx (hrun.mem hx (τ + 1))
    have hb' : ‖gh (z (τ + 1))‖ ≤ ‖gh x‖ + L * D := by
      linarith [mul_le_mul_of_nonneg_left (hD _ (hrun.mem hx (τ + 1))) hL.le]
    exact (riod_threshold_le hη hL hκ (norm_nonneg _) hb' t).trans hτ

/-- The length of a proximal step is at most `η ‖gh x‖`. Quadratic growth of the proximal
problem gives `d(x,q)² / η ≤ h(x) - h(q)`, and convexity bounds the right side. -/
private theorem dist_le_prox_of_grad {κ η : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) (hη : 0 < η) {h : M → ℝ} {gh : ∀ x, T x}
    (hc : GConvexOn X h gh) {x q : M} (hx : x ∈ X) (hq : IsProximalPoint X h η x q) :
    dist x q ≤ η * ‖gh x‖ := by
  have H := prox_stronglyGeodesicallyConvexOn hLow hκ (hc.geodesicallyConvexOn hX) hη x
  have h1 := H.add_le_of_isMinOn hX hq.1 hq.2 hx
  rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero, dist_comm q x] at h1
  have h2 := hc x hx q hq.1
  have h3 := real_inner_le_norm (-gh x) (logMap x q)
  rw [inner_neg_left, norm_neg, norm_logMap] at h3
  have hd : dist x q ^ 2 / η ≤ ‖gh x‖ * dist x q := by
    have he : dist x q ^ 2 / (2 * η) + (1 / η) / 2 * dist x q ^ 2 = dist x q ^ 2 / η := by
      field_simp
      ring
    linarith [h1, h2, h3, he]
  rw [div_le_iff₀ hη] at hd
  by_contra! hgt
  have hp := mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt (by positivity) hgt)
  nlinarith only [hd, hp]

private theorem composite_candidate_bounds {κ L : ℝ} (hLow : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) (hL : 0 < L) {h : M → ℝ} {gh : ∀ x, T x}
    (hc : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L) {x q : M} (hx : x ∈ X)
    (hq : IsProximalPoint X h (1 / (4 * L)) x q) {z : ℕ → M}
    (hrun : IsCompositeProxRun X gh L (1 / (4 * L)) x z) (s : ℕ) :
    ‖gh (z s)‖ ≤ 3 / 2 * ‖gh x‖ ∧ dist x (z s) ≤ ‖gh x‖ / (2 * L) := by
  have hη : (0 : ℝ) < 1 / (4 * L) := by positivity
  have hηL : L * (1 / (4 * L)) = 1 / 4 := by field_simp
  have h1 := composite_prox_dist_le hLow hκ hX hη hc
    (hlip.gSmoothOn (gConvexOn_iff.mp hc) hX) hL.le hx hq hrun s
  rw [hηL] at h1
  have hpow : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : dist (z s) q ≤ dist x q := by
    have hsq := h1.trans (mul_le_of_le_one_left (sq_nonneg _) hpow)
    exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hsq
  have h3 : dist x (z s) ≤ ‖gh x‖ / (2 * L) := by
    have hd := dist_le_prox_of_grad hLow hκ hX hη hc hx hq
    have h4 := dist_triangle x q (z s)
    rw [dist_comm q (z s)] at h4
    have he : 2 * ((1 / (4 * L)) * ‖gh x‖) = ‖gh x‖ / (2 * L) := by
      field_simp
      ring
    linarith
  refine ⟨?_, h3⟩
  have h4 := norm_grad_le_of_lipschitz hlip hx (hrun.mem hx s)
  rw [dist_comm (z s) x] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hL.le
  have he : L * (‖gh x‖ / (2 * L)) = ‖gh x‖ / 2 := by field_simp
  linarith

/-- In RIODA both tests have finite sufficient budgets, computed using only the two partial
gradients at the secondary points. -/
theorem rioda_composite_stopping_aux : RIODACompositeStopping := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hLM hLN hkmin hkmax X Y f gx gy L E Δ c x y qx qy
    za zb hX hY hL hE hΔ hc hx hy hf hlip hqx hqy hza hzb
  dsimp only
  let G₀ := max ‖gx x y‖ ‖gy x y‖
  let B := riodaCompositeThreshold L κmin (3 / 2 * G₀) E Δ
  let B' := riodaUnconstrainedCompositeThreshold κmin (G₀ / (2 * L)) c
  have hκ : 0 ≤ -κmin := neg_nonneg.mpr hkmin
  have hcx := gConvexOn_iff.mpr (hf.1 y hy)
  have hcy := gConvexOn_iff.mpr (hf.2 x hx)
  have bx s := composite_candidate_bounds hLM hkmax hX hL hcx (hlip.1 y hy) hx hqx hza s
  have by' s := composite_candidate_bounds hLN hkmax hY hL hcy (lipschitzGrad_neg (hlip.2.1 x hx))
    hy hqy hzb s
  have hxG : ‖gx x y‖ ≤ G₀ := le_max_left _ _
  have hyG : ‖gy x y‖ ≤ G₀ := le_max_right _ _
  have bg (s : ℕ) : max ‖gx (za s) y‖ ‖gy x (zb s)‖ ≤ 3 / 2 * G₀ := by
    have hby := (by' s).1
    simp only [norm_neg] at hby
    exact max_le ((bx s).1.trans (mul_le_mul_of_nonneg_left hxG (by norm_num)))
      (hby.trans (mul_le_mul_of_nonneg_left hyG (by norm_num)))
  have bd (s : ℕ) : max (dist x (za s)) (dist y (zb s)) ≤ G₀ / (2 * L) := by
    have hby : dist y (zb s) ≤ ‖gy x y‖ / (2 * L) := by simpa only [norm_neg] using (by' s).2
    exact max_le ((bx s).2.trans (div_le_div_of_nonneg_right hxG (by positivity)))
      (hby.trans (div_le_div_of_nonneg_right hyG (by positivity)))
  obtain ⟨τ, hτ⟩ := pow_unbounded_of_one_lt (max B B') (by norm_num : (1 : ℝ) < 4)
  refine ⟨⟨τ, hτ.le⟩, ?_, ?_⟩
  · intro τ hτ
    apply le_trans _ hτ
    unfold riodaCompositeThreshold
    have hbg := bg (τ + 1)
    gcongr
  · intro τ hτ
    apply le_trans _ hτ
    unfold riodaUnconstrainedCompositeThreshold
    have hbd := bd (τ + 1)
    have hc0 : 0 ≤ c := le_trans zero_le_one hc
    gcongr

end Lemmata.RiemannianOptimism
