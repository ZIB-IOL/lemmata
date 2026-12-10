module

public import Lemmata.RiemannianAcceleration.Proof.Proximal
public import Lemmata.RiemannianAcceleration.Proof.Geometry
public import Lemmata.RiemannianAcceleration.Proof.Weights

@[expose] public section

/-!
# The Lyapunov inequality and the accelerated rate

The weighted inexact error is paid by `Δ` times the carried energy, not the energy after the
mirror step. Keep the factor `1 - Δ` on the entire objective difference. It multiplies the
combined coefficient `1 + Δ` of the carried energy to `1 - Δ²`, which is at most one.
-/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

private theorem lyapunov_assembly {A η Δ Gp G eCarry eMirror ePrev eNext : ℝ}
    (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hGp : 0 ≤ Gp) (he : 0 ≤ eCarry)
    (hobj : A * (G - Gp) + η * G ≤ eCarry - eMirror + Δ * eCarry)
    (hgeom : eCarry - (1 - Δ) * eMirror ≤ ePrev - (1 - Δ) * eNext) :
    (1 - Δ) * ((A + η) * G + eNext) ≤ A * Gp + ePrev := by
  have h := mul_le_mul_of_nonneg_left hobj (sub_nonneg.mpr hΔ1)
  nlinarith only [h, hgeom, mul_nonneg (sq_nonneg Δ) he, mul_nonneg (mul_nonneg hΔ hA) hGp]

/-- The potential comparison for a step with general admissible weights and tolerance. -/
theorem riemacon_step_aux {κmin κmax D γ ξ A a Δ : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) (hγ : 0 < γ) (hA : 0 < A) (ha : 0 < a)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hr : ξ * γ / a ≤ 5 / 6)
    (hWlower : 3 * γ / 4 * (ξ * A + ξ * a) ≤ a ^ 2)
    (hWupper : a ^ 2 ≤ 8 * γ / 9 * (ξ * A + a)) {X : Set M} (hX : GConvexSet X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0)
    {yp x y q p : M} (hyp : yp ∈ X) (hp : p ∈ X) (hmin : ∀ u ∈ X, f p ≤ f u)
    {z : T yp} {z' : T y} (hstep : IsRiemaconStep X f γ D ξ A a Δ yp x y q z z') :
    (1 - Δ) * ((A + a / ξ) * (f y - f p) + dualEnergy ξ z' (logMap y p)) ≤
      A * (f yp - f p) + dualEnergy ξ z (logMap yp p) := by
  have hξ1 := (riemacon_penalty_bounds κmin hD).1.trans hξ
  have hξ0 := zero_lt_one.trans_le hξ1
  let c := moveDual yp x (radialClip D z)
  let u := proxDirection γ x y
  let m := c - (a / ξ) • u
  obtain ⟨hcoup, hprox, hupdate⟩ := hstep
  have hc : A • logMap x yp + a • c = 0 := riemacon_coupling_identity (add_pos hA ha) hcoup
  have hprev := mul_le_mul_of_nonneg_left (riemacon_prox_model hU hLower hκ hX hf hγ
    (y := y) hprox.1 hyp) hA.le
  have hcmp := mul_le_mul_of_nonneg_left (riemacon_prox_model hU hLower hκ hX hf hγ
    (y := y) hprox.1 hp) (div_nonneg ha.le hξ0.le)
  have herr := riemacon_weighted_error hU hLower hκ hX hf hγ hξ1 hΔ hΔ1 hA.le ha.le hWupper
    (p := p) hprox hc
  have hmirror := riemacon_mirror_assembly hξ0 hWupper (v := u) (p := logMap x p) hc
  have hu : ‖u‖ ^ 2 = γ⁻¹ ^ 2 * dist y x ^ 2 := by
    change ‖proxDirection γ x y‖ ^ 2 = _
    rw [proxDirection, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_logMap, dist_comm x y]
  have hreal : A * (dist y x ^ 2 / (2 * γ)) + (a / ξ) * (dist y x ^ 2 / (2 * γ)) -
      (A + a / ξ) * dist y x ^ 2 / (18 * γ) = 4 * γ / 9 * (A + a / ξ) * ‖u‖ ^ 2 := by
    rw [hu]
    field_simp
    ring
  have hobj : A * ((f y - f p) - (f yp - f p)) + (a / ξ) * (f y - f p) ≤
      dualEnergy ξ c (logMap x p) - dualEnergy ξ m (logMap x p) + Δ * dualEnergy ξ c (logMap x p) := by
    change -A * ⟪u, logMap x yp⟫ - (a / ξ) * ⟪u, logMap x p⟫ -
      4 * γ / 9 * (A + a / ξ) * ‖u‖ ^ 2 ≤
      dualEnergy ξ c (logMap x p) - dualEnergy ξ m (logMap x p) at hmirror
    nlinarith only [hprev, hcmp, herr, hmirror, hreal]
  have hgeom := riemacon_transport_energy hU hLower hH hκ hD hξ hγ hA ha hr hWlower
    (s := 1 - Δ) ⟨sub_nonneg.mpr hΔ1, sub_le_self _ hΔ.le⟩ hcoup (hdiam yp hyp p hp)
    (hdiam y hprox.2.1 p hp)
  change dualEnergy ξ c (logMap x p) - (1 - Δ) * dualEnergy ξ m (logMap x p) ≤
    dualEnergy ξ z (logMap yp p) - (1 - Δ) * dualEnergy ξ (moveDual x y m) (logMap y p) at hgeom
  have hz : z' = moveDual x y m := hupdate
  rw [← hz] at hgeom
  exact lyapunov_assembly hA.le hΔ.le hΔ1 (sub_nonneg.mpr (hmin yp hyp))
    (dualEnergy_nonneg hξ1 c (logMap x p)) hobj hgeom

/-- Every proximal output is feasible. -/
theorem IsRiemaconRun.mem {X : Set M} {f : M → ℝ} {γ D ξ : ℝ} {x q y : ℕ → M}
    {z : ∀ k, T (y k)} (h : IsRiemaconRun X f γ D ξ x q y z) (n : ℕ) : y n ∈ X := by
  obtain ⟨_, hinit, _, hsteps⟩ := h
  cases n with
  | zero => exact hinit.2.1
  | succ n => exact (hsteps n).2.1.2.1

/-- **Proposition 3.** A round increases the potential by at most the prescribed factor. -/
theorem riemacon_lyapunov_aux {κmin κmax γ D ξ : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) {X : Set M} (hX : GConvexSet X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0)
    {p : M} (hp : p ∈ X) (hmin : ∀ u ∈ X, f p ≤ f u) {x q y : ℕ → M} {z : ∀ k, T (y k)}
    (hrun : IsRiemaconRun X f γ D ξ x q y z) (n : ℕ) :
    (1 - riemaconDelta (n + 1)) * riemaconPotential f γ ξ (n + 1) p (y (n + 1)) (z (n + 1)) ≤
      riemaconPotential f γ ξ n p (y n) (z n) := by
  have hξ0 := zero_lt_one.trans_le ((riemacon_penalty_bounds κmin hD).1.trans hξ)
  have hw := riemacon_weights (γ := γ) hξ0 n
  have h := riemacon_step_aux hU hLower hH hκ hD hξ hγ (riemaconMass_pos hγ hξ0 n)
    (riemaconWeight_pos hγ hξ0 (n + 1)) (riemaconDelta_pos (n + 1)) (riemaconDelta_le_one (n + 1))
    ((riemaconRatio_le hγ hξ0 (n + 1)).trans (by norm_num)) hw.1 hw.2 hX hdiam hf (hrun.mem n)
    hp hmin (hrun.2.2.2 n)
  simpa only [riemaconPotential, riemaconMass_succ hξ0.ne' n] using h

/-- **Theorem 4, convex case.** Riemacon attains a quadratic rate, with explicit constant. -/
theorem riemacon_rate_aux {κmin κmax γ D ξ : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) {X : Set M} (hX : GConvexSet X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0)
    {p : M} (hp : p ∈ X) (hmin : ∀ u ∈ X, f p ≤ f u) {x q y : ℕ → M} {z : ∀ k, T (y k)}
    (hrun : IsRiemaconRun X f γ D ξ x q y z) {n : ℕ} (hn : 0 < n) :
    f (y n) - f p ≤ 1040 * ξ ^ 2 * dist (x 0) p ^ 2 / (γ * (n : ℝ) ^ 2) := by
  have hξ1 := (riemacon_penalty_bounds κmin hD).1.trans hξ
  let P := fun t => riemaconPotential f γ ξ t p (y t) (z t)
  have h0 : P 0 ≤ 104 * ξ * dist (x 0) p ^ 2 := by
    have hi := hrun.2.1
    have hb := riemacon_initial_prox hU hLower hκ hX hf hγ hi.1 hp hmin (hrun.mem 0)
      (by simpa [proxValue, riemaconDelta] using hi.2.2)
    simp only [P, riemaconPotential, hrun.2.2.1, dualEnergy, zero_sub, norm_neg,
      norm_logMap, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
    exact riemacon_initial_potential hγ hξ1 hb.1 hb.2
  have hP (k : ℕ) : (1 - 1 / ((k : ℝ) + 2) ^ 2) * P (k + 1) ≤ P k := by
    have h := riemacon_lyapunov_aux hU hLower hH hκ hγ hD hξ hX hdiam hf hp hmin hrun k
    have he : riemaconDelta (k + 1) = 1 / ((k : ℝ) + 2) ^ 2 := by
      simp only [riemaconDelta, Nat.cast_add, Nat.cast_one]
      ring
    rwa [he] at h
  exact riemacon_rate_of_potential hγ (zero_lt_one.trans_le hξ1) h0 hP
    (fun k => le_add_of_nonneg_right (dualEnergy_nonneg hξ1 (z k) (logMap (y k) p))) hn

/-- **Theorem 4, strongly convex case.** Each restart block quarters the squared distance to
the minimizer and reduces the objective gap by the corresponding accuracy budget. -/
theorem riemacon_restart_aux {κmin κmax γ D ξ μ : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hμ : 0 < μ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) {X : Set M}
    (hX : GConvexSet X) (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) {f : M → ℝ}
    (hf : StronglyGeodesicallyConvexOn X f μ) {p : M} (hp : p ∈ X) (hmin : ∀ u ∈ X, f p ≤ f u)
    {m : ℕ} (hm : 0 < m) (hbudget : 8320 * ξ ^ 2 ≤ γ * μ * (m : ℝ) ^ 2)
    {x q y : ℕ → ℕ → M} {z : ∀ j k, T (y j k)}
    (hrun : IsRiemaconRestartRun X f γ D ξ m x q y z) (j : ℕ) :
    dist (x j 0) p ^ 2 ≤ (1 / 4) ^ j * dist (x 0 0) p ^ 2 ∧
      f (y j m) - f p ≤ (μ / 8) * (1 / 4) ^ j * dist (x 0 0) p ^ 2 := by
  have hf0 : StronglyGeodesicallyConvexOn X f 0 := by
    simpa only [StronglyGeodesicallyConvexOn, GeodesicallyConvexOn, zero_div, zero_mul, sub_zero]
      using hf.geodesicallyConvexOn hμ.le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcoef : 1040 * ξ ^ 2 / (γ * (m : ℝ) ^ 2) ≤ μ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hbudget]
  have hgap (j : ℕ) : f (y j m) - f p ≤ (μ / 8) * dist (x j 0) p ^ 2 := calc
    _ ≤ 1040 * ξ ^ 2 * dist (x j 0) p ^ 2 / (γ * (m : ℝ) ^ 2) :=
      riemacon_rate_aux hU hLower hH hκ hγ hD hξ hX hdiam hf0 hp hmin (hrun.1 j) hm
    _ = (1040 * ξ ^ 2 / (γ * (m : ℝ) ^ 2)) * dist (x j 0) p ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hnext (j : ℕ) : dist (x (j + 1) 0) p ^ 2 ≤ (1 / 4) * dist (x j 0) p ^ 2 := by
    rw [hrun.2 j]
    have hg := hf.add_le_of_isMinOn hX hp hmin ((hrun.1 j).mem m)
    rw [dist_comm p (y j m)] at hg
    apply le_of_mul_le_mul_left _ (show 0 < μ / 2 by positivity)
    nlinarith only [hg, hgap j]
  have hdist (j : ℕ) : dist (x j 0) p ^ 2 ≤ (1 / 4) ^ j * dist (x 0 0) p ^ 2 := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (1 / 4 : ℝ) k, mul_assoc]
      exact (hnext k).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  exact ⟨hdist j, (hgap j).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdist j) (by positivity))⟩

end Lemmata.RiemannianAcceleration
