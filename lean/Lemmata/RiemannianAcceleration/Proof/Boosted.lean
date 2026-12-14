module

public import Lemmata.RiemannianAcceleration.Defs

@[expose] public section

/-!
# Boosting the ball optimizer

Only the accuracy of the ball optimizer is used here. The proof does not assume a tangent
pullback theorem or an implementation of that optimizer.
-/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- An exact minimizer on a ball is no farther from a better point `p` than the center is.
In fact the two squared distances from the ball minimizer obey a Pythagorean inequality. -/
theorem ball_minimizer_pythagorean {κmin κmax μ r : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) (hμ : 0 < μ) {S : Set M} {f : M → ℝ}
    (hf : StronglyGeodesicallyConvexOn S f μ) {c q p : M}
    (hS : Metric.closedBall c r ⊆ S) (hp : p ∈ S) (hq : q ∈ Metric.closedBall c r)
    (hmin : ∀ y ∈ Metric.closedBall c r, f q ≤ f y) (hfp : f p ≤ f q) :
    dist q p ^ 2 + dist q c ^ 2 ≤ dist c p ^ 2 := by
  have hang : ⟪logMap q p, logMap q c⟫ ≤ 0 := by
    by_contra! hI
    let I := ⟪logMap q p, logMap q c⟫
    have hpq : 0 < dist q p := by
      apply dist_pos.mpr
      intro h
      rw [h, logMap_self, inner_zero_left] at hI
      exact (lt_irrefl _ hI)
    let C := zeta κmin (dist q c) * dist q p ^ 2
    have hC : 0 < C := mul_pos (zeta_pos κmin dist_nonneg) (pow_pos hpq _)
    let t := min (1 / 2) (I / C)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hI hC)
    have ht1 : t ≤ 1 / 2 := min_le_left _ _
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.trans (by norm_num)⟩
    have htC : t * C ≤ I := (le_div_iff₀ hC).mp (min_le_right _ _)
    have hcos := hU q (geodesic q p t) c
    rw [logMap_geodesic q p ht, real_inner_smul_left, dist_left_geodesic q p ht] at hcos
    have hd : dist (geodesic q p t) c ^ 2 ≤ dist q c ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left htC ht0.le
      change t * (t * (zeta κmin (dist q c) * dist q p ^ 2)) ≤ t * I at hm
      nlinarith only [hm, hcos, mul_nonneg ht0.le hI.le]
    have hq' := Metric.mem_closedBall.mp hq
    have hz : geodesic q p t ∈ Metric.closedBall c r := Metric.mem_closedBall.mpr
      (((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hd).trans hq')
    have h1 := hf q (hS hq) p hp t ht
    have h2 := hmin _ hz
    have h3 := mul_le_mul_of_nonneg_left hfp ht0.le
    have h4 : 0 < μ / 2 * (t * (1 - t)) * dist q p ^ 2 := by
      have ht' : 0 < 1 - t := by linarith only [ht1]
      positivity
    nlinarith only [h1, h2, h3, h4]
  have h := hLower.of_nonpos hκ q c p
  rw [real_inner_comm] at h
  linarith only [h, hang]

private theorem small_ball_subset {R D : ℝ} (hD : D ≤ 2 * R) {p c : M}
    (hc : dist c p ≤ 2 * R) : Metric.closedBall c (D / 2) ⊆ Metric.closedBall p (3 * R) := by
  intro u hu
  have h := Metric.mem_closedBall.mp hu
  apply Metric.mem_closedBall.mpr
  linarith only [dist_triangle u c p, h, hc, hD]

/-- **Proposition 11 and the outer contraction of Theorem 6.** A finite run of sufficiently
accurate ball minimizations stays within `2R` of the minimizer and contracts the objective
up to an explicit error floor. -/
theorem boosted_riemacon_aux {κmin κmax μ R D ε' : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) (hμ : 0 < μ) (hR : 0 < R) (hD0 : 0 < D)
    (hD : D ≤ 2 * R) {f : M → ℝ} {p : M}
    (hf : StronglyGeodesicallyConvexOn (Metric.closedBall p (3 * R)) f μ)
    (hp : ∀ v ∈ Metric.closedBall p (3 * R), f p ≤ f v) {N : ℕ} (hN : 0 < N)
    (hε' : 0 ≤ ε') (hbudget : ε' ≤ μ * R ^ 2 / (2 * (N : ℝ) ^ 2))
    {x q : ℕ → M} (hinit : dist (x 0) p ≤ R) (hrun : IsBallOptimizationRun f D ε' N x q) :
    ∀ n ≤ N, dist (x n) p ≤ R + (n : ℝ) * (R / N) ∧
      f (x n) - f p ≤ (1 - D / (4 * R)) ^ n * (f (x 0) - f p) + (4 * R / D) * ε' := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let θ := D / (4 * R)
  let e := (4 * R / D) * ε'
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by positivity)]
    linarith only [hD, hR]
  have hθe : (1 - θ) * e + ε' = e := by dsimp [θ, e]; field_simp; ring
  have hp0 : p ∈ Metric.closedBall p (3 * R) := Metric.mem_closedBall.mpr (by simp; positivity)
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
    exact ⟨hinit, le_add_of_nonneg_right (by positivity)⟩
  | succ k ih =>
    intro hk
    have hkN : k < N := hk
    obtain ⟨hprev, hgap⟩ := ih hkN.le
    have h2R : dist (x k) p ≤ 2 * R := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN.le) (show 0 ≤ R / (N : ℝ) by positivity)
      have he : (N : ℝ) * (R / N) = R := by field_simp
      linarith only [hprev, h, he]
    obtain ⟨hq, hy, hmin, hval⟩ := hrun k hkN
    have hsub := small_ball_subset hD h2R
    have hqnp := ball_minimizer_pythagorean hU hLower hκ hμ hf hsub hp0 hq hmin (hp _ (hsub hq))
    have hqp : dist (q k) p ≤ dist (x k) p := by
      apply (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp
      linarith only [hqnp, sq_nonneg (dist (q k) (x k))]
    have hf' : StronglyGeodesicallyConvexOn (Metric.closedBall (x k) (D / 2)) f μ :=
      fun u hu v hv t ht => hf u (hsub hu) v (hsub hv) t ht
    have hgrow := hf'.add_le_of_isMinOn (hLower.gConvexSet_closedBall hκ _ _) hq hmin hy
    have hd : dist (x (k + 1)) (q k) ≤ R / N := by
      have hs : μ / 2 * dist (q k) (x (k + 1)) ^ 2 ≤ ε' := by linarith only [hgrow, hval]
      have he : μ * R ^ 2 / (2 * (N : ℝ) ^ 2) = μ / 2 * (R / N) ^ 2 := by field_simp
      rw [he] at hbudget
      have hs' := le_of_mul_le_mul_left (hs.trans hbudget) (show 0 < μ / 2 by positivity)
      rw [dist_comm (q k) (x (k + 1))] at hs'
      exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp hs'
    constructor
    · have htri := dist_triangle (x (k + 1)) (q k) p
      push_cast
      linarith only [htri, hd, hqp, hprev]
    · have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.le, hθ1⟩
      have hb : geodesic (x k) p θ ∈ Metric.closedBall (x k) (D / 2) := by
        apply Metric.mem_closedBall.mpr
        rw [dist_comm, dist_left_geodesic _ _ hθI]
        have h1 := mul_le_mul_of_nonneg_left h2R hθ.le
        have he : θ * (2 * R) = D / 2 := by dsimp [θ]; field_simp; norm_num
        exact h1.trans_eq he
      have hcenter : x k ∈ Metric.closedBall (x k) (D / 2) :=
        Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
      have hconv := hf.geodesicallyConvexOn hμ.le (x k) (hsub hcenter) p hp0 θ hθI
      have hstep : f (x (k + 1)) - f p ≤ (1 - θ) * (f (x k) - f p) + ε' := by
        nlinarith only [hval, hmin _ hb, hconv]
      calc
        _ ≤ (1 - θ) * ((1 - θ) ^ k * (f (x 0) - f p) + e) + ε' :=
          hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hθ1)) le_rfl)
        _ = _ := by
          change _ = (1 - θ) ^ (k + 1) * (f (x 0) - f p) + e
          rw [pow_succ' (1 - θ) k]
          linear_combination hθe

/-- An explicit iteration count for the outer loop, conditional on the ball solver. -/
theorem boosted_riemacon_accuracy_aux {κmin κmax μ L R D ε ε' : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) (hμ : 0 < μ) (hL : 0 < L) (hR : 0 < R)
    (hD0 : 0 < D) (hD : D ≤ 2 * R) (hε : 0 < ε) {f : M → ℝ} {p : M}
    (hf : StronglyGeodesicallyConvexOn (Metric.closedBall p (3 * R)) f μ)
    (hp : ∀ v ∈ Metric.closedBall p (3 * R), f p ≤ f v) {N : ℕ} (hN : 0 < N)
    (hε' : 0 ≤ ε') (hbudget : ε' ≤ μ * R ^ 2 / (2 * (N : ℝ) ^ 2))
    (hb2 : ε' ≤ D * ε / (8 * R)) (hsteps : Real.log (L * R ^ 2 / ε) ≤ (D / (4 * R)) * N)
    {x q : ℕ → M} (hinit : dist (x 0) p ≤ R) (hg0 : f (x 0) - f p ≤ L * R ^ 2 / 2)
    (hrun : IsBallOptimizationRun f D ε' N x q) : f (x N) - f p ≤ ε := by
  let θ := D / (4 * R)
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by positivity)]
    linarith only [hD, hR]
  have hθ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have he : (1 - θ) ^ N ≤ Real.exp (-(θ * N)) := by
    have h : 1 - θ ≤ Real.exp (-θ) := by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-θ)
    have h' := pow_le_pow_left₀ hθ0 h N
    rw [← Real.exp_nat_mul, mul_neg, mul_comm (N : ℝ) θ] at h'
    exact h'
  have harg : 0 < L * R ^ 2 / ε := by positivity
  have hfirst : Real.exp (-(θ * N)) * (L * R ^ 2 / 2) ≤ ε / 2 := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hsteps)
    rw [Real.exp_neg (Real.log _), Real.exp_log harg] at h
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ L * R ^ 2 / 2 by positivity)
    have heq : (L * R ^ 2 / ε)⁻¹ * (L * R ^ 2 / 2) = ε / 2 := by field_simp
    rwa [heq] at h'
  have hsecond : (4 * R / D) * ε' ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 4 * R / D by positivity)
    have heq : 4 * R / D * (D * ε / (8 * R)) = ε / 2 := by field_simp; norm_num
    rwa [heq] at h
  have hresult := (boosted_riemacon_aux hU hLower hκ hμ hR hD0 hD hf hp hN hε' hbudget
    hinit hrun N le_rfl).2
  have hinit' := mul_le_mul_of_nonneg_left hg0 (pow_nonneg hθ0 N)
  have hrec := mul_le_mul_of_nonneg_right he (show 0 ≤ L * R ^ 2 / 2 by positivity)
  linarith only [hresult, hinit', hrec, hfirst, hsecond]

/-- A closed-form diameter meets the paper's small-ball condition. The ratio `R/D` is at most
`101 ζ_R²`, so the outer iteration bound depends on the geometry only through `ζ_R²`. -/
theorem riemacon_ball_diameter_aux {κ R : ℝ} (hκ : κ ≤ 0) (hR : 0 < R) :
    let D := riemaconBallDiameter κ R
    0 < D ∧ D ≤ 2 * R ∧ 46 * R * -κ * D * zeta κ D ≤ 1 ∧ R / D ≤ 101 * zeta κ R ^ 2 := by
  let D := riemaconBallDiameter κ R
  let K := -κ
  have hK : 0 ≤ K := neg_nonneg.mpr hκ
  have hB : 0 < 1 + 100 * R ^ 2 * K := by positivity
  have hD0 : 0 < D := div_pos hR hB
  have hDR : D ≤ R := by
    change R / (1 + 100 * R ^ 2 * K) ≤ R
    rw [div_le_iff₀ hB]
    nlinarith only [mul_nonneg hR.le (mul_nonneg (sq_nonneg R) hK)]
  have hRD : R / D = 1 + 100 * R ^ 2 * K := by
    change R / (R / (1 + 100 * R ^ 2 * K)) = _
    field_simp
  have hsmall : 100 * R * K * D ≤ 1 := by
    change 100 * R * K * (R / (1 + 100 * R ^ 2 * K)) ≤ 1
    rw [← mul_div_assoc, div_le_one hB]
    nlinarith only []
  have hDs : (D * √K) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hK]
    have h := mul_le_mul_of_nonneg_right hDR (mul_nonneg hD0.le hK)
    nlinarith only [h, hsmall]
  have hDt : D * √K ≤ 1 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp
    (by simpa only [one_pow] using hDs)
  have hζD : zeta κ D ≤ 2 := by
    have h := zeta_le κ hD0.le
    change zeta κ D ≤ 1 + D * √K at h
    linarith only [h, hDt]
  have hsafe : 46 * R * -κ * D * zeta κ D ≤ 1 := by
    change 46 * R * K * D * zeta κ D ≤ 1
    have h := mul_le_mul_of_nonneg_left hζD (show 0 ≤ 46 * R * K * D by positivity)
    nlinarith only [h, hsmall]
  have hζ := one_le_zeta κ hR.le
  have hsq := pow_le_pow_left₀ (show 0 ≤ R * √K by positivity) (le_zeta κ hR.le) 2
  rw [mul_pow, Real.sq_sqrt hK] at hsq
  change 0 < D ∧ D ≤ 2 * R ∧ 46 * R * -κ * D * zeta κ D ≤ 1 ∧ R / D ≤ 101 * zeta κ R ^ 2
  refine ⟨hD0, by linarith only [hDR, hR], hsafe, ?_⟩
  rw [hRD]
  nlinarith only [hsq, pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hζ 2]

/-- The nonpositive-curvature regularizer gives the strong convexity needed by the outer
loop in the convex case of Theorem 6. -/
theorem riemacon_regularized_convexity {κ ν : ℝ} (hLower : CosineLower M κ) (hκ : κ ≤ 0)
    (hν : 0 ≤ ν) {S : Set M} {f : M → ℝ} (hf : GeodesicallyConvexOn S f) (c : M) :
    StronglyGeodesicallyConvexOn S (fun y => f y + ν / 2 * dist c y ^ 2) ν := by
  intro u hu v hv t ht
  have h1 := hf u hu v hv t ht
  have h2 := mul_le_mul_of_nonneg_left (hLower.sq_dist_geodesic_le hκ u v c ht)
    (div_nonneg hν (by norm_num : (0 : ℝ) ≤ 2))
  dsimp only
  nlinarith only [h1, h2]

/-- An approximate solution of the regularized problem yields a solution of the original
problem, with bias at most `ν R²/2`. The regularized minimizer lies within the same initial
radius. -/
theorem riemacon_regularized_accuracy {ν ε R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R)
    {S : Set M} {f : M → ℝ} {c p q y : M} (hp : p ∈ S) (hq : q ∈ S)
    (hmin : ∀ v ∈ S, f p ≤ f v) (hD : dist c p ≤ R)
    (hreg : ∀ v ∈ S, f q + ν / 2 * dist c q ^ 2 ≤ f v + ν / 2 * dist c v ^ 2)
    (hε : f y + ν / 2 * dist c y ^ 2 ≤ f q + ν / 2 * dist c q ^ 2 + ε) :
    dist c q ≤ R ∧ f y - f p ≤ ε + ν / 2 * R ^ 2 := by
  have h1 := hmin q hq
  have h2 := hreg p hp
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hD 2)
    (show 0 ≤ ν / 2 by positivity)
  have h4 : 0 ≤ ν / 2 * dist c y ^ 2 := by positivity
  refine ⟨?_, by linarith only [h2, h3, h4, hε]⟩
  apply (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).mp
  apply le_of_mul_le_mul_left _ (show 0 < ν / 2 by positivity)
  linarith only [h1, h2, h3]

end Lemmata.RiemannianAcceleration
