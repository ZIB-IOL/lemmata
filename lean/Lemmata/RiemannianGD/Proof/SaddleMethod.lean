module

public import Lemmata.RiemannianGD.Proof.ProxMethod

@[expose] public section

/-!
# The proximal point method for saddle point problems

The results on the proximal point method for a function `f : M → N → ℝ` that is convex in the
first and concave in the second variable. The pair of the two variables is a point of the
product `GProd M N`, the saddle subgradients are the vectors of the variational inequality, and
the statements are instances of those of `Proof/ProxMethod.lean` for the product space.

* The exact method does not move away from a saddle point (Proposition 6).
* The inexact method (Theorem 7): the bound for the gap against the saddle point, which is what
  the proof in the paper establishes, and the contraction in the strongly convex-concave case.
* For an upper curvature bound `κ ≤ 0` and a bounded set of comparators, the average of the
  iterates is an `ε`-saddle point.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v u' v'

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  {N : Type u'} [MetricSpace N] {S : N → Type v'} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [GeodesicSpace N S]

variable {κ κ' κmax : ℝ} {X : Set M} {Y : Set N} {f : M → N → ℝ} {zs : GProd M N} {η R : ℝ}

/-- From `d² ≤ 2 R²` to `d ≤ √2 R`. -/
theorem le_sqrt_two_mul {d R : ℝ} (hR : 0 ≤ R) (h : d ^ 2 ≤ 2 * R ^ 2) : d ≤ √2 * R := by
  have h1 : d ^ 2 ≤ (√2 * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact h
  exact (abs_le_of_sq_le_sq' h1 (mul_nonneg (Real.sqrt_nonneg 2) hR)).2

/-! ### The exact method -/

/-- **Proposition 6 for saddle point problems.** The points of the exact proximal point method
do not move away from a saddle point. -/
theorem rppa_saddle_dist_le (hM : CosineUpper M κ) (hN : CosineUpper N κ')
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hX : GConvexSet X)
    (hY : GConvexSet Y) (hf : ConvexConcaveOn X Y f)
    (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η) {z : ℕ → GProd M N}
    (hp : ∀ t, IsSaddleProximalPoint X Y f η (z t) (z (t + 1))) (h0 : dist (z 0) zs ≤ R)
    (hπ : 0 < κmax → 2 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (2 * R)) (t : ℕ) :
    dist (z (t + 1)) zs ≤ dist (z t) zs ∧ dist (z t) zs ≤ R := by
  have hL : CosineLower (GProd M N) κmax := hLM.prod hLN
  have key : ∀ t, dist (z t) zs ≤ R → dist (z (t + 1)) zs ≤ dist (z t) zs := fun t ht => by
    have h2 : 2 * dist (z t) zs ≤ 2 * R := by linarith
    exact dist_prox_le_of_obtuse hL ((hp t).dist_le hη hzs)
      (inner_le_zero_of_isSaddleProximalPoint hM hN hX hY hf hη (hp t) hzs)
      (fun hκ => (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_lt (hπ hκ))
      (hδ.trans (delta_anti κmax (by positivity) h2 hπ))
  have hR : ∀ t, dist (z t) zs ≤ R := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact (key t ih).trans ih
  exact ⟨key t (hR t), hR t⟩

/-! ### The inexact method -/

section Inexact

variable {z p : ℕ → GProd M N} {w : ∀ t, ProdTangent T S (z (t + 1))}

/-- **Theorem 7 for saddle point problems, convex-concave case.** With the two criteria of the
method and the tolerance `(t + 2)⁻²`: `d(z t, zs)² ≤ 2 R²`, and the gaps
`f(x_i, ys) - f(xs, y_i)` against the saddle point satisfy
`2 η (gap_1 + … + gap_t) + d(z t, zs)² ≤ 3 R²`. -/
theorem rippa_saddle_convex (hM : CosineUpper M κ) (hN : CosineUpper N κ')
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hX : GConvexSet X)
    (hY : GConvexSet Y) (hball : Metric.closedBall zs (5 * R) ⊆ prodSet X Y)
    (hf : ConvexConcaveOn X Y f) (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η)
    (hR : 0 ≤ R) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hp : ∀ t, IsSaddleProximalPoint X Y f η (z t) (p t))
    (hsub : ∀ t, IsSaddleSubgradientOn X Y f 0 (z (t + 1)) (w t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) (t : ℕ) :
    dist (z t) zs ^ 2 ≤ 2 * R ^ 2 ∧
      2 * η * ∑ i ∈ Finset.range t, (f (z (i + 1)).fst zs.snd - f zs.fst (z (i + 1)).snd) +
        dist (z t) zs ^ 2 ≤ 3 * R ^ 2 := by
  have hL : CosineLower (GProd M N) κmax := hLM.prod hLN
  refine rippa_vi_convex hL hη.le hR hπ hδ h0 (fun t => (hp t).dist_le hη hzs)
    (fun t => inner_le_zero_of_isSaddleProximalPoint hM hN hX hY hf hη (hp t) hzs) hc1 hc2
    (fun t ht => ?_) t
  have hmem := hball (Metric.mem_closedBall.mpr ht)
  have h1 := (hsub t).gap_le (c := zs) ⟨hzs.1, hzs.2.1⟩
  rw [zero_div, zero_mul, add_zero] at h1
  exact ⟨hzs.gap_nonneg hmem.1 hmem.2, h1⟩

/-- **Theorem 7 for saddle point problems, the average.** The uniform geodesic average
`(x̄, ȳ)` of `z 1, …, z n` satisfies `2 η n (f(x̄, ys) - f(xs, ȳ)) ≤ 3 R²`. -/
theorem rippa_saddle_average (hM : CosineUpper M κ) (hN : CosineUpper N κ')
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hX : GConvexSet X)
    (hY : GConvexSet Y) (hball : Metric.closedBall zs (5 * R) ⊆ prodSet X Y)
    (hf : ConvexConcaveOn X Y f) (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η)
    (hR : 0 ≤ R) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi) (hδ : 0 ≤ delta κmax (5 * R))
    (h0 : dist (z 0) zs ≤ R) (hp : ∀ t, IsSaddleProximalPoint X Y f η (z t) (p t))
    (hsub : ∀ t, IsSaddleSubgradientOn X Y f 0 (z (t + 1)) (w t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) {n : ℕ}
    (hn : 0 < n) :
    2 * η * n * (f (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).fst zs.snd -
        f zs.fst (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).snd) ≤
      3 * R ^ 2 := by
  have hall := rippa_saddle_convex hM hN hLM hLN hX hY hball hf hzs hη hR hπ hδ h0 hp hsub hc1
    hc2
  have hmem : ∀ i, z (i + 1) ∈ prodSet X Y := fun i => by
    apply hball
    rw [Metric.mem_closedBall]
    have h := le_of_sq_le_two_mul_sq hR (hall (i + 1)).1
    linarith
  have hJ := hf.geodesicAverage_gap_le hX hY (z := fun i => z (i + 1)) (n - 1)
    (fun i _ => hmem i) (c := zs) ⟨hzs.1, hzs.2.1⟩
  rw [Nat.sub_add_cancel hn] at hJ
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have h : ((n - 1 + 1 : ℕ) : ℝ) = n := by rw [Nat.sub_add_cancel hn]
    push_cast at h
    exact h
  rw [hcast] at hJ
  have h1 := (hall n).2
  have h2 := mul_le_mul_of_nonneg_left hJ (mul_pos zero_lt_two hη).le
  nlinarith [sq_nonneg (dist (z n) zs)]

/-- **Theorem 7 for saddle point problems, strongly convex-concave case.** With saddle
subgradients of modulus `μ ≥ 0` on sets that contain the components of the saddle point, and the
tolerance `η μ / 2`: `(1 + η μ / 2) d(z (t + 1), zs)² ≤ d(z t, zs)²` and
`d(z t, zs)² ≤ R² / (1 + η μ / 2) ^ t`. -/
theorem rippa_saddle_strongly (hM : CosineUpper M κ) (hN : CosineUpper N κ')
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hX : GConvexSet X)
    (hY : GConvexSet Y) (hball : Metric.closedBall zs (5 * R) ⊆ prodSet X Y)
    (hf : ConvexConcaveOn X Y f) (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η)
    (hR : 0 ≤ R) {μ : ℝ} (hμ : 0 ≤ μ) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (5 * R)) (h0 : dist (z 0) zs ≤ R)
    (hp : ∀ t, IsSaddleProximalPoint X Y f η (z t) (p t)) {X' : Set M} {Y' : Set N}
    (hzs' : zs ∈ prodSet X' Y')
    (hsub : ∀ t, IsSaddleSubgradientOn X' Y' f μ (z (t + 1)) (w t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) (t : ℕ) :
    (1 + η * μ / 2) * dist (z (t + 1)) zs ^ 2 ≤ dist (z t) zs ^ 2 ∧
      dist (z t) zs ^ 2 ≤ R ^ 2 / (1 + η * μ / 2) ^ t := by
  have hL : CosineLower (GProd M N) κmax := hLM.prod hLN
  have h := rippa_vi_strongly
    (g := fun t => f (z (t + 1)).fst zs.snd - f zs.fst (z (t + 1)).snd) hL hη.le hμ hR hπ hδ
    h0 (fun t => (hp t).dist_le hη hzs)
    (fun t => inner_le_zero_of_isSaddleProximalPoint hM hN hX hY hf hη (hp t) hzs) hc1 hc2
    (fun t ht => by
      have hmem := hball (Metric.mem_closedBall.mpr ht)
      exact ⟨hzs.gap_nonneg hmem.1 hmem.2, (hsub t).gap_le hzs'⟩) t
  obtain ⟨⟨hg0, hstep⟩, hpow⟩ := h
  refine ⟨?_, hpow.trans ?_⟩
  · nlinarith [mul_nonneg hη.le hg0]
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg h0 2)
      (pow_pos (by positivity) t).le

/-- **Theorem 7 for saddle point problems, the number of steps.** For `μ > 0` and `ε > 0`:
`d(z t, zs)² ≤ ε` for all `t ≥ (1 + 2 / (η μ)) log (R² / ε)`. -/
theorem rippa_saddle_strongly_complexity (hM : CosineUpper M κ) (hN : CosineUpper N κ')
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hX : GConvexSet X)
    (hY : GConvexSet Y) (hball : Metric.closedBall zs (5 * R) ⊆ prodSet X Y)
    (hf : ConvexConcaveOn X Y f) (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η)
    (hR : 0 < R) {μ : ℝ} (hμ : 0 < μ) (hπ : 0 < κmax → 5 * R * √κmax < Real.pi)
    (hδ : 0 ≤ delta κmax (5 * R)) (h0 : dist (z 0) zs ≤ R)
    (hp : ∀ t, IsSaddleProximalPoint X Y f η (z t) (p t)) {X' : Set M} {Y' : Set N}
    (hzs' : zs ∈ prodSet X' Y')
    (hsub : ∀ t, IsSaddleSubgradientOn X' Y' f μ (z (t + 1)) (w t))
    (hc1 : ∀ t, dist (z (t + 1)) (p t) ≤ dist (z t) (p t) / 2)
    (hc2 : ∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      η * μ / 2 * delta κmax (5 * R) * dist (z (t + 1)) (z t) ^ 2) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : (1 + 2 / (η * μ)) * Real.log (R ^ 2 / ε) ≤ t) :
    dist (z t) zs ^ 2 ≤ ε := by
  have h := (rippa_saddle_strongly hM hN hLM hLN hX hY hball hf hzs hη hR.le hμ.le hπ hδ h0 hp
    hzs' hsub hc1 hc2 t).2
  refine h.trans (div_pow_le_of_log_le (q := η * μ / 2) (by positivity) (by positivity) hε ?_)
  have e : 1 + 1 / (η * μ / 2) = 1 + 2 / (η * μ) := by field_simp
  rwa [e]

/-- **An `ε`-saddle point, for `κ ≤ 0`.** Let the upper curvature bound be `κmax ≤ 0`, let the
points `z (t + 1)` lie in `X × Y` and satisfy the second criterion with the tolerance
`(t + 2)⁻²`, and let all points of `X × Y` have distance at most `ρ` from the saddle point.
Then the uniform geodesic average of `z 1, …, z n` is an `ε`-saddle point of `f` on `X × Y` for
`ε = ((R + ρ)² + (√2 R + ρ)²) / (2 η n)`. -/
theorem rippa_saddle_approx (hLM : CosineLower M κmax) (hLN : CosineLower N κmax)
    (hκ : κmax ≤ 0) (hX : GConvexSet X) (hY : GConvexSet Y) (hf : ConvexConcaveOn X Y f)
    (hzs : IsSaddlePointOn X Y f zs.fst zs.snd) (hη : 0 < η) (hR : 0 ≤ R)
    (h0 : dist (z 0) zs ≤ R) (hz : ∀ t, z (t + 1) ∈ prodSet X Y)
    (hsub : ∀ t, IsSaddleSubgradientOn X Y f 0 (z (t + 1)) (w t))
    (hc2 : ∀ t, ‖η • w t - logMap (z (t + 1)) (z t)‖ ^ 2 ≤
      (((t : ℝ) + 2) ^ 2)⁻¹ * dist (z (t + 1)) (z t) ^ 2)
    {ρ : ℝ} (hρ : ∀ c ∈ prodSet X Y, dist c zs ≤ ρ) {n : ℕ} (hn : 0 < n) :
    IsApproxSaddlePointOn X Y f (((R + ρ) ^ 2 + (√2 * R + ρ) ^ 2) / (2 * η * n))
      (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).fst
      (geodesicAverage (fun _ => 1) (fun i => z (i + 1)) (n - 1)).snd := by
  have hL : CosineLower (GProd M N) κmax := hLM.prod hLN
  have hzsm : zs ∈ prodSet X Y := ⟨hzs.1, hzs.2.1⟩
  have hρ0 : 0 ≤ ρ := by
    have h := hρ zs hzsm
    rwa [dist_self] at h
  -- the points stay within `√2 R` of the saddle point
  have hdist : ∀ t, dist (z t) zs ≤ √2 * R := fun t => by
    have h := (rippa_vi_convex_of_nonpos
      (g := fun t => f (z (t + 1)).fst zs.snd - f zs.fst (z (t + 1)).snd) hL hκ hη.le h0 hc2
      (fun t => by
        have h1 := (hsub t).gap_le (c := zs) hzsm
        rw [zero_div, zero_mul, add_zero] at h1
        exact ⟨hzs.gap_nonneg (hz t).1 (hz t).2, h1⟩) t).1
    exact le_sqrt_two_mul hR h
  have hmemavg := geodesicAverage_mem_prodSet hX hY (z := fun i => z (i + 1)) (n - 1)
    (fun i _ => hz i)
  refine ⟨hmemavg.1, hmemavg.2, fun a ha b hb => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : GProd M N, c = ⟨a, b⟩ := ⟨_, rfl⟩
  have hcm : c ∈ prodSet X Y := by
    rw [hc]
    exact ⟨ha, hb⟩
  have hca : c.fst = a := by rw [hc]
  have hcb : c.snd = b := by rw [hc]
  rw [← hca, ← hcb]
  have hcρ := hρ c hcm
  have hB : ∀ t, dist (z t) c ≤ √2 * R + ρ := fun t => by
    have h1 := dist_triangle (z t) zs c
    rw [dist_comm zs c] at h1
    linarith [hdist t]
  have hcomp := rippa_vi_comparator_of_nonpos hL hκ hη.le hc2 (u := c)
    (h := fun t => f (z (t + 1)).fst c.snd - f c.fst (z (t + 1)).snd)
    (fun t => by
      have h1 := (hsub t).gap_le (c := c) hcm
      rw [zero_div, zero_mul, add_zero] at h1
      exact h1) hB n
  have hJ := hf.geodesicAverage_gap_le hX hY (z := fun i => z (i + 1)) (n - 1)
    (fun i _ => hz i) hcm
  rw [Nat.sub_add_cancel hn] at hJ
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have h : ((n - 1 + 1 : ℕ) : ℝ) = n := by rw [Nat.sub_add_cancel hn]
    push_cast at h
    exact h
  rw [hcast] at hJ
  have h0c : dist (z 0) c ^ 2 ≤ (R + ρ) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h1 := dist_triangle (z 0) zs c
    rw [dist_comm zs c] at h1
    linarith
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left hJ (mul_pos zero_lt_two hη).le
  nlinarith [sq_nonneg (dist (z n) c)]

end Inexact

end Lemmata.RiemannianGD
