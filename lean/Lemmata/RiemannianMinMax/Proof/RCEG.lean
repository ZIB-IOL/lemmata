module

public import Lemmata.RiemannianMinMax.RCEGStatement
public import Lemmata.RiemannianMinMax.Proof.ProjectedRate

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Set
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

variable {g : ∀ a, T a} {η L μ κmin κmax D r : ℝ} {x v y p : M}

omit [MetricSpace M] [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- The two step-size choices of Algorithm 3 meet the product-field condition at `2L`. -/
theorem rceg_paper_stepsize (hη : 0 ≤ η) (hL : 0 < L) (hD : 0 ≤ D)
    (hδ : 0 ≤ delta κmax D)
    (h : (μ = 0 ∧ η ≤ Real.sqrt (delta κmax D / (4 * L ^ 2 * zeta κmin D))) ∨
      (0 < μ ∧ η ≤ Real.sqrt (delta κmax D / (8 * L ^ 2 * zeta κmin D)) ∧ η ≤ delta κmax D / (2 * μ))) :
    zeta κmin D * (η * (2 * L)) ^ 2 + η * μ ≤ delta κmax D := by
  have hz := zeta_pos κmin hD
  rcases h with ⟨rfl, h⟩ | ⟨hμ, h, h'⟩
  · have hs := (Real.le_sqrt hη (by positivity)).mp h
    rw [le_div_iff₀ (by positivity)] at hs
    nlinarith only [hs]
  · have hs := (Real.le_sqrt hη (by positivity)).mp h
    rw [le_div_iff₀ (by positivity)] at hs
    rw [le_div_iff₀ (by positivity)] at h'
    nlinarith only [hs, h']

omit [MetricSpace M] [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] in
/-- Conversion of the geometric squared-distance bound into a logarithmic budget. -/
theorem rceg_log_distance {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hq : 0 ≤ 1 - η * μ / 2)
    {K : ℕ} (hK : Real.log (A / ε) ≤ η * μ / 2 * K) :
    (1 - η * μ / 2) ^ K * A ≤ ε := by
  have h := pow_le_pow_left₀ hq (show 1 - η * μ / 2 ≤ Real.exp (-(η * μ / 2)) by
    simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-(η * μ / 2))) K
  rw [← Real.exp_nat_mul, mul_neg, mul_comm (K : ℝ)] at h
  exact (mul_le_mul_of_nonneg_right h hA).trans (by
    rw [mul_comm]
    exact Proof.mul_exp_neg_le_of_log_le hA hε hK)

private theorem probe_dist (hη : 0 ≤ η) (h : IsRCEGStep g η x v y) :
    dist x v = η * ‖g x‖ := by
  rw [← norm_logMap, h.1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]

private theorem corrected_dist (hη : 0 ≤ η) (h : IsRCEGStep g η x v y) :
    dist v y = η * ‖g v - transport x v (g x)‖ := by
  have he := transport_logMap x v
  rw [h.1, map_neg, map_smul] at he
  have hback : logMap v x = η • transport x v (g x) := (neg_injective he).symm
  rw [← norm_logMap, h.2, hback, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, norm_sub_rev]

/-- The fundamental comparison preserves the probe penalty and the geometry slack.
Only the distances along the geodesic from `v` back to `x` need to be bounded for the lower comparison. -/
theorem rceg_step_aux (hU : CosineUpper M κmin) (hL : CosineLower M κmax) (hη : 0 < η)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (hD : ∀ t ∈ Icc (0 : ℝ) 1, dist p (geodesic v x t) ≤ D)
    (h : IsRCEGStep g η x v y) (hlip : ‖g v - transport x v (g x)‖ ≤ L * dist x v)
    {gap : ℝ} (hgap : gap + μ / 2 * dist v p ^ 2 ≤ -⟪g v, logMap v p⟫) :
    2 * η * gap + dist y p ^ 2 + η * μ * dist v p ^ 2 +
      (delta κmax D - zeta κmin D * (η * L) ^ 2) * dist x v ^ 2 ≤ dist x p ^ 2 := by
  have he : -(η • g v) = logMap v y - logMap v x := by rw [h.2]; abel
  have hi := congrArg (fun a : T v => ⟪a, logMap v p⟫) he
  rw [inner_neg_left, real_inner_smul_left, inner_sub_left] at hi
  have h₁ := hL v x p D hD hπ
  have h₂ := hU.le_of_le v y p (bound_left hD)
  have hd : dist v y ≤ η * L * dist x v := by rw [corrected_dist hη.le h, mul_assoc]; gcongr
  have hz : zeta κmin D * dist v y ^ 2 ≤ zeta κmin D * (η * L) ^ 2 * dist x v ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) (zeta_pos _ (bound_nonneg hD)).le
  rw [dist_comm v x] at h₁
  linarith only [h₁, h₂, hz, hi, mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * η by positivity)]

/-- The Lipschitz displacement parameter is at most one under the step-size condition. -/
private theorem step_size_small (hD : 0 ≤ D) (hη : 0 < η) (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hπ : 0 < κmax → D * √κmax < Real.pi)
    (hstep : zeta κmin D * (η * L) ^ 2 + η * μ ≤ delta κmax D) : η * L ≤ 1 := by
  have hz := one_le_zeta κmin hD
  have hd := delta_le_one κmax hD hπ
  have he : (η * L) ^ 2 ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_right hz (sq_nonneg (η * L))
    nlinarith only [hb, hd, hstep, mul_nonneg hη.le hμ]
  exact (pow_le_pow_iff_left₀ (mul_nonneg hη.le hL) zero_le_one two_ne_zero).mp (by simpa using he)

/-- The proof needs the gradient Lipschitz bound only on the radius-`2r` ball around `p`.
It does not assume in advance that the run stays there. -/
theorem rceg_local_rate_aux (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hη : 0 < η) (hL₀ : 0 ≤ L) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hD : 4 * r ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi)
    (ha : zeta κmin D * (η * L) ^ 2 + η * μ ≤ delta κmax D)
    (hp : g p = 0) (hlip : GLipschitzGradOn (Metric.closedBall p (2 * r)) g L)
    (hmodel : ∀ u ∈ Metric.closedBall p (2 * r), μ / 2 * dist u p ^ 2 ≤ -⟪g u, logMap u p⟫)
    {N : ℕ} {x v : ℕ → M} (hinit : dist (x 0) p ≤ r) (hrun : IsRCEGRun g η N x v) :
    (∀ n ≤ N, dist (x n) p ≤ r ∧ dist (x n) p ^ 2 ≤ (1 - η * μ / 2) ^ n * dist (x 0) p ^ 2) ∧
      ∀ n < N, dist (v n) p ≤ 2 * r ∧ dist (x n) (v n) ≤ dist (x n) p := by
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ 4 * r).trans hD
  have hs := step_size_small hD₀ hη hL₀ hμ hπ ha
  have hδ := delta_le_one κmax hD₀ hπ
  have hq : 0 ≤ 1 - η * μ / 2 := by
    nlinarith only [ha, hδ, mul_nonneg (zeta_pos κmin hD₀).le (sq_nonneg (η * L))]
  have hq' : 1 - η * μ / 2 ≤ 1 := sub_le_self _ (by positivity)
  have hprobe (k : ℕ) (hk : k < N) (hx : dist (x k) p ≤ r) :
      dist (x k) (v k) ≤ dist (x k) p ∧ dist (v k) p ≤ 2 * r := by
    have hxp : x k ∈ Metric.closedBall p (2 * r) := Metric.mem_closedBall.mpr (by linarith)
    have hpB : p ∈ Metric.closedBall p (2 * r) := by simpa [Metric.mem_closedBall] using (show 0 ≤ 2 * r by positivity)
    have hg := hlip (x k) hxp p hpB
    rw [hp, map_zero, sub_zero] at hg
    have ht : dist (x k) (v k) ≤ dist (x k) p := by
      rw [probe_dist hη.le (hrun k hk)]
      calc
        _ ≤ η * L * dist (x k) p := by rw [mul_assoc]; gcongr
        _ ≤ dist (x k) p := mul_le_of_le_one_left dist_nonneg hs
    exact ⟨ht, by linarith only [ht, hx, dist_triangle (v k) (x k) p, dist_comm (v k) (x k)]⟩
  have hmain (k : ℕ) (hk : k < N) (hx : dist (x k) p ≤ r) :
      dist (x (k + 1)) p ^ 2 ≤ (1 - η * μ / 2) * dist (x k) p ^ 2 := by
    obtain ⟨hd, hv⟩ := hprobe k hk hx
    have hDx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist p (geodesic (v k) (x k) t) ≤ D := by
      linarith only [dist_geodesic_le_add_right (v k) (x k) p ht, dist_comm p (x k),
        dist_comm (v k) (x k), hx, hd, hD, hr]
    have hxB : x k ∈ Metric.closedBall p (2 * r) := Metric.mem_closedBall.mpr (by linarith)
    have hvB : v k ∈ Metric.closedBall p (2 * r) := hv
    have hLip := hlip _ hvB _ hxB
    rw [dist_comm (v k) (x k)] at hLip
    have hb := rceg_step_aux hU hL hη hπ hDx (hrun k hk) hLip (μ := μ)
      (gap := 0) (by simpa only [zero_add] using hmodel _ hvB)
    have htri := dist_triangle (x k) (v k) p
    have ht : dist (x k) p ^ 2 / 2 ≤ dist (x k) (v k) ^ 2 + dist (v k) p ^ 2 := by
      have h := pow_le_pow_left₀ dist_nonneg htri 2
      nlinarith only [h, sq_nonneg (dist (x k) (v k) - dist (v k) p)]
    have hg := mul_le_mul_of_nonneg_left ht (mul_nonneg hη.le hμ)
    have hz := mul_le_mul_of_nonneg_right ha (sq_nonneg (dist (x k) (v k)))
    nlinarith only [hb, hg, hz]
  have hprim (k : ℕ) (hk : k ≤ N) : dist (x k) p ≤ r ∧
      dist (x k) p ^ 2 ≤ (1 - η * μ / 2) ^ k * dist (x 0) p ^ 2 := by
    induction k with
    | zero => simp [hinit]
    | succ k ih =>
      have hk' := Nat.lt_of_succ_le hk
      obtain ⟨hd, hdec⟩ := ih hk'.le
      have h := hmain k hk' hd
      have hmono := h.trans (mul_le_of_le_one_left (sq_nonneg _) hq')
      refine ⟨(pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).mp
        (hmono.trans (pow_le_pow_left₀ dist_nonneg hd 2)), ?_⟩
      exact (h.trans (mul_le_mul_of_nonneg_left hdec hq)).trans_eq (by simp only [pow_succ', mul_assoc])
  exact ⟨hprim, fun k hk => (hprobe k hk (hprim k hk.le).1).symm⟩

/-- Exact, noncomputably chosen runs exist when the logarithm has an exponential inverse. -/
theorem rceg_exists_aux [HasExpMap M T] (g : ∀ a, T a) (η : ℝ) (x₀ : M) (N : ℕ) :
    ∃ x v, x 0 = x₀ ∧ IsRCEGRun g η N x v := by
  let probe (x : M) := expMap x (-(η • g x))
  let advance (x : M) := expMap (probe x) (logMap (probe x) x - η • g (probe x))
  let x : ℕ → M := Nat.rec x₀ (fun _ x => advance x)
  exact ⟨x, probe ∘ x, rfl, fun k _ => ⟨logMap_expMap (x k) (-(η • g (x k))),
    logMap_expMap (probe (x k)) (logMap (probe (x k)) (x k) - η • g (probe (x k)))⟩⟩

/-- The gap estimate telescopes against any comparator whose radius and model bounds hold. -/
theorem rceg_cumulative_gap_aux (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hη : 0 < η) (hπ : 0 < κmax → D * √κmax < Real.pi)
    (ha : zeta κmin D * (η * L) ^ 2 ≤ delta κmax D) {s : M} (hD : dist p s + 2 * r ≤ D)
    (hlip : GLipschitzGradOn (Metric.closedBall s (2 * r)) g L)
    {N : ℕ} {x v : ℕ → M} (hrun : IsRCEGRun g η N x v)
    (hradius : ∀ k < N, dist (x k) s ≤ r ∧ dist (v k) s ≤ 2 * r ∧ dist (x k) (v k) ≤ dist (x k) s)
    (gap : M → ℝ) (hgap : ∀ k < N, gap (v k) ≤ -⟪g (v k), logMap (v k) p⟫) :
    2 * η * (∑ k ∈ Finset.range N, gap (v k)) + dist (x N) p ^ 2 ≤ dist (x 0) p ^ 2 := by
  have hround (k : ℕ) (hk : k < N) : 2 * η * gap (v k) + dist (x (k + 1)) p ^ 2 ≤ dist (x k) p ^ 2 := by
    obtain ⟨hx, hv, hdist⟩ := hradius k hk
    have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist p (geodesic (v k) (x k) t) ≤ D := by
      linarith only [dist_geodesic_le_add_right (v k) (x k) p ht, dist_comm (v k) (x k),
        dist_triangle p s (x k), dist_comm s (x k), hx, hdist, hD]
    have hxB : x k ∈ Metric.closedBall s (2 * r) := Metric.mem_closedBall.mpr (by linarith only [hx, dist_nonneg (x := x k) (y := s)])
    have hvB : v k ∈ Metric.closedBall s (2 * r) := hv
    have hLip := hlip _ hvB _ hxB
    rw [dist_comm (v k) (x k)] at hLip
    have hm := rceg_step_aux hU hL hη hπ hb (hrun k hk) hLip (μ := 0) (by simpa using hgap k hk)
    have hc := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (dist (x k) (v k)))
    nlinarith only [hc, hm]
  have hs (n : ℕ) (hn : n ≤ N) :
      2 * η * (∑ k ∈ Finset.range n, gap (v k)) + dist (x n) p ^ 2 ≤ dist (x 0) p ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le hn
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih hn'.le, hround n hn']
  exact hs N le_rfl

section Product

variable {N : Type*} [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- On a product region, the four component Lipschitz bounds with constant `L` give a
joint transported Lipschitz bound `2L` on the signed field. -/
theorem saddle_field_lip {X : Set M} {Y : Set N} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y}
    (hL : 0 ≤ L)
    (hx : ∀ b ∈ Y, GLipschitzGradOn X (fun a => gx a b) L)
    (hy : ∀ a ∈ X, GLipschitzGradOn Y (fun b => gy a b) L)
    (hxy : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Y, ‖gx a b - gx a c‖ ≤ L * dist b c)
    (hyx : ∀ b ∈ Y, ∀ a ∈ X, ∀ c ∈ X, ‖gy a b - gy c b‖ ≤ L * dist a c) :
    GLipschitzGradOn (prodSet X Y) (saddleField gx gy) (2 * L) := by
  intro a ha b hb
  let u := gx a.fst a.snd - transport b.fst a.fst (gx b.fst b.snd)
  let v := gy a.fst a.snd - transport b.snd a.snd (gy b.fst b.snd)
  have hu : ‖u‖ ≤ L * dist a.fst b.fst + L * dist a.snd b.snd :=
    (norm_sub_le_norm_sub_add_norm_sub _ (gx b.fst a.snd |> transport b.fst a.fst) _).trans
      (by rw [← map_sub, norm_transport]; exact add_le_add (hx _ ha.2 _ ha.1 _ hb.1) (hxy _ hb.1 _ ha.2 _ hb.2))
  have hv : ‖v‖ ≤ L * dist a.fst b.fst + L * dist a.snd b.snd :=
    (norm_sub_le_norm_sub_add_norm_sub _ (gy b.fst a.snd) _).trans
      (add_le_add (hyx _ ha.2 _ ha.1 _ hb.1) (hy _ hb.1 _ ha.2 _ hb.2))
  have he : ‖saddleField gx gy a - transport b a (saddleField gx gy b)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [prod_norm_sq]
    change ‖u‖ ^ 2 + ‖-gy a.fst a.snd - transport b.snd a.snd (-gy b.fst b.snd)‖ ^ 2 = _
    rw [map_neg]
    have he : -gy a.fst a.snd - -(transport b.snd a.snd (gy b.fst b.snd)) = -v := by dsimp [v]; abel
    rw [he, norm_neg]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [he, mul_pow, prod_dist_sq]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, pow_le_pow_left₀ (norm_nonneg _) hv 2,
    sq_nonneg (L * dist a.fst b.fst - L * dist a.snd b.snd)]

/-- The two first-order models, applied to each factor at the probe. -/
theorem rceg_saddle_model_aux {X : Set M} {Y : Set N} {f : M → N → ℝ}
    {gx : ∀ x, N → T x} {gy : M → ∀ y, S y}
    (hcx : ∀ b ∈ Y, StronglyGConvexOn X (fun a => f a b) (fun a => gx a b) μ)
    (hcy : ∀ a ∈ X, StronglyGConvexOn Y (fun b => -f a b) (fun b => -gy a b) μ)
    {a b : GProd M N} (ha : a ∈ prodSet X Y) (hb : b ∈ prodSet X Y) :
    f a.fst b.snd - f b.fst a.snd + μ / 2 * dist a b ^ 2 ≤ -⟪saddleField gx gy a, logMap a b⟫ := by
  have hx := hcx _ ha.2 _ ha.1 _ hb.1
  have hy := hcy _ ha.1 _ ha.2 _ hb.2
  rw [prod_dist_sq, prod_inner, prod_logMap_fst, prod_logMap_snd]
  change _ ≤ -(⟪gx a.fst a.snd, logMap a.fst b.fst⟫ + ⟪-gy a.fst a.snd, logMap a.snd b.snd⟫)
  linarith only [hx, hy]

/-- The local proof on a product. The smoothness assumption is a Lipschitz bound on the signed
field on the product ball; the slice inequalities apply on the two feasible domains. -/
theorem rceg_saddle_rate_aux {X : Set M} {Y : Set N} {f : M → N → ℝ}
    {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {s : GProd M N}
    (hU : CosineUpper (GProd M N) κmin) (hL : CosineLower (GProd M N) κmax)
    (hη : 0 < η) (hL₀ : 0 ≤ L) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hD : 4 * r ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (ha : zeta κmin D * (η * L) ^ 2 + η * μ ≤ delta κmax D)
    (hs : IsSaddlePointOn X Y f s.fst s.snd) (hz : saddleField gx gy s = 0)
    (hB : Metric.closedBall s (2 * r) ⊆ prodSet X Y)
    (hlip : GLipschitzGradOn (Metric.closedBall s (2 * r)) (saddleField gx gy) L)
    (hcx : ∀ b ∈ Y, StronglyGConvexOn X (fun a => f a b) (fun a => gx a b) μ)
    (hcy : ∀ a ∈ X, StronglyGConvexOn Y (fun b => -f a b) (fun b => -gy a b) μ)
    {K : ℕ} {x v : ℕ → GProd M N} (hinit : dist (x 0) s ≤ r)
    (hrun : IsRCEGRun (saddleField gx gy) η K x v) :
    (∀ n ≤ K, dist (x n) s ≤ r ∧ dist (x n) s ^ 2 ≤ (1 - η * μ / 2) ^ n * dist (x 0) s ^ 2) ∧
      ∀ n < K, dist (v n) s ≤ 2 * r ∧ dist (x n) (v n) ≤ dist (x n) s := by
  apply rceg_local_rate_aux hU hL hη hL₀ hμ hr hD hπ ha hz hlip _ hinit hrun
  intro u hu
  have hm := rceg_saddle_model_aux hcx hcy (hB hu) (show s ∈ prodSet X Y from ⟨hs.1, hs.2.1⟩)
  have hh : 0 ≤ f u.fst s.snd - f s.fst u.snd :=
    sub_nonneg.mpr ((hs.2.2.2 _ (hB hu).2).trans (hs.2.2.1 _ (hB hu).1))
  linarith only [hm, hh]

/-- **Convex–concave case.** The uniform geodesic average of the probes has the explicit
comparison gap bound. No uniform assertion is made for comparators beyond the radius. -/
theorem rceg_saddle_average_aux {X : Set M} {Y : Set N} {f : M → N → ℝ}
    {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {s : GProd M N}
    (hU : CosineUpper (GProd M N) κmin) (hL : CosineLower (GProd M N) κmax)
    (hη : 0 < η) (hL₀ : 0 ≤ L) (hr : 0 ≤ r) (hD : 4 * r ≤ D)
    (hπ : 0 < κmax → D * √κmax < Real.pi) (ha : zeta κmin D * (η * L) ^ 2 ≤ delta κmax D)
    (hs : IsSaddlePointOn X Y f s.fst s.snd) (hz : saddleField gx gy s = 0)
    (hB : Metric.closedBall s (2 * r) ⊆ prodSet X Y) (hX : GConvexSet X) (hY : GConvexSet Y)
    (hlip : GLipschitzGradOn (Metric.closedBall s (2 * r)) (saddleField gx gy) L)
    (hcx : ∀ b ∈ Y, GConvexOn X (fun a => f a b) (fun a => gx a b))
    (hcy : ∀ a ∈ X, GConvexOn Y (fun b => -f a b) (fun b => -gy a b))
    {K : ℕ} {x v : ℕ → GProd M N} (hinit : dist (x 0) s ≤ r)
    (hrun : IsRCEGRun (saddleField gx gy) η (K + 1) x v) :
    let o := geodesicAverage (fun _ => 1) v K
    o ∈ prodSet X Y ∧ ∀ p ∈ prodSet X Y, dist p s + 2 * r ≤ D →
      f o.fst p.snd - f p.fst o.snd ≤ dist (x 0) p ^ 2 / (2 * η * (K + 1)) := by
  intro o
  have hcx' (b : N) (hb : b ∈ Y) := gConvexOn_iff.mp (hcx b hb)
  have hcy' (a : M) (ha : a ∈ X) := gConvexOn_iff.mp (hcy a ha)
  obtain ⟨hp, hv⟩ := rceg_saddle_rate_aux hU hL hη hL₀ (μ := 0) le_rfl hr hD hπ (by simpa using ha)
    hs hz hB hlip hcx' hcy' hinit hrun
  have hmem (k : ℕ) (hk : k ≤ K) : v k ∈ prodSet X Y := hB (hv k (Nat.lt_succ_of_le hk)).1
  refine ⟨geodesicAverage_mem_prodSet hX hY K hmem, ?_⟩
  intro p hp' hpr
  let gap (a : GProd M N) := f a.fst p.snd - f p.fst a.snd
  have hstep (k : ℕ) (hk : k < K + 1) : gap (v k) ≤ -⟪saddleField gx gy (v k), logMap (v k) p⟫ := by
    simpa [gap] using rceg_saddle_model_aux hcx' hcy' (hmem k (Nat.le_of_lt_succ hk)) hp'
  have hj : ConvexConcaveOn X Y f :=
    ⟨fun b hb => (hcx b hb).geodesicallyConvexOn hX, fun a ha => (hcy a ha).geodesicallyConvexOn hY⟩
  have hsum := rceg_cumulative_gap_aux hU hL hη hπ ha hpr hlip hrun
    (fun k hk => ⟨(hp k hk.le).1, hv k hk⟩) gap hstep
  have hj' := hj.geodesicAverage_gap_le hX hY K hmem hp'
  change ((K : ℝ) + 1) * gap o ≤ ∑ i ∈ Finset.range (K + 1), gap (v i) at hj'
  change gap o ≤ _
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hj' (show 0 ≤ 2 * η by positivity), sq_nonneg (dist (x (K + 1)) p)]

/-- The last-iterate gap from a squared-distance rate and slice Lipschitz bounds at the
reference saddle. No attainment of any best responses away from the saddle is needed. -/
theorem rceg_saddle_last_from_distance {X : Set M} {Y : Set N} {f : M → N → ℝ}
    {s u : GProd M N} {C E : ℝ} (hC : 0 ≤ C) (hE : dist u s ^ 2 ≤ E)
    (hs : IsSaddlePointOn X Y f s.fst s.snd) (hu : u ∈ prodSet X Y)
    (hX : ∀ b ∈ Y, f u.fst b - f s.fst b ≤ C * dist u.fst s.fst)
    (hY : ∀ a ∈ X, f a s.snd - f a u.snd ≤ C * dist u.snd s.snd) :
    IsApproxSaddlePointOn X Y f (2 * C * Real.sqrt E) u.fst u.snd := by
  have hd : dist u s ≤ Real.sqrt E := (Real.le_sqrt dist_nonneg ((sq_nonneg _).trans hE)).mpr hE
  refine ⟨hu.1, hu.2, fun a ha b hb => ?_⟩
  have hm := (hs.2.2.2 b hb).trans (hs.2.2.1 a ha)
  have hx := (hX b hb).trans (mul_le_mul_of_nonneg_left ((dist_fst_le u s).trans hd) hC)
  have hy := (hY a ha).trans (mul_le_mul_of_nonneg_left ((dist_snd_le u s).trans hd) hC)
  linarith only [hm, hx, hy]

end Product
end Lemmata.RiemannianMinMax
