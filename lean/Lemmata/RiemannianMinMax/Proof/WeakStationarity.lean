module

public import Lemmata.RiemannianMinMax.Proof.RammaEnvelopes

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- Weak convexity in the first factor is represented by a negative geodesic modulus. -/
theorem weak_prox_modulus {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} {f : M → ℝ} {γ ρ : ℝ} (hγ : 0 < γ) (hf : StronglyGeodesicallyConvexOn X f (-ρ)) (c : M) :
    StronglyGeodesicallyConvexOn X (proxValue f γ c) (γ⁻¹ - ρ) := by
  intro a ha b hb s hs
  have h := hL.sq_dist_geodesic_le hκ a b c hs
  rw [dist_comm c (geodesic a b s), dist_comm c a, dist_comm c b] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ γ⁻¹ / 2 by positivity)
  have he (r : ℝ) : r / (2 * γ) = γ⁻¹ / 2 * r := by ring
  change f (geodesic a b s) + dist (geodesic a b s) c ^ 2 / (2 * γ) ≤
    (1 - s) * (f a + dist a c ^ 2 / (2 * γ)) + s * (f b + dist b c ^ 2 / (2 * γ)) -
      (γ⁻¹ - ρ) / 2 * (s * (1 - s)) * dist a b ^ 2
  simp only [he]
  linarith only [h', hf a ha b hb s hs]

private theorem abs_prox_residual_step {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ρ σ : ℝ} (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ)
    (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {x q y : M} (hx : x ∈ X)
    (h : IsAbsoluteProx X f γ σ x q y) :
    dist x q ^ 2 ≤ 4 * γ * (f x - f y) + 4 * γ * σ + 4 * σ / (γ⁻¹ - ρ) := by
  let ν := γ⁻¹ - ρ
  have hmin := h.1.le hx
  change proxValue f γ x q ≤ proxValue f γ x x at hmin
  have hstep := h.2.2.trans (add_le_add_left hmin σ)
  change f y + dist y x ^ 2 / (2 * γ) ≤ f x + dist x x ^ 2 / (2 * γ) + σ at hstep
  rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero, dist_comm y x] at hstep
  have hd : dist x y ^ 2 ≤ 2 * γ * (f x - f y + σ) := by
    rw [mul_comm (2 * γ), ← div_le_iff₀ (by positivity : 0 < 2 * γ)]
    linarith only [hstep]
  have hstrong := weak_prox_modulus hL hκ hγ hf x
  have hsc := hstrong.add_le_of_isMinOn hX h.1.1 h.1.2 h.2.1
  have hq : dist y q ^ 2 ≤ 2 * σ / ν := by
    rw [dist_comm q y] at hsc
    rw [le_div_iff₀ hν]
    linarith only [hsc, h.2.2]
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle x y q) 2
  calc
    dist x q ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y q ^ 2 := by
      nlinarith only [ht, sq_nonneg (dist x y - dist y q)]
    _ ≤ 2 * (2 * γ * (f x - f y + σ)) + 2 * (2 * σ / ν) :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ = _ := by dsimp [ν]; ring

/-- Uniform inexact proximal solves bound the sum of squared residuals. The residual is
`d(x k,q k)/γ`; no derivative of a weakly convex envelope is asserted here. -/
theorem weak_prox_residual_sum {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ρ σ : ℝ} (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ)
    (hf : StronglyGeodesicallyConvexOn X f (-ρ)) {N : ℕ} {x q : ℕ → M} (hx₀ : x 0 ∈ X)
    (hrun : ∀ k < N, IsAbsoluteProx X f γ σ (x k) (q k) (x (k + 1))) :
    (∑ k ∈ Finset.range N, dist (x k) (q k) ^ 2) ≤
      4 * γ * (f (x 0) - f (x N)) + (N : ℝ) * (4 * γ * σ + 4 * σ / (γ⁻¹ - ρ)) := by
  have hmem (k : ℕ) (hk : k ≤ N) : x k ∈ X := by
    cases k with
    | zero => exact hx₀
    | succ k => exact (hrun k (Nat.lt_of_succ_le hk)).2.1
  have h (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ Finset.range n, dist (x k) (q k) ^ 2) ≤
        4 * γ * (f (x 0) - f (x n)) + (n : ℝ) * (4 * γ * σ + 4 * σ / (γ⁻¹ - ρ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le hn
      have hs := abs_prox_residual_step hL hκ hX hγ hν hf (hmem n hn'.le) (hrun n hn')
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih hn'.le, hs]
  exact h N le_rfl

/-- A finite counting form of the probability bound for sampling uniformly from the
proximal iterates: at most one third of the scaled residuals exceed the threshold. -/
theorem weak_prox_stationarity_count {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {N : ℕ} (x q : ℕ → M)
    (hs : (∑ k ∈ Finset.range N, dist (x k) (q k) ^ 2) ≤ (N : ℝ) * (γ * ε) ^ 2 / 3) :
    3 * ((Finset.range N).filter (fun k => γ * ε < dist (x k) (q k))).card ≤ N := by
  let F := (Finset.range N).filter (fun k => γ * ε < dist (x k) (q k))
  have hF : ∀ k ∈ F, (γ * ε) ^ 2 ≤ dist (x k) (q k) ^ 2 := fun k hk =>
    pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hk).2.le 2
  have h₁ := Finset.sum_le_sum hF
  rw [Finset.sum_const, nsmul_eq_mul] at h₁
  have h₂ : (∑ k ∈ F, dist (x k) (q k) ^ 2) ≤ ∑ k ∈ Finset.range N, dist (x k) (q k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => sq_nonneg _)
  have h₃ : (3 * (F.card : ℝ)) * (γ * ε) ^ 2 ≤ (N : ℝ) * (γ * ε) ^ 2 := by
    linarith only [h₁.trans (h₂.trans hs)]
  have h := le_of_mul_le_mul_right h₃ (by positivity : 0 < (γ * ε) ^ 2)
  exact_mod_cast h

/-- The tolerances of the inexact proximal point argument give the stated finite fraction
of small residuals. Use an arbitrary lower bound; a minimizer of `f` is not needed. -/
theorem weak_prox_stationarity_budget {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} (hX : GConvexSet X) {f : M → ℝ} {γ ρ σ ε lower : ℝ}
    (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ) (hε : 0 < ε) (hf : StronglyGeodesicallyConvexOn X f (-ρ))
    (hfloor : ∀ a ∈ X, lower ≤ f a) {N : ℕ} {x q : ℕ → M} (hx₀ : x 0 ∈ X)
    (hrun : ∀ k < N, IsAbsoluteProx X f γ σ (x k) (q k) (x (k + 1)))
    (hN : 24 * (f (x 0) - lower) ≤ γ * (N : ℝ) * ε ^ 2)
    (hσ : 24 * σ * (γ + (γ⁻¹ - ρ)⁻¹) ≤ (γ * ε) ^ 2) :
    3 * ((Finset.range N).filter (fun k => γ * ε < dist (x k) (q k))).card ≤ N := by
  have hmem : x N ∈ X := by
    cases N with
    | zero => exact hx₀
    | succ k => exact (hrun k (Nat.lt_succ_self _)).2.1
  have hs := weak_prox_residual_sum hL hκ hX hγ hν hf hx₀ hrun
  have hfirst := mul_le_mul_of_nonneg_left hN hγ.le
  have hsecond := mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg N)
  have hfN := mul_le_mul_of_nonneg_left (hfloor _ hmem) (show 0 ≤ 4 * γ by positivity)
  apply weak_prox_stationarity_count hγ hε x q
  simp only [div_eq_mul_inv] at hs
  nlinarith only [hs, hfirst, hsecond, hfN]

variable {N : Type*} [MetricSpace N]

omit [MetricSpace N] in
/-- The weakly convex upper envelope admits the inexact proximal residual guarantee
when the regularized games are supplied with saddle certificates. -/
theorem ramma_wc_residual_budget {κ : ℝ} (hL : CosineLower M κ) (hκ : κ ≤ 0)
    {X : Set M} {Y : Set N} {f : M → N → ℝ} {γ ρ σ ε lower : ℝ}
    (hX : GConvexSet X) (hY : Y.Nonempty) (hγ : 0 < γ) (hν : 0 < γ⁻¹ - ρ) (hε : 0 < ε)
    (hcx : ∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) (-ρ))
    (hup : ∀ x ∈ X, BddAbove (f x '' Y)) (hfloor : ∀ a ∈ X, lower ≤ upperValue Y f a)
    {n : ℕ} {x p : ℕ → M} {y q : ℕ → N} (hx₀ : x 0 ∈ X)
    (hs : ∀ k < n, IsSaddlePointOn X Y (primalProxPayoff f γ (x k)) (p k) (q k))
    (ha : ∀ k < n, IsApproxSaddlePointOn X Y (primalProxPayoff f γ (x k)) σ (x (k + 1)) (y k))
    (hlo : ∀ k < n, BddBelow ((fun a => primalProxPayoff f γ (x k) a (y k)) '' X))
    (hn : 24 * (upperValue Y f (x 0) - lower) ≤ γ * (n : ℝ) * ε ^ 2)
    (hσ : 24 * σ * (γ + (γ⁻¹ - ρ)⁻¹) ≤ (γ * ε) ^ 2) :
    3 * ((Finset.range n).filter (fun k => γ * ε < dist (x k) (p k))).card ≤ n := by
  have hw := Proof.upper_value_strongly_convex X Y f (-ρ) hY hup hcx
  apply weak_prox_stationarity_budget hL hκ hX hγ hν hε hw hfloor hx₀ _ hn hσ
  intro k hk
  have hh := ha k hk
  have hb : BddAbove (primalProxPayoff f γ (x k) (x (k + 1)) '' Y) := by
    obtain ⟨B, hB⟩ := hup _ hh.1
    exact ⟨B + dist (x (k + 1)) (x k) ^ 2 / (2 * γ), fun r ⟨v, hv, hr⟩ =>
      hr ▸ add_le_add_left (hB ⟨v, hv, rfl⟩) _⟩
  exact primal_envelope_prox_certificate (hs k hk) hup hh.1
    (approximate_saddle_envelope_gaps (hs k hk) hh hb (hlo k hk)).1

/-- The same finite count can be expressed using the norm of the proximal log field.
Identifying that field with a derivative of the weakly convex Moreau envelope is separate. -/
theorem weak_prox_count_log_norm {γ ε : ℝ} (hγ : 0 < γ) {n : ℕ} (x p : ℕ → M) :
    ((Finset.range n).filter (fun k => ε < ‖-(γ⁻¹ • logMap (x k) (p k))‖)).card =
      ((Finset.range n).filter (fun k => γ * ε < dist (x k) (p k))).card := by
  congr 1
  ext k
  simp only [Finset.mem_filter, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hγ.le), norm_logMap, ← div_eq_inv_mul]
  rw [lt_div_iff₀ hγ, mul_comm ε γ]

end Lemmata.RiemannianMinMax
