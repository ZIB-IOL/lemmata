module

public import Lemmata.RiemannianMinMax.Proof.AbsoluteLyapunov
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

/-! # The finite absolute-accuracy rate and the paper's budget -/

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

private theorem riemaconSC_scalar_rate {c K ε' A : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hε' : 0 ≤ ε')
    {N : ℕ} (P : ℕ → ℝ) (hinit : P 0 ≤ A + ε')
    (hstep : ∀ n < N, (1 + c) * P (n + 1) ≤ P n + (1 + c) * (2 * (K + 1)) * ε') :
    ∀ n ≤ N, P n ≤ (1 + c)⁻¹ ^ n * A + ((1 + c) * (2 * (K + 1)) * ε') / c := by
  let t := 1 + c
  let E := t * (2 * (K + 1)) * ε'
  let B := E / c
  have ht : 0 < t := by dsimp [t]; positivity
  have hB : ε' ≤ B := by
    change ε' ≤ (1 + c) * (2 * (K + 1)) * ε' / c
    rw [le_div_iff₀ hc]
    have he : c ≤ (1 + c) * (2 * (K + 1)) := by
      nlinarith only [hK, hc, mul_nonneg hc.le (show 0 ≤ K by linarith only [hK])]
    linarith only [mul_le_mul_of_nonneg_right he hε']
  have he : t * B = B + E := by
    change (1 + c) * (E / c) = E / c + E
    field_simp
  intro n
  change n ≤ N → P n ≤ t⁻¹ ^ n * A + B
  induction n with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    exact hinit.trans (add_le_add le_rfl hB)
  | succ n ih =>
    intro hn
    have hl := (hstep n (Nat.lt_of_succ_le hn)).trans
      (add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl)
    apply le_of_mul_le_mul_left _ ht
    have eq : t * (t⁻¹ ^ (n + 1) * A + B) = t⁻¹ ^ n * A + B + E := by
      rw [mul_add, he, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      ring
    rwa [eq]

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The gap at every output through the specified horizon. The error floor is the exact
geometric-sum coefficient of the Lyapunov proof, without dropping `1 + c` or `K + 1`. -/
theorem riemaconSC_rate_aux {κmin κmax γ μ D ξ ε' : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hμ : 0 < μ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ)
    (hK : 9 * ξ ≤ riemaconSCCondition γ μ) (hε' : 0 ≤ ε')
    {X : Set M} (hX : GConvexSet X) (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f μ) {p : M} (hp : p ∈ X)
    {N : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)}
    (hrun : IsRiemaconSCRun X f γ μ D ξ ε' N x q y w) :
    let K := riemaconSCCondition γ μ
    let c := riemaconSCGrowth ξ K
    ∀ n ≤ N, f (y n) - f p ≤ (1 + c)⁻¹ ^ n * (5 * dist (x 0) p ^ 2 / (9 * γ)) +
      ((1 + c) * (2 * (K + 1)) * ε') / c := by
  intro K c n hn
  have hξ₁ := (riemacon_penalty_bounds κmin hD).1.trans hξ
  have hK₉ : 9 ≤ K := by change 9 * ξ ≤ K at hK; linarith only [hK, hξ₁]
  have hc : 0 < c := (riemaconSCGrowth_bounds hξ₁ hK).1
  have hcap : γ * μ ≤ 1 / 9 := by
    have h := mul_le_mul_of_nonneg_left hK₉ (show 0 ≤ γ * μ by positivity)
    have eq : γ * μ * K = 1 := mul_inv_cancel₀ (mul_pos hγ hμ).ne'
    linarith only [h, eq]
  let P (k : ℕ) := riemaconSCNormalized f μ ξ p (y k) (w k)
  have hinit : P 0 ≤ 5 * dist (x 0) p ^ 2 / (9 * γ) + ε' := by
    dsimp only [P]
    rw [hrun.2.2.1]
    exact riemaconSC_initial hμ.le hγ hcap hrun.2.1 hp
  have hs (k : ℕ) (hk : k < N) : (1 + c) * P (k + 1) ≤ P k + (1 + c) * (2 * (K + 1)) * ε' :=
    riemaconSC_step_aux hU hL hH hκ hγ hμ hD hξ hK hX hdiam hf (hrun.mem hk.le) hp (hrun.2.2.2 k hk)
  apply le_trans _ (riemaconSC_scalar_rate hc (by linarith only [hK₉]) hε' P hinit hs n hn)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (dualEnergy_nonneg hξ₁ _ _))

private theorem exp_growth_le {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    Real.exp (c * Real.log 2) ≤ 1 + c := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hc₁) hc (sub_add_cancel 1 c)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_one] at h
  linarith only [h]

private theorem riemaconSC_decay_from_budget {γ c R ε : ℝ} {N : ℕ} (hγ : 0 < γ) (hc : 0 < c)
    (hc₁ : c ≤ 1) (hε : 0 < ε) (hN : Real.logb 2 (2 * R ^ 2 / (γ * ε)) ≤ c * (N : ℝ)) :
    (1 + c)⁻¹ ^ N * (R ^ 2 / γ) ≤ ε / 2 := by
  by_cases hR : R = 0
  · simp only [hR, zero_pow two_ne_zero, zero_div, mul_zero]
    positivity
  have hbase : 0 < 2 * R ^ 2 / (γ * ε) := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_div_log, div_le_iff₀ hlog] at hN
  have he := (Real.log_le_iff_le_exp hbase).mp hN
  have hd := pow_le_pow_left₀ (Real.exp_pos (c * Real.log 2)).le (exp_growth_le hc.le hc₁) N
  rw [← Real.exp_nat_mul] at hd
  have hb : 2 * R ^ 2 / (γ * ε) ≤ (1 + c) ^ N := by
    apply le_trans he
    rw [show c * (N : ℝ) * Real.log 2 = (N : ℝ) * (c * Real.log 2) by ring]
    exact hd
  have ht : 0 < (1 + c) ^ N := pow_pos (by positivity) N
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ ht]
  rw [div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ hγ]
  nlinarith only [hb]

/-- The paper's proximal tolerance is sufficient with its binary-logarithm round budget.
The sharper initial-potential bound leaves room for the exact accumulation of the errors. -/
theorem riemaconSC_accuracy_aux {κmin κmax γ μ D ξ ε : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hμ : 0 < μ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ)
    (hK : 9 * ξ ≤ riemaconSCCondition γ μ) (hε : 0 < ε)
    {X : Set M} (hX : GConvexSet X) (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f μ) {p : M} (hp : p ∈ X)
    {N : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)} :
    let K := riemaconSCCondition γ μ
    let c := riemaconSCGrowth ξ K
    IsRiemaconSCRun X f γ μ D ξ (riemaconSCTolerance K c ε) N x q y w →
    Real.logb 2 (2 * dist (x 0) p ^ 2 / (γ * ε)) ≤ c * (N : ℝ) → f (y N) - f p ≤ ε := by
  intro K c hrun hN
  have hξ₁ := (riemacon_penalty_bounds κmin hD).1.trans hξ
  have hK₉ : 9 ≤ K := by change 9 * ξ ≤ K at hK; linarith only [hK, hξ₁]
  have hK₀ : 0 < K := by linarith only [hK₉]
  obtain ⟨hc, _, _, hc₆⟩ := riemaconSCGrowth_bounds hξ₁ hK
  change 0 < c at hc
  change c ≤ 1 / 6 at hc₆
  have ht : 0 ≤ riemaconSCTolerance K c ε := by unfold riemaconSCTolerance; positivity
  have hr := riemaconSC_rate_aux hU hL hH hκ hγ hμ hD hξ hK ht hX hdiam hf hp hrun N le_rfl
  have hdecay := riemaconSC_decay_from_budget hγ hc (hc₆.trans (by norm_num)) hε hN
  have hfirst : (1 + c)⁻¹ ^ N * (5 * dist (x 0) p ^ 2 / (9 * γ)) ≤ 5 / 18 * ε := by
    have he : 5 * dist (x 0) p ^ 2 / (9 * γ) = 5 / 9 * (dist (x 0) p ^ 2 / γ) := by ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hdecay (by norm_num : (0 : ℝ) ≤ 5 / 9)]
  have hcoef : (K + 1) / K ≤ 10 / 9 := by rw [div_le_iff₀ hK₀]; linarith only [hK₉]
  have hprod : (1 + c) * ((K + 1) / K) ≤ 35 / 27 := calc
    _ ≤ (7 / 6) * (10 / 9) := mul_le_mul (by linarith only [hc₆]) hcoef (by positivity) (by norm_num)
    _ = _ := by norm_num
  have hsecond : ((1 + c) * (2 * (K + 1)) * riemaconSCTolerance K c ε) / c ≤ 35 / 54 * ε := by
    have he : ((1 + c) * (2 * (K + 1)) * riemaconSCTolerance K c ε) / c =
        ((1 + c) * ((K + 1) / K)) * (ε / 2) := by
      unfold riemaconSCTolerance
      field_simp
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ε / 2)]
  change f (y N) - f p ≤ (1 + c)⁻¹ ^ N * (5 * dist (x 0) p ^ 2 / (9 * γ)) +
    ((1 + c) * (2 * (K + 1)) * riemaconSCTolerance K c ε) / c at hr
  linarith only [hr, hfirst, hsecond, hε]

/-- The cap used in the paper changes the condition number to `max{1/(γ μbar), 9ξ}`. -/
theorem riemaconSCCondition_cap {γ ξ μbar : ℝ} (hγ : 0 < γ) (hξ : 1 ≤ ξ) (hμbar : 0 < μbar) :
    let μ := riemaconSCModulus γ ξ μbar
    0 < μ ∧ riemaconSCCondition γ μ = max (riemaconSCCondition γ μbar) (9 * ξ) := by
  intro μ
  have hξ₀ : 0 < ξ := by linarith only [hξ]
  have hd : 0 < 9 * ξ * γ := by positivity
  refine ⟨lt_min hμbar (inv_pos.mpr hd), ?_⟩
  by_cases h : μbar ≤ (9 * ξ * γ)⁻¹
  · have h' : 9 * ξ ≤ (γ * μbar)⁻¹ := by
      have hh := h
      rw [← one_div, le_div_iff₀ hd] at hh
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith only [hh]
    simp only [μ, riemaconSCModulus, riemaconSCCondition, min_eq_left h, max_eq_left h']
  · have hh : (9 * ξ * γ)⁻¹ ≤ μbar := le_of_not_ge h
    rw [← one_div, div_le_iff₀ hd] at hh
    have h' : (γ * μbar)⁻¹ ≤ 9 * ξ := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith only [hh]
    simp only [μ, riemaconSCModulus, riemaconSCCondition, min_eq_right (le_of_not_ge h), max_eq_right h']
    field_simp

/-- **Theorem 7 with the paper's cap.** Specialize the rate to the effective modulus and the
absolute tolerance of Algorithm 4. -/
theorem riemaconSC_accuracy_capped_aux {κmin κmax γ μbar D ξ ε : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hμbar : 0 < μbar) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) (hε : 0 < ε)
    {X : Set M} (hX : GConvexSet X) (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f μbar) {p : M} (hp : p ∈ X)
    {N : ℕ} {x q y : ℕ → M} {w : ∀ k, T (y k)} :
    let μ := riemaconSCModulus γ ξ μbar
    let K := riemaconSCCondition γ μ
    let c := riemaconSCGrowth ξ K
    IsRiemaconSCRun X f γ μ D ξ (riemaconSCTolerance K c ε) N x q y w →
    Real.logb 2 (2 * dist (x 0) p ^ 2 / (γ * ε)) ≤ c * (N : ℝ) → f (y N) - f p ≤ ε := by
  intro μ K c hrun hN
  have hξ₁ := (riemacon_penalty_bounds κmin hD).1.trans hξ
  obtain ⟨hpos, hcap⟩ := riemaconSCCondition_cap hγ hξ₁ hμbar
  have hK : 9 * ξ ≤ riemaconSCCondition γ μ := by
    change riemaconSCCondition γ μ = _ at hcap
    rw [hcap]
    exact le_max_right _ _
  have hμle : μ ≤ μbar := min_le_left _ _
  have hf' : StronglyGeodesicallyConvexOn X f μ := by
    intro a ha b hb s hs
    have hbnd := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμle (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (dist a b)))
    linarith only [hf a ha b hb s hs, hbnd]
  exact riemaconSC_accuracy_aux hU hL hH hκ hγ hpos hD hξ hK hε hX hdiam hf' hp hrun hN

end Lemmata.RiemannianMinMax
