module

public import Lemmata.RiemannianMinMax.Proof.AbsoluteProx
public import Lemmata.RiemannianMinMax.Proof.AbsoluteTransport

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- The perturbed Lyapunov inequality for one absolute-error round, normalized by the old mass.
The comparator need only be feasible for this inequality. -/
theorem riemaconSC_step_aux {κmin κmax γ μ D ξ ε' : ℝ} (hU : CosineUpper M κmin)
    (hL : CosineLower M κmax) (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0)
    (hγ : 0 < γ) (hμ : 0 < μ) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ)
    (hK : 9 * ξ ≤ riemaconSCCondition γ μ) {X : Set M} (hX : GConvexSet X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, dist u v ≤ D) {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f μ)
    {yp x q y p : M} (hyp : yp ∈ X) (hp : p ∈ X) {w : T yp} {w' : T y}
    (hstep : IsRiemaconSCStep X f γ D ξ (riemaconSCCondition γ μ)
      (riemaconSCGrowth ξ (riemaconSCCondition γ μ)) ε' yp x q y w w') :
    let K := riemaconSCCondition γ μ
    let c := riemaconSCGrowth ξ K
    (1 + c) * riemaconSCNormalized f μ ξ p y w' ≤
      riemaconSCNormalized f μ ξ p yp w + (1 + c) * (2 * (K + 1)) * ε' := by
  intro K c
  have hξ₁ := (riemacon_penalty_bounds κmin hD).1.trans hξ
  have hξ₀ := zero_lt_one.trans_le hξ₁
  obtain ⟨hc, hscale, hs, _⟩ := riemaconSCGrowth_bounds hξ₁ hK
  change 0 < c at hc
  change 4 * ξ * K * c ^ 2 = 1 at hscale
  change ξ * c ≤ 1 / 6 at hs
  obtain ⟨hx, hprox, hw'⟩ := hstep
  let u := moveDual yp x (radialClip D w)
  let m := riemaconSCMirror K c u (logMap x y)
  change w' = moveDual x y m at hw'
  have hs₀ : 0 < ξ * c := mul_pos hξ₀ hc
  have hcouple := riemacon_coupling_identity (A := 1) (a := ξ * c) (add_pos zero_lt_one hs₀) hx
  change (1 : ℝ) • logMap x yp + (ξ * c) • u = 0 at hcouple
  rw [one_smul] at hcouple
  have hbefore : logMap x yp = (-(ξ * c)) • u := by
    calc
      _ = (logMap x yp + (ξ * c) • u) - (ξ * c) • u := by abel
      _ = _ := by rw [hcouple, zero_sub, neg_smul]
  have hmirror := riemaconSC_tangent_balance hξ₁ hK hc hscale hs u (logMap x y) (logMap x p)
  dsimp only at hmirror
  rw [← hbefore] at hmirror
  change _ ≤ 2 * dualEnergy ξ u (logMap x p) - 2 * (1+c) * dualEnergy ξ m (logMap x p) at hmirror
  have hmirror' := mul_le_mul_of_nonneg_left hmirror (by positivity : 0 ≤ μ / 4)
  have hmodel₁ := absolute_prox_model_aux hL hκ hX hμ hγ hf hprox hyp
  have hmodel₂ := absolute_prox_model_aux hL hκ hX hμ hγ hf hprox hp
  have hγ' : γ⁻¹ = μ * K := by dsimp [K, riemaconSCCondition]; field_simp
  have he : 2 / (γ * μ) + 2 = 2 * (K + 1) := by dsimp [K, riemaconSCCondition]; ring
  rw [proxDirection, inner_neg_left, real_inner_smul_left, hγ', he] at hmodel₁ hmodel₂
  have hweighted := mul_le_mul_of_nonneg_left hmodel₂ hc.le
  have hmove := riemaconSC_transport_aux hU hL hH hκ hD hξ hK hc hscale hs hx
    (hdiam yp hyp p hp) (hdiam y hprox.2.1 p hp)
  change dualEnergy ξ u (logMap x p) - (1+c) * dualEnergy ξ m (logMap x p) ≤
    dualEnergy ξ w (logMap yp p) - (1+c) * dualEnergy ξ (moveDual x y m) (logMap y p) at hmove
  rw [← hw'] at hmove
  have hmove' := mul_le_mul_of_nonneg_left hmove (by positivity : 0 ≤ μ / 2)
  unfold riemaconSCNormalized
  linarith only [hmodel₁, hweighted, hmirror', hmove']

/-- Every proximal output through the specified horizon is feasible. -/
theorem IsRiemaconSCRun.mem {X : Set M} {f : M → ℝ} {γ μ D ξ ε' : ℝ} {N n : ℕ}
    {x q y : ℕ → M} {w : ∀ k, T (y k)} (h : IsRiemaconSCRun X f γ μ D ξ ε' N x q y w)
    (hn : n ≤ N) : y n ∈ X :=
  match n with
  | 0 => h.2.1.2.1
  | n + 1 => (h.2.2.2 n (Nat.lt_of_succ_le hn)).2.1.2.1

end Lemmata.RiemannianMinMax
