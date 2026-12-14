module

public import Lemmata.RiemannianAcceleration.Proof.Mirror

@[expose] public section

/-! # Relative proximal accuracy and the affine model -/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian
open scoped RealInnerProductSpace

universe u v

variable {M : Type u} [MetricSpace M] {T : M → Type v} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

/-- **Warm start for Theorem 4.** Let `q` be the proximal point of `x`, and let `y` satisfy
the round-zero relative accuracy test. This gives bounds on both terms of the initial
potential when the two dual vectors are zero. -/
theorem riemacon_initial_prox {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0) {γ : ℝ} (hγ : 0 < γ)
    {x q y p : M} (hq : IsProximalPoint X f γ x q) (hp : p ∈ X)
    (hmin : ∀ z ∈ X, f p ≤ f z) (hy : y ∈ X)
    (hε : f y + dist y x ^ 2 / (2 * γ) ≤ f q + dist q x ^ 2 / (2 * γ) + dist x q ^ 2 / (78 * γ)) :
    f y - f p ≤ 20 * dist x p ^ 2 / (39 * γ) ∧ dist y p ^ 2 ≤ 2 * dist x p ^ 2 := by
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX hf hγ hq
  have hp' := hLower.prox_add_le_of_nonpos hκ hγ hsub hp
  have hy' := hLower.prox_add_le_of_nonpos hκ hγ hsub hy
  have hval := hmin q hq.1
  have ds : dist x q ^ 2 + dist q p ^ 2 ≤ dist x p ^ 2 := by
    rw [dist_comm q x, dist_comm p x] at hp'
    have h1 : (dist x q ^ 2 + dist q p ^ 2) / (2 * γ) ≤ dist x p ^ 2 / (2 * γ) := by
      rw [add_div]
      linarith only [hp', hval]
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h1
  have hd : dist y q ^ 2 ≤ dist x q ^ 2 / 39 := by
    have hyq : dist q y ^ 2 / (2 * γ) ≤ dist x q ^ 2 / (78 * γ) := by linarith only [hy', hε]
    rw [dist_comm q y, div_le_iff₀ (by positivity)] at hyq
    have eq : dist x q ^ 2 / (78 * γ) * (2 * γ) = dist x q ^ 2 / 39 := by
      field_simp
      ring
    rwa [eq] at hyq
  constructor
  · have h1 : dist x q ^ 2 / (78 * γ) ≤ dist x p ^ 2 / (78 * γ) :=
      div_le_div_of_nonneg_right (by linarith only [ds, sq_nonneg (dist q p)]) (by positivity)
    have h2 := hq.le hp
    rw [dist_comm p x] at h2
    have he : dist x p ^ 2 / (2 * γ) + dist x p ^ 2 / (78 * γ) =
        20 * dist x p ^ 2 / (39 * γ) := by field_simp; ring
    have hy0 : 0 ≤ dist y x ^ 2 / (2 * γ) := by positivity
    linarith only [h1, h2, he, hy0, hε]
  · have h1 : dist y p ^ 2 ≤ (dist y q + dist q p) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (dist_triangle y q p) _
    nlinarith only [h1, hd, ds, sq_nonneg (dist y q - dist q p), sq_nonneg (dist x q)]

/-- The perturbed affine lower model of Lemma 8 (first part), stated directly in
terms of logarithms. The proximal center `x` need not be feasible. -/
theorem riemacon_prox_model {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0) {γ : ℝ} (hγ : 0 < γ)
    {x q y p : M} (hq : IsProximalPoint X f γ x q) (hp : p ∈ X) :
    f y + ⟪proxDirection γ x y, logMap x p⟫ + dist y x ^ 2 / (2 * γ) -
      proxError f γ x q y p ≤ f p := by
  simp only [proxDirection, inner_neg_left, real_inner_smul_left, proxError, proxValue]
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX hf hγ hq p hp
  rw [real_inner_smul_left] at hsub
  norm_num only [zero_div, zero_mul, add_zero] at hsub
  have h1 := hLower.of_nonpos hκ x q p
  have h2 := hLower.of_nonpos hκ q x p
  rw [dist_comm x q] at h1
  have hh : dist q x ^ 2 ≤ ⟪logMap x q, logMap x p⟫ + ⟪logMap q x, logMap q p⟫ := by
    linarith only [h1, h2]
  have h3 := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hγ.le)
  have he : γ⁻¹ * dist q x ^ 2 = 2 * (dist q x ^ 2 / (2 * γ)) := by
    field_simp
  have hp0 : 0 ≤ dist q x ^ 2 / (2 * γ) := by positivity
  rw [he, mul_add] at h3
  rw [inner_sub_left, mul_sub]
  linarith only [hsub, h3, hp0]


private theorem riemacon_scalar_error {γ ξ Δ A a e K : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hB : 0 ≤ A + a / ξ) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hW : a ^ 2 ≤ 8 * γ / 9 * (ξ * A + a)) (hε : e ≤ Δ * K / (39 * γ)) :
    (A + a / ξ) * e + a ^ 2 / (Δ * γ * ξ) * e ≤ (A + a / ξ) * K / (18 * γ) := by
  let B := A + a / ξ
  have hcoef : a ^ 2 / (Δ * γ * ξ) ≤ (8 / 9) / Δ * B := calc
    _ ≤ (8 * γ / 9 * (ξ * A + a)) / (Δ * γ * ξ) :=
      div_le_div_of_nonneg_right hW (by positivity)
    _ = _ := by dsimp [B]; field_simp
  have hrat : (Δ + 8 / 9) / (39 * γ) ≤ 1 / (18 * γ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hΔ1 hγ.le, hγ]
  calc
    B * e + a ^ 2 / (Δ * γ * ξ) * e ≤ (B + (8 / 9) / Δ * B) * e := by
      rw [add_mul B ((8 / 9) / Δ * B) e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef he)
    _ ≤ (B + (8 / 9) / Δ * B) * (Δ * K / (39 * γ)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    _ = B * K * ((Δ + 8 / 9) / (39 * γ)) := by field_simp
    _ ≤ B * K / (18 * γ) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrat (mul_nonneg hB hK)

/-- The weighted error of Lemma 8. The coupling identity is in the tangent space at the
proximal center `x`. The lost part of the dual energy is that of the old, carried vector. -/
theorem riemacon_weighted_error {κmin κmax : ℝ} (hU : CosineUpper M κmin)
    (hLower : CosineLower M κmax) (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn X f 0) {γ ξ Δ A a : ℝ} (hγ : 0 < γ)
    (hξ : 1 ≤ ξ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hW : a ^ 2 ≤ 8 * γ / 9 * (ξ * A + a)) {x q y yp p : M}
    (hprox : IsRiemaconProx X f γ Δ x q y) {z : T x}
    (hcouple : A • logMap x yp + a • z = 0) :
    A * proxError f γ x q y yp + (a / ξ) * proxError f γ x q y p ≤
      (A + a / ξ) * dist y x ^ 2 / (18 * γ) + Δ * dualEnergy ξ z (logMap x p) := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ
  let e := proxValue f γ x y - proxValue f γ x q
  have he : 0 ≤ e := sub_nonneg.mpr (hprox.1.le hprox.2.1)
  have heq : e ≤ Δ * dist x q ^ 2 / (78 * γ) := by
    have hh := hprox.2.2
    dsimp [e]
    linarith only [hh]
  have hsub := hU.isSubgradientOn_of_isProximalPoint hX hf hγ hprox.1
  have hnear : dist y q ^ 2 ≤ 2 * γ * e := by
    have hg := hLower.prox_add_le_of_nonpos hκ hγ hsub hprox.2.1
    have hd : dist q y ^ 2 / (2 * γ) ≤ e := by
      unfold e proxValue
      linarith only [hg]
    rw [dist_comm q y, div_le_iff₀ (by positivity)] at hd
    linarith only [hd]
  have hlog := hLower.norm_logMap_sub_le hκ x y q
  have hlog' := (pow_le_pow_left₀ (norm_nonneg _) hlog 2).trans hnear
  have hq4 : dist y q ≤ dist x q / 4 := by
    have hd := hnear.trans (mul_le_mul_of_nonneg_left heq (show 0 ≤ 2 * γ by positivity))
    have he' : 2 * γ * (Δ * dist x q ^ 2 / (78 * γ)) = Δ * dist x q ^ 2 / 39 := by
      field_simp
      ring
    rw [he'] at hd
    apply (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp
    nlinarith only [hd, mul_le_mul_of_nonneg_right hΔ1 (sq_nonneg (dist x q)),
      sq_nonneg (dist x q)]
  have hxd : dist x q ≤ 4 / 3 * dist y x := by
    have h := dist_triangle x y q
    rw [dist_comm x y] at h
    linarith only [h, hq4]
  have hdxq : dist x q ^ 2 ≤ 2 * dist y x ^ 2 := by
    nlinarith only [pow_le_pow_left₀ dist_nonneg hxd 2, sq_nonneg (dist y x)]
  have hey : e ≤ Δ * dist y x ^ 2 / (39 * γ) := calc
    _ ≤ Δ * dist x q ^ 2 / (78 * γ) := heq
    _ ≤ Δ * (2 * dist y x ^ 2) / (78 * γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdxq hΔ.le) (by positivity)
    _ = _ := by ring
  let u := logMap x y - logMap x q
  have hc : A * ⟪u, logMap x yp⟫ + a * ⟪u, z⟫ = 0 := by
    simpa only [inner_add_right, real_inner_smul_right, inner_zero_right] using
      congrArg (fun w => ⟪u, w⟫) hcouple
  have hform : A * proxError f γ x q y yp + (a / ξ) * proxError f γ x q y p =
      (A + a / ξ) * e - (a / (γ * ξ)) * ⟪u, logMap x p - ξ • z⟫ := by
    change A * (e - γ⁻¹ * ⟪u, logMap x yp⟫) + (a / ξ) * (e - γ⁻¹ * ⟪u, logMap x p⟫) = _
    rw [inner_sub_right, real_inner_smul_right]
    field_simp
    linear_combination -ξ * hc
  have hY := riemacon_weighted_young (a := a) hγ hξ hΔ (p := logMap x p) (z := z) hlog'
  have hreal := riemacon_scalar_error hγ hξ0 hΔ hΔ1 (by positivity) he
    (sq_nonneg (dist y x)) hW hey
  rw [hform, sub_eq_add_neg, ← neg_mul]
  linarith only [hY, hreal]

end Lemmata.RiemannianAcceleration
