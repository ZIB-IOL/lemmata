module

public import Lemmata.RiemannianMinMax.Statement

public section

namespace Lemmata.RiemannianMinMax.Proof

open Lemmata.Riemannian
open scoped RealInnerProductSpace

/-- Strong monotonicity on one slice, with the two first-order optimality conditions. -/
theorem min_response_dist : MinResponseDist := by
  intro M _ T _ _ _ N _ X f g μ L B₁ B₂ y z a b hX hμ hcvx hs₁ hs₂ hcross ha hb
  have hmono := hcvx.mul_sq_dist_le_inner ha.1 hb.1
  have haopt := hs₁.inner_nonneg_of_isMinOn hX ha.1 ha.2 hb.1
  have hbopt := hs₂.inner_nonneg_of_isMinOn hX hb.1 hb.2 ha.1
  have ht : ⟪transport b a (g b z), logMap a b⟫ ≤ 0 := by
    rw [inner_transport, transport_logMap, inner_neg_right]
    exact neg_nonpos.mpr hbopt
  have hcs := real_inner_le_norm (transport b a (g b y) - transport b a (g b z)) (logMap a b)
  rw [← map_sub, norm_transport, norm_logMap, map_sub, inner_sub_left] at hcs
  rw [inner_sub_left] at hmono
  have hmul := mul_le_mul_of_nonneg_right hcross (dist_nonneg (x := a) (y := b))
  have hd : μ * dist a b ^ 2 ≤ L * dist y z * dist a b := by
    linarith only [hmono, haopt, ht, hcs, hmul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  by_cases h : dist a b = 0
  · rw [h, zero_mul]
    exact (norm_nonneg _).trans hcross
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne dist_nonneg (Ne.symm h))
    nlinarith only [hd]

theorem max_response_dist : MaxResponseDist := by
  intro M _ N _ S _ _ _ Y f g μ L B₁ B₂ x z a b hY hμ hcvx hs₁ hs₂ hcross ha hb
  refine min_response_dist Y (fun y x => -f x y) (fun y x => -g y x) μ L B₁ B₂ x z a b
    hY hμ hcvx hs₁ hs₂ ?_ ⟨ha.1, fun _ hy => neg_le_neg (ha.2 _ hy)⟩
    ⟨hb.1, fun _ hy => neg_le_neg (hb.2 _ hy)⟩
  have he : -g b x - (-g b z) = -(g b x - g b z) := by abel
  rwa [he, norm_neg]

end Lemmata.RiemannianMinMax.Proof
