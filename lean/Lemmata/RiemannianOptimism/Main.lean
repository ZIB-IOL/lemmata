module

public import Lemmata.RiemannianOptimism.Statement
public import Lemmata.RiemannianOptimism.Proof.Regret

@[expose] public section

/-!
# Riemannian implicit optimism: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem prox_optimality_gradient : ProxOptimalityGradient :=
  fun _ hU _ _ _ _ _ _ _ _ hX hs hη hq hy => inner_le_of_isProximalPoint hU hX hs hη hq hy

theorem prox_accuracy : ProxAccuracy :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ hX hf hη hp ha hval =>
    sq_dist_le_of_isProximalPoint hU hL hκ hX hf hη hp ha hval

theorem riod_step_exact : RIODStepExact :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hℓ hh ha hb hu =>
    ⟨riod_step_exact_aux hU hL hκ hX hη hμ hℓ hh ha hb hu,
      riod_step_exact_norm hU hL hκ hX hη hμ hℓ hh ha hb hu⟩

theorem riod_exact_regret : RIODExactRegret :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hℓ hh hrun hu N =>
    riod_exact_regret_aux hU hL hκ hX hη hμ hℓ hh hrun hu N

theorem riod_exact_dynamic : RIODExactDynamic :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ _ hX hD hη hμ hℓ hh hrun hu N =>
    riod_exact_dynamic_aux hU hL hκ hX hD hη hμ hℓ hh hrun hu N

theorem riod_step : RIODStep :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hμη hℓ hh hlip hstep hε
      hε4 hΔ hΔ1 hE hu =>
    ⟨riod_step_aux hU hL hH hκmin hκ hX hη hμ hμη hℓ hh hlip hstep hε hε4 hΔ hΔ1 hE hu,
      fun hC => riod_step_norm_aux hU hL hH hκmin hκ hX hη hμ hμη hℓ hh hlip hstep hε hε4 hΔ
        hΔ1 hE hu hC⟩

theorem riod_precision : RIODPrecision := fun _ L κ D G _ t hη hκ hD hγ0 hγ =>
  ⟨riodPrecision_nonneg hη t, two_mul_riodPrecision_lt hη L κ D G t,
    riodConstant_add_le hη hκ hD hγ0 hγ t⟩

theorem riod_dynamic_regret : RIODDynamicRegret :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hX hD0 hD hη hμ hμη hℓ hh hlip hrun
      hG hu N =>
    riod_regret_aux hU hL hH hκmin hκ hX hD0 hD hη hμ hμη hℓ hh hlip hrun hG hu N

theorem riod_regret : RIODRegret :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ _ _ _ _ _ _ u hX hD0 hD hη hℓ hh hlip hrun hG hu
      N => by
    have h := riod_regret_aux hU hL hH hκmin hκ hX hD0 hD hη le_rfl (by simp)
      (fun t => gConvexOn_iff.mp (hℓ t)) hh hlip hrun hG (u := fun _ => u) (fun _ => hu) N
    simp only [zero_div, zero_mul, add_zero, dist_self, Finset.sum_const_zero, mul_zero,
      zero_add] at h
    exact h
-- DOCS_END_MAIN

end Lemmata.RiemannianOptimism
