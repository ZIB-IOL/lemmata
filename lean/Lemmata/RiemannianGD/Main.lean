module

public import Lemmata.RiemannianGD.Statement
public import Lemmata.RiemannianGD.Proof.Complexity
public import Lemmata.RiemannianGD.Proof.Subgradient

@[expose] public section

/-!
# Riemannian gradient descent: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem rgd_run_exists : RGDRunExists := fun grad η x₀ =>
  exists_run (fun _ x => -(η • grad x)) x₀

theorem step_inequality : StepInequality :=
  fun _ hU _ _ _ _ _ _ _ _ _ hc hs hy hy' hσ hstep hlam hζ =>
    step_inequality_aux hU hc hs hy hy' hσ hstep hlam hζ

theorem rgd_bounded : RGDBounded :=
  fun _ hU _ _ _ _ _ _ _ _ hc hs hmin hL hη hlam hζ hrun hx0 hstart t =>
    ⟨rgd_mem_closedBall hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t,
      rgd_antitone hU hc hs hmin hL hη hlam hζ hrun hx0 hstart (Nat.le_succ t),
      rgd_rate hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t⟩

theorem rgd_linear_rate : RGDLinear :=
  fun _ hU _ _ _ _ _ _ _ _ _ hc hs hmin hL hη hlam hζ hrun hx0 hstart hμ hsc t =>
    rgd_linear hU hc hs hmin hL hη hlam hζ hrun hx0 hstart hμ hsc t

theorem rgd_fejer_monotone : RGDFejer :=
  fun _ hU _ _ _ _ _ _ _ hc hs hmin hL hη hζ hrun hx0 t =>
    rgd_fejer hU hc hs hmin hL hη hζ hrun hx0 t

theorem zeta_golden : ZetaGolden := fun κ _ hR =>
  ⟨zeta_golden_le κ hR, one_add_golden_mul_sq_le (one_le_zeta κ hR)⟩

theorem rgd_iterates : RGDIterates := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  rgd_one_mem hU hL hc hs hg hrun hx0 t

theorem rgd_rate_convex : RGDRate := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  rgd_one_rate hU hL hc hs hg hrun hx0 t

theorem rgd_complexity : RGDComplexity :=
  fun _ hU _ _ _ _ _ _ _ hL hε hc hs hg hrun hx0 _ ht =>
    rgd_one_complexity hU hL hc hs hg hrun hx0 hε ht

theorem rgd_stronglyConvex : RGDStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ hL hμ hc hs hsc hg hrun hx0 t =>
    rgd_one_linear hU hL hc hs hg hrun hx0 hμ hsc t

theorem rgd_stronglyConvex_complexity : RGDStronglyConvexComplexity :=
  fun _ hU _ _ _ _ _ _ _ _ hL hμ hε hc hs hsc hg hrun hx0 _ ht =>
    rgd_one_linear_complexity hU hL hμ hc hs hsc hg hrun hx0 hε ht

theorem rgd_initialGap : RGDInitialGap :=
  fun _ hU _ _ _ _ _ _ _ _ hL hc1 hC hc hs hg hrun hx0 hgap t =>
    ⟨rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t,
      rgd_one_rate_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t⟩

theorem rgd_initialGap_stronglyConvex : RGDInitialGapStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ _ _ hL hc1 hC hμ hc hs hsc hg hrun hx0 hgap t =>
    rgd_one_linear_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap hμ hsc t

theorem rgd_hyperbolic : RGDHyperbolic :=
  fun κ hU f _ L R xs x hL hc hs hg hrun hx0 hgap t => by
    have h17 : (√17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have h0 : (0 : ℝ) ≤ √17 := Real.sqrt_nonneg 17
    have hc1 : (1 : ℝ) < 4 + √17 := by linarith
    have hC : (8 : ℝ) * (4 + √17) + 1 ≤ (4 + √17) ^ 2 := by nlinarith
    have hgap' : zeta κ R * (f (x 0) - f xs) ≤ 8 * L * R ^ 2 / 2 := by linarith
    exact ⟨rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap' t,
      rgd_one_rate_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap' t⟩

theorem rgd_zeta : RGDZeta := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  ⟨rgd_zeta_mem hU hL hc hs hg hrun hx0 t, rgd_zeta_rate hU hL hc hs hg hrun hx0 t⟩

theorem rgd_zeta_stronglyConvex : RGDZetaStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ hL hμ hc hs hsc hg hrun hx0 t =>
    rgd_zeta_linear hU hL hc hs hg hrun hx0 hμ hsc t

theorem rgd_zeta_steps : RGDZetaComplexity :=
  fun _ hU _ _ _ _ _ _ _ hL hε hc hs hg hrun hx0 _ =>
    ⟨fun ht => rgd_zeta_complexity hU hL hc hs hg hrun hx0 hε ht,
      fun _ hμ hsc ht => rgd_zeta_linear_complexity hU hL hμ hc hs hsc hg hrun hx0 hε ht⟩

theorem subgradient_method : SubgradientMethod :=
  fun _ hU _ _ _ _ _ _ _ _ hX hc hmin hG hη hN0 hrun hx0 hN =>
    ⟨fun _ ht => subgradient_mem hU hc hmin hG hη hrun hx0 hN ht,
      subgradient_average hU hX hc hmin hG hη hN0 hrun hx0 hN⟩

theorem subgradient_rate_average : SubgradientRate :=
  fun _ hU _ _ _ _ _ _ _ hX hc hmin hG hG0 hR hN0 hrun hx0 =>
    ⟨fun _ ht => subgradient_mem_of_step hU hc hmin hG hG0 hR hN0 hrun hx0 ht,
      subgradient_rate hU hX hc hmin hG hG0 hR hN0 hrun hx0⟩

theorem subgradient_steps : SubgradientComplexity :=
  fun _ hU _ _ _ _ _ _ _ _ hX hc hmin hG hG0 hR hN0 hε hrun hx0 hN =>
    subgradient_complexity hU hX hc hmin hG hG0 hR hN0 hrun hx0 hε hN
-- DOCS_END_MAIN

end Lemmata.RiemannianGD
