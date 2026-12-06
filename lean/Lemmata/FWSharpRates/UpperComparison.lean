module

public import Lemmata.FWSharpRates.Runs
public import Lemmata.FrankWolfe.Proof.StepRules
public import Lemmata.FWUniformlyConvex.Main

@[expose] public section

namespace Lemmata.FWSharpRates

open Lemmata.FrankWolfe Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Either rule used by the lower theorems supplies exactly the within-set
quadratic decrease used by the archive's uniform-convexity upper theorem. -/
theorem concrete_rules_sufficient {C : Set E} {f : E → ℝ} {L : NNReal}
    {x v : ℕ → E} {γ : ℕ → ℝ} (hc : Convex ℝ C)
    (hs : IsSmoothOn C f (L : ℝ)) (hl : 0 < L)
    (run : IsELSRun C f x v γ ∨ FixedShortRun C f (L : ℝ) x v γ) :
    IsShortStepRun C f L x v γ := by
  rcases run with ls | sh
  · exact Lemmata.FrankWolfe.Proof.els_run_is_short_step_run C f L x v γ hc hs ls
  · apply Lemmata.FrankWolfe.Proof.short_step_is_short_step_run C f L x v γ hc hs hl sh.1
    intro t
    rw [sh.2 t,min_comm,norm_sub_rev (x t)]

/-- The upper theorem of Kerdreux, d'Aspremont and Pokutta, with the
archive's exact burn-in and constants, applies to each of the two concrete
step rules. The upper entry uses ambient smoothness for this formulation. -/
theorem concrete_heb_upper {C : Set E} {f : E → ℝ} {L : NNReal} {α p μ θ : ℝ}
    {x v : ℕ → E} {γ : ℕ → ℝ} (compact : IsCompact C) (convex : Convex ℝ C)
    (uc : IsUniformlyConvexSet C α p) (hp : 2 ≤ p) (hα : 0 < α)
    (hl : 0 < L) (diam : 0 < Metric.diam C) (cv : ConvexOn ℝ univ f)
    (sm : IsSmooth f L) (heb : IsHolderErrorBound C f μ θ) (hm : 0 < μ)
    (ht : θ ∈ Ioc (0:ℝ) (1/2)) (run : IsELSRun C f x v γ ∨ FixedShortRun C f (L:ℝ) x v γ)
    {xStar : E} (star : xStar ∈ minimizers C f) {t : ℕ} (htime : 1 ≤ t) :
    let a := 1-2*θ/p
    let K := ((L:ℝ)*(μ/α)^(2/p))^(1/a)
    let T : ℤ := max (⌊Real.logb (1/2) (2*K/(L*Metric.diam C^2))⌋+2) 1
    ((t:ℤ)<T → f (x t)-f xStar ≤ L*Metric.diam C^2/2*(1/2)^(t-1)) ∧
    (T≤(t:ℤ) → f (x t)-f xStar ≤ K/(1+a/2*((t:ℝ)-T))^(1/a)) := by
  have smC : IsSmoothOn C f L := fun b _ d _ => sm.le_quadratic b d
  exact Lemmata.FWUniformlyConvex.heb_rate C f L α p μ θ x v γ compact convex uc hp hα
    (show (0:ℝ)<L from hl) diam cv sm heb hm ht
    (concrete_rules_sufficient convex smC hl run) xStar star t htime

end Lemmata.FWSharpRates
