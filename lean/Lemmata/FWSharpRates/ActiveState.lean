module

public import Lemmata.AwayStepFW.Invariants
public import Lemmata.AwayStepFW.Pairwise

@[expose] public section

namespace Lemmata.FWSharpRates

open Lemmata.FrankWolfe Lemmata.AwayStepFW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A maintained short step preserves the finite representation on an arbitrary
convex domain. Only the current support and the newly queried atom enter the
finite ambient set in the archive's weighted-state invariants. -/
theorem curved_active_step {D : Set E} (hD : Convex ℝ D) {L : ℝ} (hL : 0 ≤ L)
    {g : StrongDual ℝ E} {x x' v a : E} {S S' : Finset E} {w w' : E → ℝ}
    (state : IsWeightedState S x S w) (inside : ∀ b ∈ S, b ∈ D)
    (hv : v ∈ D) (lm : ∀ b ∈ D, g v ≤ g b) (ha : a ∈ S)
    (worst : ∀ b ∈ S, g b ≤ g a)
    (step : IsAFWStep L g x S w v a x' S' w' ∨ IsPFWStep L g x S w v a x' S' w') :
    IsWeightedState S' x' S' w' ∧ (∀ b ∈ S', b ∈ D) ∧ x' ∈ D := by
  classical
  let V := insert v S
  have cold : IsWeightedState V x S w :=
    ⟨Finset.subset_insert _ _,state.2⟩
  have inV : ∀ b ∈ V, b ∈ D := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hs
    · exact hv
    · exact inside b hs
  have best : ∀ b ∈ V, g v ≤ g b := fun b hb => lm b (inV b hb)
  have vn : v ∈ V := Finset.mem_insert_self _ _
  have hot : IsWeightedState V x' S' w' := by
    rcases step with af | pf
    · exact Lemmata.AwayStepFW.Proof.afw_step_inv hL cold vn best ha worst af
    · exact Lemmata.AwayStepFW.Proof.pfw_step_inv hL cold vn best ha worst pf
  have member : ∀ b ∈ S', b ∈ D := fun b hb => inV b (hot.1 hb)
  exact ⟨⟨fun _ h => h,hot.2⟩,member,(convexHull_min (fun b hb => member b hb) hD) hot.mem_convexHull⟩

end Lemmata.FWSharpRates
