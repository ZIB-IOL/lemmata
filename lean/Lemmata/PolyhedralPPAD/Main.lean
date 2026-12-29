module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareMain
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerMain
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleInstance
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleQueries
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.UpperMain
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Main
public import Lemmata.PolyhedralPPAD.Coding.CodeHullExact
public import Lemmata.PolyhedralPPAD.Coding.ParityCone
public import Lemmata.PolyhedralPPAD.Coding.RSSharp
public import Lemmata.PolyhedralPPAD.Coding.TensorExact
public import Lemmata.PolyhedralPPAD.Complexity.PDClassDoor
public import Lemmata.PolyhedralPPAD.Complexity.PDMember
public import Lemmata.PolyhedralPPAD.Complexity.PaperTM
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircSize
public import Lemmata.PolyhedralPPAD.Complexity.WeakReduction
public import Lemmata.PolyhedralPPAD.Geometry.CornerLemmas

public section

namespace Lemmata.PolyhedralPPAD.Coding

-- DOCS_BEGIN_MAIN
/-- The worst amplification is already present below any positive uncertainty cutoff. -/
theorem sharp_at_every_scale {I S : Type*} [Fintype I] [Nonempty I]
    [Fintype S] [DecidableEq S] [AddCommGroup S]
    {Q : Set (Fam I S)} {μ : I → ℝ} (hQ : DiffClosed Q) (hne : Q ≠ {word 0})
    (hμ : ∀ i, 0 < μ i) (hμ1 : ∑ i, μ i = 1) {η : ℝ} (hη : 0 < η) :
    sSup (uncRatios μ Q (fun a => a < η)) = sSup (uncRatios μ Q (fun _ => True)) := by
  obtain ⟨hall, hsmall⟩ := mfd_sup_below hQ hne hμ hμ1
  exact (hsmall η hη).trans hall.symm
-- DOCS_END_MAIN

end Lemmata.PolyhedralPPAD.Coding
