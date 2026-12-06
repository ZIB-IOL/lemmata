module

public import Lemmata.FWSharpRates.ActiveState
public import Lemmata.FWSharpRates.Anisotropic
public import Lemmata.FWSharpRates.Away
public import Lemmata.FWSharpRates.Cover
public import Lemmata.FWSharpRates.Critical
public import Lemmata.FWSharpRates.CriticalOn
public import Lemmata.FWSharpRates.HEBAll
public import Lemmata.FWSharpRates.HEBAttract
public import Lemmata.FWSharpRates.HEBBand
public import Lemmata.FWSharpRates.HEBClass
public import Lemmata.FWSharpRates.HEBContinuous
public import Lemmata.FWSharpRates.HEBGeometry
public import Lemmata.FWSharpRates.HEBLink
public import Lemmata.FWSharpRates.HEBLower
public import Lemmata.FWSharpRates.HEBMap
public import Lemmata.FWSharpRates.HEBNeutral
public import Lemmata.FWSharpRates.HEBNeutralTrack
public import Lemmata.FWSharpRates.HEBRepel
public import Lemmata.FWSharpRates.HEBRoot
public import Lemmata.FWSharpRates.HEBRun
public import Lemmata.FWSharpRates.HEBSafe
public import Lemmata.FWSharpRates.HEBSharp
public import Lemmata.FWSharpRates.HEBSmooth
public import Lemmata.FWSharpRates.HEBTwoLimit
public import Lemmata.FWSharpRates.HEBTwoLocal
public import Lemmata.FWSharpRates.IntervalCert
public import Lemmata.FWSharpRates.Inverse
public import Lemmata.FWSharpRates.InverseLag
public import Lemmata.FWSharpRates.InverseRate
public import Lemmata.FWSharpRates.Local
public import Lemmata.FWSharpRates.Matched
public import Lemmata.FWSharpRates.NeutralMap
public import Lemmata.FWSharpRates.Quadratic
public import Lemmata.FWSharpRates.Runs
public import Lemmata.FWSharpRates.Transfer
public import Lemmata.FWSharpRates.UpperComparison
public import Lemmata.FWSharpRates.WeakUpper

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

-- DOCS_BEGIN_MAIN
/-- In the plane a common exact/short-step trajectory attains the original
explicit asymptotic constant at every sufficiently small starting radius. -/
theorem planar_quadratic_witness {p : ℝ} (hp : 2 ≤ p) (h3 : p < 3) :
    ∃ cap > 0, ∀ u ∈ Ioc (0:ℝ) cap, ∃ y > 0, ∃ x v γ,
      x 0 = point 0 p u y ∧ IsELSRun (lpBall p 2) (projObj 0) x v γ ∧
      FixedShortRun (lpBall p 2) (projObj 0) 2 x v γ ∧
      Tendsto (fun t : ℕ => projObj 0 (x t)*(t:ℝ)^(p/(p-1))) atTop (𝓝 (lbConst p)) := by
  obtain ⟨cap,hcap,H⟩ := quadratic_both_rules 0 hp h3
  refine ⟨cap,hcap,fun u hu => ?_⟩
  obtain ⟨y,hy,_,⟨x,v,γ,he,hs,hi⟩,all⟩ := H u hu
  exact ⟨y,hy,x,v,γ,hi,he,hs,(all x v γ (Or.inl he) hi).1⟩
-- DOCS_END_MAIN

end Lemmata.FWSharpRates
