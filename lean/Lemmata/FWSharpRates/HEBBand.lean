module

public import Lemmata.FWSharpRates.HEBAttract
public import Lemmata.FWSharpRates.HEBNeutral

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

noncomputable def hebNext (short : Bool) (p a L : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1*(1-hebGamma short p a L z.1 z.2*dD p z.1 z.2), hebPhi short p a (2/L) z.1 z.2)

noncomputable abbrev hebF (short : Bool) (p L : ℝ) :=
  transverseMap p (if short then 2/L else 1)

/-- The interior and radial decrement conditions needed at each actual step. -/
def HEBOneSafe (short : Bool) (p a L k : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ 0 < dD p z.1 z.2 ∧
  hebGamma short p a L z.1 z.2 ∈ Ioo (0:ℝ) 1 ∧
  hebGamma short p a L z.1 z.2*dD p z.1 z.2 < 1 ∧
  k ≤ hebMultiplier short p a (2/L) z.1 z.2*dD p z.1 z.2 ∧
  (z.1^(a-2/p)*rootTop z.2 (dD p z.1 z.2) (hebD p (a-2/p) z.1 z.2)*dD p z.1 z.2 < 1 ∧
  z.1^(a-2/p)*rootTop z.2 (dD p z.1 z.2) (hebD p (a-2/p) z.1 z.2) < 1)

/-- Conditions on a closed even-time interval. Its odd-time image may be wider. -/
structure HEBNeutralBand (short : Bool) (p a L C l r cap k : ℝ) : Prop where
  hlr : l<r
  hcap : 0<cap
  hk : 0<k
  both : ∀ z ∈ Ioc (0:ℝ) cap ×ˢ Icc l r,
    HEBOneSafe short p a L k z ∧ HEBOneSafe short p a L k (hebNext short p a L z)
  cont : ContinuousOn (fun z => hebNext short p a L (hebNext short p a L z))
    (Ioc (0:ℝ) cap ×ˢ Icc l r)
  faces : ∀ u ∈ Ioc (0:ℝ) cap,
    (hebNext short p a L (hebNext short p a L (u,l))).2 ≤ l ∧
    r ≤ (hebNext short p a L (hebNext short p a L (u,r))).2
  approx : ∀ ε>0, ∃ t>0, ∀ u∈Ioc (0:ℝ) t, ∀ y∈Icc l r,
    |(hebNext short p a L (hebNext short p a L (u,y))).2-hebF short p L (hebF short p L y)|≤ε
  contF2 : ContinuousOn (fun y => hebF short p L (hebF short p L y)) (Icc l r)
  outward : ∀ y ∈ Icc l r, y≠C →
    |y-C| < |hebF short p L (hebF short p L y)-C|

end Lemmata.FWSharpRates
