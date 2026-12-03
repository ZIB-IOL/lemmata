module

public import Lemmata.ThreeSpaceColoring.NeighborCircle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A mixed-density point of a periodic class -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Function Set

/-- At a maximum of the centered primitive, every symmetric interval has
density between half the period mean and half of one plus the mean. -/
theorem balanced_periodic_center {f : ℝ → ℝ} {T m : ℝ} (hT : 0 < T)
    (hp : Periodic f T) (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hb : ∀ x, f x ∈ Icc 0 1) (hm : (∫ t in 0..T, f t) = m*T) :
    ∃ x : ℝ, ∀ r > 0, m/2 ≤ (∫ t in (x-r)..(x+r), f t)/(2*r) ∧
      (∫ t in (x-r)..(x+r), f t)/(2*r) ≤ (1+m)/2 := by
  let F (x : ℝ) := (∫ t in 0..x, f t) - m*x
  have hc : Continuous F := (intervalIntegral.continuous_primitive hi 0).sub
    (continuous_const.mul continuous_id)
  have hper : Periodic F T := by
    intro x
    dsimp [F]
    rw [hp.intervalIntegral_add_eq_add 0 x hi,zero_add,hm]
    ring
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  have hmax' (z : ℝ) : F z ≤ F x := by
    obtain ⟨u,hu,he⟩ := hper.exists_mem_Ioc hT z 0
    rw [he]
    exact hmax ⟨hu.1.le,by simpa using hu.2⟩
  have hd (a b : ℝ) : F b - F a = (∫ t in a..b, f t) - m*(b-a) := by
    dsimp [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
    ring
  refine ⟨x,fun r hr => ?_⟩
  have hr' : 0 < 2*r := by positivity
  have hL := hd (x-r) x
  have hR := hd x (x+r)
  have hL' := hmax' (x-r)
  have hR' := hmax' (x+r)
  have hleft : (∫ t in (x-r)..x, f t) ≤ r := by
    have H := intervalIntegral.integral_mono (μ := volume) (a := x-r) (b := x)
      (by linarith) (hi _ _) (intervalIntegrable_const (c := (1:ℝ))) (fun z => (hb z).2)
    simpa using H
  have hright := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := x) (b := x+r)
    (by linarith) (fun u => (hb u).1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (x-r) x) (hi x (x+r)),
    le_div_iff₀ hr',div_le_iff₀ hr']
  constructor <;> nlinarith

end Lemmata.ThreeSpaceColoring
