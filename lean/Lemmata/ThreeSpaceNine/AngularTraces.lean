module

public import Lemmata.ThreeSpaceNine.CircleSequences

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

private theorem angular_mass_zero {k : ℕ} {C : SpherePalette k} {U : ℕ → FrameGroup}
    {b : ℕ → ℝ} {i : Fin k} {T : AngularTrace k} (hw : WeakLimit (fun n => circleVector C (U n) (b n) i) (T.mass i))
    (hz : Tendsto (fun n => angleLaw.real (chartClass C (U n) (b n) i)) atTop (𝓝 0)) : T.mass i = 0 := by
  have he (n) : ⟪circleVector C (U n) (b n) i,oneL2 angleLaw⟫ = angleLaw.real (chartClass C (U n) (b n) i) := by
    simpa only [inter_univ,circleVector,oneL2] using L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (μ := angleLaw) (measurableSet_chartClass C (U n) (b n) i) MeasurableSet.univ
  have hlim := hw (oneL2 angleLaw)
  simp only [he] at hlim
  have hm := tendsto_nhds_unique hlim hz
  rw [real_inner_comm,oneL2,L2.inner_indicatorConstLp_one,setIntegral_univ] at hm
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ((integral_eq_zero_iff_of_nonneg_ae ((T.range i).mono fun _ h => h.1)
    ((Lp.memLp (T.mass i)).integrable (by norm_num))).mp hm)

theorem PersistentPairAt.avoiding_trace {k : ℕ} {C : SpherePalette k} {i j : Fin k} (V : FrameGroup)
    (hp : PersistentPairAt (C.carrier i) (C.carrier j) (rotate V northPole)) :
    ∃ T : AngularTrace k, IsAngularTraceAt C V T ∧ T.mass i = 0 ∧ T.mass j = 0 := by
  obtain ⟨U,hU,hgood,hi,hj⟩ := hp.avoiding_circles V
  obtain ⟨T,φ,hφ,hw⟩ := exists_angular_trace C hgood
  refine ⟨T,⟨U ∘ φ,fun _ => 1/2,hU.comp hφ.tendsto_atTop,tendsto_const_nhds,fun n => hgood (φ n),hw⟩,?_,?_⟩
  all_goals
    apply angular_mass_zero (hw _)
    have he (n) (l : Fin k) : chartClass C (U n) (1/2) l = (fun t => rotate (U n) (neighborCircle t)) ⁻¹' C.carrier l := by
      have hh (t : AngularCircle) : sphereLatitude ((1/2:ℝ),t) = neighborCircle t := by
        apply Subtype.ext; change latitude _ _ = latitude _ _; norm_num
      simp only [chartClass,hh]
    simp only [he]
  · change Tendsto (fun n => circleFraction (C.carrier i) (U (φ n))) _ _
    simp [hi]
  · exact hj.comp hφ.tendsto_atTop

end Lemmata.ThreeSpaceNine
