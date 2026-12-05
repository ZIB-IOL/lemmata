module

public import Lemmata.ThreeSpaceNine.WeakMotion
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : ℝ≥0∞}

/-- Composition on square-integrable representatives when the pushforward
law is bounded by a fixed multiple of the reference measure. -/
noncomputable def boundedPull {T : X → Y} (hm : Measurable T) (hk : K ≠ ⊤)
    (h : μ.map T ≤ K • ν) : RealL2 ν →L[ℝ] RealL2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ T (show MeasurePreserving T μ (μ.map T) from ⟨hm,rfl⟩)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hk h)

theorem boundedPull_ae {T : X → Y} (hm : Measurable T) (hk : K ≠ ⊤) (h : μ.map T ≤ K • ν)
    (f : RealL2 ν) : (boundedPull hm hk h f : X → ℝ) =ᵐ[μ] f ∘ T := by
  let mp : MeasurePreserving T μ (μ.map T) := ⟨hm,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving _ mp).trans
    (mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul hk h f))

theorem boundedPull_norm_le {T : X → Y} (hm : Measurable T) (hk : K ≠ ⊤) (h : μ.map T ≤ K • ν)
    (f : RealL2 ν) : ‖boundedPull hm hk h f‖ ≤ K.toReal ^ ((1 / (2:ℝ≥0∞)).toReal) * ‖f‖ := by
  let L : RealL2 ν →L[ℝ] RealL2 (μ.map T) := Lp.LpToLpOfMeasureLeSMul hk h
  change ‖Lp.compMeasurePreserving T _ (L f)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right (Lp.norm_LpToLpOfMeasureLeSMul_le hk h) (norm_nonneg _))

/-- A fixed square-integrable test converges strongly under pointwise
convergent maps with uniformly bounded pushforward densities. -/
theorem tendsto_boundedPull [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [ν.WeaklyRegular] {T : ℕ → X → Y} {S : X → Y}
    (hm : ∀ n, Measurable (T n)) (hs : Measurable S) (hk : K ≠ ⊤)
    (hT : ∀ n, μ.map (T n) ≤ K • ν) (hS : μ.map S ≤ K • ν)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (S x))) (f : RealL2 ν) :
    Tendsto (fun n => boundedPull (hm n) hk (hT n) f) atTop (𝓝 (boundedPull hs hk hS f)) := by
  let L (n : ℕ) := boundedPull (hm n) hk (hT n)
  let M := boundedPull hs hk hS
  let k : ℝ≥0 := ⟨K.toReal ^ ((1/(2:ℝ≥0∞)).toReal),Real.rpow_nonneg ENNReal.toReal_nonneg _⟩
  have he := LipschitzWith.uniformEquicontinuous (fun n u => L n u) k (fun n =>
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_eq_norm,← map_sub]; exact boundedPull_norm_le ..)
  have hc : IsClosed {u | Tendsto (fun n => L n u) atTop (𝓝 (M u))} :=
    he.equicontinuous.isClosed_setOfPred_tendsto M.continuous
  refine (ContinuousMap.toLp_denseRange ℝ ν ℝ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).induction_on f hc ?_
  intro g
  let v : RealL2 ν := ContinuousMap.toLp 2 ν ℝ g
  have half (A : X → Y) (ha : Measurable A) (hdom : μ.map A ≤ K • ν) :
      (boundedPull ha hk hdom v : X → ℝ) =ᵐ[μ] fun x => g (A x) :=
    (boundedPull_ae _ _ _ _).trans ((show QuasiMeasurePreserving A μ ν from
      ⟨ha,Measure.absolutelyContinuous_of_le_smul hdom⟩).ae_eq_comp (ContinuousMap.coeFn_toLp ν g))
  let err (n : ℕ) (x : X) := (g (T n x)-g (S x))^2
  have herr (n) : ‖L n v-M v‖^2 = ∫ x, err n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L n v) (M v), half (T n) (hm n) (hT n),half S hs hS] with x hx h1 h2
    change L n v x = _ at h1
    change M v x = _ at h2
    rw [hx,Pi.sub_apply,h1,h2,Real.inner_apply]; unfold err; ring
  have hconv : Tendsto (fun n => ∫ x, err n x ∂μ) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (2*‖g‖)^2)
      (F := err) (f := fun _ => 0)
      (fun n => (((g.continuous.measurable.comp (hm n)).sub (g.continuous.measurable.comp hs)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x => by
        dsimp only [err]
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith [g.norm_coe_le_norm (T n x),g.norm_coe_le_norm (S x)]))
      (hlim.mono fun x hx => by simpa [err] using (((g.continuous.tendsto _).comp hx).sub
        (tendsto_const_nhds (x := g (S x)))).pow 2)
    simpa using H
  apply tendsto_iff_dist_tendsto_zero.mpr
  have H := (Real.continuous_sqrt.tendsto 0).comp hconv
  simpa only [Function.comp_def,← herr,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using H

end Lemmata.ThreeSpaceNine
