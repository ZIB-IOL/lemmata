module

public import Lemmata.ThreeSpaceNine.BoundedPullback
public import Lemmata.ThreeSpaceColoring.SphericalCoordinates
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

/-- An inverse Lipschitz bound controls the density of a real chart's image
law. The target set may be chosen separately from the source. -/
theorem real_chart_domination {I J : Set ℝ} {b : ℝ → ℝ} {K : ℝ≥0}
    (hm : Measurable b) (hmap : MapsTo b I J)
    (hinv : ∀ r ∈ I, ∀ t ∈ I, dist r t ≤ (K:ℝ) * dist (b r) (b t)) :
    (volume.restrict I).map b ≤ (K:ℝ≥0∞) • volume.restrict J := by
  let f : I → ℝ := fun r => b r
  have ha : AntilipschitzWith K f := AntilipschitzWith.of_le_mul_dist fun r t => hinv r r.prop t t.prop
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply hm hE,Measure.restrict_apply (hm hE),Measure.smul_apply,
    Measure.restrict_apply hE]
  have he : Subtype.val '' (f ⁻¹' (E ∩ J)) = b ⁻¹' E ∩ I := by
    ext x; constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨hz.1,z.prop⟩
    · rintro ⟨hx,hi⟩; exact ⟨⟨x,hi⟩,⟨hx,hmap hi⟩,rfl⟩
  have hv := (isometry_subtype_coe (s := I)).hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) (f ⁻¹' (E ∩ J))
  rw [hausdorffMeasure_real,he] at hv
  rw [hv]
  simpa only [hausdorffMeasure_real,ENNReal.rpow_one,ENNReal.coe_ofNat,smul_eq_mul] using
    ha.hausdorffMeasure_preimage_le (d := 1) (by norm_num) (E ∩ J)

noncomputable def chartDensity : ℝ≥0∞ := 2 * ENNReal.ofReal (2*π)

theorem chartDensity_ne_top : chartDensity ≠ ⊤ := by unfold chartDensity; finiteness

theorem circle_chart_domination {I : Set ℝ} {a : ℝ} {b : ℝ → ℝ}
    (hm : Measurable b) (hmap : MapsTo b I (Ioc a (a+2*π)))
    (hinv : ∀ r ∈ I, ∀ t ∈ I, dist r t ≤ 2 * dist (b r) (b t)) :
    (volume.restrict I).map (fun r => (b r : AngularCircle)) ≤ chartDensity • angleLaw := by
  let c : ℝ → AngularCircle := (↑)
  have hc : Measurable c := (AddCircle.continuous_mk' (2*π)).measurable
  have H := Measure.map_mono (f := c) (real_chart_domination (K := 2) hm hmap hinv) hc
  rw [Measure.map_map hc hm,Measure.map_smul,(AddCircle.measurePreserving_mk (2*π) a).map_eq] at H <;> try exact hc.aemeasurable
  exact H.trans_eq (by change (2:ℝ≥0∞) • (ENNReal.ofReal (2*π) • angleLaw) = _; rw [smul_smul]; rfl)

/-- A weak sequence on fixed coordinates can be tested against a fixed
function pulled back by varying charts with uniformly bounded densities. -/
theorem chart_exclusion_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : X → AngularCircle} {T : ℕ → X → AngularCircle} {S : X → AngularCircle}
    (ha : Measurable a) (hm : ∀ n, Measurable (T n)) (hs : Measurable S)
    (hA : μ.map a ≤ chartDensity • angleLaw)
    (hT : ∀ n, μ.map (T n) ≤ chartDensity • angleLaw) (hS : μ.map S ≤ chartDensity • angleLaw)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {u : ℕ → RealL2 angleLaw} {v : RealL2 angleLaw} (hw : WeakLimit u v)
    (hr : ∀ n, ∀ᵐ t ∂angleLaw, ‖u n t‖ ≤ 1) (hv : ∀ᵐ t ∂angleLaw, 0 ≤ v t)
    (g : RealL2 angleLaw) (hz : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, u n (a x) * g (T n x) = 0) :
    ∀ᵐ x ∂μ, v (a x) * g (S x) = 0 := by
  let L := boundedPull ha chartDensity_ne_top hA
  let M (n : ℕ) := boundedPull (hm n) chartDensity_ne_top (hT n)
  let N := boundedPull hs chartDensity_ne_top hS
  have hq : QuasiMeasurePreserving a μ angleLaw := ⟨ha,Measure.absolutelyContinuous_of_le_smul hA⟩
  have hc := (hw.map L).ae_mul_zero (g := fun n => M n g) (c := N g)
    (fun n => by filter_upwards [boundedPull_ae ha chartDensity_ne_top hA (u n),hq.ae (hr n)] with x he hx; exact he.symm ▸ hx)
    (by filter_upwards [boundedPull_ae ha chartDensity_ne_top hA v,hq.ae hv] with x he hx; exact he.symm ▸ hx)
    (tendsto_boundedPull hm hs chartDensity_ne_top hT hS hlim g) MeasurableSet.univ
    (by
      filter_upwards [ae_all_iff.mpr (fun n => boundedPull_ae ha chartDensity_ne_top hA (u n)),
        ae_all_iff.mpr (fun n => boundedPull_ae (hm n) chartDensity_ne_top (hT n) g),hz] with x hx hy hz _
      filter_upwards [hz] with n hn
      exact (hx n).symm ▸ (hy n).symm ▸ hn)
  filter_upwards [hc,boundedPull_ae ha chartDensity_ne_top hA v,boundedPull_ae hs chartDensity_ne_top hS g] with x hx hu hg
  have h := hx trivial
  change L v x = v (a x) at hu
  change N g x = g (S x) at hg
  rwa [← hu,← hg]

end Lemmata.ThreeSpaceNine
