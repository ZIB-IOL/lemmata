module

public import Lemmata.ThreeSpaceNine.AngularTraceSpace
public import Lemmata.ThreeSpaceNine.HaarChords

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- At one fixed endpoint height the other endpoint is parametrized by its
height and a shifted longitude. Its law stays uniform on the sphere. -/
noncomputable def fanPoint {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (b : ℝ)
    (p : ℝ × AngularCircle) : UnitSphere := chartLeft hε sign U 0 ((p.1,b),p.2)

private theorem continuous_fanPoint {ε : ℝ} (hε : 0 < ε) (sign : Bool) :
    Continuous (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) => fanPoint hε sign q.1.1 q.1.2 q.2) := by
  have harg : Continuous (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) => ((0:ℝ),(q.2.1,q.1.2))) := by fun_prop
  have hc : Continuous (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) => branchAngle ε sign 0 (q.2.1,q.1.2)) :=
    by
      change Continuous ((fun z : ℝ × (ℝ × ℝ) => branchAngle ε sign z.1 z.2) ∘ (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) => ((0:ℝ),(q.2.1,q.1.2))))
      exact Continuous.comp (continuous_branchAngle hε sign) harg
  change Continuous (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) => rotate q.1.1
    (sphereLatitude (q.2.1,q.2.2+branchAngle ε sign 0 (q.2.1,q.1.2))))
  have hx : Continuous (fun q : (FrameGroup × ℝ) × (ℝ × AngularCircle) =>
    (q.2.1,q.2.2+branchAngle ε sign 0 (q.2.1,q.1.2))) :=
    (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add hc)
  exact continuous_rotate.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_sphereLatitude.comp hx))

theorem fanPoint_law {ε : ℝ} (hε : 0 < ε) (sign : Bool) (U : FrameGroup) (b : ℝ) :
    MeasurePreserving (fanPoint hε sign U b) (heightLaw.prod angleLaw) surface := by
  let shift (p : ℝ × AngularCircle) := (p.1,p.2+branchAngle ε sign 0 (p.1,b))
  have harg : Continuous (fun t : ℝ => ((0:ℝ),(t,b))) := by fun_prop
  have hc : Continuous (fun t : ℝ => branchAngle ε sign 0 (t,b)) :=
    by
      change Continuous ((fun z : ℝ × (ℝ × ℝ) => branchAngle ε sign z.1 z.2) ∘ (fun t : ℝ => ((0:ℝ),(t,b))))
      exact Continuous.comp (continuous_branchAngle hε sign) harg
  have hs : MeasurePreserving shift (heightLaw.prod angleLaw) (heightLaw.prod angleLaw) :=
    (MeasurePreserving.id heightLaw).skew_product (g := fun h a => a+branchAngle ε sign 0 (h,b))
      (measurable_snd.add (hc.measurable.comp measurable_fst))
      (.of_forall fun h => (measurePreserving_add_right angleLaw _).map_eq)
  exact (measurePreserving_rotate U).comp (sphereLatitude_law.comp hs)

/-- A positive angular trace excludes its own ambient class at almost every
unit neighbor represented in a transverse height chart. -/
theorem IsAngularTraceAt.fan_exclusion {k : ℕ} {C : SpherePalette k} {V : FrameGroup}
    {T : AngularTrace k} (ht : IsAngularTraceAt C V T) (i : Fin k)
    {ε : ℝ} (hε : 0 < ε) (sign : Bool) :
    ∀ᵐ p ∂heightLaw.prod angleLaw, RegularHeights ε 0 ((p.1,1/2),p.2) →
      fanPoint hε sign V (1/2) p ∈ C.carrier i → T.mass i p.2 = 0 := by
  obtain ⟨U,b,hU,hb,_,hw⟩ := ht
  let μ := heightLaw.prod angleLaw
  let f (n : ℕ) := circleVector C (U n) (b n) i
  let F (z : RealL2 angleLaw) := Lp.compMeasurePreserving _ (measurePreserving_snd (μ := heightLaw) (ν := angleLaw)) z
  let G (U : FrameGroup) (b : ℝ) := Lp.compMeasurePreserving _ (fanPoint_law hε sign U b) (C.vector i)
  have heF (z : RealL2 angleLaw) : (F z : ℝ × AngularCircle → ℝ) =ᵐ[μ] fun p => z p.2 :=
    Lp.coeFn_compMeasurePreserving _ _
  have heG (W : FrameGroup) (c : ℝ) : (G W c : ℝ × AngularCircle → ℝ) =ᵐ[μ]
      fun p => (C.carrier i).indicator (fun _ => (1:ℝ)) (fanPoint hε sign W c p) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans ((fanPoint_law hε sign W c).quasiMeasurePreserving.ae_eq_comp (C.vector_ae i))
  have hfR (n : ℕ) : ∀ᵐ p ∂μ, ‖F (f n) p‖ ≤ 1 := by
    filter_upwards [heF (f n),(measurePreserving_snd (μ := heightLaw)).quasiMeasurePreserving.ae
      (circleVector_range C (U n) (b n) i)] with p hp hv
    rw [hp,Real.norm_of_nonneg hv.1]; exact hv.2
  have hf0 : ∀ᵐ p ∂μ, 0 ≤ F (T.mass i) p := by
    filter_upwards [heF (T.mass i),(measurePreserving_snd (μ := heightLaw)).quasiMeasurePreserving.ae (T.range i)] with p hp hv
    rw [hp]; exact hv.1
  let mapFan (q : FrameGroup × ℝ) : C(ℝ × AngularCircle,UnitSphere) :=
    ⟨fanPoint hε sign q.1 q.2,(continuous_fanPoint hε sign).comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous mapFan := ContinuousMap.continuous_of_continuous_uncurry mapFan (continuous_fanPoint hε sign)
  have hg : Tendsto (fun n => G (U n) (b n)) atTop (𝓝 (G V (1/2))) :=
    (tendsto_const_nhds (x := C.vector i)).compMeasurePreservingLp
      ((hc.tendsto (V,1/2)).comp (hU.prodMk_nhds hb)) (fun n => fanPoint_law hε sign (U n) (b n))
      (fanPoint_law hε sign V (1/2)) (by norm_num)
  let S := {p : ℝ × AngularCircle | RegularHeights ε 0 ((p.1,1/2),p.2)}
  have hS : MeasurableSet S := ((regular_open ε).preimage (show Continuous
    (fun p : ℝ × AngularCircle => ((0:ℝ),((p.1,(1/2:ℝ)),p.2))) from
      continuous_const.prodMk ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))).measurableSet
  have H := ((hw i).pullback (measurePreserving_snd (μ := heightLaw))).ae_mul_zero hfR hf0 hg hS
  have hseq (n : ℕ) : ∀ᵐ p ∂μ, RegularHeights ε 0 ((p.1,b n),p.2) → F (f n) p * G (U n) (b n) p = 0 := by
    filter_upwards [heF (f n),heG (U n) (b n),(measurePreserving_snd (μ := heightLaw)).quasiMeasurePreserving.ae
      (circleVector_ae C (U n) (b n) i)] with p h₁ h₂ h₃ hreg
    rw [h₁,h₂]
    change f n p.2 = _ at h₃
    rw [h₃]
    by_cases hi : p.2 ∈ chartClass C (U n) (b n) i
    · have hnot : fanPoint hε sign (U n) (b n) p ∉ C.carrier i := by
        intro he
        apply C.independent i _ he _ hi
        have hd := chartLeft_unit hε sign (U n) 0 ((p.1,b n),p.2) hreg
        change dist (fanPoint hε sign (U n) (b n) p : Space) (rotate (U n) (sphereLatitude (b n,p.2)) : Space) = 1
        simpa [fanPoint,chartRight,rightEndpoint] using hd
      simp [hnot]
    · simp [hi]
  have hz : ∀ᵐ p ∂μ, p ∈ S → ∀ᶠ n in atTop, F (f n) p * G (U n) (b n) p = 0 := by
    filter_upwards [ae_all_iff.mpr hseq] with p hp hreg
    have Hc : Continuous (fun c : ℝ => ((0:ℝ),((p.1,c),p.2))) :=
      continuous_const.prodMk ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    exact (hb.eventually (((regular_open ε).preimage Hc).mem_nhds hreg)).mono fun n hn => hp n hn
  filter_upwards [H hz,heF (T.mass i),heG V (1/2)] with p hp hf hg hreg hi
  have hzero : F (T.mass i) p * G V (1/2) p = 0 := hp hreg
  simpa only [hf,hg,Set.indicator_of_mem hi,mul_one] using hzero

end Lemmata.ThreeSpaceNine
