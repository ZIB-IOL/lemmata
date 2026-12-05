module

public import Lemmata.ThreeSpaceNine.ChordCharts
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- A latitude chart expressed by its center, cosine vector and sine vector. -/
abbrev CircleCoefficients := Space × Space × Space

noncomputable def evalCircle (A : CircleCoefficients) (t : ℝ) : Space :=
  A.1 + cos t • A.2.1 + sin t • A.2.2

noncomputable def circleCoefficients (U : FrameGroup) (b : ℝ) : CircleCoefficients :=
  let z := max (-1:ℝ) (min 1 b)
  let L : Space →L[ℝ] Space := U
  (z • L (northPole : Space),latitudeRadius z • L (EuclideanSpace.single (0:Fin 3) 1),
    latitudeRadius z • L (EuclideanSpace.single (1:Fin 3) 1))

theorem continuous_circleCoefficients : Continuous (Function.uncurry circleCoefficients) := by
  let z (p : FrameGroup × ℝ) := max (-1:ℝ) (min 1 p.2)
  have hz : Continuous z := continuous_const.max (continuous_const.min continuous_snd)
  have hr : Continuous (fun p => latitudeRadius (z p)) := continuous_sqrt.comp (continuous_const.sub (hz.pow 2))
  have hL (x : Space) : Continuous (fun p : FrameGroup × ℝ => (p.1:Space →L[ℝ] Space) x) :=
    (continuous_subtype_val.comp continuous_fst).clm_apply continuous_const
  exact (hz.smul (hL _)).prodMk ((hr.smul (hL _)).prodMk (hr.smul (hL _)))

theorem eval_circleCoefficients (U : FrameGroup) (b t : ℝ) :
    evalCircle (circleCoefficients U b) t = (rotate U (sphereLatitude (b,(t:AngularCircle))) : Space) := by
  let z := max (-1:ℝ) (min 1 b)
  let L : Space →L[ℝ] Space := U
  have he : z • (northPole : Space) + cos t • (latitudeRadius z • EuclideanSpace.single (0:Fin 3) (1:ℝ)) +
      sin t • (latitudeRadius z • EuclideanSpace.single (1:Fin 3) (1:ℝ)) = latitude z (t:AngularCircle) := by
    ext i
    fin_cases i <;> simp [latitude,latitudeRadius,northPole,Matrix.cons_val,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> first | change cos t * _ = _ * cos t; ring | change sin t * _ = _ * sin t; ring
  unfold evalCircle circleCoefficients
  change z • L _ + cos t • (latitudeRadius z • L _) + sin t • (latitudeRadius z • L _) = L (latitude z (t:AngularCircle))
  simpa only [map_add,map_smul] using congrArg L he

abbrev CirclePair := CircleCoefficients × CircleCoefficients

/-- Dot product along the source and target circles, with the target angle
last so its nonzero partial derivative defines the transverse branch. -/
noncomputable def circleIncidence (z : (CirclePair × ℝ) × ℝ) : ℝ :=
  ⟪evalCircle z.1.1.1 z.1.2,evalCircle z.1.1.2 z.2⟫

private theorem incidence_smooth : ContDiff ℝ 1 circleIncidence := by
  unfold circleIncidence evalCircle
  apply ContDiff.inner ℝ <;> fun_prop

private theorem base_incidence (U : FrameGroup) (r t : ℝ) :
    let A := circleCoefficients U (1/2)
    circleIncidence (((A,A),r),t) = 1/4+3/4*cos (r-t) := by
  intro A
  unfold circleIncidence
  dsimp only [A]
  rw [eval_circleCoefficients,eval_circleCoefficients]
  change ⟪(U:Space →L[ℝ] Space) _,(U:Space →L[ℝ] Space) _⟫ = _
  rw [Unitary.inner_map_map]
  change ⟪latitude (max (-1:ℝ) (min 1 (1/2))) (r:AngularCircle),latitude _ (t:AngularCircle)⟫ = _
  rw [inner_latitudes]
  have hr : latitudeRadius (1/2) * latitudeRadius (1/2) = 3/4 := by
    rw [← sq,latitudeRadius,Real.sq_sqrt (by norm_num)]; norm_num
  rw [min_eq_right (by norm_num),max_eq_right (by norm_num),hr,← AddCircle.coe_sub]
  change _ + 3/4*cos (r-t) = _
  ring

private theorem invertible_real_map {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x*L 1 := by simpa using L.map_smul x (1:ℝ)
  have hinj : Function.Injective L := fun x y hxy => mul_right_cancel₀ h (by simpa only [← he] using hxy)
  have hsurj : Function.Surjective L := fun y => ⟨y/L 1,by rw [he,div_mul_cancel₀ _ h]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj),rfl⟩

/-- Near any oriented unit chord on a neighbor circle, the perturbed unit
chord has a unique nearby target angle. At the base parameters the branch
is exactly translation by the angular step. -/
theorem exists_transverse_circle_branch (U : FrameGroup) (s δ : ℝ) (hc : cos δ = 1/3) :
    let A := circleCoefficients U (1/2)
    let P : CirclePair := (A,A)
    ∃ B : CirclePair × ℝ → ℝ, ContDiffAt ℝ 1 B (P,s) ∧ B (P,s) = s+δ ∧
      (∀ᶠ q in 𝓝 ((P,s),s+δ), circleIncidence q = 1/2 ↔ B q.1 = q.2) ∧
      (∀ᶠ r in 𝓝 s, B (P,r) = r+δ) := by
  intro A P
  let z := ((P,s),s+δ)
  let L := fderiv ℝ circleIncidence z
  have hF : ContDiffAt ℝ 1 circleIncidence z := incidence_smooth.contDiffAt
  have he (r t : ℝ) : circleIncidence ((P,r),t) = 1/4+3/4*cos (r-t) := base_incidence U r t
  have hz : circleIncidence z = 1/2 := by
    rw [show z = ((P,s),s+δ) from rfl,he,show s-(s+δ) = -δ by ring,cos_neg,hc]; norm_num
  have hsin : sin δ ≠ 0 := by intro h; have H := sin_sq_add_cos_sq δ; rw [h,hc] at H; norm_num at H
  have hd : HasDerivAt (fun t => circleIncidence ((P,s),t)) ((-3/4)*sin δ) (s+δ) := by
    simp_rw [he]
    have h := ((((Real.hasDerivAt_cos (s-(s+δ))).comp (s+δ)
      ((hasDerivAt_id (s+δ)).const_sub s)).const_mul (3/4)).const_add (1/4))
    convert h using 1 <;> simp [show s-(s+δ) = -δ by ring]
    ring
  let D := L ∘L ContinuousLinearMap.inr ℝ (CirclePair × ℝ) ℝ
  have hd' : HasDerivAt (fun t => circleIncidence ((P,s),t)) (D 1) (s+δ) :=
    ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp (s+δ) (hasFDerivAt_prodMk_right (P,s) (s+δ))).hasDerivAt
  have hD : D.IsInvertible := invertible_real_map (hd'.unique hd ▸ mul_ne_zero (by norm_num) hsin)
  let B := hF.implicitFunction one_ne_zero hD
  have hgraph := hF.eventually_apply_eq_iff_implicitFunction one_ne_zero hD
  rw [hz] at hgraph
  refine ⟨B,hF.contDiffAt_implicitFunction one_ne_zero hD,hF.implicitFunction_apply_self one_ne_zero hD,hgraph,?_⟩
  have hlim : Tendsto (fun r : ℝ => ((P,r),r+δ)) (𝓝 s) (𝓝 z) :=
    (continuous_const.prodMk continuous_id |>.prodMk (continuous_id.add continuous_const)).continuousAt.tendsto
  filter_upwards [hlim.eventually hgraph] with r hr
  apply hr.mp
  rw [he,show r-(r+δ) = -δ by ring,cos_neg,hc]; norm_num

end Lemmata.ThreeSpaceNine
