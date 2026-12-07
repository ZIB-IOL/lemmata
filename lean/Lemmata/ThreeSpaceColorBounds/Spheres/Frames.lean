module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Lemmata.ThreeSpaceNine.RotationFractions

/-! Orthogonal averaging and density, generalized from Lemmata's
`ThreeSpaceColoring/Rotations`, `FrameDensity`, and `ThreeSpaceNine/RotationFractions`. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open Lemmata.ThreeSpaceColoring (reciprocalRadius reciprocalRadius_pos)
open scoped ENNReal Topology RealInnerProductSpace
variable {m : ℕ}
/-- The orthogonal group of a finite-dimensional Euclidean space, equipped with its operator-norm topology. -/
noncomputable abbrev Frames (m : ℕ) := unitary ((E m) →L[ℝ] (E m))

private instance : ContinuousStar ((E m) →L[ℝ] (E m)) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance : CompactSpace (Frames m) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : (E m) →L[ℝ] (E m)) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  rw [mem_closedBall, dist_zero_right]
  apply U.opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using (Unitary.norm_map (⟨U, hU⟩ : (Frames m)) x).le

noncomputable instance : MeasurableSpace (Frames m) := borel (Frames m)
instance : BorelSpace (Frames m) := ⟨rfl⟩

instance : IsTopologicalGroup (Frames m) where
  continuous_mul := continuous_mul
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val

/-- Haar probability on the orthogonal group, invariant on both sides. -/
noncomputable def frameLaw (m : ℕ) : Measure (Frames m) := haarMeasure ⊤

instance : IsHaarMeasure (frameLaw m) := by unfold frameLaw; infer_instance
instance : IsProbabilityMeasure (frameLaw m) := ⟨haarMeasure_self (K₀ := ⊤)⟩

instance : (frameLaw m).IsMulRightInvariant := by
  constructor
  intro V
  have : IsProbabilityMeasure ((frameLaw m).map (· * V)) := Measure.isProbabilityMeasure_map_iff
    (measurable_id.mul measurable_const).aemeasurable |>.mpr inferInstance
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The action of an orthogonal frame on a direction. -/
def rotate (U : (Frames m)) (u : (S m)) : (S m) :=
  ⟨(U : (E m) →L[ℝ] (E m)) (u : E m), by
    simp [Unitary.norm_map]⟩

theorem rotate_mul (U V : (Frames m)) (u : (S m)) :
    rotate (U*V) u = rotate U (rotate V u) := rfl

theorem continuous_rotate : Continuous (Function.uncurry (rotate (m := m))) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

theorem exists_rotate (x y : (S m)) : ∃ U : (Frames m), rotate U x = y := by
  let e : E m ≃ₗᵢ[ℝ] (E m) := (ℝ ∙ ((x : E m)-(y : E m)))ᗮ.reflection
  use Unitary.linearIsometryEquiv.symm e
  apply Subtype.ext
  exact Submodule.reflection_sub (by simp : ‖(x : E m)‖ = ‖(y : E m)‖)


/-- The area probability is the uniform orbit of a pole. -/
noncomputable def pole (m : ℕ) : S (m+1) :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

noncomputable def area (m : ℕ) : Measure (S (m+1)) :=
  (frameLaw (m+1)).map (fun U => rotate U (pole m))

theorem orbit_measurable (u : S m) : Measurable (fun U : Frames m => rotate U u) :=
  (continuous_rotate.comp (continuous_id.prodMk continuous_const)).measurable

instance : IsProbabilityMeasure (area m) :=
  Measure.isProbabilityMeasure_map_iff (orbit_measurable (pole m)).aemeasurable |>.mpr inferInstance

theorem frame_orbit_law (x : S (m+1)) : (frameLaw (m+1)).map (fun U => rotate U x) = area m := by
  obtain ⟨V, rfl⟩ := exists_rotate (pole m) x
  unfold area
  change (frameLaw (m+1)).map ((fun U => rotate U (pole m)) ∘ (· * V)) = _
  have hV : Measurable (fun U : Frames (m+1) => U * V) := measurable_id.mul measurable_const
  rw [← Measure.map_map (orbit_measurable (pole m)) hV,
    (measurePreserving_mul_right _ V).map_eq]

theorem measurePreserving_orbit (x : S (m+1)) :
    MeasurePreserving (fun U => rotate U x) (frameLaw (m+1)) (area m) :=
  ⟨orbit_measurable x, frame_orbit_law x⟩

theorem dist_rotate (U : Frames m) (x y : S m) : dist (rotate U x) (rotate U y) = dist x y :=
  (Unitary.linearIsometryEquiv U).dist_map x.val y.val

theorem dist_rotate_self (U : Frames m) (x : S m) : dist (rotate U x) x ≤ dist U 1 := by
  change dist (U.val x.val) x.val ≤ dist U.val (1 : Frames m).val
  rw [dist_eq_norm, dist_eq_norm]
  have H := (U.val - (1 : Frames m).val).le_opNorm x.val
  rwa [mem_sphere_zero_iff_norm.mp x.prop, mul_one] at H
instance : HasBesicovitchCovering (Frames (m+1)) := by
  obtain ⟨N,t,ht,h⟩ := HasBesicovitchCovering.no_satelliteConfig (α := (E (m+1)) →L[ℝ] (E (m+1)))
  exact ⟨N,t,ht,⟨fun s => h.false ⟨fun i => (s.c i).val,s.r,s.rpos,s.h,s.hlast,s.inter⟩⟩⟩

theorem frame_dist_right (U V W : (Frames (m+1))) : dist (U*W) (V*W) = dist U V := by
  have le (a b c : (Frames (m+1))) : dist (a*c) (b*c) ≤ dist a b := by
    change dist (a.val*c.val) (b.val*c.val) ≤ dist a.val b.val
    rw [dist_eq_norm,dist_eq_norm]
    rw [← sub_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [mul_apply_eq_comp,Function.comp_apply,Unitary.norm_map] using
      (a.val-b.val).le_opNorm (c.val x)
  exact le_antisymm (le _ _ _) (by simpa only [mul_assoc,mul_inv_cancel,mul_one] using le (U*W) (V*W) W⁻¹)

/-- Proportion of frames near the identity carrying the point into the given class. -/
noncomputable def frameFraction (S : Set (Spheres.S (m+1))) (r : ℝ) (x : (Spheres.S (m+1))) : ℝ :=
  (frameLaw (m+1)).real (((fun U => rotate U x) ⁻¹' S) ∩ closedBall 1 r) / (frameLaw (m+1)).real (closedBall 1 r)

theorem measurable_frameFraction {S : Set (Spheres.S (m+1))} (hS : MeasurableSet S) (r : ℝ) :
    Measurable (frameFraction S r) := by
  let T : Set ((Spheres.S (m+1)) × (Frames (m+1))) := {p | rotate p.2 p.1 ∈ S ∧ p.2 ∈ closedBall 1 r}
  have hm : MeasurableSet T := (hS.preimage (continuous_rotate.measurable.comp measurable_swap)).inter
    (measurableSet_closedBall.preimage measurable_snd)
  exact (measurable_measure_prodMk_left (ν := (frameLaw (m+1))) hm).ennreal_toReal.div_const _

private theorem frameFraction_orbit (S : Set (Spheres.S (m+1))) (r : ℝ) (U : (Frames (m+1))) :
    frameFraction S r (rotate U (pole m)) =
      (frameLaw (m+1)).real (((fun V => rotate V (pole m)) ⁻¹' S) ∩ closedBall U r) /
        (frameLaw (m+1)).real (closedBall U r) := by
  have he : (· * U) ⁻¹' closedBall U r = closedBall 1 r := by
    ext V
    change dist (V*U) U ≤ r ↔ dist V 1 ≤ r
    rw [← frame_dist_right V 1 U,one_mul]
  simp only [frameFraction,measureReal_def]
  rw [← measure_preimage_mul_right (frameLaw (m+1)) U (((fun V => rotate V (pole m)) ⁻¹' S) ∩ closedBall U r),
    ← measure_preimage_mul_right (frameLaw (m+1)) U (closedBall U r),preimage_inter,he]
  rfl

/-- At almost every point of a Borel set the fraction of small rotations
preserving membership tends to one. -/
theorem ae_frameFraction_one {S : Set (Spheres.S (m+1))} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(area m), x ∈ S →
      Tendsto (fun n : ℕ => frameFraction S (1/((n:ℝ)+1)) x) atTop (𝓝 1) := by
  let T := (fun U : (Frames (m+1)) => rotate U (pole m)) ⁻¹' S
  have hT := hS.preimage (measurePreserving_orbit (pole m)).measurable
  have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => by change 0<1/((n:ℝ)+1); positivity⟩
  rw [← frame_orbit_law (pole m)]
  apply (ae_map_iff (measurePreserving_orbit (pole m)).measurable.aemeasurable (p := fun x => x ∈ S → _) (by
    simp only [imp_iff_not_or]
    exact hS.compl.union (measurableSet_tendsto (𝓝 1) (fun n : ℕ => measurable_frameFraction hS (1/((n:ℝ)+1)))))).mpr
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (frameLaw (m+1)) hT] with U hU
  intro hu
  have hmem : U ∈ T := hu
  have hlim : Tendsto (fun r => (frameLaw (m+1)) (T ∩ closedBall U r) / (frameLaw (m+1)) (closedBall U r)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [show U ∈ (fun V : (Frames (m+1)) => rotate V (pole m)) ⁻¹' S from hu, indicator_of_mem,Pi.one_apply] using hU
  simpa only [Function.comp_def,frameFraction_orbit,measureReal_def,ENNReal.toReal_div,ENNReal.toReal_one,T] using
    (ENNReal.continuousAt_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).tendsto.comp (hlim.comp hs)


noncomputable abbrev L2Space {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ
noncomputable abbrev fraction (A : Set (S (m+1))) (n : ℕ) (u : S (m+1)) :=
  frameFraction A (reciprocalRadius n) u

/-- At fixed radius a rotation-averaged Borel indicator is continuous in the
point, even when the unsmoothed indicator jumps. -/
theorem continuous_fraction {A : Set (S (m+1))} (hA : MeasurableSet A) (n : ℕ) :
    Continuous (fraction A n) := by
  let f : L2Space (area m) := indicatorConstLp 2 hA (measure_ne_top _ _) 1
  let orbit (u : (S (m+1))) : C((Frames (m+1)),(S (m+1))) :=
    ⟨fun U => rotate U u,continuous_rotate.comp (continuous_id.prodMk continuous_const)⟩
  have ho : Continuous orbit := ContinuousMap.continuous_of_continuous_uncurry orbit
    (continuous_rotate.comp continuous_swap)
  let L (u : (S (m+1))) := Lp.compMeasurePreserving _ (measurePreserving_orbit u) f
  have hL : Continuous L := (continuous_const (y := f)).compMeasurePreservingLp ho
    (fun u => measurePreserving_orbit u) (by norm_num)
  let B := closedBall (1 : (Frames (m+1))) (reciprocalRadius n)
  let w : L2Space (frameLaw (m+1)) := indicatorConstLp 2 (s := B) measurableSet_closedBall (measure_ne_top _ _) 1
  have he (u) : fraction A n u = ⟪w,L u⟫ / (frameLaw (m+1)).real B := by
    dsimp only [w]
    rw [L2.inner_indicatorConstLp_one]
    have ha := ((Lp.coeFn_compMeasurePreserving f (measurePreserving_orbit u)).trans
      ((measurePreserving_orbit u).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2)
        (hs := hA) (hμs := measure_ne_top _ _) (c := (1:ℝ)))))
    change (frameLaw (m+1)).real (((fun U => rotate U u) ⁻¹' A) ∩ B) / (frameLaw (m+1)).real B = _
    rw [integral_congr_ae (ae_restrict_of_ae ha)]
    have heq : A.indicator (fun _ => (1:ℝ)) ∘ (fun U => rotate U u) =
        ((fun U => rotate U u) ⁻¹' A).indicator (fun _ => 1) := by
      ext U
      by_cases h : rotate U u ∈ A <;> simp [h]
    rw [heq, ← Pi.one_def, integral_indicator_one (hA.preimage (measurePreserving_orbit u).measurable),
      measureReal_restrict_apply (hA.preimage (measurePreserving_orbit u).measurable)]
  simp_rw [funext he]
  exact (continuous_const.inner hL).div_const _


end Lemmata.ThreeSpaceColorBounds.Spheres
