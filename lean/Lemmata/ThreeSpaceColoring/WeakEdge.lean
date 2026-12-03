module

public import Lemmata.ThreeSpaceColoring.CompactNeighbor

/-! # Closedness of the edge constraint under bounded weak convergence -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory Set Filter Topology

theorem measurePreserving_orbit (x : UnitSphere) :
    MeasurePreserving (fun U => rotate U x) frameLaw surface :=
  ⟨continuous_rotate.measurable.comp (measurable_id.prodMk measurable_const), frame_orbit_law x⟩

theorem dist_rotate (V : FrameGroup) (x y : UnitSphere) :
    dist (rotate V x) (rotate V y) = dist x y :=
  (Unitary.linearIsometryEquiv V).isometry.dist_eq _ _

/-- All oriented unit chords lie in one orbit of the orthogonal group. -/
theorem exists_rotate_edge {x y : UnitSphere} (h : dist x y = 1) :
    ∃ V : FrameGroup, rotate V northPole = x ∧ rotate V (neighborCircle 0) = y := by
  obtain ⟨U,hu⟩ := exists_rotate northPole x
  let z := rotate U⁻¹ y
  have hz : rotate U z = y := by
    change rotate U (rotate U⁻¹ y) = y
    rw [← rotate_mul, mul_inv_cancel]
    rfl
  have hd : dist northPole z = 1 := by rw [← dist_rotate U, hu, hz, h]
  change ‖(northPole : Space) - (z : Space)‖ = 1 at hd
  have hn := congrArg (fun r : ℝ => r^2) hd
  simp only [norm_sub_sq_real, inner_north] at hn
  have hh : (z : Space) 2 = 1/2 := by simp at hn; linarith
  have he : neighborCircle (longitude z) = z := by
    apply Subtype.ext
    change latitude (1/2) (longitude z) = (z : Space)
    simpa only [hh] using latitude_height_longitude z
  exact ⟨U * axialFrame (longitude z), by rw [rotate_mul,axial_north,hu],
    by rw [rotate_mul,axial_neighbor,zero_add,he,hz]⟩

private theorem abs_unit {a : ℝ} (h : a ∈ Icc 0 1) : |a| ≤ 1 := by
  simpa only [abs_of_nonneg h.1] using h.2

private theorem integrable_edge {f g : UnitSphere → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) (x y : UnitSphere) :
    Integrable (fun U => f (rotate U x)*g (rotate U y)) frameLaw := by
  apply Integrable.of_bound ((hf.comp (measurePreserving_orbit x).measurable).mul
    (hg.comp (measurePreserving_orbit y).measurable)).aestronglyMeasurable 1
  refine .of_forall fun U => ?_
  change |f (rotate U x)*g (rotate U y)| ≤ 1
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (hf' _) (hg' _) (abs_nonneg _) zero_le_one

/-- Coordinatewise clipping gives bounded Borel representatives, including at exceptional points. -/
@[expose] noncomputable def clipped (b : RealL2 surface) (x : UnitSphere) := max 0 (min 1 (b x))

theorem measurable_clipped (b : RealL2 surface) : Measurable (clipped b) :=
  measurable_const.max (measurable_const.min (Lp.stronglyMeasurable b).measurable)

theorem clipped_range (b : RealL2 surface) (x) : clipped b x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem clipped_ae {b : RealL2 surface} (hb : ∀ᵐ x ∂surface, b x ∈ Icc 0 1) :
    clipped b =ᵐ[surface] b := hb.mono fun x hx => by
  simp [clipped, min_eq_right hx.2, max_eq_right hx.1]

/-- The positive support of each weak-limit coordinate avoids a random unit edge. -/
theorem weak_support_independent {k : ℕ} (C : ℕ → SpherePalette k) (a : Fin k)
    (b : RealL2 surface) (hb : ∀ᵐ x ∂surface, b x ∈ Icc 0 1)
    (hw : ∀ v, Tendsto (fun n => inner ℝ ((C n).vector a) v) atTop (𝓝 (inner ℝ b v))) :
    ∀ᵐ U ∂frameLaw, ¬ (0 < clipped b (rotate U northPole) ∧
      0 < clipped b (rotate U (neighborCircle 0))) := by
  classical
  let A (n : ℕ) := ((C n).carrier a).indicator (fun _ => (1 : ℝ))
  let B := clipped b
  let d (n : ℕ) (x : UnitSphere) := A n x - B x
  have hA (n) : Measurable (A n) := measurable_const.indicator ((C n).measurable a)
  have ha (n x) : A n x ∈ Icc 0 1 := by
    by_cases h : x ∈ (C n).carrier a <;> simp [A,h]
  have hB : Measurable B := measurable_clipped b
  have hba := clipped_range b
  have hd (n) : Measurable (d n) := (hA n).sub hB
  have hd' (n x) : |d n x| ≤ 1 := abs_le.mpr ⟨by dsimp [d,B]; linarith [(ha n x).1,(hba x).2],
    by dsimp [d,B]; linarith [(ha n x).2,(hba x).1]⟩
  have hw' (ν : Measure UnitSphere) [IsFiniteMeasure ν] (hν : ν ≪ surface) :
      Tendsto (fun n => ∫ x, d n x ∂ν) atTop (𝓝 0) := by
    have H := tendsto_integral_of_ac_weak (fun n => ((C n).vector_range a).mono fun _ h => abs_unit h)
      (hb.mono fun _ h => abs_unit h) hw hν
    have he (n) : (∫ x, d n x ∂ν) = (∫ x, (C n).vector a x ∂ν) - ∫ x, b x ∂ν := by
      change (∫ x, A n x - B x ∂ν) = _
      rw [integral_sub (Integrable.of_bound (hA n).aestronglyMeasurable 1
        (.of_forall fun x => abs_unit (ha n x))) (Integrable.of_bound hB.aestronglyMeasurable 1
        (.of_forall fun x => abs_unit (hba x))), integral_congr_ae (hν.ae_le ((C n).vector_ae a).symm),
        integral_congr_ae (hν.ae_le (clipped_ae hb))]
    simpa only [he,sub_self] using H.sub (tendsto_const_nhds (x := ∫ x, b x ∂ν))
  have ht := tendsto_neighbor_energy hd hd' hw'
  let Q (f g : UnitSphere → ℝ) := correlation f g northPole (neighborCircle 0)
  have h1 := tendsto_edge_cross hd hA hd' (fun n x => abs_unit (ha n x)) ht
  have h2 := tendsto_edge_cross hd (fun _ => hB) hd' (fun _ x => abs_unit (hba x)) ht
  have he (n) : Q (A n) (d n) + Q B (d n) = -Q B B := by
    have subR {f : UnitSphere → ℝ} (hf : Measurable f) (hf' : ∀ x, |f x| ≤ 1) :
        Q f (d n) = Q f (A n) - Q f B := by
      unfold Q correlation
      rw [← integral_sub (integrable_edge hf (hA n) hf' (fun x => abs_unit (ha n x)) _ _)
        (integrable_edge hf hB hf' (fun x => abs_unit (hba x)) _ _)]
      exact integral_congr_ae (.of_forall fun U => mul_sub ..)
    have hzero : Q (A n) (A n) = 0 := by
      apply integral_eq_zero_of_ae
      refine .of_forall fun U => ?_
      have he := dist_rotate U northPole (neighborCircle 0)
      rw [dist_north_neighbor] at he
      by_cases hx : rotate U northPole ∈ (C n).carrier a
      · have hy : rotate U (neighborCircle 0) ∉ (C n).carrier a :=
          fun hy => (C n).independent a _ hx _ hy he
        simp [A,hy]
      · simp [A,hx]
    rw [subR (hA n) (fun x => abs_unit (ha n x)), subR hB (fun x => abs_unit (hba x)), hzero,
      show Q (A n) B = Q B (A n) from correlation_edge_symm ..]
    ring
  have hz : Q B B = 0 := by
    have H : Tendsto (fun _ : ℕ => -(Q B B)) atTop (𝓝 0) := by
      have H : Tendsto (fun n => Q (A n) (d n) + Q B (d n)) atTop (𝓝 (0+0)) := h1.add h2
      simpa only [he,zero_add] using H
    simpa using (tendsto_nhds_unique tendsto_const_nhds H)
  have H := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun U =>
    mul_nonneg (hba (rotate U northPole)).1 (hba (rotate U (neighborCircle 0))).1)
    (integrable_edge hB hB (fun x => abs_unit (hba x)) (fun x => abs_unit (hba x)) ..)).mp hz
  exact H.mono fun U h hp => (mul_pos hp.1 hp.2).ne' h

end Lemmata.ThreeSpaceColoring
