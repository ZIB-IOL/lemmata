module

public import Lemmata.ThreeSpaceColoring.FrameDensity

/-! # One-dimensional densities of spherical classes along the latitude flow -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped ENNReal

/-- Move a unit vector through a real angle about the vertical axis. -/
@[expose] noncomputable def turn (t : ℝ) (x : UnitSphere) := rotate (axialFrame (t : AngularCircle)) x

set_option maxHeartbeats 800000 in
theorem measurable_turn : Measurable (Function.uncurry turn) := by
  change Measurable ((fun p : UnitSphere × AngularCircle => rotate (axialFrame p.2) p.1) ∘
    fun p : ℝ × UnitSphere => (p.2, (p.1 : AngularCircle)))
  exact measurable_axial_action.comp (measurable_snd.prodMk ((show Measurable ((↑) : ℝ → AngularCircle) from AddCircle.measurable_mk').comp measurable_fst))

theorem turn_add (s t : ℝ) (x : UnitSphere) : turn (s+t) x = turn s (turn t x) := by
  apply Subtype.ext
  rw [turn,axial_eq_latitude]
  change _ = axialMap (s : AngularCircle) (rotate (axialFrame (t : AngularCircle)) x : Space)
  rw [axial_eq_latitude,axial_latitude,AddCircle.coe_add]
  congr 1
  abel

theorem turn_periodic (x : UnitSphere) : Function.Periodic (fun t => turn t x) (2*Real.pi) := by
  intro t
  change rotate (axialFrame ((t+2*Real.pi : ℝ) : AngularCircle)) x = _
  rw [AddCircle.coe_add_period]
  rfl

/-- Local color frequency under a common rotation through angles from $-r$ to $r$. -/
@[expose] noncomputable def axialFraction (S : Set UnitSphere) (r : ℝ) (x : UnitSphere) :=
  volume.real (((fun t => turn t x) ⁻¹' S) ∩ closedBall 0 r) / volume.real (closedBall (0:ℝ) r)

theorem measurable_axialFraction {S : Set UnitSphere} (hS : MeasurableSet S) (r : ℝ) :
    Measurable (axialFraction S r) := by
  let T : Set (UnitSphere × ℝ) := {p | turn p.2 p.1 ∈ S ∧ p.2 ∈ closedBall 0 r}
  have hm : MeasurableSet T := (hS.preimage (measurable_turn.comp measurable_swap)).inter
    (measurableSet_closedBall.preimage measurable_snd)
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal.div_const _

theorem axialFraction_shift (S : Set UnitSphere) (r t : ℝ) (x : UnitSphere) :
    axialFraction S r (turn t x) =
      volume.real (((fun u => turn u x) ⁻¹' S) ∩ closedBall t r) / volume.real (closedBall t r) := by
  have he : (· + t) ⁻¹' closedBall t r = closedBall 0 r := by
    ext u; simp [mem_closedBall]
  simp only [axialFraction,measureReal_def]
  rw [← measure_preimage_add_right volume t (((fun u => turn u x) ⁻¹' S) ∩ closedBall t r),
    ← measure_preimage_add_right volume t (closedBall t r),preimage_inter,he]
  simp only [preimage_preimage,turn_add]

@[expose] noncomputable def reciprocalRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem reciprocalRadius_pos (n : ℕ) : 0 < reciprocalRadius n := by unfold reciprocalRadius; positivity
theorem reciprocalRadius_le_one (n : ℕ) : reciprocalRadius n ≤ 1 := by
  unfold reciprocalRadius
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem reciprocalRadius_tendsto : Tendsto reciprocalRadius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall reciprocalRadius_pos⟩

/-- Points where the axial density of a class tends to one. -/
@[expose] def axialPure (S : Set UnitSphere) : Set UnitSphere :=
  {x | Tendsto (fun n => axialFraction S (reciprocalRadius n) x) atTop (𝓝 1)}

theorem measurableSet_axialPure {S : Set UnitSphere} (hS : MeasurableSet S) :
    MeasurableSet (axialPure S) := measurableSet_tendsto _ (fun n => measurable_axialFraction hS (reciprocalRadius n))

theorem measurable_turn_time (x : UnitSphere) : Measurable (fun t => turn t x) :=
  measurable_turn.of_uncurry_right

private theorem ae_turn_pure {S : Set UnitSphere} (hS : MeasurableSet S) (x : UnitSphere) :
    ∀ᵐ t : ℝ, turn t x ∈ S → turn t x ∈ axialPure S := by
  let T := (fun t => turn t x) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage (measurable_turn_time x)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hT] with t ht
  intro htx
  have ht' : t ∈ T := htx
  simp only [indicator_of_mem ht',Pi.one_apply] at ht
  have H := (ENNReal.continuousAt_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (ht.comp reciprocalRadius_tendsto)
  change Tendsto (fun n => axialFraction S (reciprocalRadius n) (turn t x)) atTop (𝓝 1)
  simpa only [axialFraction_shift,Function.comp_def,measureReal_def,
    ENNReal.toReal_div,ENNReal.toReal_one,T] using H

private theorem ae_of_ae_times {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℝ → X → X} (hm : Measurable (Function.uncurry F)) (hp : ∀ t, MeasurePreserving (F t) μ μ)
    {A : Set X} (hA : MeasurableSet A) (he : ∀ x, ∀ᵐ t : ℝ, F t x ∈ A) :
    ∀ᵐ x ∂μ, x ∈ A := by
  have H := (ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ)) (p := fun x t => F t x ∈ A)
    (hA.preimage (hm.comp measurable_swap))).mp (.of_forall he)
  obtain ⟨t,ht⟩ := H.exists
  have K := (ae_map_iff (hp t).measurable.aemeasurable (p := fun x => x ∈ A) hA).mpr ht
  rwa [(hp t).map_eq] at K

/-- Almost every member of a measurable class has axial density one. -/
theorem ae_axialPure {S : Set UnitSphere} (hS : MeasurableSet S) :
    ∀ᵐ x ∂surface, x ∈ S → x ∈ axialPure S := by
  let A := {x : UnitSphere | x ∈ S → x ∈ axialPure S}
  have hm : MeasurableSet A := by
    simp only [A,imp_iff_not_or]
    exact hS.compl.union (measurableSet_axialPure hS)
  exact ae_of_ae_times (F := turn) (A := A) measurable_turn (fun t => measurePreserving_rotate
    (axialFrame (t : AngularCircle))) hm (ae_turn_pure hS)

theorem axialFraction_nonneg (S : Set UnitSphere) (r : ℝ) (x) : 0 ≤ axialFraction S r x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem axialFraction_pair {S : Set UnitSphere} (hS : MeasurableSet S)
    (hind : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) {r : ℝ} (hr : 0 < r)
    {x y : UnitSphere} (he : dist x y = 1) : axialFraction S r x + axialFraction S r y ≤ 1 := by
  apply window_fraction_pair measurableSet_closedBall
    (hS.preimage (measurable_turn.comp (measurable_id.prodMk measurable_const))) measure_closedBall_lt_top.ne
    (ENNReal.toReal_pos (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne)
  exact .of_forall fun t h => hind _ h.1 _ h.2 ((dist_rotate (axialFrame (t : AngularCircle)) x y).trans he)

theorem axialPure_independent {S : Set UnitSphere} (hS : MeasurableSet S)
    (hind : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) {x y : UnitSphere} (hx : x ∈ axialPure S)
    (hy : y ∈ axialPure S) : dist x y ≠ 1 := by
  intro he
  have H := le_of_tendsto' (hx.add hy) (fun n => axialFraction_pair hS hind (reciprocalRadius_pos n) he)
  norm_num at H

end Lemmata.ThreeSpaceColoring
