module

public import Lemmata.ThreeSpaceColorBounds.Radial
public import Lemmata.ThreeSpaceColoring.Main

/-! Averaging a finite drawing over orthogonal frames and translations. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped ENNReal Topology
noncomputable section

abbrev Frame := Lemmata.ThreeSpaceColoring.FrameGroup
abbrev move (U : Frame) (v : Space) := (U : Space →L[ℝ] Space) v

def mark (A : Set Space) : Space → ℝ := A.indicator (fun _ => 1)

private theorem mark_bounds (A : Set Space) (x : Space) : mark A x ∈ Icc (0:ℝ) 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [mark,hx]

private theorem mark_meas {A : Set Space} (hm : MeasurableSet A) : Measurable (mark A) :=
  measurable_const.indicator hm

private theorem mark_int {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤) :
    Integrable (mark A) := integrable_indicator_iff hm |>.mpr (integrableOn_const hv)

private theorem continuous_move (v : Space) : Continuous (fun U : Frame => move U v) :=
  continuous_subtype_val.clm_apply continuous_const

/-- A single label on both endpoints after rotating and translating the graph. -/
def pairEvent (A : Set Space) (a b : Space) (z : Frame × Space) : ℝ :=
  mark A (z.2 + move z.1 a) * mark A (z.2 + move z.1 b)

private theorem pair_nonneg (A : Set Space) (a b : Space) (z : Frame × Space) :
    0 ≤ pairEvent A a b z := mul_nonneg (mark_bounds ..).1 (mark_bounds ..).1

private theorem pair_meas {A : Set Space} (hm : MeasurableSet A) (a b : Space) :
    Measurable (pairEvent A a b) :=
  ((mark_meas hm).comp (measurable_snd.add ((continuous_move a).measurable.comp measurable_fst))).mul
    ((mark_meas hm).comp (measurable_snd.add ((continuous_move b).measurable.comp measurable_fst)))

private theorem pair_int {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤) (a b : Space) :
    Integrable (pairEvent A a b) (frameLaw.prod volume) := by
  let major (z : Frame × Space) := mark A (z.2 + move z.1 a)
  have i1 := mark_int hm hv
  have meas : Measurable major := (mark_meas hm).comp
    (measurable_snd.add ((continuous_move a).measurable.comp measurable_fst))
  have hmaj : Integrable major (frameLaw.prod volume) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun U => (measurePreserving_add_right volume (move U a)).integrable_comp_of_integrable i1, ?_⟩
    change Integrable (fun U : Frame => ∫ x, ‖mark A (x + move U a)‖) frameLaw
    simpa only [integral_add_right_eq_self (fun x => ‖mark A x‖)] using
      (integrable_const (μ := frameLaw) (∫ x, ‖mark A x‖))
  apply hmaj.mono' (pair_meas hm a b).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (pair_nonneg ..)]
  exact (mul_le_mul_of_nonneg_left (mark_bounds A _).2 (mark_bounds A _).1).trans_eq (mul_one _)

private theorem frame_radius (A : Set Space) (hm : MeasurableSet A) (x v : Space) (hv : 0 < ‖v‖) :
    (∫ U : Frame, mark A (x + move U v) ∂frameLaw) =
    ∫ u, mark A (x + ‖v‖ • u) ∂directionLaw := by
  let u : UnitSphere := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv.ne']⟩
  let F (z : UnitSphere) := mark A (x + ‖v‖ • (z:Space))
  have hF : Measurable F := (mark_meas hm).comp (by fun_prop : Continuous (fun z : UnitSphere => x + ‖v‖ • (z:Space))).measurable
  have hl (U : Frame) : F (rotate U u) = mark A (x + move U v) := by
    dsimp [F, rotate, u]
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  calc
    _ = ∫ U : Frame, F (rotate U u) ∂frameLaw := integral_congr_ae (.of_forall fun U => (hl U).symm)
    _ = ∫ z, F z ∂surface := by
      rw [← frame_orbit_law u, integral_map (measurePreserving_orbit u).measurable.aemeasurable]
      exact hF.stronglyMeasurable.aestronglyMeasurable
    _ = _ := by
      let g (z : Space) := mark A (x + ‖v‖ • z)
      have hg : Measurable g := (mark_meas hm).comp (by fun_prop : Continuous (fun z : Space => x + ‖v‖ • z)).measurable
      exact (integral_map_of_stronglyMeasurable (μ := surface) (f := g) measurable_subtype_coe hg.stronglyMeasurable).symm

/-- Rotating a fixed displacement yields the spherical autocorrelation at its actual length. -/
theorem pair_integral {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤)
    (a b : Space) (hd : 0 < dist a b) :
    (∫ z, pairEvent A a b z ∂frameLaw.prod volume) = hits A (dist a b) := by
  let v := b-a
  have hn : ‖v‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have htrans (U : Frame) : (∫ x : Space, pairEvent A a b (U,x)) = ∫ x : Space, mark A x * mark A (x + move U v) := by
    let f (x : Space) := mark A x * mark A (x + move U v)
    have he (x : Space) : pairEvent A a b (U,x) = f (x + move U a) := by
      dsimp [f, pairEvent, v, move]; rw [map_sub]; congr 2; abel
    simp_rw [he]
    exact integral_add_right_eq_self f _
  rw [integral_prod _ (pair_int hm hv a b)]
  simp_rw [htrans]
  have he (z : Frame × Space) : pairEvent A 0 v z = mark A z.2 * mark A (z.2 + move z.1 v) := by simp [pairEvent]
  have hI : Integrable (fun z : Frame × Space => mark A z.2 * mark A (z.2 + move z.1 v)) (frameLaw.prod volume) :=
    (pair_int hm hv 0 v).congr (.of_forall he)
  rw [integral_integral_swap hI]
  simp_rw [integral_const_mul, frame_radius A hm _ v (hn.trans_gt hd), hn]
  rw [hits, ← integral_indicator hm]
  exact integral_congr_ae (.of_forall fun x => by classical
                                                   by_cases hx : x ∈ A <;> simp [mark, hx])

/-- A drawing can have repeated positions. Only endpoints joined by a tested edge
must have positive distance. Indexed edges also allow parallel edges. -/
structure Drawing (V E : Type*) where
  point : V → Space
  src : E → V
  dst : E → V

def Drawing.length {V E : Type*} (G : Drawing V E) (e : E) : ℝ :=
  dist (G.point (G.src e)) (G.point (G.dst e))

def conflictWeight {V E : Type*} [Fintype E] {k : ℕ} (G : Drawing V E)
    (w : E → ℝ) (c : V → Fin k) : ℝ :=
  ∑ e, if c (G.src e) = c (G.dst e) then w e else 0

theorem ball_volume (r : ℝ) (hr : 0 < r) :
    volume.real (ball (0 : Space) r) = r^3 * volume.real (ball (0 : Space) 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume (0 : Space) hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp [Space]

/-- The expected conflict bound in a finite translation window. -/
theorem window_hits_bound {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (C : ColorClasses 9) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ}
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c)
    (hlen : ∀ e, 0 < G.length e) {M : ℝ} (hM : ∀ v, ‖G.point v‖ ≤ M)
    {R : ℝ} :
    m * volume.real (ball (0 : Space) R) ≤
      ∑ e, w e * ∑ i, hits (C.carrier i ∩ ball 0 (R+M)) (G.length e) := by
  classical
  let Q := ball (0 : Space) R
  let K := ball (0 : Space) (R+M)
  let A (i : Fin 9) := C.carrier i ∩ K
  have hA (i) : MeasurableSet (A i) := (C.measurable i).inter measurableSet_ball
  have hV (i) : volume (A i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  let P (e : E) (i : Fin 9) := pairEvent (A i) (G.point (G.src e)) (G.point (G.dst e))
  let μ := frameLaw.prod (volume : Measure Space)
  have pi' (e i) : Integrable (P e i) μ := pair_int (hA i) (hV i) _ _
  have pn (e i z) : 0 ≤ P e i z := pair_nonneg ..
  have pa (e) : Integrable (fun z => ∑ i, P e i z) μ := integrable_finsetSum _ (fun i _ => pi' e i)
  have wb (e) : Integrable (fun z => w e * ∑ i, P e i z) μ := (pa e).const_mul _
  have hcover (U : Frame) : ∀ᵐ x ∂volume, ∀ v : V, ∃ i, x + move U (G.point v) ∈ C.carrier i :=
    ae_all_iff.mpr fun v => (eventually_add_right_iff volume _).mpr C.cover
  have hQ (U : Frame) : ∀ᵐ x ∂volume, Q.indicator (fun _ => m) x ≤ ∑ e, w e * ∑ i, P e i (U,x) := by
    filter_upwards [hcover U] with x hx
    by_cases h : x ∈ Q
    · rw [indicator_of_mem h]
      choose c hc using hx
      have hpos (v) : x + move U (G.point v) ∈ A (c v) := by
        refine ⟨hc v, mem_ball_zero_iff.mpr ?_⟩
        exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp h)
          ((Unitary.norm_map U _).le.trans (hM v)))
      apply (hmin c).trans (Finset.sum_le_sum fun e _ => ?_)
      by_cases he : c (G.src e) = c (G.dst e)
      · rw [ite_eq_left he]
        apply (mul_one (w e)).ge.trans (mul_le_mul_of_nonneg_left _ (hw e))
        apply le_trans _ (Finset.single_le_sum (f := fun i => P e i (U,x)) (fun i _ => pn e i _) (Finset.mem_univ (c (G.src e))))
        have h₂ := hpos (G.dst e)
        rw [← he] at h₂
        simp [P, pairEvent, mark, hpos (G.src e), h₂]
      · rw [ite_eq_right he]
        exact mul_nonneg (hw e) (Finset.sum_nonneg fun i _ => pn e i _)
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (Finset.sum_nonneg fun i _ => pn e i _)
  have hint : Integrable (fun z : Frame × Space => Q.indicator (fun _ => m) z.2) μ := by
    exact (measurePreserving_snd (μ := frameLaw) (ν := (volume : Measure Space))).integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne))
  have hsum : Integrable (fun z => ∑ e, w e * ∑ i, P e i z) μ := integrable_finsetSum _ (fun e _ => wb e)
  have hle : (∫ z : Frame × Space, Q.indicator (fun _ => m) z.2 ∂μ) ≤ ∫ z, ∑ e, w e * ∑ i, P e i z ∂μ := by
    apply integral_mono_ae hint hsum
    apply (ae_prod_iff_ae_ae ?_).mpr (.of_forall hQ)
    apply measurableSet_le ((measurable_const.indicator measurableSet_ball).comp measurable_snd)
    exact Finset.measurable_sum _ fun e _ => measurable_const.mul (Finset.measurable_sum _ fun i _ => pair_meas (hA i) _ _)
  rw [integral_prod _ hint] at hle
  simp only [integral_indicator (show MeasurableSet Q from measurableSet_ball), smul_eq_mul, integral_const, probReal_univ] at hle
  rw [integral_finsetSum _ (fun e _ => wb e)] at hle
  refine (by simpa [mul_comm] using hle : m * volume.real Q ≤ _) |>.trans ?_
  apply Finset.sum_le_sum
  intro e _
  rw [integral_const_mul, integral_finsetSum _ fun i _ => pi' e i]
  exact le_of_eq (congrArg (fun z => w e*z) (Finset.sum_congr rfl fun i _ =>
    pair_integral (hA i) (hV i) _ _ (hlen e)))

/-- The expected conflict bound in a finite translation window. -/
private theorem window_bound {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (C : ColorClasses 9) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ}
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c)
    (hlen : ∀ e, 0 < G.length e) {M : ℝ} (hM : ∀ v, ‖G.point v‖ ≤ M)
    {R : ℝ} :
    m * volume.real (ball (0 : Space) R) ≤
      (∑ e, w e * (|G.length e - 1| / G.length e)) * volume.real (ball (0 : Space) (R+M)) := by
  let K := ball (0 : Space) (R+M)
  let A (i : Fin 9) := C.carrier i ∩ K
  have hA (i) : MeasurableSet (A i) := (C.measurable i).inter measurableSet_ball
  have hV (i) : volume (A i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hvsum : ∑ i, volume.real (A i) ≤ volume.real K := by
    rw [← measureReal_iUnion_fintype (fun i j hij => (C.disjoint hij).mono inter_subset_left inter_subset_left) hA hV]
    exact measureReal_mono (iUnion_subset fun _ => inter_subset_right) measure_ball_lt_top.ne
  apply (window_hits_bound G C w hw hmin hlen hM).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  have hn := hlen e
  calc
    _ ≤ ∑ i, (|G.length e-1| / G.length e) * volume.real (A i) := by
      exact Finset.sum_le_sum fun i _ => hits_le (hA i) (hV i)
        (fun x hx y hy => C.independent i x hx.1 y hy.1) hn
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hvsum (div_nonneg (abs_nonneg _) hn.le)

/-- If all assignments incur conflict weight `m`, nine colors in space force
at least `m` total relative length error. -/
theorem drawing_bound {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ} (_hm : 0 ≤ m)
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c) (hlen : ∀ e, 0 < G.length e)
    (c : Space → Fin 9) (hc : Proper c) : m ≤ ∑ e, w e * (|G.length e-1| / G.length e) := by
  classical
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  let M := ∑ v, ‖G.point v‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let D := ∑ e, w e * (|G.length e - 1| / G.length e)
  have hu (v) : ‖G.point v‖ ≤ M := Finset.single_le_sum (fun j _ => norm_nonneg (G.point j)) (Finset.mem_univ v)
  have hball : 0 < volume.real (ball (0 : Space) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr (by norm_num))).ne' measure_ball_lt_top.ne
  have each (n : ℕ) : m ≤ D * (1 + M * (1 / ((n:ℝ)+1)))^3 := by
    let R : ℝ := (n:ℝ)+1
    have hr : 0 < R := by dsimp [R]; positivity
    have H := window_bound (R := R) G C w hw hmin hlen hu
    rw [ball_volume _ hr, ball_volume _ (add_pos_of_pos_of_nonneg hr hM), ← mul_assoc, ← mul_assoc] at H
    have H' : m*R^3 ≤ D*(R+M)^3 := le_of_mul_le_mul_right H hball
    apply le_of_mul_le_mul_right (a := R^3) _ (pow_pos hr _)
    convert H' using 1
    dsimp [R] at *
    field_simp
  have ht := ((tendsto_const_nhds (x := D)).mul
    (((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := M)).mul
       tendsto_one_div_add_atTop_nhds_zero_nat)).pow 3))
  simpa [D] using le_of_tendsto_of_tendsto' tendsto_const_nhds ht each

end
end Lemmata.ThreeSpaceColorBounds
