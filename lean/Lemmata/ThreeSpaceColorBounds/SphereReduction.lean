module

public import Lemmata.ThreeSpaceColoring.Main
public import Lemmata.ThreeSpaceNine.SphereTrace

/-!
# From nine spatial colors to six measurable colors on the unit sphere

The ball-overlap and smoothing proofs below adapt Nico Pelleriti's seven-color
arguments in ThreeSpaceColoring to nine labels. The constants 7 in the Lipschitz
estimate and 140 in the ball radius are geometric and do not change with the palette.
Source: ZIB-IOL/lemmata, 0fd971fc443340d4fffe5621cb96e1f0dbd67e69.
-/

public section
namespace Lemmata.ThreeSpaceColorBounds.SphereReduction
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine
open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal Topology

theorem disks_have_triple (C : ColorClasses 9) {α : ℝ}
    (hα : 0 < α) (hα' : α < 1 / 9) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ closedBall (0 : ℂ) 5,
      horizontal t z ∈ tripleOverlap C (r n) α := by
  have hevery (i : Fin 9) := eventually_small_connected_sets (C.measurable i)
    (C.independent i) isCompact_cylinder hα hr
  filter_upwards [eventually_all.mpr hevery, (tendsto_nhdsWithin_iff.mp hr).2] with n hn hrn
  intro t ht
  let f := horizontal t
  let U (i : Fin 9) := ball (0 : ℂ) 6 ∩ {z | α < ballDensity (C.carrier i) (r n) (f z)}
  have ho (i : Fin 9) : IsOpen (U i) := isOpen_ball.inter
    (isOpen_lt continuous_const ((continuous_ballDensity _ hrn).comp (isometry_horizontal t).continuous))
  have hcov (z : ℂ) (hz : z ∈ closedBall 0 5) : ∃ i, z ∈ U i := by
    have hex : ∃ i, α < ballDensity (C.carrier i) (r n) (f z) := by
      by_contra! h
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      rw [C.sum_ballDensity _ hrn] at hh
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      norm_num at hh
      linarith
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, closedBall_subset_ball (by norm_num : (5 : ℝ) < 6) hz, hi⟩
  have hdiam (i : Fin 9) (w : ℂ) := hn i (f '' connectedComponentIn (U i) w)
  have hd (i : Fin 9) (w : ℂ) : ∀ x ∈ connectedComponentIn (U i) w,
      ∀ y ∈ connectedComponentIn (U i) w, dist x y ≤ 2 := by
    have hsub := connectedComponentIn_subset (U i) w
    have hsmall := hdiam i w (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(t,v), ⟨ht, ball_subset_closedBall (hsub hv).1⟩, rfl⟩)
      ((isPreconnected_connectedComponentIn).image f (isometry_horizontal t).continuous.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact (hsub hv).2)
    intro x hx y hy
    simpa [f, (isometry_horizontal t).dist_eq] using
      hsmall (f x) ⟨x, hx, rfl⟩ (f y) ⟨y, hy, rfl⟩
  obtain ⟨z, hz, i, j, l, hij, hil, hjl, hi, hj, hl⟩ :=
    exists_triple_of_small_components U ho hcov hd
  exact ⟨z, hz, i, j, l, hij, hil, hjl, hi.2, hj.2, hl.2⟩

theorem thicken_triple (C : ColorClasses 9) {r : ℝ} (hr : 0 < r)
    {x : Space} (hx : x ∈ tripleOverlap C r (1/10)) :
    ball x (r / 140) ⊆ tripleOverlap C r (1/20) := by
  intro y hy
  have persist (i : Fin 9) (hi : 1/10 < ballDensity (C.carrier i) r x) :
      1/20 < ballDensity (C.carrier i) r y := by
    have d := ballDensity_dist_le (C.carrier i) hr y x
    rw [Real.dist_eq, abs_le] at d
    have hb : (7 / r) * dist y x < 1 / 20 := calc
      _ < (7 / r) * (r / 140) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = _ := by field_simp; ring
    linarith [d.1]
  rcases hx with ⟨i,j,l,hij,hil,hjl,hi,hj,hl⟩
  exact ⟨i,j,l,hij,hil,hjl,persist i hi,persist j hj,persist l hl⟩

theorem triple_volume_lower (C : ColorClasses 9) :
    ∀ᶠ n : ℕ in atTop, let r := 1 / ((n : ℝ) + 1)
      (volume.real (ball (0 : Space) 1) / 140^3) * r^2 ≤
        volume.real (overlapRegion ∩ tripleOverlap C r (1/20)) := by
  let scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ht : Tendsto scale atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  filter_upwards [disks_have_triple C (by norm_num : (0 : ℝ) < 1/10)
    (by norm_num) ht] with n hn
  let r := scale n
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hr1 : r ≤ 1 := by dsimp [r, scale]; rw [div_le_one (by positivity)]; linarith
  let bad := Lemmata.ThreeSpaceColoring.cylinder ∩ tripleOverlap C r (1/10)
  let enlarged := overlapRegion ∩ tripleOverlap C r (1/20)
  have hen : ∀ x ∈ bad, ball x (r/140) ⊆ enlarged := by
    intro x hx y hy
    refine ⟨mem_cthickening_of_dist_le y x 1 Lemmata.ThreeSpaceColoring.cylinder hx.1 ?_, thicken_triple C hr hx.2 hy⟩
    exact (show dist y x < r/140 from hy).le.trans (by linarith)
  have hmass : (n + 1 : ℕ) * (r / 140)^3 * volume.real (ball (0 : Space) 1) ≤
      volume.real enlarged := by
    by_contra! hsmall
    obtain ⟨j, hj⟩ := exists_height_avoiding (n := n+1) hr (by positivity : 0 < r/140)
      (by linarith) hen (measure_ne_top_of_subset inter_subset_left isCompact_overlapRegion.measure_lt_top.ne)
      hsmall
    let t := (j.val : ℝ) * r
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by positivity) hr.le, ?_⟩
      change j.val * (1 / ((n : ℝ) + 1)) ≤ 1
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast j.isLt.le
    obtain ⟨z, hz, htr⟩ := hn t ht'
    exact hj (horizontal t z) ⟨⟨(t,z), ⟨ht', closedBall_subset_closedBall (by norm_num) hz⟩, rfl⟩, htr⟩ rfl
  change _ ≤ volume.real enlarged
  convert hmass using 1
  dsimp [r, scale]
  push_cast
  field_simp

/-- In particular, a proper nine-color palette precludes the little-o volume
estimate on the fixed compact region. -/
theorem positive_triple_volume (C : ColorClasses 9) :
    ¬ (fun r : ℝ => volume.real (overlapRegion ∩ tripleOverlap C r (1/20)))
      =o[𝓝[>] 0] (fun r => r^2) := by
  intro ho
  let c := volume.real (ball (0 : Space) 1) / 140^3
  have hc : 0 < c := by
    have hv := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1)) : 0 < volume (ball (0 : Space) 1)).ne'
      measure_ball_lt_top.ne
    exact div_pos hv (by norm_num)
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  obtain ⟨n, hlo, hhi⟩ := ((triple_volume_lower C).and
    (ht.eventually (ho.def (half_pos hc)))).exists
  change c * (s n)^2 ≤ volume.real (overlapRegion ∩ tripleOverlap C (s n) (1/20)) at hlo
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg (s n))] at hhi
  have hpos : 0 < s n := by dsimp [s]; positivity
  nlinarith [mul_pos (half_pos hc) (sq_pos_of_pos hpos)]

@[expose] def TripleGap : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ A : Fin 9 → Set UnitSphere,
    (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
    (∀ᵐ u ∂surface, ∃ i, u ∈ A i) →
    (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, dist u v ≠ 1) →
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → η ≤ surface.real (A i) + surface.real (A j) + surface.real (A l)

theorem ae_sphere_triples (h : TripleGap) (C : ColorClasses 9) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ x ∂volume, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      η ≤ sphereAverage (C.carrier i) x + sphereAverage (C.carrier j) x + sphereAverage (C.carrier l) x := by
  obtain ⟨η, hη, hall⟩ := h
  refine ⟨η, hη, ?_⟩
  filter_upwards [C.ae_cover_sections] with x hx
  exact hall (fun i => sectionClass (C.carrier i) x) (fun i => measurableSet_sectionClass (C.measurable i) x)
    (fun i j hij => (C.disjoint hij).preimage _) hx
    (fun i u hu v hv => C.section_independent x i u v hu hv)

theorem smoothed_triples (h : TripleGap) (C : ColorClasses 9) :
    ∃ η : ℝ, 0 < η ∧ ∀ r > 0, ∀ x : Space, ∀ i j l : Fin 9, i ≠ j → i ≠ l → j ≠ l →
      η ≤ smooth r (sphereAverage (C.carrier i)) x + smooth r (sphereAverage (C.carrier j)) x +
        smooth r (sphereAverage (C.carrier l)) x := by
  obtain ⟨η, hη, hae⟩ := ae_sphere_triples h C
  refine ⟨η, hη, ?_⟩
  intro r hr x i j l hij hil hjl
  let := ballLaw_probability hr
  have hall := (eventually_add_left_iff volume x).mpr hae
  have hint (i : Fin 9) := integrable_translated_sphereAverage (C.measurable i) x hr
  have he : ∀ᵐ v ∂ballLaw r, η ≤ sphereAverage (C.carrier i) (x+v) +
      sphereAverage (C.carrier j) (x+v) + sphereAverage (C.carrier l) (x+v) :=
    (hall.mono fun _ hv => hv i j l hij hil hjl).filter_mono (ballLaw_ac r).ae_le
  calc
    η = ∫ _ : Space, η ∂ballLaw r := by simp
    _ ≤ _ := integral_mono_ae (integrable_const η) (((hint i).add (hint j)).add (hint l)) he
    _ = _ := by
      unfold smooth
      rw [← integral_add (hint i) (hint j)]
      exact integral_add ((hint i).add (hint j)) (hint l)

theorem energy_lower {C : ColorClasses 9} {r α η : ℝ} (hη : 0 < η)
    {x : Space} (hx : x ∈ tripleOverlap C r α) (b : Fin 9 → ℝ)
    (htriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → η ≤ b i + b j + b l) :
    α * (η/3)^2 ≤ ∑ i, ballDensity (C.carrier i) r x * (b i)^2 := by
  obtain ⟨i,j,l,hij,hil,hjl,hi,hj,hl⟩ := hx
  have hex : ∃ t, α ≤ ballDensity (C.carrier t) r x ∧ η/3 ≤ b t := by
    have H := htriple i j l hij hil hjl
    by_cases h : η/3 ≤ b i
    · exact ⟨i, hi.le, h⟩
    by_cases h' : η/3 ≤ b j
    · exact ⟨j, hj.le, h'⟩
    exact ⟨l, hl.le, by linarith⟩
  obtain ⟨t, h₁, h₂⟩ := hex
  calc
    _ ≤ ballDensity (C.carrier t) r x * (b t)^2 := by gcongr; exact ballDensity_nonneg _ _ _
    _ ≤ _ := Finset.single_le_sum (f := fun i => ballDensity (C.carrier i) r x * (b i)^2)
      (fun i _ => mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)) (Finset.mem_univ t)

/-- An integral upper bound for the overlap volume. The supplied functions
are the ball-averaged spherical color densities in the application. -/
theorem triple_volume_le_moment {C : ColorClasses 9} {r α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) (b : Fin 9 → Space → ℝ)
    (hb : ∀ x ∈ overlapRegion, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      η ≤ b i x + b j x + b l x)
    (hint : IntegrableOn (fun x => ∑ i, ballDensity (C.carrier i) r x * (b i x)^2) overlapRegion) :
    (α * (η/3)^2) * volume.real (overlapRegion ∩ tripleOverlap C r α) ≤
      ∫ x in overlapRegion, ∑ i, ballDensity (C.carrier i) r x * (b i x)^2 := by
  let e (x : Space) := ∑ i, ballDensity (C.carrier i) r x * (b i x)^2
  let τ := α * (η/3)^2
  have hm := mul_meas_ge_le_integral_of_nonneg (f := e)
    (.of_forall fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ballDensity_nonneg _ _ _) (sq_nonneg _)) hint τ
  rw [measureReal_restrict_apply' isCompact_overlapRegion.measurableSet] at hm
  have hsub : overlapRegion ∩ tripleOverlap C r α ⊆ {x | τ ≤ e x} ∩ overlapRegion :=
    fun x hx => ⟨energy_lower hη hx.2 (fun i => b i x) (hb x hx.1), hx.1⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub
    (measure_ne_top_of_subset inter_subset_right isCompact_overlapRegion.measure_lt_top.ne))
    (mul_nonneg hα.le (sq_nonneg _))).trans hm

private theorem weighted_square_integrable {K : Set Space} (hK : IsCompact K)
    {p b : Space → ℝ} (hp : Measurable p) (hb : Measurable b)
    (hp' : ∀ x, p x ∈ Icc 0 1) (hb' : ∀ x, b x ∈ Icc 0 1) :
    IntegrableOn (fun x => p x * (b x)^2) K := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  apply Integrable.of_bound (hp.mul (hb.pow_const 2)).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  change |p x * (b x)^2| ≤ 1
  rw [abs_of_nonneg (mul_nonneg (hp' x).1 (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hp' x).2 (sq_nonneg _)).trans
    (by simpa using pow_le_one₀ (hb' x).1 (hb' x).2 (n := 2))

private theorem component_integrable (C : ColorClasses 9) (i : Fin 9) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => ballDensity (C.carrier i) r x *
      (smooth r (sphereAverage (C.carrier i)) x)^2) overlapRegion :=
  weighted_square_integrable isCompact_overlapRegion (continuous_ballDensity _ hr).measurable
    (measurable_smooth hr (measurable_sphereAverage (C.measurable i)))
    (fun _ => ⟨ballDensity_nonneg _ _ _, ballDensity_le_one _ hr _⟩)
    (smooth_sphereAverage_mem_Icc (C.measurable i) hr)

/-- The ball-smoothed moment keeps the same little-o estimate. -/
theorem small_smoothed_moment (C : ColorClasses 9)
    (i : Fin 9) : (fun r => ∫ x in overlapRegion, ballDensity (C.carrier i) r x *
      (smooth r (sphereAverage (C.carrier i)) x)^2) =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [C.spherical_translation_estimate i _ isCompact_overlapRegion.cthickening δ hδ,
    self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with r htrans hr hr1
  change 0 < r at hr
  have hnon := integral_nonneg (μ := volume.restrict overlapRegion) (fun x =>
    mul_nonneg (ballDensity_nonneg (C.carrier i) r x) (sq_nonneg (smooth r (sphereAverage (C.carrier i)) x)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnon, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  apply smoothed_moment_le (C.measurable i) isCompact_overlapRegion.measure_lt_top.ne hr
    (measurable_sphereAverage (C.measurable i)) (fun x => ⟨sphereAverage_nonneg _ _, sphereAverage_le_one _ _⟩)
  intro v hv w hw
  rw [mem_closedBall_zero_iff] at hv hw
  exact (shifted_moment_le (C.measurable i) isCompact_overlapRegion
    (measurable_sphereAverage (C.measurable i)) (fun x => ⟨sphereAverage_nonneg _ _, sphereAverage_le_one _ _⟩)
    (hv.trans hr1.le) w).trans (htrans (w-v) (by linarith [norm_sub_le w v]))

/-- The two overlap estimates exclude even a partition defined only on a conull set. -/
theorem no_nine_cores (hs : TripleGap)
    (C : ColorClasses 9) : False := by
  obtain ⟨η, hη, hb⟩ := smoothed_triples hs C
  apply positive_triple_volume C
  apply IsLittleO.of_bound
  intro δ hδ
  let τ := (1/20 : ℝ) * (η/3)^2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hf (i : Fin 9) := (small_smoothed_moment C i).def (show 0 < δ*τ/9 by positivity)
  filter_upwards [eventually_all.mpr hf, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  let p (i : Fin 9) (x : Space) := ballDensity (C.carrier i) r x * (smooth r (sphereAverage (C.carrier i)) x)^2
  have hi (i) : IntegrableOn (p i) overlapRegion := component_integrable C i hpos
  have hj := triple_volume_le_moment (C := C) (r := r) (by norm_num : (0 : ℝ) < 1/20)
    hη (fun i => smooth r (sphereAverage (C.carrier i))) (fun x _ => hb r hpos x)
    (integrable_finsetSum _ (fun i _ => hi i))
  change τ * _ ≤ ∫ x in overlapRegion, ∑ i, p i x at hj
  rw [integral_finsetSum _ (fun i _ => hi i)] at hj
  have hu (i : Fin 9) : (∫ x in overlapRegion, p i x) ≤ δ*τ/9*r^2 := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] using hr i)
  have hh := hj.trans (Finset.sum_le_sum (fun i _ => hu i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg r)]
  apply le_of_mul_le_mul_left (a := τ) _ hτ
  linarith

/-- Surface measurability here is measurability for the completion. The coloring
is proper on every unit chord, including chords with exceptional endpoints. -/
@[expose] def SphereColorable (l : ℕ) : Prop :=
  ∃ d : UnitSphere → Fin l, Proper d ∧ ∀ i, NullMeasurableSet {x | d x = i} surface

abbrev MeasurableSix := SphereColorable 6

/-- A trace supported on a prescribed set of labels gives a proper coloring on
the whole unit sphere with that many surface-measurable classes. -/
theorem measurable_of_trace {k l : ℕ} [NeZero l] (T : SphereTrace k) (s : Finset (Fin k))
    (hs : s.card = l) (hz : ∀ i ∉ s, T.mass i = 0) : SphereColorable l := by
  classical
  let e : Fin l ≃ s := Fintype.equivOfCardEq (by simpa using hs.symm)
  obtain ⟨c, hm, hc⟩ := T.select (fun a => (e a).val) (by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ T.mass, oneL2_ae surface,
      ae_all_iff.mpr (fun i => clipped_ae (T.range i)), Lp.coeFn_zero ℝ 2 surface]
      with x hsum hone hclip hzero
    rw [T.total] at hsum
    by_contra! h
    have null (i) : T.mass i x = 0 := by
      by_cases hi : i ∈ s
      · obtain ⟨a, ha⟩ := e.surjective ⟨i,hi⟩
        have he : (e a).val = i := congrArg Subtype.val ha
        exact (hclip i).symm.trans (le_antisymm (he ▸ h a) (clipped_range ..).1)
      · rw [hz i hi]; exact hzero
    simp [hone, null] at hsum)
  obtain ⟨d, _, hd, hdm⟩ := weak_spherical_completion c hm hc
  exact ⟨d, hd, hdm⟩

private theorem triple_gap_of_no_six (h : ¬ MeasurableSix) : TripleGap := by
  classical
  by_contra hf
  unfold TripleGap at hf
  push Not at hf
  have H (n : ℕ) := hf (1 / ((n : ℝ)+1)) (by positivity)
  have ex (n : ℕ) : ∃ t : Fin 9 × Fin 9 × Fin 9, ∃ C : SpherePalette 9,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      surface.real (C.carrier t.1) + surface.real (C.carrier t.2.1) +
        surface.real (C.carrier t.2.2) < 1 / ((n : ℝ)+1) := by
    obtain ⟨A, hm, hd, hc, hp, i, j, l, hij, hil, hjl, hlt⟩ := H n
    exact ⟨(i,j,l), ⟨A, hm, hd, hc, hp⟩, hij, hil, hjl, hlt⟩
  obtain ⟨⟨i,j,l⟩, hfreq⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp (Eventually.of_forall ex).frequently
  let P (n : ℕ) := ∃ C : SpherePalette 9, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    surface.real (C.carrier i) + surface.real (C.carrier j) + surface.real (C.carrier l) < 1 / ((n : ℝ)+1)
  obtain ⟨φ,hφ,hp⟩ := subseq_forall_of_frequently (p := P) (x := id) tendsto_id hfreq
  choose C hij hil hjl hsmall using hp
  have vanish : Tendsto (fun n => surface.real ((C n).carrier i) +
      surface.real ((C n).carrier j) + surface.real ((C n).carrier l)) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) (fun n => (hsmall n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ)
  obtain ⟨T, ψ, hψ, hw⟩ := exists_sphere_trace C
  let s : Finset (Fin 9) := Finset.univ \ {i,j,l}
  apply h (measurable_of_trace T s ?_ ?_)
  · simp [s, Finset.card_sdiff_of_subset (Finset.subset_univ _), hij 0, hil 0, hjl 0]
  · intro a ha
    have ha' : a = i ∨ a = j ∨ a = l := by
      by_contra hn
      exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hn⟩)
    have small : Tendsto (fun n => surface.real ((C n).carrier a)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) vanish
      have hi : 0 ≤ surface.real ((C n).carrier i) := measureReal_nonneg
      have hj : 0 ≤ surface.real ((C n).carrier j) := measureReal_nonneg
      have hl : 0 ≤ surface.real ((C n).carrier l) := measureReal_nonneg
      rcases ha' with rfl | rfl | rfl <;> linarith
    exact trace_mass_zero (C := C ∘ ψ) (hw a) (small.comp hψ.tendsto_atTop)

/-- The spherical condition imposed by any ordinary nine-coloring of space. -/
theorem measurable_six_of_nine (c : Space → Fin 9) (hc : Proper c) : MeasurableSix := by
  by_contra h
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  exact no_nine_cores (triple_gap_of_no_six h) C

/-- Seven measurable colors on the unit sphere would force ten ordinary colors in ℝ³. -/
theorem ten_of_no_measurable_six (h : ¬ MeasurableSix) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  change (9 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 9)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c, hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  exact h (measurable_six_of_nine c hc)

end Lemmata.ThreeSpaceColorBounds.SphereReduction
