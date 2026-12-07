module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Density
public import Lemmata.ThreeSpaceColorBounds.Spheres.Covers
public import Lemmata.ThreeSpaceColorBounds.ContactCubes

/-! Multiplicity in a prescribed unit cube, generalized from ThreeSpaceColorBounds/ContactCubes. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Lemmata.ThreeSpaceNine
open Lemmata.ThreeSpaceColoring (reciprocalRadius reciprocalRadius_pos reciprocalRadius_tendsto reciprocalRadius_le_one)
open Lemmata.ThreeSpaceColorBounds.Contacts (common_closure)
open Metric Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
variable {d : ℕ}
/-- The closed axis-parallel cube of side one with lower corner `a`. -/
def closedUnitCube (a : (E d)) : Set (E d) :=
  {x | ∀ j, x j ∈ Icc (a j) (a j + 1)}

/-- Around any limit of centers with positive ball density, each neighborhood
contains a density-one point of the set. -/
private theorem density_one_near {A : Set (E d)} {u : ℕ → (E d)} {a : (E d)} {r : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝[>] 0))
    (hpos : ∀ n, 0 < ballDensity A (r n) (u n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ ball a δ, Tendsto (fun n => ballDensity A (r n) z) atTop (𝓝 1) := by
  have hr₀ := (tendsto_nhdsWithin_iff.mp hr).1
  obtain ⟨n, hu', hr'⟩ := ((hu.eventually (ball_mem_nhds a (half_pos hδ))).and
    (hr₀.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have hsub : closedBall (u n) (r n) ⊆ ball a δ := by
    intro w hw
    have := dist_triangle w (u n) a
    change dist w (u n) ≤ r n at hw
    change dist (u n) a < δ / 2 at hu'
    change dist w a < δ
    linarith
  have hmass : (volume.restrict A) (ball a δ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    intro h
    have hz := measure_mono_null (inter_subset_inter_right A hsub) h
    simpa [ballDensity, measureReal_def, hz] using hpos n
  obtain ⟨z, hz, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass
    ((ae_ballDensity_tendsto_one A).filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z, hz, hd.comp hr⟩

/-- On a fixed compact set, the limiting upper bound on the diameters of
connected positive-density superlevel sets of an independent class is one. -/
theorem eventually_diameter_le_of_one_lt {A : Set (E d)} (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {K : Set (E d)} (hK : IsCompact K)
    {α limit : ℝ} (hα : 0 < α) (hd : 1 < limit) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, ∀ S ⊆ K, IsPreconnected S →
      (∀ x ∈ S, α < ballDensity A (r n) x) → ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ limit := by
  classical
  by_contra hf
  rw [not_eventually] at hf
  push Not at hf
  obtain ⟨f, hfmono, hbad⟩ := extraction_of_frequently_atTop hf
  choose S hSK hconn hden u hu v hv hfar using hbad
  obtain ⟨a, _, g, hgmono, hlim⟩ := hK.tendsto_subseq fun n => hSK n (hu n)
  have hrs := (hr.comp hfmono.tendsto_atTop).comp hgmono.tendsto_atTop
  let δ := min 1 (limit - 1) / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z, hz, hdens⟩ := density_one_near hlim hrs
    (fun n => hα.trans (hden (g n) _ (hu (g n)))) hδ
  obtain ⟨n, hun, hzn, hrn⟩ := ((hlim.eventually (ball_mem_nhds a hδ)).and
    ((hdens.eventually (lt_mem_nhds (show 1 - α < 1 by linarith))).and
      (tendsto_nhdsWithin_iff.mp hrs).2)).exists
  let m := g n
  have hnear : dist (u m) z < min 1 (limit - 1) := by
    change dist (u m) a < δ at hun
    change dist z a < δ at hz
    dsimp [δ] at hun hz hδ
    linarith [dist_triangle_right (u m) z a]
  have d₁ := hnear.trans_le (min_le_left _ _)
  have d₂ : 1 < dist (v m) z := by
    linarith [hnear.trans_le (min_le_right _ _), dist_triangle_right (u m) (v m) z, hfar m]
  obtain ⟨q, hq, hqz⟩ := (hconn m).intermediate_value (hu m) (hv m)
    (f := fun x => dist x z) (by fun_prop) ⟨d₁.le, d₂.le⟩
  have hsum := ballDensity_add_le_one hA hind (show 0 < r (f m) from hrn) hqz
  change 1 - α < ballDensity A (r (f m)) z at hzn
  linarith [hden m q hq]

private def cubePoint (a : (E d)) (s : ℝ) (u : @Cubical.unit_cube d) : E d :=
  a + s • WithLp.toLp 2 u.val

private theorem cubePoint_mem (a : (E d)) (u : @Cubical.unit_cube d) :
    cubePoint a 1 u ∈ closedUnitCube a := by
  intro j
  change a j ≤ a j + 1 * u.val j ∧ a j + 1 * u.val j ≤ a j + 1
  constructor <;> linarith [show 0 ≤ u.val j from u.prop.1 j, show u.val j ≤ 1 from u.prop.2 j]

private theorem cubePoint_near (a : (E d)) (u : @Cubical.unit_cube d) {s : ℝ}
    (hlo : 1 ≤ s) (hhi : s ≤ 1 + 1 / (2*((d : ℝ)+1))) : dist (cubePoint a s u) (cubePoint a 1 u) ≤ 1 / 2 := by
  have hnorm : ‖(WithLp.toLp 2 u.val : E d)‖ ≤ (d : ℝ)+1 := by
    have hb : ‖(WithLp.toLp 2 u.val : E d)‖^2 ≤ (d : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          change (u.val i)^2 ≤ 1
          have h₀ : 0 ≤ u.val i := u.prop.1 i
          have h₁ : u.val i ≤ 1 := u.prop.2 i
          nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
        _ = _ := by simp
    nlinarith [sq_nonneg (d : ℝ), show 0 ≤ (d : ℝ) by positivity, norm_nonneg (WithLp.toLp 2 u.val : E d)]
  rw [cubePoint, cubePoint, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hlo)]
  have he : s-1 ≤ 1/(2*((d:ℝ)+1)) := by linarith
  calc
    _ ≤ (s-1)*((d:ℝ)+1) := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hlo)
    _ ≤ _ := by have H := (le_div_iff₀ (by positivity)).mp he; linarith

private theorem density_sum {k : ℕ} {A : Fin k → Set (E d)} (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {x : (E d)} {r : ℝ} (hr : 0 < r)
    (cover : ∀ᵐ z ∂volume, z ∈ closedBall x r → ∃ i, z ∈ A i) :
    ∑ i, ballDensity (A i) r x = 1 := by
  let B := closedBall x r
  let S (i : Fin k) := A i ∩ B
  have hunion : (⋃ i, S i) =ᵐ[volume] B := by
    filter_upwards [cover] with z hz
    exact propext ⟨fun h => (mem_iUnion.mp h).elim fun _ hi => hi.2,
      fun h => (hz h).elim fun i hi => mem_iUnion.mpr ⟨i, hi, h⟩⟩
  have dis : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    (hd hij).mono inter_subset_left inter_subset_left
  have hsum := measureReal_iUnion_fintype (μ := volume) dis
    (fun i => (hm i).inter measurableSet_closedBall)
    (fun _ => measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
  rw [measureReal_congr hunion] at hsum
  have hB := ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  simp only [ballDensity, ← Finset.sum_div]
  exact (div_eq_one_iff_eq hB.ne').mpr hsum.symm

private theorem closures_on_larger_cube {k : ℕ} (a : (E d)) (A : Fin k → Set (E d))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hcover : ∀ᵐ z ∂volume, z ∈ cthickening 1 (closedUnitCube a) → ∃ i, z ∈ A i)
    {s : ℝ} (hslo : 1 < s) (hshi : s ≤ 1 + 1 / (2*((d : ℝ)+1))) :
    ∃ (u : @Cubical.unit_cube d) (t : Finset (Fin k)), t.card = d+1 ∧
      ∀ i ∈ t, cubePoint a s u ∈ closure (A i) := by
  classical
  let : CompactSpace (@Cubical.unit_cube d) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin d → ℝ) 1))
  let embed := cubePoint a s
  have vec : Continuous (fun u : @Cubical.unit_cube d => (WithLp.toLp 2 u.val : (E d))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have hec : Continuous embed := continuous_const.add (vec.const_smul s)
  let K := range embed
  have hK : IsCompact K := isCompact_range hec
  suffices H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin k), ∃ x ∈ K, t.card = d+1 ∧
      ∀ i ∈ t, ∃ z ∈ A i, dist z x ≤ reciprocalRadius n by
    obtain ⟨_, ⟨u, rfl⟩, t, ht, h⟩ := common_closure A hK H
    exact ⟨u, t, ht, h⟩
  apply Eventually.frequently
  let α : ℝ := ((k : ℝ) + 1)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hs (i : Fin k) := eventually_diameter_le_of_one_lt (hm i) (hi i) hK hα
    (limit := (1 + s) / 2) (by linarith) reciprocalRadius_tendsto
  have hrsmall := (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_all.mpr hs, hrsmall] with n hn hrn
  let r := reciprocalRadius n
  have hr : 0 < r := reciprocalRadius_pos n
  let U (i : Fin k) := {u : @Cubical.unit_cube d | α < ballDensity (A i) r (embed u)}
  have ho (i : Fin k) : IsOpen (U i) := isOpen_lt continuous_const ((continuous_ballDensity _ hr).comp hec)
  have hcov (u) : ∃ i, u ∈ U i := by
    have hb : closedBall (embed u) r ⊆ cthickening 1 (closedUnitCube a) := by
      intro w hw
      apply closedBall_subset_cthickening (cubePoint_mem a u) 1
      change dist w (cubePoint a 1 u) ≤ 1
      have hw' : dist w (embed u) ≤ r := hw
      have hu : dist (embed u) (cubePoint a 1 u) ≤ 1 / 2 := cubePoint_near a u hslo.le hshi
      change r < 1 / 2 at hrn
      linarith [dist_triangle w (embed u) (cubePoint a 1 u)]
    have hsum := density_sum (A := A) hm hd (x := embed u) hr
      (hcover.mono fun _ hz hw => hz (hb hw))
    by_contra! h
    have hle := Finset.sum_le_sum (s := Finset.univ) (f := fun i => ballDensity (A i) r (embed u))
      (g := fun _ => α) (fun i _ => not_lt.mp (h i))
    rw [hsum] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    change 1 ≤ (k : ℝ) * ((k : ℝ) + 1)⁻¹ at hle
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hle
    linarith
  have hex : ∃ u, d+1 ≤ (Finset.univ.filter (fun i => u ∈ U i)).card := by
    by_contra! h
    obtain ⟨i,S,hsub,hconn,j,x,hx,y,hy,hxj,hyj⟩ := cube_connected_crossing U ho hcov (fun u => by have := h u; omega)
    have hdiam := hn i (embed '' S) (image_subset_range _ _) (hconn.image _ hec.continuousOn)
      (by rintro _ ⟨u,hu,rfl⟩; exact hsub hu) (embed x) (mem_image_of_mem _ hx) (embed y) (mem_image_of_mem _ hy)
    have H := PiLp.dist_apply_le (embed x) (embed y) j
    change dist (a j + s * x.val j) (a j + s * y.val j) ≤ dist (embed x) (embed y) at H
    rw [hxj, hyj, mul_zero, mul_one, add_zero, dist_comm, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (by linarith : 0 < s)] at H
    linarith
  obtain ⟨u,hu⟩ := hex
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨t,embed u,mem_range_self u,htc,?_⟩
  intro i hi
  have hpos : α < ballDensity (A i) r (embed u) := (Finset.mem_filter.mp (ht hi)).2
  have hnz : (A i ∩ closedBall (embed u) r).Nonempty := by
    by_contra! h
    simp [ballDensity,h] at hpos
    exact (not_lt_of_ge hα.le) hpos
  exact hnz

/-- In every closed unit cube in dimension d, at least d+1 distinct color closures meet. Almost-everywhere
coverage of the closed unit neighborhood of the cube suffices. -/
theorem spatial_closures_in_cube {k : ℕ} (a : (E d)) (A : Fin k → Set (E d))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ᵐ z ∂volume, z ∈ cthickening 1 (closedUnitCube a) → ∃ i, z ∈ A i) :
    ∃ x ∈ closedUnitCube a, ∃ t : Finset (Fin k), t.card = d+1 ∧ ∀ i ∈ t, x ∈ closure (A i) := by
  classical
  let : CompactSpace (@Cubical.unit_cube d) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin d → ℝ) 1))
  let s (n : ℕ) := 1 + reciprocalRadius n / (2*((d : ℝ)+1))
  have H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin k), ∃ u : @Cubical.unit_cube d,
      t.card = d+1 ∧ ∀ i ∈ t, cubePoint a (s n) u ∈ closure (A i) := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    obtain ⟨u, t, ht, hu⟩ := closures_on_larger_cube a A hm hd hi cover
      (s := s n) (by dsimp [s]; exact lt_add_of_pos_right _ (div_pos (reciprocalRadius_pos n) (by positivity)))
      (by dsimp [s]; exact add_le_add_right (div_le_div_of_nonneg_right (reciprocalRadius_le_one n) (by positivity)) 1)
    exact ⟨t, u, ht, hu⟩
  obtain ⟨t, ht⟩ := frequently_exists.mp H
  obtain ⟨f, hf, hall⟩ := extraction_of_frequently_atTop ht
  choose u hcard hmem using hall
  obtain ⟨w, g, hg, hw⟩ := CompactSpace.tendsto_subseq u
  have hs : Tendsto (fun n => s (f (g n))) atTop (𝓝 1) := by
    have h := (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.comp (hf.comp hg).tendsto_atTop
    simpa [s, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add (h.div_const (2*((d:ℝ)+1)))
  have vec : Continuous (fun v : @Cubical.unit_cube d => (WithLp.toLp 2 v.val : (E d))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have lim : Tendsto (fun n => cubePoint a (s (f (g n))) (u (g n))) atTop (𝓝 (cubePoint a 1 w)) :=
    (tendsto_const_nhds (x := a)).add (hs.smul (vec.continuousAt.tendsto.comp hw))
  exact ⟨_, cubePoint_mem a w, t, hcard 0, fun i hi =>
    isClosed_closure.mem_of_tendsto lim (.of_forall fun n => hmem (g n) i hi)⟩


end
end Lemmata.ThreeSpaceColorBounds.Spheres
