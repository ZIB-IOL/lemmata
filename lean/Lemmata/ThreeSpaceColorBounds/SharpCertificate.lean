module

public import Lemmata.ThreeSpaceColorBounds.WindowSpectrum
public import Lemmata.ThreeSpaceColorBounds.Slab

/-! # The asymmetric finite-drawing certificate and the slab edge cutoff -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory Metric Set Real Filter
open scoped ENNReal Topology
noncomputable section

/-- Cost of stretching or compressing an edge in a three-dimensional drawing. -/
def edgeCost (r : ℝ) : ℝ :=
  (8*(3/4*|r-1|)+(3/4)*(r-1))/(9*r)

theorem compressed_cost {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    edgeCost r = (7/12)*(1/r-1) := by
  rw [edgeCost, abs_of_nonpos (sub_nonpos.mpr h)]
  field_simp; ring

theorem stretched_cost {r : ℝ} (hr : 0 < r) (h : 1 ≤ r) :
    edgeCost r = (3/4)*(1-1/r) := by
  rw [edgeCost, abs_of_nonneg (sub_nonneg.mpr h)]
  field_simp; ring

private theorem weighted_int {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤)
    {g : Space → ℝ} (hc : Continuous g) {B : ℝ} (hb : ∀ ξ, |g ξ| ≤ B) :
    Integrable (fun ξ => g ξ*powerSpectrum A ξ) := by
  have hp := integrable_power hm hv
  apply (hp.norm.const_mul B).mono' (hc.aestronglyMeasurable.mul hp.aestronglyMeasurable)
  exact .of_forall fun ξ => by
    change ‖g ξ * powerSpectrum A ξ‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (g ξ)]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

theorem kernel_integral {A : Set Space} (hm : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {r : ℝ} (hr : 0 < r) :
    (∫ ξ, centeredKernel r ξ*powerSpectrum A ξ) = r*hits A r := by
  let P := powerSpectrum A
  have hs (d : ℝ) : Integrable (fun ξ => sinc (d*frequency ξ)*P ξ) :=
    weighted_int hm hv (by unfold frequency; fun_prop) (fun _ => abs_sinc_le_one _)
  have hc : Integrable (fun ξ => cos (frequency ξ)*P ξ) :=
    weighted_int hm hv (by unfold frequency; fun_prop) (fun _ => abs_cos_le_one _)
  have intdiff : Integrable (fun ξ => r*(sinc (r*frequency ξ)*P ξ)-sinc (1*frequency ξ)*P ξ) :=
    ((hs r).const_mul r).sub (hs 1)
  have h1 := (hits_spectral hm hv (by norm_num : (0:ℝ) ≤ 1)).symm.trans (hits_one_zero hind)
  have h0 := cosine_moment_zero hm hv hind
  calc
    _ = ∫ ξ, (r*(sinc (r*frequency ξ)*P ξ)-sinc (1*frequency ξ)*P ξ)-
        ((r-1)/4)*(cos (frequency ξ)*P ξ) :=
      integral_congr_ae (.of_forall fun ξ => by dsimp [centeredKernel,P]; simp only [one_mul]; ring)
    _ = _ := by
      rw [integral_sub intdiff (hc.const_mul ((r-1)/4)),
        integral_sub ((hs r).const_mul r) (hs 1), integral_const_mul, integral_const_mul]
      change r*(∫ ξ, sinc (r*(2*π*‖ξ‖))*powerSpectrum A ξ)-
        (∫ ξ, sinc (1*(2*π*‖ξ‖))*powerSpectrum A ξ)-
        (r-1)/4*(∫ ξ, cos (frequency ξ)*powerSpectrum A ξ) = _
      rw [h1,h0,← hits_spectral hm hv hr.le]; ring

/-- The window correction is the spectral energy forced by the sum of all
nine indicators. Its limiting value distinguishes contraction from expansion. -/
theorem finite_window_edge (C : ColorClasses 9) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑ i, hits (C.carrier i ∩ window R) r ≤
      (8*(3/4*|r-1|)*volume.real (window R) +
        ∫ ξ, centeredKernel r ξ*powerSpectrum (window R) ξ)/(9*r) := by
  let K := window R
  let A (i : Fin 9) := C.carrier i ∩ K
  let S (ξ : Space) := ∑ i, powerSpectrum (A i) ξ
  let M := (3/4)*|r-1|
  let g := centeredKernel r
  let P := powerSpectrum K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm (i) : MeasurableSet (A i) := (C.measurable i).inter measurableSet_ball
  have hv (i) : volume (A i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hK : MeasurableSet K := measurableSet_ball
  have hfin : volume K ≠ ⊤ := measure_ball_lt_top.ne
  have intS : Integrable S := integrable_finsetSum _ (fun i _ => integrable_power (hm i) (hv i))
  have intP := integrable_power hK hfin
  have intg (i) : Integrable (fun ξ => g ξ*powerSpectrum (A i) ξ) :=
    weighted_int (hm i) (hv i) (kernel_continuous r) (kernel_bound hr)
  have intgP : Integrable (fun ξ => g ξ*P ξ) := weighted_int hK hfin (kernel_continuous r) (kernel_bound hr)
  have idg : (∫ ξ, ∑ i, g ξ*powerSpectrum (A i) ξ) = r*∑ i, hits (A i) r := by
    rw [integral_finsetSum _ (fun i _ => intg i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => kernel_integral (hm i) (hv i)
      (fun x hx y hy => C.independent i x hx.1 y hy.1) hr
  have volS : (∫ ξ, S ξ) ≤ volume.real K := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => integrable_power (hm i) (hv i))]
    simp_rw [total_power (hm _) (hv _)]
    rw [← measureReal_iUnion_fintype (fun i j hij => (C.disjoint hij).mono inter_subset_left inter_subset_left) hm hv]
    exact measureReal_mono (iUnion_subset fun _ => inter_subset_right) hfin
  have intdiff : Integrable (fun ξ => M*P ξ-g ξ*P ξ) := (intP.const_mul M).sub intgP
  have H : (∫ ξ, ∑ i, g ξ*powerSpectrum (A i) ξ) ≤
      ∫ ξ, M*S ξ - (M*P ξ-g ξ*P ξ)/9 := by
    apply integral_mono (integrable_finsetSum _ (fun i _ => intg i))
      ((intS.const_mul M).sub (intdiff.div_const 9))
    intro ξ
    change (∑ i, g ξ*powerSpectrum (A i) ξ) ≤ M*S ξ-(M*P ξ-g ξ*P ξ)/9
    rw [← Finset.mul_sum]
    change g ξ*S ξ ≤ _
    have hb : 0 ≤ M-g ξ := sub_nonneg.mpr ((le_abs_self _).trans (kernel_bound hr ξ))
    have hP : 0 ≤ 9*S ξ-P ξ := sub_nonneg.mpr (palette_power_lower C R ξ)
    nlinarith [mul_nonneg hb hP]
  rw [idg,integral_sub (intS.const_mul M) (intdiff.div_const 9),
    integral_div,integral_sub (intP.const_mul M) intgP,integral_const_mul,integral_const_mul,
    total_power hK hfin] at H
  apply (le_div_iff₀ (by positivity : 0 < 9*r)).mpr
  change (∑ i, hits (A i) r)*(9*r) ≤ 8*M*volume.real K + ∫ ξ, g ξ*P ξ
  linarith [mul_le_mul_of_nonneg_left volS hM]

/-- Every ordinary nine-coloring forces the weighted error budget to cover the
minimum monochromatic weight in the finite graph. -/
theorem sharp_drawing_bound {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ}
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c) (hd : ∀ e, 0 < G.length e)
    (c : Space → Fin 9) (hc : Proper c) : m ≤ ∑ e, w e * edgeCost (G.length e) := by
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  let M := ∑ v, ‖G.point v‖
  let B := volume.real (window 1)
  have hB : 0 < B := ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (by norm_num : (0:ℝ)<1))).ne' measure_ball_lt_top.ne
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have bound (v : V) : ‖G.point v‖ ≤ M := Finset.single_le_sum (fun j _ => norm_nonneg (G.point j)) (Finset.mem_univ v)
  let R (n : ℕ) : ℝ := ((n:ℝ)+1)+M
  have hr (n) : 0 < R n := by dsimp [R]; positivity
  have hlim : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n; dsimp [R]; linarith
  let correction (e : E) (n : ℕ) :=
    (∫ ξ, centeredKernel (G.length e) ξ * powerSpectrum (window (R n)) ξ)/(R n)^3
  let value (e : E) (u : ℝ) :=
    w e*((8*(3/4*|G.length e-1|)*B+u)/(9*G.length e))
  have H (n : ℕ) : m*B*(1-M/(R n))^3 ≤ ∑ e, value e (correction e n) := by
    let Q := (n:ℝ)+1
    have hq : 0 < Q := by dsimp [Q]; positivity
    have hwin := window_hits_bound (R := Q) G C w hw hmin hd bound
    have he := hwin.trans (Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_left (finite_window_edge C (R n) (hd e)) (hw e)))
    rw [ball_volume _ hq] at he
    change m*(Q^3*B) ≤ ∑ e, w e * ((8*(3/4*|G.length e-1|)*volume.real (window (R n))+
      ∫ ξ, centeredKernel (G.length e) ξ*powerSpectrum (window (R n)) ξ)/(9*G.length e)) at he
    rw [show volume.real (window (R n)) = (R n)^3*B from ball_volume _ (hr n)] at he
    apply le_of_mul_le_mul_right (a := (R n)^3) _ (pow_pos (hr n) _)
    rw [Finset.sum_mul]
    convert he using 1
    · have hqeq : R n - M = Q := by dsimp [R,Q]; ring
      rw [show 1-M/R n = (R n-M)/(R n) by field_simp [(hr n).ne'], hqeq]
      field_simp [(hr n).ne']
    · apply Finset.sum_congr rfl
      intro e _
      dsimp [value,correction]
      field_simp [(hr n).ne',(hd e).ne']
  have hl : Tendsto (fun n => m*B*(1-M/R n)^3) atTop (𝓝 (m*B)) := by
    have hz := (tendsto_inv_atTop_zero.comp hlim).const_mul M
    simpa [div_eq_mul_inv] using (((tendsto_const_nhds (x := (1:ℝ))).sub hz).pow 3).const_mul (m*B)
  have ht (e : E) : Tendsto (fun n => value e (correction e n)) atTop
      (𝓝 (w e*edgeCost (G.length e)*B)) := by
    have h := window_concentrates (kernel_continuous _) (kernel_bound (hd e)) hr hlim
    rw [kernel_at_zero] at h
    convert (((tendsto_const_nhds (x := 8*(3/4*|G.length e-1|)*B)).add h).div_const (9*G.length e)).const_mul (w e) using 1
    dsimp [edgeCost,B]; ring_nf
  have hsum := tendsto_finsetSum Finset.univ (fun e _ => ht e)
  have H' := le_of_tendsto_of_tendsto' hl hsum H
  rw [← Finset.sum_mul] at H'
  exact le_of_mul_le_mul_right H' hB

theorem ten_of_weighted_certificate {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ}
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c) (hd : ∀ e, 0 < G.length e)
    (budget : ∑ e, w e * edgeCost (G.length e) < m) : 10 ≤ unitDistanceGraph.chromaticNumber := by
  change (9 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 9)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c,hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  exact (not_lt_of_ge (sharp_drawing_bound G w hw hmin hd c hc)) budget

end
end Lemmata.ThreeSpaceColorBounds
