module

public import Lemmata.ThreeSpaceNine.RadialJumps
public import Lemmata.ThreeSpaceNine.SlopeDensity

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

private theorem eitherPair_volume_le {A C D : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (r : ℝ) :
    (volume.prod volume).real (eitherPair A C D r) ≤ 2*(volume.prod volume).real (pairWindow A C D r) := by
  have he : Prod.swap ⁻¹' pairWindow A C D r = pairWindow C A D r := by
    ext q
    exact and_congr and_comm (by simp only [Prod.fst_swap,Prod.snd_swap,mem_ofPred_eq,dist_comm])
  rw [two_mul]
  apply (measureReal_union_le ..).trans_eq
  rw [← he,measureReal_def,measureReal_def,measurePreserving_swap.measure_preimage
    (measurableSet_pairWindow hA hC hD r).nullMeasurableSet]

/-- A cubic little-o interaction forces invariance under a fixed radial translation
on binary rays, provided the translated segment stays inside a buffered region. -/
theorem radial_jump_zero {A C D K B : Set (ℝ × ℝ)} {E : Set ℝ} {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hE : MeasurableSet E) (hD : MeasurableSet D) (hK : MeasurableSet K) (hfin : volume D ≠ ⊤)
    (hbuf : ∀ x ∈ K, closedBall x η ⊆ D)
    (hpath : ∀ x ∈ B, ∀ t ∈ Icc 0 τ, radialShift t x ∈ K)
    (hbin : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ D → x.1 ∈ E → x ∈ A ∨ x ∈ C)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow A C D r)) =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    volume (jumpSet A E B τ) = 0 := by
  let h (n : ℕ) : ℝ := τ/(n+1:ℕ)
  have hp (n) : 0 < h n := div_pos hτ (by positivity)
  have hlim : Tendsto h atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat τ).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n => 3*h n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hlim.const_mul 3,.of_forall fun n => mul_pos (by norm_num) (hp n)⟩
  have he (n) : (n+1:ℕ)*h n = τ := by dsimp [h]; field_simp
  have hKD : K ⊆ D := fun x hx => hbuf x hx (mem_closedBall_self hη.le)
  have hBK : B ⊆ K := fun x hx => by simpa [radialShift] using hpath x hx 0 ⟨le_rfl,hτ.le⟩
  have hfK := measure_ne_top_of_subset hKD hfin
  have hfB := measure_ne_top_of_subset hBK hfK
  have hfH (r) : (volume.prod volume) (eitherPair A C D r) ≠ ⊤ := by
    apply measure_ne_top_of_subset (s := D ×ˢ D)
    · rintro x (hx|hx) <;> exact ⟨hx.1.1.1,hx.1.2.1⟩
    · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hfin hfin
  have hzero (N : ℕ) : volume (jumpSet A (denseSlopes E h N) B τ) = 0 := by
    let F := denseSlopes E h N
    let a := volume.real (jumpSet A F B τ)
    have hma : MeasurableSet F := measurableSet_denseSlopes hE h N
    have hfa : volume (jumpSet A F B τ) ≠ ⊤ := measure_ne_top_of_subset (fun _ hx => hx.1) hfB
    by_contra hn
    have hap : 0 < a := ENNReal.toReal_pos hn hfa
    let ε := a/(216*τ)
    have hε : 0 < ε := div_pos hap (by positivity)
    obtain ⟨n,⟨hnN,hnη⟩,hnε⟩ := (((eventually_ge_atTop N).and (hlim.eventually (Iio_mem_nhds hη))).and
      (h3.eventually (hsmall.bound hε))).exists
    let b := volume.real (jumpSet A F K (h n))
    have hfb : volume (jumpSet A F K (h n)) ≠ ⊤ := measure_ne_top_of_subset (fun _ hx => hx.1) hfK
    have htel := telescope_radial_jumps (B := B) hA hma hK (n+1) (h n) (fun x hx k =>
      hpath x hx _ ⟨mul_nonneg (Nat.cast_nonneg _) (hp n).le, (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr k.isLt.le) (hp n).le).trans (he n).le⟩)
    rw [he] at htel
    have hab : a ≤ (n+1:ℕ)*b := by
      simpa only [a,b,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfb) htel
    have hj := radial_jump_bound (F := F) (hp n) hA hC hD hK hma (fun _ hs => hs.1)
      (fun s hs => mem_iInter.mp hs.2 ⟨n,hnN⟩)
      (fun x hx => (closedBall_subset_closedBall hnη.le).trans (hbuf x hx)) hbin
    have hb : (h n)^2*b ≤ 2*(volume.prod volume).real (eitherPair A C D (3*h n)) := by
      simpa only [b,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (hfH _)) hj
    change ‖(volume.prod volume).real _‖ ≤ ε*‖(3*h n)^3‖ at hnε
    rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg (by positivity)] at hnε
    have H : a*(h n)^3 ≤ 108*τ*ε*(h n)^3 := calc
      _ ≤ ((n+1:ℕ)*b)*(h n)^3 := mul_le_mul_of_nonneg_right hab (by positivity)
      _ = ((n+1:ℕ)*h n)*((h n)^2*b) := by ring
      _ ≤ τ*(2*(2*(ε*(3*h n)^3))) := by
        rw [he]
        apply mul_le_mul_of_nonneg_left _ hτ.le
        exact hb.trans (mul_le_mul_of_nonneg_left ((eitherPair_volume_le hA hC hD _).trans
          (mul_le_mul_of_nonneg_left hnε (by norm_num))) (by norm_num))
      _ = _ := by ring
    have H' := (le_of_mul_le_mul_right H (pow_pos (hp n) 3))
    dsimp [ε] at H'
    field_simp [hτ.ne'] at H'
    nlinarith
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_mem_denseSlopes hE hp hlim),
    ae_all_iff.mpr (fun N => measure_eq_zero_iff_ae_notMem.mp (hzero N))] with x hx hN hj
  obtain ⟨N,hs⟩ := hx hj.2.1
  exact hN N ⟨hj.1,hs,hj.2.2⟩

end Lemmata.ThreeSpaceNine
