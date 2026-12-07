module

public import Lemmata.ThreeSpaceColorBounds.Placements
public import Lemmata.ThreeSpaceColorBounds.Stationarity

/-! # A sequence of bounded approximate drawings can certify ten colors -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring MeasureTheory Metric Set Filter
open scoped ENNReal Topology
noncomputable section

/-- All the drawings fit in one ball. The total weighted absolute edge error
stays bounded, a nine-color assignment always costs at least one, and individual
edge errors can be made uniformly arbitrarily small. -/
theorem ten_of_bounded_approximations {V E : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    (G : ∀ n, Drawing (V n) (E n)) (w : ∀ n, E n → ℝ) (hw : ∀ n e, 0 ≤ w n e)
    {M B : ℝ} (hM : ∀ n v, ‖(G n).point v‖ ≤ M)
    (hB : ∀ n, ∑ e, w n e * |(G n).length e - 1| ≤ B)
    (hmin : ∀ n (c : V n → Fin 9), 1 ≤ conflictWeight (G n) (w n) c)
    (close : ∀ δ > (0:ℝ), ∃ n, ∀ e, |(G n).length e - 1| < δ) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  classical
  change (9 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 9)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c,hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  obtain ⟨C⟩ := cores_of_arbitrary_coloring c hc
  let A (i : Fin 9) := C.carrier i ∩ ball 0 (1+M)
  let L := volume.real (ball (0 : Space) 1)
  have hL : 0 < L := ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (by norm_num : (0:ℝ) < 1))).ne' measure_ball_lt_top.ne
  let α := L/(36*(|B|+1))
  have hα : 0 < α := div_pos hL (by positivity)
  have small (i : Fin 9) : ∀ᶠ r in 𝓝 (1:ℝ), hits (A i) r ≤ 2*α*|r-1| := by
    have H := hits_littleO (A := A i) ((C.measurable i).inter measurableSet_ball)
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
      (fun x hx y hy => C.independent i x hx.1 y hy.1)
    filter_upwards [H.bound hα,lt_mem_nhds (by norm_num : (1/2:ℝ)<1)] with r hr hhalf
    change ‖r*hits (A i) r‖ ≤ α*‖r-1‖ at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hr
    have hpos := hits_nonneg (A i) r
    nlinarith [le_abs_self (r*hits (A i) r),mul_nonneg (sub_nonneg.mpr hhalf.le) hpos]
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr small)
  obtain ⟨n,hn⟩ := close (min δ (1/2)) (lt_min hδ (by norm_num))
  have err (e) := (hn e).trans_le (min_le_left ..)
  have pos (e) : 0 < (G n).length e := by
    have he := (abs_lt.mp ((hn e).trans_le (min_le_right ..))).1
    linarith
  have H := window_hits_bound (R := 1) (G n) C (w n) (hw n) (hmin n) pos (hM n)
  have sum (e : E n) : ∑ i, hits (A i) ((G n).length e) ≤ 18*α*|(G n).length e - 1| := by
    have HH := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hnear (by simpa [Real.dist_eq] using err e) i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
    exact HH.trans_eq (by push_cast; ring)
  have bound : L ≤ 18*α*B := calc
    L ≤ ∑ e, w n e * ∑ i, hits (A i) ((G n).length e) := by simpa [L,A] using H
    _ ≤ ∑ e, w n e*(18*α*|(G n).length e - 1|) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum e) (hw n e)
    _ = 18*α * ∑ e, w n e*|(G n).length e-1| := by rw [Finset.mul_sum]; congr 1; ext; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB n) (by positivity)
  have strict : 18*α*B < L := by
    dsimp [α]
    rw [show 18*(L/(36*(|B|+1)))*B = L*(18*B)/(36*(|B|+1)) by ring,
      div_lt_iff₀ (by positivity)]
    apply mul_lt_mul_of_pos_left _ hL
    linarith [le_abs_self B, abs_nonneg B]
  exact strict.not_ge bound

end
end Lemmata.ThreeSpaceColorBounds
