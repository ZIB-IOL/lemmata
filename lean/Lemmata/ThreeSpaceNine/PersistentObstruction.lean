module

public import Lemmata.ThreeSpaceNine.FillPatches
public import Lemmata.ThreeSpaceNine.ExceptionalComponents
public import Lemmata.ThreeSpaceNine.ComponentCover

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory
open scoped Topology Classical

/-- Some sphere map into a persistent face complex does not extend even if the
whole two-skeleton of the label simplex is allowed as the target of the filling. -/
theorem exists_persistent_sphere_obstruction (C : ColorClasses 8) :
    ∃ a : Space, ¬ FillsIntoSpatialBalls (faceSpace (fun s => PersistentAt C s a))
      (faceSpace (fun s => s.card ≤ 3)) := by
  classical
  by_contra! hfill
  let : CompactSpace (@Cubical.unit_cube 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) 1))
  let embed (u : @Cubical.unit_cube 3) : Space := WithLp.toLp 2 (fun j => 5 * u.val j)
  have hec : Continuous embed := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  let K := range embed
  have hK : IsCompact K := isCompact_range hec
  obtain ⟨P, R, hR, hcover, hsmall⟩ := finite_witness_patches C hK
  have hpatch (a : P) : ∀ᶠ t : ℝ in 𝓝[>] 0, t < R a.val/8 :=
    nhdsWithin_le_nhds (gt_mem_nhds (div_pos (hR _) (by norm_num)))
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨τ, hτP, hτ, hτsmall⟩ := ((eventually_all.mpr hpatch).and
    (hpositive.and (nhdsWithin_le_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))))).exists
  change 0 < τ at hτ
  let ε (n : ℕ) := τ * (1/2 : ℝ)^n
  have hε (n) : 0 < ε n := mul_pos hτ (by positivity)
  have hετ (n) : ε n ≤ τ := mul_le_of_le_one_right hτ.le (pow_le_one₀ (by norm_num) (by norm_num))
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  have hα8 : 8*α < 1 := by norm_num [α]
  have ex (n : ℕ) := ((simultaneous_exceptional_balls C P R (fun a _ => hR a) hsmall hα (hε n)).and
    (hpositive.and (nhdsWithin_le_nhds
      (gt_mem_nhds (by positivity : 0 < 1/((n:ℝ)+1)))))).exists
  choose r hr using ex
  choose T hpos hdis hrad hbad using fun n => (hr n).1
  have hrpos (n) : 0 < r n := (hr n).2.1
  have hrt : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨
    squeeze_zero (fun n => (hrpos n).le) (fun n => (hr n).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall hrpos⟩
  have hbounded (n b) (hb : b ∈ T n) : b.2 ≤ ∑ a ∈ T n, a.2 :=
    Finset.single_le_sum (fun a ha => (hpos n a ha).le) hb
  have hsum : Summable (fun n => ∑ a ∈ T n, a.2) := Summable.of_nonneg_of_le
    (fun n => Finset.sum_nonneg fun a ha => (hpos n a ha).le) (fun n => (hrad n).le)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left τ)
  have hmod (n) := fill_persistent_patches C P R hcover (faceSpace (fun s : Finset (Fin 8) => s.card ≤ 3))
    (fun a _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.card_le_three⟩) (fun a _ => hfill a) (hrpos n) hα8 (T n)
    (hpos n) (hdis n) (fun a ha => (hrad n).le.trans ((hετ n).trans (hτP ⟨a,ha⟩).le)) (hbad n)
  choose F hface hout using hmod
  have hdiam (i : Fin 8) := eventually_small_modified_components (C.measurable i) (C.independent i)
    hK hα hrt T (fun n a ha => ⟨hpos n a ha,
      (hbounded n a ha).trans ((hrad n).le.trans ((hετ n).trans hτsmall.le))⟩) hdis hsum
  obtain ⟨n, hn⟩ := (eventually_all.mpr hdiam).exists
  let U (i : Fin 8) := {u : @Cubical.unit_cube 3 | 0 < F n (embed u) i}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt continuous_const (((continuous_apply i).comp (F n).continuous).comp hec)
  have hf (u) := hface n (embed u) (mem_range_self u)
  have hc (u) : ∃ i, u ∈ U i := by
    have hp := hf u
    by_contra! h
    have hz : ∀ i, F n (embed u) i = 0 := fun i =>
      le_antisymm (not_lt.mp (h i)) (hp.1 i)
    have htotal := hp.2.1
    simp [hz] at htotal
  have hcard (u) : (Finset.univ.filter (fun i => u ∈ U i)).card ≤ 3 := by
    have hp := hf u
    exact hp.2.2
  obtain ⟨i, S, hSU, hSc, j, x, hx, y, hy, hxj, hyj⟩ := cube_connected_crossing U ho hc hcard
  have hd := hn i (embed '' S) (image_subset_range _ _) (hSc.image embed hec.continuousOn)
    (by
      rintro _ ⟨u, hu, rfl⟩ huout
      have hh : 0 < F n (embed u) i := hSU hu
      rw [hout n _ huout] at hh
      exact ((thresholdMap_properties C (hrpos n) hα8 _).2.2 i).mp hh)
    (embed x) (mem_image_of_mem _ hx) (embed y) (mem_image_of_mem _ hy)
  have hj := PiLp.dist_apply_le (embed x) (embed y) j
  change dist (5*x.val j) (5*y.val j) ≤ dist (embed x) (embed y) at hj
  rw [hxj, hyj] at hj
  norm_num [Real.dist_eq] at hj
  linarith

/-- Some persistent face complex admits a sphere map which does not extend
over the enclosed ball with values in that same complex. -/
theorem exists_nonfillable_persistent_complex (C : ColorClasses 8) :
    ∃ a : Space, ¬ FillsSpatialBalls (faceSpace (fun s => PersistentAt C s a)) := by
  obtain ⟨a, ha⟩ := exists_persistent_sphere_obstruction C
  exact ⟨a, fun h => ha (h.into (fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.card_le_three⟩))⟩

end Lemmata.ThreeSpaceNine
