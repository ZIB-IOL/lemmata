module

public import Lemmata.ThreeSpaceNine.SecantDirections
public import Lemmata.ThreeSpaceNine.ContinuumLimits
public import Lemmata.ThreeSpaceNine.AnnulusData

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Topology

private theorem ae_avoids_summable_caps (B : ℕ → Finset (UnitSphere × ℝ))
    (hb : ∀ n, ∀ b ∈ B n, 0 < b.2) (hs : Summable (fun n => ∑ b ∈ B n, b.2)) :
    ∀ᵐ z ∂surface, ∀ᶠ n in atTop, ∀ b ∈ B n, ∀ y ∈ closedBall b.1 b.2, dist y z ≠ 1 := by
  classical
  let T (n) := (B n).filter (fun b => b.2 < 1/2)
  have he (n) (b) (h : b ∈ T n) := Finset.mem_filter.mp h
  have H := ae_sphere_avoids_exceptional_neighbors T (fun n b h => ⟨hb n b (he n b h).1,(he n b h).2⟩)
    (Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun b h => (hb n b (he n b h).1).le)
      (fun n => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b h _ => (hb n b h).le)) hs)
  filter_upwards [H] with z hz
  filter_upwards [hz,hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hsmall
  intro b h
  exact hn b (Finset.mem_filter.mpr ⟨h,lt_of_le_of_lt (Finset.single_le_sum (f := fun b : UnitSphere × ℝ => b.2)
    (fun b h => (hb n b h).le) h) hsmall⟩)

/-- A Hausdorff limit of connected sets carrying positive threshold weight
outside the exceptional caps excludes the label from its open straddling set. -/
theorem continuum_avoids_support {C : SpherePalette 5} {p : UnitSphere} {α : ℝ} {hcut : 5*α < 1}
    (hα : 0 < α) (D : ℕ → ChargedAnnulus C p α hcut) (i : Fin 5)
    (hk : Tendsto (fun n => (D n).scale) atTop atTop)
    (hs : Summable (fun n => ∑ b ∈ (D n).caps, b.2))
    (K : ℕ → NonemptyCompacts UnitSphere) (L : NonemptyCompacts UnitSphere)
    (hlim : Tendsto K atTop (𝓝 L)) (hconn : ∀ n, IsPreconnected (K n : Set UnitSphere))
    (hpos : ∀ n, ∀ z ∈ K n, 0 < (D n).map z i) :
    Disjoint (straddledBy L) (surface.restrict (C.carrier i)).support := by
  have hav := ae_avoids_summable_caps (fun n => (D n).caps) (fun n => (D n).positive) hs
  have H : ∀ᵐ z ∂surface, z ∈ straddledBy L → z ∉ C.carrier i := by
    filter_upwards [hav,ae_frameFraction_one (C.measurable i)] with z hz hden hstr hmem
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hstr
    let U := {x : UnitSphere | dist x z < 1}
    let V := {x : UnitSphere | 1 < dist x z}
    have hu := hlim.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      (show IsOpen U from isOpen_lt (continuous_id.dist continuous_const) continuous_const)).mem_nhds ⟨a,ha,ha'⟩)
    have hv := hlim.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      (show IsOpen V from isOpen_lt continuous_const (continuous_id.dist continuous_const))).mem_nhds ⟨b,hb,hb'⟩)
    have h₁ : Tendsto (fun n => rotationFraction (C.carrier i) (D n).scale z) atTop (𝓝 1) := by
      simpa only [rotationFraction_eq_frameFraction (C.measurable i),reciprocalRadius,Function.comp_def] using (hden hmem).comp hk
    obtain ⟨n,hun,hvn,hen,hzn⟩ := (hu.and (hv.and (hz.and (h₁.eventually (lt_mem_nhds (show 1-α < 1 by linarith)))))).exists
    obtain ⟨u,huk,hu'⟩ := hun
    obtain ⟨v,hvk,hv'⟩ := hvn
    obtain ⟨y,hy,hyz⟩ := (hconn n).intermediate_value huk hvk (f := fun y => dist y z) (by fun_prop)
      ⟨(show dist u z < 1 from hu').le,(show 1 < dist v z from hv').le⟩
    have hh := hpos n y hy
    rw [(D n).threshold y (fun b h hb => hen b h y (ball_subset_closedBall hb) hyz)] at hh
    have hfrac := ((sphereThreshold_properties C _ hcut y).2.2 i).mp hh
    have hsum := rotationFraction_add_le_one (C.measurable i) (C.independent i) hyz (D n).scale
    change 1-α < rotationFraction (C.carrier i) (D n).scale z at hzn
    linarith
  apply disjoint_left.mpr
  intro z hz hsup
  have hmass := (mem_support_iff_forall _).mp hsup _ ((isOpen_straddledBy L).mem_nhds hz)
  rw [Measure.restrict_apply (isOpen_straddledBy L).measurableSet] at hmass
  exact hmass.ne' (measure_eq_zero_iff_ae_notMem.mpr (H.mono fun _ h h' => h h'.1 h'.2))

end Lemmata.ThreeSpaceNine
