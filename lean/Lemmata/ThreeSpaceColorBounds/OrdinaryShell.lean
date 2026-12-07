module

public import Lemmata.ThreeSpaceColorBounds.MarkedField
public import Lemmata.ThreeSpaceColorBounds.ShellPacking
public import Lemmata.ThreeSpaceColorBounds.MeasurableShell
public import Lemmata.ThreeSpaceNine.Main
import all Lemmata.ThreeSpaceColoring.Main

/-! # Six ordinary colors in every neighborhood of a unit sphere -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceColorBounds.LocalTransfer
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Classical
noncomputable section

private theorem sampled_cores {k : ℕ} (d : X → Fin k) (hm : Measurable d)
    (proper : ∀ y : X, Transfer.OAI.HN3.usq y = 1 → ∀ᵐ x ∂volume, d x ≠ d (x+y)) :
    ∃ B : Fin k → Set X, (∀ i, MeasurableSet (B i)) ∧ (∀ᵐ x ∂volume, x ∈ B (d x)) ∧
      ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Transfer.OAI.HN3.usq (x-y) ≠ 1 := by
  let N := {x : X | ¬ Transfer.OAI.HN3.DensityOne3 {z | d z = d x} x}
  have hn : volume N = 0 := by
    have H := Transfer.OAI.HN3.ae_density_actual3 d hm
    rwa [ae_iff] at H
  let D := toMeasurable volume N
  have hd : volume D = 0 := by simpa [D] using hn
  refine ⟨fun i => {z | d z = i} \ D, fun i => (measurableSet_eq_fun hm measurable_const).diff
    (measurableSet_toMeasurable _ _), (measure_eq_zero_iff_ae_notMem.mp hd).mono fun _ hz => ⟨rfl,hz⟩,?_⟩
  intro i x hx y hy dxy
  have dens {t : X} (ht : t ∈ {z | d z=i} \ D) : Transfer.OAI.HN3.DensityOne3 {z | d z=i} t := by
    have H : t ∉ N := fun h => ht.2 (subset_toMeasurable _ _ h)
    have good : Transfer.OAI.HN3.DensityOne3 {z | d z=d t} t := not_not.mp H
    exact (show d t = i from ht.1) ▸ good
  exact Transfer.OAI.HN3.density_unit_free d hm proper i dxy (dens hy) (dens hx)

/-- Even with completely arbitrary color classes, five labels do not suffice
on an open shell of any positive thickness about the unit sphere. -/
theorem no_five_ordinary_shell {ε : ℝ} (hε : 0<ε) :
    ¬ ∃ c : shellDomain ε → Fin 5, Proper c := by
  rintro ⟨c,hc⟩
  obtain ⟨r,ω,hr,full⟩ := model_of_shell hε c hc
  obtain ⟨η,⟨p,_,inside⟩,d,hm,hprop,allowedLabels⟩ := marked_sample permitted ω full
  obtain ⟨B,hB,cover,ind⟩ := sampled_cores d hm hprop
  let O : Set X := {z | |dist (coordinates.symm z) p-1| < r}
  have ho : IsOpen O := isOpen_lt (((coordinates.symm.toContinuousLinearEquiv.continuous.dist
    continuous_const).sub continuous_const).abs) continuous_const
  have pos (z : X) (hz : z ∈ O) : 0 < marker permitted η z := by
    obtain ⟨δ,hδ,ball_in⟩ := Metric.isOpen_iff.mp ho z hz
    have H := marker_lower permitted η (x:=z) (d:=min 1 δ) (min_le_left ..) (fun b hb => by
      apply inside b
      apply ball_in
      change dist (Transfer.OAI.HN3.emb b) z < δ
      rw [dist_comm]
      exact hb.trans_le (min_le_right ..))
    exact (lt_min zero_lt_one hδ).trans_le H
  let A (i : Fin 5) := coordinates ⁻¹' B (firstFive i)
  apply no_five_measurable_shell p hr A
  · intro i; exact ((hB _).preimage quasiMeasurePreserving_coordinates.measurable).nullMeasurableSet
  · intro i x hx y hy hxy
    apply ind (firstFive i) _ hx _ hy
    change ‖(coordinates x).1-(coordinates y).1‖^2+((coordinates x).2-(coordinates y).2)^2=1
    rw [← coordinate_distance_sq,hxy,one_pow]
  · filter_upwards [quasiMeasurePreserving_coordinates.ae allowedLabels,quasiMeasurePreserving_coordinates.ae cover]
      with z allowed hz hnear
    have inc : coordinates z ∈ O := by simpa [O] using hnear
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (allowed (pos _ inc))
    refine ⟨i,?_⟩
    change coordinates z ∈ B (firstFive i)
    rw [he]
    exact hz

/-- Every open set containing an entire sphere of radius one has ordinary
unit-distance chromatic number at least six. -/
theorem no_five_neighborhood (p : Space) (U : Set Space) (ho : IsOpen U) (inc : sphere p 1 ⊆ U) :
    ¬ ∃ c : U → Fin 5, Proper c := by
  rintro ⟨c,hc⟩
  obtain ⟨ε,hε,near⟩ := thin_shell_in_open ho inc
  apply no_five_ordinary_shell hε
  let f (z : shellDomain ε) : U := ⟨p+z.val,near _ (by rw [dist_eq_norm,add_sub_cancel_left]; exact z.property)⟩
  exact ⟨c ∘ f, fun x y h => hc (f x) (f y) (by change dist (p+x.val) (p+y.val)=1; rwa [dist_add_left])⟩

/-- In particular every open thickening of the unit sphere contains a finite
unit-distance graph that forces six ordinary colors. -/
theorem finite_six_witness (p : Space) {ε : ℝ} (hε : 0<ε) :
    ∃ V : Finset (shell (sphere p 1) ε), Witness 5 V :=
  (finite_witness_iff _).mp (no_five_neighborhood p _ isOpen_thickening (self_subset_thickening hε _))

/-- Every open neighborhood of a unit sphere contains a finite induced
unit-distance graph whose chromatic number is at least six. -/
theorem finite_graph_in_neighborhood (p : Space) (U : Set Space) (ho : IsOpen U) (inc : sphere p 1 ⊆ U) :
    ∃ V : Finset U, 6 ≤ (unitDistanceGraph.comap (fun z : V => z.val.val)).chromaticNumber := by
  obtain ⟨V,hV⟩ := (finite_witness_iff U).mp (no_five_neighborhood p U ho inc)
  let G := unitDistanceGraph.comap (fun z : V => z.val.val)
  refine ⟨V,?_⟩
  change (5 : ℕ∞) + 1 ≤ G.chromaticNumber
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 5)).2
  apply lt_of_not_ge
  intro small
  obtain ⟨color⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp small
  let d (x : U) : Fin 5 := if hx : x ∈ V then color ⟨x,hx⟩ else 0
  obtain ⟨x,hx,y,hy,hd,he⟩ := hV d
  exact color.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hd (by simpa only [d,dite_eq_left hx,dite_eq_left hy] using he)

/-- In a shell of fixed positive thickness any five measurable independent
sets leave a positive volume uncovered, uniformly over the five sets. -/
theorem uniform_shell_volume_gap (p : Space) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > (0:ℝ), ∀ A : Fin 5 → Set Space, (∀ i, MeasurableSet (A i)) →
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) →
      δ ≤ volume.real ({z | |dist z p-1| < ε} \ ⋃ i, A i) := by
  let U (t : ℝ) : Set Space := {z | |dist z p-1| < t}
  have ho (t) : IsOpen (U t) := isOpen_lt (((continuous_id.dist continuous_const).sub continuous_const).abs) continuous_const
  have inc : sphere p 1 ⊆ U (ε/2) := by
    intro x hx
    change |dist x p-1| < ε/2
    rw [mem_sphere.mp hx,sub_self,abs_zero]
    exact half_pos hε
  obtain ⟨V,hV⟩ := (finite_witness_iff (k:=5) _).mp (no_five_neighborhood p _ (ho _) inc)
  let B := ball (0:Space) (ε/2)
  have hB : 0 < volume.real B := ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (half_pos hε))).ne' measure_ball_lt_top.ne
  obtain ⟨z,hz,_,_,_,_⟩ := hV (fun _ => 0)
  have card : (0:ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr (show V.Nonempty from ⟨z,hz⟩)
  refine ⟨volume.real B/V.card,div_pos hB card,fun A hm hind => ?_⟩
  apply (div_le_iff₀ card).mpr
  rw [mul_comm]
  apply witness_volume_gap V hV _ (ho ε).measurableSet _ A hm hind
  · intro x _ b hb
    have H := abs_dist_sub_le (b+x.val) x.val p
    change dist b 0 < ε/2 at hb
    rw [dist_eq_norm b 0,sub_zero] at hb
    rw [show dist (b+x.val) x.val = ‖b‖ by rw [dist_eq_norm,add_sub_cancel_right]] at H
    have hi : |dist x.val p-1| < ε/2 := x.property
    change |dist (b+x.val) p-1| < ε
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp H).1,(abs_lt.mp hi).1],
      by linarith [(abs_le.mp H).2,(abs_lt.mp hi).2]⟩
  · exact measure_ne_top_of_subset (show U ε ⊆ ball p (1+ε) from fun z hz => by
      change |dist z p-1| < ε at hz
      change dist z p < 1+ε
      linarith [(abs_lt.mp hz).2]) measure_ball_lt_top.ne

/-- Every sphere of radius one meets at least six distinct color closures in
every finite proper coloring of three-space, without a regularity assumption. -/
theorem six_closures_on_every_unit_sphere {k : ℕ} (c : Space → Fin k) (hc : Proper c) (p : Space) :
    6 ≤ (Finset.univ.filter fun i => (sphere p 1 ∩ closure {x | c x=i}).Nonempty).card := by
  let t := Finset.univ.filter fun i => (sphere p 1 ∩ closure {x | c x=i}).Nonempty
  change 6 ≤ t.card
  by_contra! h
  have ambient := (Lemmata.ThreeSpaceNine.three_space_chromatic_lower_bounds.2).trans
    (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (unitDistanceGraph_colorable_iff.mpr ⟨c,hc⟩))
  have hn : 9 ≤ k := by exact_mod_cast ambient
  obtain ⟨s,ts,_,hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) (show t.card ≤ 5 by omega)
    (show 5 ≤ (Finset.univ : Finset (Fin k)).card by simp; omega)
  obtain ⟨i,hi,hit⟩ := extra_closure (isCompact_sphere p 1) (k:=5) (fun ε hε =>
    no_five_neighborhood p _ isOpen_thickening (self_subset_thickening hε _)) c hc s hs
  exact hi (ts (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩))

end
end Lemmata.ThreeSpaceColorBounds.Shell
