module

public import Lemmata.ThreeSpaceColorBounds.Persistence
public import Lemmata.ThreeSpaceNine.SphereThreshold
public import Lemmata.ThreeSpaceNine.EssentialInteriors

/-! # Countable self-contact is incompatible with nine Borel colors

The spatial cube crossing and the spherical component estimate are Pelleriti's.
The limits localize four spatial colors and three more colors on one unit sphere.
The common circle is then almost everywhere covered by just two Borel classes.
-/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Contacts
open Lemmata Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine
open Metric Set Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section

/-- Simultaneous positive mass at arbitrarily small scales gives a common point
of closure after taking a finite-label and compact-center subsequence. -/
private theorem common_closure {X : Type*} [MetricSpace X] {k q : ℕ}
    (A : Fin k → Set X) {K : Set X} (hK : IsCompact K)
    (H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin k), ∃ x ∈ K, t.card = q ∧
      ∀ i ∈ t, ∃ z ∈ A i, dist z x ≤ reciprocalRadius n) :
    ∃ x ∈ K, ∃ t : Finset (Fin k), t.card = q ∧ ∀ i ∈ t, x ∈ closure (A i) := by
  obtain ⟨t,ht⟩ := frequently_exists.mp H
  obtain ⟨f,hf,hall⟩ := extraction_of_frequently_atTop ht
  choose x hx hc hz using hall
  obtain ⟨a,ha,g,hg,hlim⟩ := hK.tendsto_subseq hx
  refine ⟨a,ha,t,hc 0,?_⟩
  intro i hi
  choose z hzi hnear using fun n => hz (g n) i hi
  apply mem_closure_of_tendsto (b := atTop) (f := z) _ (.of_forall hzi)
  have hr := ((tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.comp
    (hf.tendsto_atTop.comp hg.tendsto_atTop))
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_triangle (z n) (x (g n)) a).trans (add_le_add (hnear n) le_rfl))
    (by simpa using hr.add (tendsto_iff_dist_tendsto_zero.mp hlim)))

/-- Four closures meet for every nine-class Borel partition of almost all of space. -/
theorem four_spatial_closures (C : ColorClasses 9) :
    ∃ (x : Space) (t : Finset (Fin 9)), t.card = 4 ∧ ∀ i ∈ t, x ∈ closure (C.carrier i) := by
  let : CompactSpace (@Cubical.unit_cube 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) 1))
  let embed (u : @Cubical.unit_cube 3) : Space := WithLp.toLp 2 (fun j => 5 * u.val j)
  have hec : Continuous embed := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  let K := range embed
  have hK : IsCompact K := isCompact_range hec
  suffices H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin 9), ∃ x ∈ K, t.card = 4 ∧
      ∀ i ∈ t, ∃ z ∈ C.carrier i, dist z x ≤ reciprocalRadius n by
    obtain ⟨x,_,t,ht,h⟩ := common_closure C.carrier hK H
    exact ⟨x,t,ht,h⟩
  apply Eventually.frequently
  have hs (i : Fin 9) := eventually_small_connected_sets (C.measurable i) (C.independent i)
    hK (by norm_num : (0:ℝ) < 1/10) reciprocalRadius_tendsto
  filter_upwards [eventually_all.mpr hs] with n hn
  let r := reciprocalRadius n
  have hr : 0 < r := reciprocalRadius_pos n
  let U (i : Fin 9) := {u : @Cubical.unit_cube 3 | (1/10:ℝ) < ballDensity (C.carrier i) r (embed u)}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const ((continuous_ballDensity _ hr).comp hec)
  have hcov (u) : ∃ i, u ∈ U i := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (f := fun i => ballDensity (C.carrier i) r (embed u)) (g := fun _ => (1/10:ℝ)) (fun i _ => not_lt.mp (h i))
    change (∑ i, ballDensity (C.carrier i) r (embed u)) ≤ ∑ _ : Fin 9, (1/10 : ℝ) at H
    rw [C.sum_ballDensity _ hr] at H
    norm_num at H
  have hex : ∃ u, 4 ≤ (Finset.univ.filter (fun i => u ∈ U i)).card := by
    by_contra! h
    obtain ⟨i,S,hsub,hconn,j,x,hx,y,hy,hxj,hyj⟩ := cube_connected_crossing U ho hcov (fun u => by have := h u; omega)
    have hdiam := hn i (embed '' S) (image_subset_range _ _) (hconn.image _ hec.continuousOn)
      (by rintro _ ⟨u,hu,rfl⟩; exact hsub hu) (embed x) (mem_image_of_mem _ hx) (embed y) (mem_image_of_mem _ hy)
    have H := PiLp.dist_apply_le (embed x) (embed y) j
    change dist (5*x.val j) (5*y.val j) ≤ dist (embed x) (embed y) at H
    rw [hxj,hyj] at H
    norm_num [Real.dist_eq] at H
    linarith
  obtain ⟨u,hu⟩ := hex
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨t,embed u,mem_range_self u,htc,?_⟩
  intro i hi
  have hpos : (1/10:ℝ) < ballDensity (C.carrier i) r (embed u) := (Finset.mem_filter.mp (ht hi)).2
  have hnz : (C.carrier i ∩ closedBall (embed u) r).Nonempty := by
    by_contra! h
    simp [ballDensity,h] at hpos
    norm_num at hpos
  exact hnz

/-- A five-class Borel palette on the unit sphere has a point in three of its
relative color closures. -/
theorem three_spherical_closures (C : SpherePalette 5) :
    ∃ (u : UnitSphere) (s : Finset (Fin 5)), s.card = 3 ∧ ∀ i ∈ s, u ∈ closure (C.carrier i) := by
  suffices H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin 5), ∃ x ∈ (univ : Set UnitSphere), t.card = 3 ∧
      ∀ i ∈ t, ∃ z ∈ C.carrier i, dist z x ≤ reciprocalRadius n by
    obtain ⟨u,_,s,hs,h⟩ := common_closure C.carrier isCompact_univ H
    exact ⟨u,s,hs,h⟩
  apply Eventually.frequently
  let B : ℕ → Finset (UnitSphere × ℝ) := fun _ => ∅
  have hα : (0:ℝ) < 1/10 := by norm_num
  have small := eventually_all.mpr fun i => sphere_eventually_small_components
    (C.measurable i) (C.independent i) hα (show (0:ℝ) < 1/4 by norm_num)
    (k := id) tendsto_id B (by simp [B]) (by simp [B]) (by simp [B])
  filter_upwards [small] with n hn
  let U (i : Fin 5) := {u | (1/10:ℝ) < rotationFraction (C.carrier i) n u}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (continuous_rotationFraction (C.measurable i) n)
  have hcov (u) : ∃ i, u ∈ U i := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (f := fun i => rotationFraction (C.carrier i) n u) (g := fun _ => (1/10:ℝ)) (fun i _ => not_lt.mp (h i))
    change (∑ i, rotationFraction (C.carrier i) n u) ≤ ∑ _ : Fin 5, (1/10 : ℝ) at H
    rw [sum_rotationFraction] at H
    norm_num at H
  have hex : ∃ u, 3 ≤ (Finset.univ.filter (fun i => u ∈ U i)).card := by
    by_contra! h
    obtain ⟨i,S,hS,hconn,x,hx,y,hy,hd⟩ := sphere_connected_crossing U ho hcov (fun u => by have := h u; omega)
    have H := hn i S hconn (fun z hz _ => hS hz) x hx y hy
    change Real.sqrt 2 ≤ dist x y at hd
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  obtain ⟨u,hu⟩ := hex
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨t,u,mem_univ _,htc,?_⟩
  intro i hi
  have hpos : (1/10:ℝ) < rotationFraction (C.carrier i) n u := (Finset.mem_filter.mp (ht hi)).2
  rw [rotationFraction_eq_frameFraction (C.measurable i)] at hpos
  have hnz : (((fun U => rotate U u) ⁻¹' C.carrier i) ∩ closedBall 1 (reciprocalRadius n)).Nonempty := by
    by_contra! h
    simp [frameFraction,h] at hpos
    norm_num at hpos
  obtain ⟨V,hV,hnear⟩ := hnz
  refine ⟨rotate V u,hV,le_trans ?_ hnear⟩
  change dist (V.val (u:Space)) (u:Space) ≤ dist V.val (1:FrameGroup).val
  rw [dist_eq_norm,dist_eq_norm]
  have H := (V.val - (1:FrameGroup).val).le_opNorm (u:Space)
  rw [mem_sphere_zero_iff_norm.mp u.prop,mul_one] at H
  exact H

private theorem angular_countable_null {S : Set AngularCircle} (h : S.Countable) :
    volume S = 0 := by
  let T := 2*Real.pi
  let g (t : AngularCircle) : ℝ := (AddCircle.equivIoc T 0 t).val
  have law : MeasurePreserving g volume (volume.restrict (Ioc 0 (0+T))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc T)
  exact measure_mono_null (subset_preimage_image g S)
    (law.quasiMeasurePreserving.preimage_null ((h.image g).measure_zero _))

/-- Nine Borel colors force an uncountable set of same-color contacts with a
unit sphere whose center lies in that color's closure. -/
theorem uncountable_contact_of_nine (c : Space → Fin 9) (hm : Measurable c) (hc : Proper c) :
    ∃ (i : Fin 9) (x : Space), x ∈ closure {z | c z = i} ∧
      ¬ (({z | c z = i} : Set Space) ∩ sphere x 1).Countable := by
  by_contra! h
  let A (i : Fin 9) := c ⁻¹' {i}
  have hA (i) : MeasurableSet (A i) := hm (measurableSet_singleton i)
  let C : ColorClasses 9 :=
    { carrier := A
      measurable := hA
      disjoint := fun _ _ hij => (Set.disjoint_singleton.mpr hij).preimage _
      cover := .of_forall fun x => ⟨c x,rfl⟩
      independent := fun i x hx y hy hd => hc x y hd (hx.trans hy.symm) }
  obtain ⟨x,I,hI,hx⟩ := four_spatial_closures C
  let f (u : UnitSphere) : Space := x+(u:Space)
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  have hfi : Function.Injective f := fun u v huv => Subtype.ext (add_left_cancel huv)
  have hsph (u : UnitSphere) : f u ∈ sphere x 1 := by simp [f]
  let D := Finset.univ \ I
  have hD : D.card = 5 := by simp [D,Finset.card_sdiff_of_subset (Finset.subset_univ _),hI]
  let e : Fin 5 ≃ D := Fintype.equivOfCardEq (by simpa using hD.symm)
  have hnull (i) (hi : i ∈ I) : surface (f ⁻¹' A i) = 0 := by
    have cnt := (h i x (hx i hi)).preimage hfi
    let _ : NullSingletonClass surface := ⟨surface_singleton⟩
    apply Set.Countable.measure_zero (s := f ⁻¹' A i) _ surface
    apply cnt.mono
    intro u hu
    exact ⟨hu,hsph u⟩
  let B : SpherePalette 5 :=
    { carrier := fun j => f ⁻¹' A (e j).val
      measurable := fun j => (hA _).preimage hf.measurable
      disjoint := fun _ _ hij => (C.disjoint (fun he => hij (e.injective (Subtype.ext he)))).preimage _
      independent := fun j u hu v hv hd => C.independent _ _ hu _ hv (by change dist (x+(u:Space)) (x+(v:Space)) = 1; rw [dist_add_left]; exact hd)
      cover := by
        filter_upwards [ae_all_iff.mpr (fun i : I => (measure_eq_zero_iff_ae_notMem.mp (hnull _ i.prop)))] with u hu
        have hmem : c (f u) ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi => hu ⟨_,hi⟩ rfl⟩
        exact ⟨e.symm ⟨_,hmem⟩, by change c (f u) = (e (e.symm _)).val; simp⟩ }
  obtain ⟨u,s,hs,hy⟩ := three_spherical_closures B
  let y := f u
  let J := s.image (fun j => (e j).val)
  have hinj : Function.Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  have hjcard : J.card = 3 := (Finset.card_image_of_injective s hinj).trans hs
  have hJ (i) (hi : i ∈ J) : y ∈ closure (A i) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (closure_mono (image_preimage_subset f (A (e j).val))) (mem_closure_image hf.continuousAt (hy j hj))
  have hdIJ : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_sdiff.mp (e j).prop).2 hi
  let L := Finset.univ \ (I ∪ J)
  have hL : L.card = 2 := by
    simp [L,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint hdIJ,hI,hjcard]
  obtain ⟨a,b,hab,habt⟩ := Finset.card_eq_two.mp hL
  obtain ⟨U,hU⟩ := exists_rotate northPole u
  let p (t : AngularCircle) := f (rotate U (neighborCircle t))
  have pm : Measurable p := hf.measurable.comp ((measurePreserving_rotate U).measurable.comp measurable_neighborCircle)
  have injN : Function.Injective neighborCircle := fun a b he =>
    latitude_injective_at (by norm_num : (1/2:ℝ) ∈ Ioo (-1:ℝ) 1) (congrArg Subtype.val he)
  have injR : Function.Injective (rotate U) := (show Isometry (rotate U) from fun a b => by
    rw [edist_dist,edist_dist,dist_rotate]).injective
  have injp : Function.Injective p := hfi.comp (injR.comp injN)
  have py (t) : p t ∈ sphere y 1 := by
    change dist (x+(rotate U (neighborCircle t):Space)) (x+(u:Space)) = 1
    rw [dist_add_left]
    change dist (rotate U (neighborCircle t)) u = 1
    rw [← hU,dist_rotate,dist_comm,dist_north_neighbor]
  have almost (i) (hi : i ∈ I ∪ J) : volume (p ⁻¹' A i) = 0 := by
    apply angular_countable_null
    rcases Finset.mem_union.mp hi with hxi | hyi
    · apply ((h i x (hx i hxi)).preimage injp).mono
      intro t ht; exact ⟨ht,hsph _⟩
    · apply ((h i y (hJ i hyi)).preimage injp).mono
      intro t ht; exact ⟨ht,py t⟩
  have cover : ∀ᵐ t ∂volume, t ∈ p ⁻¹' A a ∨ t ∈ p ⁻¹' A b := by
    filter_upwards [ae_all_iff.mpr (fun i : (I ∪ J : Finset (Fin 9)) =>
      measure_eq_zero_iff_ae_notMem.mp (almost _ i.prop))] with t ht
    have hm : c (p t) ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi => ht ⟨_,hi⟩ rfl⟩
    rw [habt] at hm
    simpa [p,A] using hm
  obtain ⟨t,ht⟩ := neighbor_circle_monochromatic ((hA a).preimage pm).nullMeasurableSet cover
  have unit : dist (p t) (p (t+(neighborAngle:AngularCircle))) = 1 := by
    change dist (x+_) (x+_) = 1
    rw [dist_add_left]
    change dist (rotate U (neighborCircle t)) (rotate U (neighborCircle _)) = 1
    rw [dist_rotate,dist_neighbor_step]
  rcases ht with ⟨ht,ht'⟩ | ⟨ht,ht'⟩ <;> exact hc _ _ unit (ht.trans ht'.symm)

end
end Lemmata.ThreeSpaceColorBounds.Contacts
