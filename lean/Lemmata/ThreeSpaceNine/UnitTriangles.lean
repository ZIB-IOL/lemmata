module

public import Lemmata.ThreeSpaceNine.RotationFractions
public import Lemmata.ThreeSpaceColoring.BoundaryNeighbors

public import Mathlib.Analysis.Normed.Module.Connected

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology

/-- At each scale the three probabilities on a unit equilateral triangle
sum to a number between one and two. -/
def TriangleBalance (p : ℕ → UnitSphere → ℝ) : Prop :=
  ∀ n x y z, dist x y = 1 → dist x z = 1 → dist y z = 1 →
    p n x + p n y + p n z ∈ Icc 1 2

/-- Along a sequence of probabilities, purity means convergence to zero or one. -/
def BinaryPure (p : ℕ → UnitSphere → ℝ) (x : UnitSphere) : Prop :=
  Tendsto (fun n => p n x) atTop (𝓝 0) ∨ Tendsto (fun n => p n x) atTop (𝓝 1)

private theorem pure_of_neighbor_purity {p : ℕ → UnitSphere → ℝ}
    (hm : ∀ n, Measurable (p n)) (hr : ∀ n x, p n x ∈ Icc 0 1)
    (ht : TriangleBalance p) (U : FrameGroup)
    (hp : ∀ᵐ t ∂angleLaw, BinaryPure p (rotate U (neighborCircle t))) :
    BinaryPure p (rotate U northPole) := by
  let y (t : AngularCircle) := rotate U (neighborCircle t)
  let A (b : ℝ) := {t | Tendsto (fun n => p n (y t)) atTop (𝓝 b)}
  have hA : MeasurableSet (A 0) := measurableSet_tendsto _ fun n =>
    (hm n).comp ((measurePreserving_rotate U).measurable.comp measurable_neighborCircle)
  obtain ⟨t, h⟩ := neighbor_circle_monochromatic hA.nullMeasurableSet
    (B := A 1) (volume_ac_angleLaw.ae_le hp)
  let s := t + (neighborAngle : AngularCircle)
  have he (n) := ht n (rotate U northPole) (y t) (y s)
    ((dist_rotate ..).trans (dist_north_neighbor _)) ((dist_rotate ..).trans (dist_north_neighbor _))
    ((dist_rotate ..).trans (dist_neighbor_step t))
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · right
    change Tendsto (fun n => p n (y t)) atTop (𝓝 0) at h₁
    change Tendsto (fun n => p n (y s)) atTop (𝓝 0) at h₂
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub (h₁.add h₂)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hl) tendsto_const_nhds
      (fun n => ?_) (fun n => (hr n _).2)
    linarith [(he n).1]
  · left
    change Tendsto (fun n => p n (y t)) atTop (𝓝 1) at h₁
    change Tendsto (fun n => p n (y s)) atTop (𝓝 1) at h₂
    have hu := (tendsto_const_nhds (x := (2:ℝ))).sub (h₁.add h₂)
    apply squeeze_zero (fun n => (hr n _).1) (fun n => ?_) (by convert hu using 2; norm_num)
    linarith [(he n).2]

/-- Purity propagates from almost every point to every point. A two-step walk
has an absolutely continuous endpoint law from every starting point. -/
theorem binaryPure_everywhere {p : ℕ → UnitSphere → ℝ}
    (hm : ∀ n, Measurable (p n)) (hr : ∀ n x, p n x ∈ Icc 0 1)
    (ht : TriangleBalance p) (hp : ∀ᵐ y ∂surface, BinaryPure p y) (x : UnitSphere) :
    BinaryPure p x := by
  obtain ⟨U, rfl⟩ := exists_rotate northPole x
  let V (t : AngularCircle) := U * axialFrame t * chordFlip
  have he (t : AngularCircle) : rotate (V t) northPole = rotate U (neighborCircle t) := by
    simp [V, rotate_mul, chordFlip_north, axial_neighbor]
  have hw := ((measurePreserving_rotate U).quasiMeasurePreserving.comp
    quasiMeasurePreserving_twoStep).ae hp
  have htwo : ∀ᵐ t ∂angleLaw, ∀ᵐ s ∂angleLaw, BinaryPure p (rotate (V t) (neighborCircle s)) :=
    ae_ae_of_ae_prod ((measurePreserving_swap ..).quasiMeasurePreserving.ae
      (p := fun q => BinaryPure p (rotate U (twoStep q))) hw)
  apply pure_of_neighbor_purity hm hr ht U
  filter_upwards [htwo] with t hs
  rw [← he]
  exact pure_of_neighbor_purity hm hr ht (V t) hs

/-- A continuous balanced function must attain an intermediate value. -/
private theorem balanced_point {p : ℕ → UnitSphere → ℝ} (hc : ∀ n, Continuous (p n))
    (ht : TriangleBalance p) (n : ℕ) : ∃ x, p n x ∈ Icc (1/3 : ℝ) (2/3) := by
  let a := northPole
  let b := neighborCircle 0
  let c := neighborCircle (0 + (neighborAngle : AngularCircle))
  have h := ht n a b c (dist_north_neighbor _) (dist_north_neighbor _) (dist_neighbor_step 0)
  have hlo : ∃ x, p n x ≤ 2/3 := by
    by_contra! hh
    linarith [hh a, hh b, hh c, h.2]
  have hhi : ∃ x, 1/3 ≤ p n x := by
    by_contra! hh
    linarith [hh a, hh b, hh c, h.1]
  obtain ⟨x,hx⟩ := hlo
  obtain ⟨y,hy⟩ := hhi
  by_cases hx' : 1/3 ≤ p n x
  · exact ⟨x,hx',hx⟩
  have : PreconnectedSpace UnitSphere := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; decide : 1 < Module.finrank ℝ Space)) 0 1)
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
    (hc n).continuousOn (show (1/3 : ℝ) ∈ Icc (p n x) (p n y) from ⟨le_of_not_ge hx',hy⟩)
  exact ⟨z, by rw [hz]; exact ⟨le_rfl, by norm_num⟩⟩

/-- A sequence of continuous balanced functions cannot approach an indicator
almost everywhere. Recenter at an intermediate value and use two-step purity. -/
theorem triangleBalance_not_indicator {p : ℕ → UnitSphere → ℝ} (hc : ∀ n, Continuous (p n))
    (hr : ∀ n x, p n x ∈ Icc 0 1) (ht : TriangleBalance p) {A : Set UnitSphere}
    (hA : MeasurableSet A)
    (hp : ∀ᵐ x ∂surface, Tendsto (fun n => p n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))) :
    False := by
  classical
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  choose x hx using balanced_point hc ht
  choose V hV using fun n => exists_rotate northPole (x n)
  obtain ⟨U,_,φ,hφ,hU⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (V n))
  let err (n : ℕ) (u : UnitSphere) := p n u - g u
  have herr : TendstoInMeasure surface err atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hc n).measurable.sub hg).aestronglyMeasurable)
      (hp.mono fun u hu => by simpa [err,g] using hu.sub (tendsto_const_nhds (x := g u)))
  have he : TendstoInMeasure surface (fun n u => err (φ n) (rotate (V (φ n)) u)) atTop 0 := by
    intro ε hε
    convert (herr ε hε).comp hφ.tendsto_atTop using 1
    funext n
    exact (measurePreserving_rotate (V (φ n))).measure_preimage
      (measurableSet_le measurable_const (((hc (φ n)).measurable.sub hg).edist measurable_const)).nullMeasurableSet
  let f : RealL2 surface := indicatorConstLp 2 hA (measure_ne_top _ _) 1
  let R (W : FrameGroup) : C(UnitSphere,UnitSphere) :=
    ⟨rotate W, continuous_rotate.comp (continuous_const.prodMk continuous_id)⟩
  have hR : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R continuous_rotate
  let F (W : FrameGroup) : RealL2 surface := Lp.compMeasurePreserving _ (measurePreserving_rotate W) f
  have hm (W) : (F W : UnitSphere → ℝ) =ᵐ[surface] fun u => g (rotate W u) :=
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_rotate W)).trans
      ((measurePreserving_rotate W).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top _ _) (c := (1:ℝ))))
  have hF : Continuous F := (continuous_const (y := f)).compMeasurePreservingLp hR
    (fun W => measurePreserving_rotate W) (by norm_num)
  have hmain := (tendstoInMeasure_of_tendsto_Lp ((hF.tendsto U).comp hU)).congr
    (fun n => hm (V (φ n))) (hm U)
  obtain ⟨ψ,hψ,hψg⟩ := hmain.exists_seq_tendsto_ae
  obtain ⟨σ,hσ,hσe⟩ := (he.comp hψ.tendsto_atTop).exists_seq_tendsto_ae
  let k (n : ℕ) := φ (ψ (σ n))
  let q (n : ℕ) (u : UnitSphere) := p (k n) (rotate (V (k n)) u)
  have hq : ∀ᵐ u ∂surface, BinaryPure q u := by
    filter_upwards [hψg,hσe] with u hu he'
    have hlim := he'.add (hu.comp hσ.tendsto_atTop)
    have hqg : Tendsto (fun n => q n u) atTop (𝓝 (g (rotate U u))) := by
      simpa only [q,k,Function.comp_apply,err,sub_add_cancel,Pi.zero_apply,zero_add] using hlim
    by_cases h : rotate U u ∈ A
    · exact Or.inr (by simpa [g,h] using hqg)
    · exact Or.inl (by simpa [g,h] using hqg)
  have htq : TriangleBalance q := fun n a b c hab hac hbc =>
    ht (k n) _ _ _ ((dist_rotate ..).trans hab) ((dist_rotate ..).trans hac) ((dist_rotate ..).trans hbc)
  have hqn (n) : q n northPole ∈ Icc (1/3 : ℝ) (2/3) := by simpa [q,hV] using hx (k n)
  rcases binaryPure_everywhere (p := q) (fun n => ((hc _).comp (R (V (k n))).continuous).measurable)
    (fun n u => hr _ _) htq hq northPole with hz | ho
  · have := ge_of_tendsto' hz (fun n => (hqn n).1)
    norm_num at this
  · have := le_of_tendsto' ho (fun n => (hqn n).2)
    norm_num at this

/-- Every measurable two-coloring of the unit sphere gives a monochromatic
unit equilateral triangle on a positive-measure family of frames. -/
theorem monochromatic_unit_triangle (A : Set UnitSphere) (hA : MeasurableSet A) :
    ∃ x y z : UnitSphere, dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1 ∧
      ∃ᵐ U ∂frameLaw, (rotate U x ∈ A ∧ rotate U y ∈ A ∧ rotate U z ∈ A) ∨
        (rotate U x ∉ A ∧ rotate U y ∉ A ∧ rotate U z ∉ A) := by
  classical
  by_contra! h
  let p (n : ℕ) (u : UnitSphere) := rotationFraction A n u
  have hc n : Continuous (p n) := continuous_rotationFraction hA n
  have hr n u : p n u ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := smallFrameLaw n))⟩
  have ht : TriangleBalance p := by
    intro n x y z hxy hxz hyz
    let ev (a : UnitSphere) := (fun U : FrameGroup => rotate U a) ⁻¹' A
    have hm (a) : MeasurableSet (ev a) := hA.preimage (measurePreserving_orbit a).measurable
    let f (a : UnitSphere) := (ev a).indicator (fun _ => (1:ℝ))
    have hi (a) : Integrable (f a) (smallFrameLaw n) := (integrable_const _).indicator (hm a)
    have he (a) : p n a = ∫ U, f a U ∂smallFrameLaw n := (integral_indicator_one (hm a)).symm
    have heq : p n x + p n y + p n z = ∫ U, f x U + f y U + f z U ∂smallFrameLaw n := by
      rw [he,he,he,← integral_add (hi x) (hi y)]
      exact (integral_add (f := fun U => f x U + f y U) ((hi x).add (hi y)) (hi z)).symm
    have hb : ∀ᵐ U ∂smallFrameLaw n, f x U + f y U + f z U ∈ Icc (1:ℝ) 2 := by
      filter_upwards [(smallFrameLaw_ac n).ae_le (h x y z hxy hxz hyz)] with U hU
      by_cases hx : rotate U x ∈ A <;> by_cases hy : rotate U y ∈ A <;>
        by_cases hz : rotate U z ∈ A <;>
        norm_num [f,ev,hx,hy,hz] at *
    rw [heq]
    have hi' := ((hi x).add (hi y)).add (hi z)
    exact ⟨by simpa using integral_mono_ae (integrable_const (1:ℝ)) hi' (hb.mono fun _ h => h.1),
      by simpa using integral_mono_ae hi' (integrable_const (2:ℝ)) (hb.mono fun _ h => h.2)⟩
  apply triangleBalance_not_indicator hc hr ht hA
  filter_upwards [ae_frameFraction_one hA,ae_frameFraction_one hA.compl] with u hu hv
  by_cases hh : u ∈ A
  · simpa [p,rotationFraction_eq_frameFraction hA,reciprocalRadius,hh] using hu hh
  · have H := rotationFraction_compl_tendsto hA.compl u (hv hh)
    simpa [p,hh] using H

end Lemmata.ThreeSpaceNine
