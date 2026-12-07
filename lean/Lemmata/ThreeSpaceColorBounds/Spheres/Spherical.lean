module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Frames
public import Lemmata.ThreeSpaceColorBounds.Spheres.Covers
public import Lemmata.ThreeSpaceColorBounds.ContactCubes

/-! Multiplicity for measurable independent pieces covering almost all of a round sphere. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Filter MeasureTheory MeasureTheory.Measure
open Lemmata.ThreeSpaceColoring (reciprocalRadius reciprocalRadius_pos reciprocalRadius_tendsto window_fraction_pair)
open Lemmata.ThreeSpaceColorBounds.Contacts (common_closure)
open scoped ENNReal Topology Classical
variable {m : ℕ}

private theorem fraction_pair {A : Set (S (m+1))} (hA : MeasurableSet A) {b : ℝ}
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ b) {x y : S (m+1)} (hxy : dist x y = b) (n : ℕ) :
    fraction A n x + fraction A n y ≤ 1 := by
  apply window_fraction_pair measurableSet_closedBall (hA.preimage (orbit_measurable y))
    (measure_ne_top _ _) (ENNReal.toReal_pos (measure_closedBall_pos (frameLaw _) 1 (reciprocalRadius_pos n)).ne' (measure_ne_top _ _))
  exact .of_forall fun U h => hind _ h.1 _ h.2 ((dist_rotate U x y).trans hxy)

private theorem density_one_near {A : Set (S (m+1))} (hA : MeasurableSet A) {u : ℕ → S (m+1)}
    {x : S (m+1)} {f : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 x)) (hf : Tendsto f atTop atTop)
    (hp : ∀ n, 0 < fraction A (f n) (u n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ ball x δ, Tendsto (fun n => fraction A n z) atTop (𝓝 1) := by
  have hr := (tendsto_nhdsWithin_iff.mp reciprocalRadius_tendsto).1.comp hf
  obtain ⟨n,hun,hrn⟩ := ((hu.eventually (ball_mem_nhds x (half_pos hδ))).and
    (hr.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have hmass : area m (A ∩ ball x δ) ≠ 0 := by
    intro he
    rw [← (measurePreserving_orbit (u n)).measure_preimage (hA.inter measurableSet_ball).nullMeasurableSet] at he
    have hz : frameLaw (m+1) (((fun V => rotate V (u n)) ⁻¹' A) ∩ closedBall 1 (reciprocalRadius (f n))) = 0 := by
      apply measure_mono_null _ he
      intro V hV
      refine ⟨hV.1, ?_⟩
      apply lt_of_le_of_lt (dist_triangle _ (u n) x)
      linarith [mem_ball.mp hun, mem_closedBall.mp hV.2, dist_rotate_self V (u n), show reciprocalRadius (f n) < δ/2 from hrn]
    simpa [fraction, frameFraction, measureReal_def, hz] using hp n
  obtain ⟨z,hz,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass
    ((ae_frameFraction_one hA).filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z, hz.2, hh hz.1⟩

private theorem small_components {A : Set (S (m+1))} (hA : MeasurableSet A) {b a α : ℝ}
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ b) (hb : 0 < b) (ha : b < a) (hα : 0 < α) :
    ∀ᶠ n in atTop, ∀ T : Set (S (m+1)), IsPreconnected T → (∀ x ∈ T, α < fraction A n x) →
      ∀ u ∈ T, ∀ v ∈ T, dist u v ≤ a := by
  by_contra hf
  rw [not_eventually] at hf
  push Not at hf
  obtain ⟨f, hfmono, hbad⟩ := extraction_of_frequently_atTop hf
  choose T hconn hden u hu v hv hfar using hbad
  obtain ⟨x,g,hg,hlim⟩ := CompactSpace.tendsto_subseq u
  have hgf := hfmono.tendsto_atTop.comp hg.tendsto_atTop
  let δ := min b (a-b) / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,hdens⟩ := density_one_near hA hlim hgf
    (fun n => hα.trans (hden (g n) _ (hu (g n)))) hδ
  obtain ⟨n,hun,hzn⟩ := ((hlim.eventually (ball_mem_nhds x hδ)).and
    ((hdens.comp hgf).eventually (lt_mem_nhds (show 1-α < 1 by linarith)))).exists
  let l := g n
  have hnear : dist (u l) z < min b (a-b) := by
    change dist (u l) x < δ at hun
    change dist z x < δ at hz
    dsimp [δ] at hun hz hδ
    linarith [dist_triangle_right (u l) z x]
  have h₁ := hnear.trans_le (min_le_left _ _)
  have h₂ : b < dist (v l) z := by
    linarith [hnear.trans_le (min_le_right _ _), dist_triangle_right (u l) (v l) z, hfar l]
  obtain ⟨q,hq,hqz⟩ := (hconn l).intermediate_value (hu l) (hv l) (f := fun w => dist w z)
    (by fun_prop) ⟨h₁.le,h₂.le⟩
  have H := fraction_pair hA hind hqz (f l)
  change 1-α < fraction A (f l) z at hzn
  linarith [hden l q hq]

private theorem sum_fraction {k : ℕ} (A : Fin k → Set (S (m+1))) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hc : ∀ᵐ u ∂area m, ∃ i, u ∈ A i) (n : ℕ) (u : S (m+1)) :
    ∑ i, fraction (A i) n u = 1 := by
  let B := closedBall (1 : Frames (m+1)) (reciprocalRadius n)
  let T (i : Fin k) := ((fun U => rotate U u) ⁻¹' A i) ∩ B
  have hu : (⋃ i, T i) =ᵐ[frameLaw _] B := by
    filter_upwards [(measurePreserving_orbit u).quasiMeasurePreserving.ae hc] with U hU
    exact propext ⟨fun h => (mem_iUnion.mp h).elim fun _ hi => hi.2,
      fun h => hU.elim fun i hi => mem_iUnion.mpr ⟨i,hi,h⟩⟩
  have hdis : Pairwise (Function.onFun Disjoint T) := fun i j h =>
    ((hd h).preimage _).mono inter_subset_left inter_subset_left
  have hsum := measureReal_iUnion_fintype (μ := frameLaw _) hdis
    (fun i => ((hm i).preimage (orbit_measurable u)).inter measurableSet_closedBall) (fun _ => measure_ne_top _ _)
  rw [measureReal_congr hu] at hsum
  have hpos := ENNReal.toReal_pos (measure_closedBall_pos (frameLaw (m+1)) 1 (reciprocalRadius_pos n)).ne' (measure_ne_top _ _)
  simp only [fraction, frameFraction, ← Finset.sum_div]
  exact (div_eq_one_iff_eq hpos.ne').mpr hsum.symm

/-- On the unit sphere of dimension m, a forbidden chord below √2 forces m+1 relative closures at one point. -/
theorem spherical_closures {k : ℕ} (A : Fin k → Set (S (m+1))) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {b : ℝ} (hb : 0 < b) (hb' : b < Real.sqrt 2)
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ b) (hc : ∀ᵐ u ∂area m, ∃ i, u ∈ A i) :
    ∃ (u : S (m+1)) (t : Finset (Fin k)), t.card = m+1 ∧ ∀ i ∈ t, u ∈ closure (A i) := by
  suffices H : ∃ᶠ n : ℕ in atTop, ∃ t : Finset (Fin k), ∃ x ∈ (univ : Set (S (m+1))),
      t.card = m+1 ∧ ∀ i ∈ t, ∃ z ∈ A i, dist z x ≤ reciprocalRadius n by
    obtain ⟨u,_,t,ht,hu⟩ := common_closure A isCompact_univ H
    exact ⟨u,t,ht,hu⟩
  let α : ℝ := ((k : ℝ)+1)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have small := eventually_all.mpr fun i => small_components (hm i) (hi i) hb
    (show b < (b+Real.sqrt 2)/2 by linarith) hα
  apply Eventually.frequently
  filter_upwards [small] with n hn
  let U (i : Fin k) := {u | α < fraction (A i) n u}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (continuous_fraction (hm i) n)
  have cov (u) : ∃ i, u ∈ U i := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.univ) (f := fun i => fraction (A i) n u) (g := fun _ => α) (fun i _ => not_lt.mp (h i))
    rw [sum_fraction A hm hd hc] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change 1 ≤ (k : ℝ) * ((k : ℝ)+1)⁻¹ at hh
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hh
    linarith
  have ex : ∃ u, m+1 ≤ (Finset.univ.filter (fun i => u ∈ U i)).card := by
    by_contra! h
    obtain ⟨i,T,hT,ht,x,hx,y,hy,hdist⟩ := sphere_connected_crossing U ho cov (fun u => by have := h u; omega)
    have he := hn i T ht (fun z hz => hT hz) x hx y hy
    change Real.sqrt 2 ≤ dist x y at hdist
    linarith
  obtain ⟨u,hu⟩ := ex
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨t,u,mem_univ _,htc,?_⟩
  intro i hi'
  have hp : α < fraction (A i) n u := (Finset.mem_filter.mp (ht hi')).2
  have hnz : (((fun U => rotate U u) ⁻¹' A i) ∩ closedBall 1 (reciprocalRadius n)).Nonempty := by
    by_contra! hnz
    simp [fraction,frameFraction,hnz] at hp
    linarith
  obtain ⟨V,hV,hnear⟩ := hnz
  exact ⟨_,hV,(dist_rotate_self V u).trans hnear⟩

/-- Every fixed point of the template has uniform surface distribution under
a random frame. Thus almost-everywhere null rotated traces imply zero area.
The parameter measure may be any nonzero s-finite measure. -/
theorem surface_null_of_rotated_traces {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SFinite ν] [NeZero ν] {γ : T → (Spheres.S (m+1))} (hγ : Measurable γ)
    {S : Set (Spheres.S (m+1))} (hS : MeasurableSet S)
    (h : ∀ᵐ U ∂frameLaw (m+1), ν {t | rotate U (γ t) ∈ S} = 0) : area m S = 0 := by
  have hrot : Measurable (fun z : (Frames (m+1)) × T => rotate z.1 (γ z.2)) :=
    continuous_rotate.measurable.comp (measurable_fst.prodMk (hγ.comp measurable_snd))
  have hmeas : MeasurableSet {z : (Frames (m+1)) × T | rotate z.1 (γ z.2) ∉ S} :=
    (hS.preimage hrot).compl
  have havoid : ∀ᵐ U ∂frameLaw (m+1), ∀ᵐ t ∂ν, rotate U (γ t) ∉ S :=
    h.mono fun _ hU => measure_eq_zero_iff_ae_notMem.mp hU
  obtain ⟨t, ht⟩ := ((ae_ae_comm (μ := frameLaw (m+1)) (ν := ν) (p := fun (U : Frames (m+1)) (t : T) => rotate U (γ t) ∉ S) hmeas).mp havoid).exists
  rw [← (measurePreserving_orbit (γ t)).measure_preimage hS.nullMeasurableSet]
  exact measure_eq_zero_iff_ae_notMem.mpr ht

end Lemmata.ThreeSpaceColorBounds.Spheres
