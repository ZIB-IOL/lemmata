module

public import Lemmata.ThreeSpaceColoring.GoodLatitudes

/-! # The obstruction at a mixed latitude density -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology

/-- Some axial density is one at almost every point. -/
theorem SpherePalette.ae_pure {k : ℕ} (C : SpherePalette k) :
    ∀ᵐ x ∂surface, ∃ i, x ∈ axialPure (C.carrier i) := by
  filter_upwards [C.cover,ae_all_iff.mpr (fun i => ae_axialPure (C.measurable i))] with x hx hd
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hd i hi⟩

/-- A finite partition of unity without a density-one coordinate has at least
two coordinates that fail to tend to zero. -/
theorem two_active_coordinates {k : ℕ} [NeZero k] (p : Fin k → ℕ → ℝ)
    (hs : ∀ n, ∑ i, p i n = 1) (hn : ∀ i, ¬ Tendsto (p i) atTop (𝓝 1)) :
    ∃ i j, i ≠ j ∧ ¬ Tendsto (p i) atTop (𝓝 0) ∧ ¬ Tendsto (p j) atTop (𝓝 0) := by
  classical
  have H (i : Fin k) (hi : ∀ j, j ≠ i → Tendsto (p j) atTop (𝓝 0)) : False := by
    let s := Finset.univ.erase i
    have ht := tendsto_finsetSum s (fun j hj => hi j (Finset.mem_erase.mp hj).1)
    have he (n) : p i n = 1 - ∑ j ∈ s, p j n := by
      have hh := Finset.sum_erase_add (s := Finset.univ) (fun j => p j n) (Finset.mem_univ i)
      rw [hs] at hh
      dsimp [s]; linarith
    apply hn i
    simp_rw [funext he]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  by_contra! h
  by_cases hall : ∀ i, Tendsto (p i) atTop (𝓝 0)
  · exact H 0 (fun j _ => hall j)
  · obtain ⟨i,hi⟩ := not_forall.mp hall
    exact H i (fun j hj => h i j hj.symm hi)

private theorem pure_neighbor_zero {k : ℕ} (C : SpherePalette k) (i : Fin k) {x y : UnitSphere}
    (hxy : dist x y = 1) (hy : y ∈ axialPure (C.carrier i)) :
    Tendsto (fun n => axialFraction (C.carrier i) (reciprocalRadius n) x) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => axialFraction_nonneg ..)
    (fun n => (le_sub_iff_add_le).mpr (axialFraction_pair (C.measurable i) (C.independent i)
      (reciprocalRadius_pos n) hxy))
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hy

/-- If the center is mixed, a neighbor circle consisting almost entirely of
pure points would have just two available colors. The irrational unit step forbids this. -/
theorem mixed_center_obstruction (C : SpherePalette 4) (U : FrameGroup)
    (hg : C.goodHeight ((rotate U northPole : Space) 2))
    (hm : ∀ i, rotate U northPole ∉ axialPure (C.carrier i))
    (hc : ∀ᵐ t ∂angleLaw, ∃ i, rotate U (neighborCircle t) ∈ axialPure (C.carrier i)) : False := by
  let x := rotate U northPole
  let p (i : Fin 4) (n : ℕ) := axialFraction (C.carrier i) (reciprocalRadius n) x
  obtain ⟨i,j,hij,hi,hj⟩ := two_active_coordinates p
    (fun n => C.sum_axialFraction hg (reciprocalRadius_pos n) (reciprocalRadius_le_one n)) hm
  have four : ∀ i j : Fin 4, i ≠ j → ∃ a b : Fin 4, ∀ q : Fin 4, q ≠ i → q ≠ j → q = a ∨ q = b := by decide
  obtain ⟨a,b,hab⟩ := four i j hij
  let D (q : Fin 4) := (fun t => rotate U (neighborCircle t)) ⁻¹' axialPure (C.carrier q)
  have hc' : ∀ᵐ t ∂volume, t ∈ D a ∨ t ∈ D b := by
    filter_upwards [volume_ac_angleLaw.ae_le hc] with t ht
    obtain ⟨q,hq⟩ := ht
    have he : dist x (rotate U (neighborCircle t)) = 1 := (dist_rotate ..).trans (dist_north_neighbor t)
    have hqi : q ≠ i := by rintro rfl; exact hi (pure_neighbor_zero C q he hq)
    have hqj : q ≠ j := by rintro rfl; exact hj (pure_neighbor_zero C q he hq)
    rcases hab q hqi hqj with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  have hd (q) : MeasurableSet (D q) := (measurableSet_axialPure (C.measurable q)).preimage
    ((measurePreserving_rotate U).measurable.comp measurable_neighborCircle)
  obtain ⟨t,ht⟩ := neighbor_circle_monochromatic (hd a).nullMeasurableSet hc'
  have he := (dist_rotate U _ _).trans (dist_neighbor_step t)
  rcases ht with ht | ht
  · exact axialPure_independent (C.measurable a) (C.independent a) ht.1 ht.2 he
  · exact axialPure_independent (C.measurable b) (C.independent b) ht.1 ht.2 he

/-- Absolute continuity after two steps supplies a mixed center with a pure
neighbor circle whenever any mixed point exists on a covered, nonpolar latitude. -/
theorem impossible_mixed_point (C : SpherePalette 4) (x : UnitSphere)
    (hx : |(x : Space) 2| < 1) (hg : C.goodHeight ((x : Space) 2))
    (hm : ∀ i, x ∉ axialPure (C.carrier i)) : False := by
  obtain ⟨U,hu⟩ := exists_rotate northPole x
  subst x
  let V (t : AngularCircle) := U * axialFrame t * chordFlip
  have hV (t) : rotate (V t) northPole = rotate U (neighborCircle t) := by
    simp [V,rotate_mul,chordFlip_north,axial_neighbor]
  have hwalk := ((measurePreserving_rotate U).quasiMeasurePreserving.comp
    quasiMeasurePreserving_twoStep).ae C.ae_pure
  have htwo : ∀ᵐ t ∂angleLaw, ∀ᵐ s ∂angleLaw, ∃ i,
      rotate (V t) (neighborCircle s) ∈ axialPure (C.carrier i) :=
    ae_ae_of_ae_prod ((measurePreserving_swap ..).quasiMeasurePreserving.ae
      (p := fun p => ∃ i, rotate U (twoStep p) ∈ axialPure (C.carrier i)) hwalk)
  apply mixed_center_obstruction C U hg hm
  filter_upwards [htwo,C.neighbor_goodHeight U hx] with t ht hgood
  by_contra! hnone
  exact mixed_center_obstruction C (V t) (hV t ▸ hgood.2) (hV t ▸ hnone) ht

end Lemmata.ThreeSpaceColoring
