module

public import Lemmata.ThreeSpaceNine.IsolationWindow
public import Lemmata.ThreeSpaceNine.PalettePencils
public import Lemmata.ThreeSpaceNine.PencilIsolation

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- At an accumulation of common essential support points, a projection
pole supplying the missing color for each active quadruple forces at least
three distinct persistent edges incident to one label at the limit. -/
theorem accumulating_support_three_edges {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    {p : UnitSphere} {W : ℕ → UnitSphere} (hW : Tendsto W atTop (𝓝 p)) (hne : ∀ n, W n ≠ p)
    {J : Finset (Fin 5)} (hfour : ∀ i : Fin 4, i.castSucc ∈ J)
    (hp : ∀ i ∈ J, p ∈ (surface.restrict (C.carrier i)).support)
    (hn : ∀ n i, i ∈ J → W n ∈ (surface.restrict (C.carrier i)).support)
    (habs : ∀ i ∉ J, p ∉ (surface.restrict (C.carrier i)).support)
    (V : FrameGroup) (hV : p ≠ rotate V northPole)
    (hpole : ∀ e : Equiv.Perm (Fin 5), (∀ i : Fin 4, e i.castSucc ∈ J) →
      rotate V northPole ∈ (surface.restrict (C.carrier (e 4))).support) :
    ∃ c : Fin 5, ∃ leaves : Finset (Fin 5), 3 ≤ leaves.card ∧ c ∉ leaves ∧
      ∀ j ∈ leaves, PersistentPairAt (C.carrier j) (C.carrier c) p := by
  obtain ⟨R,hR,hzero,hsmall⟩ := exists_isolation_window C hV habs
  let z := chartPlane V p
  let D := ball z R
  let A (i : Fin 5) := D ∩ chartSphere V ⁻¹' C.carrier i
  have hm (i) : MeasurableSet (A i) := measurableSet_ball.inter ((continuous_chartSphere V).measurable (C.measurable i))
  have hs (i) : A i ⊆ D := inter_subset_left
  have hf : volume D ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have hfA (i) := measure_ne_top_of_subset (hs i) hf
  have hz : z ∈ D := mem_ball_self hR
  have hsup (i) (hi : i ∈ J) : z ∈ (volume.restrict (A i)).support :=
    chartPlane_mem_support hV (hp i hi) isOpen_ball hz
  have hpos (i : Fin 4) : volume (A i.castSucc) ≠ 0 := by
    have H := (mem_support_iff_forall _).mp (hsup _ (hfour i)) univ univ_mem
    simpa only [Measure.restrict_apply_univ,gt_iff_lt,pos_iff_ne_zero] using H
  have hcov : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ D → ∃ i, w ∈ A i :=
    ((nonsingular_chartSphere V).ae C.cover).mono fun _ ⟨i,hi⟩ hw => ⟨i,hw,hi⟩
  have hJ : 4 ≤ J.card := by
    have hi : Finset.univ.map (Fin.castSuccEmb : Fin 4 ↪ Fin 5) ⊆ J := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact hfour i
    simpa using Finset.card_le_card hi
  have hx (y : ℂ) (hy : ∀ i ∈ J, y ∈ (volume.restrict (A i)).support) :
      ∀ᵐ s ∂(volume : Measure ℝ), (lineProfile A y s).card ≤ 2 :=
    ae_profile_card_le_two hm hfA hJ hzero (fun e he => no.excludesFourOnLines V e (hpole e he) D) hy
  have hmap := (continuousAt_chartPlane hV).tendsto.comp hW
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hW.eventually (eventually_ne_nhds hV)).and (hmap.eventually (ball_mem_nhds z hR)))
  let Y (n : ℕ) := chartPlane V (W (n+N))
  have hY : Tendsto Y atTop (𝓝 z) := hmap.comp (tendsto_add_atTop_nat N)
  have he (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  have hyne (n : ℕ) : Y n ≠ z := by
    intro hy
    have H := congrArg (chartSphere V) hy
    change chartSphere V (chartPlane V (W (n+N))) = chartSphere V (chartPlane V p) at H
    exact hne _ (by simpa only [chartSphere_plane (he n).1,chartSphere_plane hV] using H)
  have hys (n i) (hi : i ∈ J) : Y n ∈ (volume.restrict (A i)).support :=
    chartPlane_mem_support (he n).1 (hn _ i hi) isOpen_ball (he n).2
  obtain ⟨c,L,hL,hcL,H⟩ := accumulating_pencils_three_interactions hm isOpen_ball (convex_ball ..) hf hs hpos
    hcov hz hY hyne (hx z hsup) (fun n => hx (Y n) (hys n))
  exact ⟨c,L,hL,hcL,fun j hj => Classical.byContradiction fun h => H j hj (hsmall j c h)⟩

end Lemmata.ThreeSpaceNine
