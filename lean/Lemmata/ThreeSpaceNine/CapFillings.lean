module

public import Lemmata.ThreeSpaceNine.CapCharts
public import Lemmata.ThreeSpaceNine.DiskCones
public import Lemmata.ThreeSpaceNine.FillBalls
public import Lemmata.ThreeSpaceNine.GraphContraction

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set

/-- A global coordinate map filling the boundary in the one-skeleton. -/
@[expose] def CapFills (p : UnitSphere) (r : ℝ) (F : C(UnitSphere,Fin 5 → ℝ)) : Prop :=
  ∃ g : C(UnitSphere,Fin 5 → ℝ), MapsTo g (closedBall p r) (graphRealization ⊤) ∧ EqOn g F (sphere p r)

/-- Boundary data in a contractible target extend across a spherical cap. -/
theorem contractible_cap_extension {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (x : UnitSphere) {r : ℝ} (hr : 0 < r) (hr' : r < 2) (f : C(sphere x r,Y)) :
    ∃ g : C(closedBall x r,Y), ∀ z : sphere x r, g ⟨z.val,sphere_subset_closedBall z.property⟩ = f z := by
  obtain ⟨V,rfl⟩ := exists_centered_chart x
  let ψ : C(sphere (0:ℂ) (planarRadius r),sphere (chartSphere V 0) r) :=
    ⟨fun z => ⟨chartSphere V z.val,((chartSphere_cap V hr hr' z).2).mpr z.property⟩,
      ((continuous_chartSphere V).comp continuous_subtype_val).subtype_mk _⟩
  let θ (p : closedBall (chartSphere V 0) r) : closedBall (0:ℂ) (planarRadius r) :=
    ⟨chartPlane V p.val,((chartSphere_cap V hr hr' _).1).mp (by
      rw [chartSphere_plane (cap_avoids_pole hr' p.property)]
      exact p.property)⟩
  have hc : Continuous θ := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p =>
    (continuousAt_chartPlane (cap_avoids_pole hr' p.property)).comp continuous_subtype_val.continuousAt) _
  obtain ⟨H,hH⟩ := contractible_disk_extension 0 (planarRadius_pos hr hr') (f.comp ψ)
  refine ⟨H.comp ⟨θ,hc⟩,fun z => ?_⟩
  have hz := cap_avoids_pole hr' (sphere_subset_closedBall z.property)
  let w : sphere (0:ℂ) (planarRadius r) := ⟨chartPlane V z.val,((chartSphere_cap V hr hr' _).2).mp
    (by rw [chartSphere_plane hz]; exact z.property)⟩
  exact (hH w).trans (congrArg f (Subtype.ext (chartSphere_plane hz)))

/-- Use a spanning tree containing the forest to fill cap boundary data in
the one-skeleton of the full label simplex. -/
theorem forest_cap_filling {k : ℕ} [Nonempty (Fin k)] {G : SimpleGraph (Fin k)} (hG : G.IsAcyclic)
    {x : UnitSphere} {r : ℝ} (hr : 0 < r) (hr' : r < 2) (q : C(UnitSphere,Fin k → ℝ))
    (hf : MapsTo q (sphere x r) (graphRealization G)) :
    ∃ g : C(UnitSphere,Fin k → ℝ), MapsTo g (closedBall x r) (graphRealization ⊤) ∧ EqOn g q (sphere x r) := by
  classical
  obtain ⟨T,hGT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (show G ≤ ⊤ from le_top) hG
  let : ContractibleSpace (GraphSpace T) := graphTree_contractible hT
  let f : C(sphere x r,GraphSpace T) := ⟨fun z => ⟨q z.val,graphRealization_mono hGT (hf z.property)⟩,
    (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨g,hg⟩ := contractible_cap_extension x hr hr' f
  let g' : C(closedBall x r,Fin k → ℝ) := ⟨fun z => (g z).val,continuous_subtype_val.comp g.continuous⟩
  obtain ⟨F,hF⟩ := g'.exists_restrict_eq isClosed_closedBall
  have he (z : closedBall x r) : F z.val = (g z).val := congrArg (fun h => DFunLike.coe h z) hF
  exact ⟨F,fun z hz => (he ⟨z,hz⟩) ▸ graphRealization_mono le_top (g ⟨z,hz⟩).property,
    fun z hz => (he ⟨z,sphere_subset_closedBall hz⟩).trans (congrArg Subtype.val (hg ⟨z,hz⟩))⟩

end Lemmata.ThreeSpaceNine
