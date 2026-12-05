module

public import Lemmata.ThreeSpaceNine.CapFillings

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set Topology

/-- Cone a cylinder homotopy which is constant on its final boundary. -/
theorem fill_disk_of_constant_end {Y : Type*} [TopologicalSpace Y] {s : ℝ} (hs : 0 < s)
    (H : C(unitInterval × sphere (0:ℂ) s,Y)) (a : Y) (ha : ∀ z, H (1,z) = a) :
    ∃ G : C(closedBall (0:ℂ) s,Y), ∀ z : sphere (0:ℂ) s, G ⟨z.val,sphere_subset_closedBall z.property⟩ = H (0,z) := by
  let : CompactSpace (sphere (0:ℂ) s) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hf : Function.FactorsThrough H (diskCone 0 hs) := by
    intro p q he
    rcases diskCone_fiber 0 hs he with rfl | ⟨hp,hq⟩
    · rfl
    · exact (show H (p.1,p.2) = a by rw [hp,ha]).trans (show H (q.1,q.2) = a by rw [hq,ha]).symm
  have hquot := IsQuotientMap.of_surjective_continuous (diskCone_surjective 0 hs) (diskCone 0 hs).continuous
  refine ⟨hquot.lift H hf,fun z => ?_⟩
  have h₀ : diskCone 0 hs (0,z) = ⟨z.val,sphere_subset_closedBall z.property⟩ := by
    apply Subtype.ext; simp [diskCone]
  rw [← h₀]
  exact DFunLike.congr_fun (hquot.lift_comp H hf) (0,z)

/-- A null homotopy of the inner boundary, expressed in centered chart
coordinates, supplies a global filling for pasting. -/
theorem capFills_of_constant_end (V : FrameGroup) {r : ℝ} (hr : 0 < r) (hr' : r < 2)
    (F : C(UnitSphere,Fin 5 → ℝ))
    (H : C(unitInterval × sphere (0:ℂ) (planarRadius r),GraphSpace (⊤ : SimpleGraph (Fin 5))))
    (a : GraphSpace (⊤ : SimpleGraph (Fin 5))) (ha : ∀ z, H (1,z) = a)
    (h₀ : ∀ z, (H (0,z)).val = F (chartSphere V z.val)) : CapFills (chartSphere V 0) r F := by
  obtain ⟨g,hg⟩ := fill_disk_of_constant_end (planarRadius_pos hr hr') H a ha
  let θ (p : closedBall (chartSphere V 0) r) : closedBall (0:ℂ) (planarRadius r) :=
    ⟨chartPlane V p.val,((chartSphere_cap V hr hr' _).1).mp (by
      rw [chartSphere_plane (cap_avoids_pole hr' p.property)]
      exact p.property)⟩
  have hc : Continuous θ := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p =>
    (continuousAt_chartPlane (cap_avoids_pole hr' p.property)).comp continuous_subtype_val.continuousAt) _
  let f : C(closedBall (chartSphere V 0) r,Fin 5 → ℝ) :=
    ⟨fun p => (g (θ p)).val,continuous_subtype_val.comp (g.continuous.comp hc)⟩
  obtain ⟨G,hG⟩ := f.exists_restrict_eq isClosed_closedBall
  have he (z : closedBall (chartSphere V 0) r) : G z.val = (g (θ z)).val := congrArg (fun h => DFunLike.coe h z) hG
  refine ⟨G,fun z hz => (he ⟨z,hz⟩) ▸ (g _).property,fun z hz => ?_⟩
  have hne := cap_avoids_pole hr' (sphere_subset_closedBall hz)
  let w : sphere (0:ℂ) (planarRadius r) := ⟨chartPlane V z,((chartSphere_cap V hr hr' _).2).mp
    (by rw [chartSphere_plane hne]; exact hz)⟩
  exact (he ⟨z,sphere_subset_closedBall hz⟩).trans ((congrArg Subtype.val (hg w)).trans
    ((h₀ w).trans (congrArg F (chartSphere_plane hne))))

end Lemmata.ThreeSpaceNine
