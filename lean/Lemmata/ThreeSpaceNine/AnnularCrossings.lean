module

public import Lemmata.ThreeSpaceNine.BoundaryHomotopy
public import Lemmata.ThreeSpaceNine.CrossingGraph

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set Topology

/-- Radial coordinates on a spherical annulus, starting from the planar
circle that parametrizes the inner boundary. -/
noncomputable def annulusPoint (V : FrameGroup) (r R : ℝ)
    (w : unitInterval × sphere (0:ℂ) (planarRadius r)) : UnitSphere :=
  chartSphere V ((planarRadius ((1-w.1.val)*r+w.1.val*R) / planarRadius r) • w.2.val)

private theorem annulus_radii {r R : ℝ} (hrR : r ≤ R) (t : unitInterval) :
    r ≤ (1-t.val)*r+t.val*R ∧ (1-t.val)*r+t.val*R ≤ R := by
  constructor <;> nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hrR),
    mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hrR)]

theorem continuous_annulusPoint (V : FrameGroup) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R < 2) :
    Continuous (annulusPoint V r R) := by
  let d (w : unitInterval × sphere (0:ℂ) (planarRadius r)) := (1-w.1.val)*r+w.1.val*R
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hc : Continuous (fun w => planarRadius (d w)) := hd.div
    (Real.continuous_sqrt.comp (continuous_const.sub (hd.pow 2))) (fun w => by
      have H := annulus_radii hrR w.1
      apply ne_of_gt (Real.sqrt_pos.mpr _)
      dsimp [d]
      nlinarith [(sq_lt_sq₀ (hr.le.trans H.1) (by norm_num : (0:ℝ) ≤ 2)).mpr (H.2.trans_lt hR)])
  exact (continuous_chartSphere V).comp ((hc.div_const _).smul (continuous_subtype_val.comp continuous_snd))

theorem annulusPoint_dist (V : FrameGroup) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R < 2)
    (w : unitInterval × sphere (0:ℂ) (planarRadius r)) :
    dist (annulusPoint V r R w) (chartSphere V 0) = (1-w.1.val)*r+w.1.val*R := by
  let d := (1-w.1.val)*r+w.1.val*R
  obtain ⟨hl,hu⟩ := annulus_radii hrR w.1
  have hp := planarRadius_pos hr (hrR.trans_lt hR)
  have hd : 0 < planarRadius d := planarRadius_pos (hr.trans_le hl) (hu.trans_lt hR)
  apply ((chartSphere_cap V (hr.trans_le hl) (hu.trans_lt hR) _).2).mpr
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_nonneg hd.le hp.le)]
  rw [show ‖w.2.val‖ = planarRadius r by simpa only [mem_sphere,dist_zero_right] using w.2.property]
  exact div_mul_cancel₀ _ hp.ne'

theorem annulusPoint_zero (V : FrameGroup) {r R : ℝ} (hr : 0 < r) (hr' : r < 2)
    (z : sphere (0:ℂ) (planarRadius r)) : annulusPoint V r R (0,z) = chartSphere V z.val := by
  simp [annulusPoint,(planarRadius_pos hr hr').ne']

/-- If the inner boundary cannot be filled, a cycle of midpoint fibers
crosses the annulus. Each edge of that graph supplies an actual compact
connected set meeting both spherical boundaries. -/
theorem annular_crossing_cycle (V : FrameGroup) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R < 2)
    (F : C(UnitSphere,Fin 5 → ℝ)) (hno : ¬ CapFills (chartSphere V 0) r F)
    (hval : ∀ x, r ≤ dist x (chartSphere V 0) → dist x (chartSphere V 0) ≤ R → F x ∈ graphRealization ⊤) :
    ∃ G : SimpleGraph (Fin 5), ¬ G.IsAcyclic ∧ ∀ i j, G.Adj i j →
      ∃ K : Set UnitSphere, IsCompact K ∧ IsConnected K ∧
        (∀ x ∈ K, F x = graphEdgePoint i j (1/2)) ∧ (K ∩ sphere (chartSphere V 0) r).Nonempty ∧
        (K ∩ sphere (chartSphere V 0) R).Nonempty := by
  let Z := sphere (0:ℂ) (planarRadius r)
  let X := unitInterval × Z
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let φ := annulusPoint V r R
  let f : C(X,GraphSpace (⊤ : SimpleGraph (Fin 5))) := ⟨fun w => ⟨F (φ w),hval _
    (by rw [annulusPoint_dist V hr hrR hR]; exact (annulus_radii hrR w.1).1)
    (by rw [annulusPoint_dist V hr hrR hR]; exact (annulus_radii hrR w.1).2)⟩,
    (F.continuous.comp (continuous_annulusPoint V hr hrR hR)).subtype_mk _⟩
  let A := {w : X | w.1 = 1}
  let B := {w : X | w.1 = 0}
  let G := crossingGraph (fun w => (f w).val) A B
  refine ⟨G,fun h => ?_,?_⟩
  · have hd : Disjoint A B := disjoint_left.mpr fun w h₁ h₀ => one_ne_zero ((show w.1=1 from h₁).symm.trans h₀)
    obtain ⟨a,g,ha,hb⟩ := graph_forest_patch f (isClosed_eq continuous_fst continuous_const)
      (isClosed_eq continuous_fst continuous_const) hd h
    apply hno (capFills_of_constant_end V hr (hrR.trans_lt hR) F g a (fun z => ha (show (1,z) ∈ A from rfl)) _)
    intro z
    rw [hb (show (0,z) ∈ B from rfl)]
    exact congrArg F (annulusPoint_zero V hr (hrR.trans_lt hR) z)
  · intro i j hij
    obtain ⟨K,hK,hconn,he,⟨a,ha,ha₁⟩,⟨b,hb,hb₀⟩⟩ := hij.2
    have hc := continuous_annulusPoint V hr hrR hR
    refine ⟨φ '' K,hK.image hc,hconn.image _ hc.continuousOn,?_,⟨φ b,mem_image_of_mem _ hb,?_⟩,
      ⟨φ a,mem_image_of_mem _ ha,?_⟩⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact he hw
    · change dist (annulusPoint V r R b) (chartSphere V 0) = r
      rw [annulusPoint_dist V hr hrR hR,(show b.1=0 from hb₀)]
      simp
    · change dist (annulusPoint V r R a) (chartSphere V 0) = R
      rw [annulusPoint_dist V hr hrR hR,(show a.1=1 from ha₁)]
      simp

end Lemmata.ThreeSpaceNine
