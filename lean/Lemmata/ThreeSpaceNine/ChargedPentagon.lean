module

public import Lemmata.ThreeSpaceNine.AnnulusData
public import Lemmata.ThreeSpaceNine.AnnularCrossings
public import Lemmata.ThreeSpaceNine.PuncturedCycle
public import Lemmata.ThreeSpaceNine.ProjectedLines

public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Filter Set MeasureTheory ContinuousMap
open scoped ENNReal RealInnerProductSpace Topology

private theorem outer_hits_vertex {C : SpherePalette 5} {p : UnitSphere} {α : ℝ} {hcut : 5*α < 1}
    (D : ChargedAnnulus C p α hcut) (e : Equiv.Perm (Fin 5))
    (hcy : HasLabeledCycle (permuteSpherePalette C e) p true) (v : Fin 5) :
    ∃ x ∈ sphere p D.outer, 1 ≤ D.map x v := by
  by_contra! hmiss
  obtain ⟨V,rfl⟩ := exists_centered_chart p
  let Z := sphere (0:ℂ) (planarRadius D.inner)
  let Y := GraphSpace (⊤ : SimpleGraph (Fin 5))
  let φ := annulusPoint V D.inner D.outer
  have hh (t : unitInterval × Z) := annulusPoint_dist V D.radii.1 D.radii.2.1.le D.radii.2.2 t
  have H (t : unitInterval × Z) : D.map (φ t) ∈ graphRealization ⊤ := by
    apply D.graph <;> rw [show φ t = annulusPoint V D.inner D.outer t from rfl,hh]
    · nlinarith [mul_nonneg t.1.property.1 (sub_nonneg.mpr D.radii.2.1.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.1.property.2) (sub_nonneg.mpr D.radii.2.1.le)]
  let F : C(unitInterval × Z,Y) := ⟨fun t => ⟨D.map (φ t),H t⟩,
    (D.map.continuous.comp (continuous_annulusPoint V D.radii.1 D.radii.2.1.le D.radii.2.2)).subtype_mk _⟩
  let ends (t : unitInterval) : C(Z,Y) := ⟨fun z => F (t,z),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let hom : (ends 0).Homotopy (ends 1) := { F with map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }
  have outer (z : Z) : φ (1,z) ∈ sphere (chartSphere V 0) D.outer := by
    change dist (annulusPoint V D.inner D.outer (1,z)) (chartSphere V 0) = _
    rw [hh]; simp
  obtain ⟨T,hT,hsub⟩ := pentagon_tree_off_label (persistentGraph C (chartSphere V 0)) e (fun i j h =>
    (hcy.adj_iff i j).mp ⟨fun he => h.1 (congrArg e he),h.2⟩) v
  obtain ⟨a,hn⟩ := graph_map_null_of_missing_vertex v hT hsub (ends 1)
    (fun z => D.localGraph _ (mem_sphere.mp (outer z)).le (fun b hb hx =>
      disjoint_left.mp (D.clear b hb) (outer z) (ball_subset_closedBall hx))) (fun z => hmiss _ (outer z))
  obtain ⟨J⟩ := (show (ends 0).Homotopic (ends 1) from ⟨hom⟩).trans hn
  apply D.charged
  exact capFills_of_constant_end V D.radii.1 (D.radii.2.1.trans D.radii.2.2) D.map J.toContinuousMap a
    (fun z => J.map_one_left z) (fun z => (congrArg Subtype.val (J.map_zero_left z)).trans
      (congrArg D.map (annulusPoint_zero V D.radii.1 (D.radii.2.1.trans D.radii.2.2) z)))

/-- A charged annulus at a sufficiently small threshold cannot have a
pentagonal persistent graph under the no-rainbow-circle hypothesis. -/
theorem charged_pentagon_impossible {C : SpherePalette 5} (no : NoRainbowCircle C.carrier)
    {p : UnitSphere} {α : ℝ} {hcut : 5*α < 1} (hα : 20*α < 1)
    (D : ChargedAnnulus C p α hcut) (e : Equiv.Perm (Fin 5))
    (hcy : HasLabeledCycle (permuteSpherePalette C e) p true) : False := by
  classical
  choose x hx hv using outer_hits_vertex D e hcy
  have he (i) := D.threshold (x i) (fun b hb h => disjoint_left.mp (D.clear b hb) (hx i) (ball_subset_closedBall h))
  have pure (i j : Fin 5) (hne : j ≠ i) : rotationFraction (C.carrier j) D.scale (x i) ≤ α := by
    by_contra! h
    obtain ⟨hn,hs,hpos⟩ := sphereThreshold_properties C D.scale hcut (x i)
    have hi := hv i
    rw [he i] at hi
    have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin 5)))
      (fun l _ _ => hn l)
    rw [Finset.sum_pair hne.symm,hs] at H
    linarith [(hpos j).mpr h]
  have bound (i) : 1-4*α ≤ rotationFraction (C.carrier i) D.scale (x i) := by
    let s := (Finset.univ : Finset (Fin 5)).erase i
    have h := Finset.sum_le_sum (s := s) (fun j hj => pure i j (Finset.ne_of_mem_erase hj))
    have hc : s.card = 4 := by simp [s]
    rw [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] at h
    have H := Finset.add_sum_erase Finset.univ (fun j => rotationFraction (C.carrier j) D.scale (x i)) (Finset.mem_univ i)
    rw [sum_rotationFraction] at H
    change rotationFraction (C.carrier i) D.scale (x i) + ∑ j ∈ s, rotationFraction (C.carrier j) D.scale (x i) = 1 at H
    linarith
  have hplane (i) : ⟪(p:Space),(x i:Space)⟫ = (2-D.outer^2)/2 := by
    have H := sphere_dist_sq p (x i)
    rw [dist_comm,show dist (x i) p = D.outer from hx i] at H
    linarith
  have hne : (p:Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.prop]; norm_num)
  let bad (i : Fin 5) := (fun U => rotate U (x i)) ⁻¹' (C.carrier i)ᶜ
  have hcov : ⋃ i, bad i = univ := eq_univ_of_forall (fun U => by
    have h := no.plane_exclusion x p.val hne hplane U (Equiv.refl _)
    push Not at h
    exact mem_iUnion.mpr h)
  have miss (i) : (smallFrameLaw D.scale).real (bad i) ≤ 4*α := by
    rw [show bad i = ((fun U => rotate U (x i)) ⁻¹' C.carrier i)ᶜ from rfl,
      measureReal_compl ((C.measurable i).preimage (measurePreserving_orbit _).measurable),probReal_univ]
    change 1-rotationFraction (C.carrier i) D.scale (x i) ≤ _
    linarith [bound i]
  have H := (measureReal_iUnion_fintype_le (μ := smallFrameLaw D.scale) bad).trans (Finset.sum_le_sum fun i _ => miss i)
  rw [hcov,probReal_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith

end Lemmata.ThreeSpaceNine
