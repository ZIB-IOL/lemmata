module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Spatial
public import Lemmata.ThreeSpaceColoring.Completion

/-! Completing spherical palettes and the space-to-sphere bound for countably convex colors.
The finite-prescription argument generalizes ThreeSpaceColoring/SphericalCompletion. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set Filter MeasureTheory
open Lemmata.ThreeSpaceColoring (reciprocalRadius reciprocalRadius_pos complete_prescribed_coloring AngularCircle)
open scoped Classical ENNReal Topology
variable {m : ℕ}
/-- Haar probability conditioned on a shrinking ball around the identity. -/
noncomputable def smallFrameLaw (m n : ℕ) : Measure (Frames (m+1)) :=
  (frameLaw (m+1) (closedBall 1 (reciprocalRadius n)))⁻¹ • (frameLaw (m+1)).restrict (closedBall 1 (reciprocalRadius n))

instance (n : ℕ) : IsProbabilityMeasure (smallFrameLaw m n) := by
  refine ⟨?_⟩
  simp only [smallFrameLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos (frameLaw _) 1 (reciprocalRadius_pos n)).ne' (measure_ne_top _ _)

theorem smallFrameLaw_ac (n) : smallFrameLaw m n ≪ frameLaw (m+1) :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous


/-- A Borel independent palette covering area-almost all of a round sphere extends to an everywhere proper coloring, measurable for the completion of surface measure. -/
theorem complete_sphere_palette {k : ℕ} (A : Fin k → Set (S (m+1))) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {b : ℝ} (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ b)
    (hc : ∀ᵐ u ∂area m, ∃ i, u ∈ A i) : ∃ c : S (m+1) → Fin k,
      (∀ x y, dist x y = b → c x ≠ c y) ∧ ∀ i, NullMeasurableSet {u | c u = i} (area m) := by
  obtain ⟨_,i₀,_⟩ := hc.exists
  let c (u : S (m+1)) := if h : ∃ i, u ∈ A i then h.choose else i₀
  have label {x i} (h : x ∈ A i) : c x = i := by
    have ex : ∃ j, x ∈ A j := ⟨i,h⟩
    dsimp only [c]
    rw [dite_eq_left ex]
    by_contra H
    exact Set.disjoint_left.mp (hd H) ex.choose_spec h
  let G (x : S (m+1)) := (fun U => rotate U x) ⁻¹' A (c x)
  have hG (x) : MeasurableSet (G x) := (hm _).preimage (orbit_measurable x)
  let D := {x : S (m+1) | Tendsto (fun n => (smallFrameLaw m n).real (G x)) atTop (𝓝 1)}
  have hD : ∀ᵐ x ∂area m, x ∈ D := by
    filter_upwards [hc, ae_all_iff.mpr (fun i => ae_frameFraction_one (hm i))] with x hx h'
    obtain ⟨i, hi'⟩ := hx
    have H := h' i hi'
    change Tendsto (fun n => (smallFrameLaw m n).real (G x)) atTop (𝓝 1)
    have he (n) : (smallFrameLaw m n).real (G x) = frameFraction (A i) (reciprocalRadius n) x := by
      rw [smallFrameLaw,measureReal_ennreal_smul_apply,measureReal_restrict_apply (hG x), ENNReal.toReal_inv]
      simp only [frameFraction,div_eq_inv_mul,measureReal_def,G,label hi']
    simpa only [he,reciprocalRadius] using H
  obtain ⟨d,hfix,hproper⟩ := complete_prescribed_coloring (fun x y : S (m+1) => dist x y = b) D c (by
    intro s
    let P := s.filter (· ∈ D)
    have hlim (x) (hx : x ∈ P) : Tendsto (fun n => (smallFrameLaw m n).real (G x)ᶜ) atTop (𝓝 0) := by
      have hh := (Finset.mem_filter.mp hx).2
      change Tendsto (fun n => (smallFrameLaw m n).real (G x)) atTop (𝓝 1) at hh
      simpa only [measureReal_compl (hG x),probReal_univ,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
    have hsum := tendsto_finsetSum P hlim
    simp only [Finset.sum_const_zero] at hsum
    obtain ⟨n,hn⟩ := (hsum.eventually_lt_const zero_lt_one).exists
    let Bad := ⋃ x ∈ P, (G x)ᶜ
    have hbad : (smallFrameLaw m n).real Bad < 1 := (measureReal_biUnion_finset_le P (fun x => (G x)ᶜ)).trans_lt hn
    have hmB : MeasurableSet Bad := P.finite_toSet.measurableSet_biUnion (fun x _ => (hG x).compl)
    have hgood : smallFrameLaw m n Badᶜ ≠ 0 := by
      have hh := measureReal_compl (μ := smallFrameLaw m n) hmB
      rw [probReal_univ] at hh
      intro hz
      have he : (smallFrameLaw m n).real Badᶜ = 0 := by simp [measureReal_def,hz]
      linarith
    have hE : ∀ᵐ U ∂smallFrameLaw m n, ∀ x ∈ s, ∀ y ∈ s, dist x y = b →
        c (rotate U x) ≠ c (rotate U y) := by
      apply (smallFrameLaw_ac (m := m) n).ae_le
      filter_upwards [(s.eventually_all).mpr (fun x _ => (measurePreserving_orbit x).quasiMeasurePreserving.ae hc)] with U hU
      intro x hx y hy he hsame
      obtain ⟨i,hi'⟩ := hU x hx
      obtain ⟨j,hj'⟩ := hU y hy
      have hij := (label hi').symm.trans (hsame.trans (label hj'))
      subst j
      exact hi i _ hi' _ hj' ((dist_rotate U _ _).trans he)
    have hfreq : ∃ U ∈ Badᶜ, ∀ x ∈ s, ∀ y ∈ s, dist x y = b →
        c (rotate U x) ≠ c (rotate U y) := by
      have : NeZero ((smallFrameLaw m n).restrict Badᶜ) := ⟨fun h => hgood (Measure.restrict_eq_zero.mp h)⟩
      exact ((ae_restrict_mem hmB.compl).and (ae_restrict_of_ae hE)).exists
    obtain ⟨U,hu,hU⟩ := hfreq
    refine ⟨fun x => c (rotate U x),fun x hx hd => ?_,hU⟩
    have hh : x ∈ P := Finset.mem_filter.mpr ⟨hx,hd⟩
    apply label
    by_contra hn
    exact hu (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hh,hn⟩⟩))
  refine ⟨d,hproper,fun i => (hm i).nullMeasurableSet.congr ?_⟩
  filter_upwards [hc,hD] with x hx hxD
  obtain ⟨j,hj⟩ := hx
  rw [hfix x hxD]
  exact propext ⟨label, fun hh => (label hj ▸ hh) ▸ hj⟩

/-- For d = n+2, d+1 colors meeting at a cube point can be removed entirely from an everywhere proper completed-surface-measurable coloring of its unit sphere. -/
theorem sphere_after_deleting_spatial_colors {n k : ℕ} (a : E (n+2)) (A : Fin k → Set (E (n+2)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (hc : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (ht : ∀ i x, x ∈ closure (A i) → (A i ∩ sphere x 1).Countable) :
    ∃ c : S (n+2) → Fin (k-(n+3)), (∀ u v, dist u v = 1 → c u ≠ c v) ∧
      ∀ i, NullMeasurableSet {u | c u = i} (area (n+1)) := by
  obtain ⟨x,hx,I,hs,hI⟩ := spatial_closures_in_cube a A hm hd hi (.of_forall hc)
  let D := Finset.univ \ I
  have he : D.card = k-(n+3) := by simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ _), hs]
  let e : Fin (k-(n+3)) ≃ D := Fintype.equivOfCardEq (by simpa using he.symm)
  let B (i : Fin (k-(n+3))) := (onSphere x) ⁻¹' A (e i).val
  apply complete_sphere_palette B (fun i => (hm _).preimage (onSphere_continuous x).measurable)
    (fun _ _ hij => (hd (fun h => hij (e.injective (Subtype.ext h)))).preimage _)
  · intro i u hu v hv hdist
    apply hi _ _ hu _ hv
    change dist (x+u.val) (x+v.val) = 1
    rwa [dist_add_left]
  apply area_covered_of_curves 0 B (fun i => (hm _).preimage (onSphere_continuous x).measurable)
  intro F
  have null (i : I) : volume ((spatialCurve x F) ⁻¹' A i.val) = 0 := by
    apply angular_countable_null
    apply ((ht i.val x (hI _ i.prop)).preimage ((onSphere_injective x).comp (F.injective_curve 0))).mono
    intro t h
    exact ⟨h,spatialCurve_unit x F t 0⟩
  filter_upwards [ae_all_iff.mpr (fun i : I => measure_eq_zero_iff_ae_notMem.mp (null i))] with t ht'
  have hh : spatialCurve x F t ∈ cthickening 1 (closedUnitCube a) :=
    closedBall_subset_cthickening hx 1 (spatialCurve_unit x F t 0).le
  obtain ⟨i,hi'⟩ := hc _ hh
  have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ht' ⟨i,h⟩ hi'⟩
  exact ⟨e.symm ⟨i,hiD⟩, by simpa [B,spatialCurve] using hi'⟩

end Lemmata.ThreeSpaceColorBounds.Spheres
