module

public import Lemmata.ThreeSpaceNine.RayConstancy

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- A recurring leaf of a two-label pencil with center label c has radial
constancy whenever its planar interaction with c is negligible. -/
theorem star_leaf_rayAgreement {k : ℕ} (p : ℂ) {A : Fin k → Set ℂ} {c j : Fin k} (hcj : c ≠ j)
    (hm : ∀ i, MeasurableSet (A i)) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hf : volume Ω ≠ ⊤) (hcover : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → ∃ i, z ∈ A i)
    (hstar : ∀ᵐ s ∂(volume : Measure ℝ), c ∈ lineProfile A p s ∧ (lineProfile A p s).card ≤ 2)
    (hsmall : (fun r => (volume.prod volume).real (pairWindow (A j) (A c) Ω r))
      =o[𝓝[>] (0:ℝ)] (fun r => r^3)) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      rayAgreement p (A j) Ω s t u := by
  let E := {s | j ∈ lineProfile A p s}
  have hE : MeasurableSet E := ((measurable_finset_mem j).comp (measurable_lineProfile hm p)).setOf
  have hac : ((volume : Measure ℝ).prod volume) ≪ volume.prod radialLaw :=
    Measure.AbsolutelyContinuous.prod .rfl volume_ac_radial
  have hact : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ i, slopePoint p x.1 x.2 ∈ A i → i ∈ lineProfile A p x.1 := hac.ae_le (ae_mem_lineProfile hm p)
  apply binary_ray_constancy p (hm j) (hm c) hE hΩ hconv hf _ (hact.mono fun _ h => h j) hsmall
  filter_upwards [hact,hac.ae_le ((slopePoint_law p).quasiMeasurePreserving.ae hcover),
    quasiMeasurePreserving_fst.ae hstar] with x hx hcov hs hwin hE
  obtain ⟨i,hi⟩ := hcov hwin
  have he : ({c,j} : Finset (Fin k)) = lineProfile A p x.1 :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hs.1 (Finset.singleton_subset_iff.mpr hE))
      (hs.2.trans_eq (by simp [hcj]))
  have hi' := he ▸ hx i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
  rcases hi' with rfl | rfl
  · exact Or.inr hi
  · exact Or.inl hi

/-- Positive dilation about a fixed planar center. -/
noncomputable def rayDilation (p : ℂ) (k : ℝ) (z : ℂ) : ℂ := k • (z-p) + p

theorem continuous_rayDilation (p : ℂ) (k : ℝ) : Continuous (rayDilation p k) := by
  unfold rayDilation; fun_prop

theorem rayDilation_slopePoint (p : ℂ) (s t k : ℝ) :
    rayDilation p k (slopePoint p s t) = slopePoint p s (k*t) := by
  apply Complex.ext <;> simp [rayDilation,slopePoint,Complex.real_smul]; ring

/-- Almost-everywhere constancy on each half-ray implies invariance under
every fixed positive dilation wherever its two endpoints are in the window. -/
theorem ae_rayDilation {p : ℂ} {A Ω : Set ℂ} (hA : MeasurableSet A) (hΩ : IsOpen Ω)
    (hray : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      rayAgreement p A Ω s t u) {k : ℝ} (hk : 0 < k) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → rayDilation p k z ∈ Ω → (z ∈ A ↔ rayDilation p k z ∈ A) := by
  let T := rayDilation p k
  let P (z : ℂ) := z ∈ Ω → T z ∈ Ω → (z ∈ A ↔ T z ∈ A)
  have hm := (continuous_rayDilation p k).measurable
  have hP : MeasurableSet {z | P z} := hΩ.measurableSet.imp ((hm hΩ.measurableSet).imp (hA.iff (hm hA)))
  change ∀ᵐ z ∂(volume : Measure ℂ), P z
  rw [← (slopePoint_law p).map_eq,ae_map_iff (slopePoint_law p).measurable.aemeasurable hP]
  apply (ae_prod_iff_ae_ae ((slopePoint_law p).measurable hP)).mpr
  filter_upwards [hray] with s hs
  apply (withDensity_absolutelyContinuous (volume : Measure ℝ) _).ae_le
  have hkmp := (quasiMeasurePreserving_smul (volume : Measure ℝ) hk.ne').ae hs
  filter_upwards [hs,hkmp,ae_ne (μ := (volume : Measure ℝ)) 0] with t ht ht' hne htΩ hkΩ
  simp only [T,Function.uncurry_apply_pair,rayDilation_slopePoint] at hkΩ ⊢
  let B := {u | slopePoint p s u ∈ Ω ∧ 0 < t*u}
  have ho : IsOpen B := (hΩ.preimage ((continuous_slopePoint p).comp (continuous_const.prodMk continuous_id))).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  have hb : t ∈ B := ⟨htΩ,mul_self_pos.mpr hne⟩
  obtain ⟨u,hu,hu1,hu2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ho.measure_ne_zero _ ⟨t,hb⟩)
    (ae_restrict_of_ae (ht.and ht'))
  exact (hu1 htΩ hu.1 hu.2).trans (hu2 hkΩ hu.1 (by
    change 0 < (k*t)*u
    rw [mul_assoc]; exact mul_pos hk hu.2)).symm

end Lemmata.ThreeSpaceNine
