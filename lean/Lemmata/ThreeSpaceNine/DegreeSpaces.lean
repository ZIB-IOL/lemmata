module

public import Lemmata.ThreeSpaceNine.ZonalDensity
public import Lemmata.ThreeSpaceNine.LatitudeAction
public import Lemmata.ThreeSpaceNine.LatitudeOperator

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set Polynomial MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal

noncomputable abbrev spherePower (q : UnitSphere) (l : ℕ) : RealL2 surface :=
  sphereToL2 (zonalFunction q (X ^ l))

def zonalGenerators (n : ℕ) : Set (RealL2 surface) :=
  {v | ∃ (q : UnitSphere) (l : ℕ), l < n ∧ v = spherePower q l}

/-- Closed span of restrictions of powers of directional coordinates of degree below `n`. -/
noncomputable def degreeSpace (n : ℕ) : Submodule ℝ (RealL2 surface) :=
  (Submodule.span ℝ (zonalGenerators n)).topologicalClosure

theorem degreeSpace_closed (n : ℕ) : IsClosed (degreeSpace n : Set (RealL2 surface)) :=
  Submodule.isClosed_topologicalClosure _

theorem degreeSpace_mono : Monotone degreeSpace := fun _ _ h =>
  Submodule.topologicalClosure_mono (Submodule.span_mono
    (by rintro _ ⟨q,l,hl,rfl⟩; exact ⟨q,l,hl.trans_le h,rfl⟩))

theorem spherePower_mem {n l : ℕ} (h : l < n) (q : UnitSphere) : spherePower q l ∈ degreeSpace n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q,l,h,rfl⟩)

theorem degreeSpace_zero : degreeSpace 0 = ⊥ := by
  have he : zonalGenerators 0 = ∅ := by ext v; simp [zonalGenerators]
  simp [degreeSpace,he]

private theorem sphere_power_expansion (q : UnitSphere) (P : ℝ[X]) {n : ℕ} (hn : P.natDegree < n) :
    sphereToL2 (zonalFunction q P) = ∑ i ∈ Finset.range n, P.coeff i • spherePower q i := by
  have he : zonalFunction q P = ∑ i ∈ Finset.range n, P.coeff i • zonalFunction q (X^i) := by
    ext x
    simpa [zonalFunction] using P.eval_eq_sum_range' hn ⟪(q:Space),(x:Space)⟫
  rw [he,map_sum]
  simp

/-- The operator minus its degree-`n` scalar lowers the filtration degree. -/
theorem latitude_lowers_degree {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (n : ℕ)
    {v : RealL2 surface} (hv : v ∈ degreeSpace (n+1)) :
    latitudeOperator b v - (zonalPolynomial b n).coeff n • v ∈ degreeSpace n := by
  let T := latitudeOperator b - (zonalPolynomial b n).coeff n • ContinuousLinearMap.id ℝ (RealL2 surface)
  let W := (degreeSpace n).comap T.toLinearMap
  have hW : IsClosed (W : Set (RealL2 surface)) := (degreeSpace_closed n).preimage T.continuous
  suffices hh : degreeSpace (n+1) ≤ W from hh hv
  apply Submodule.topologicalClosure_minimal _ _ hW
  apply Submodule.span_le.mpr
  rintro _ ⟨q,l,hl,rfl⟩
  change latitudeOperator b (spherePower q l) - (zonalPolynomial b n).coeff n • spherePower q l ∈ degreeSpace n
  rw [latitudeOperator_zonal_power q hb, sphere_power_expansion q _ (Nat.lt_succ_of_le (zonalPolynomial_degree b l)),
    Finset.sum_range_succ]
  by_cases he : l = n
  · subst l
    rw [add_sub_cancel_right]
    exact (degreeSpace n).sum_mem fun i hi => (degreeSpace n).smul_mem _ (spherePower_mem (Finset.mem_range.mp hi) q)
  · have hln : l < n := by omega
    apply (degreeSpace n).sub_mem
    · apply (degreeSpace n).add_mem
      · exact (degreeSpace n).sum_mem fun i hi => (degreeSpace n).smul_mem _
          (spherePower_mem ((Finset.mem_range.mp hi).trans hln) q)
      · exact (degreeSpace n).smul_mem _ (spherePower_mem hln q)
    · exact (degreeSpace n).smul_mem _ (spherePower_mem hln q)

theorem latitude_preserves_degree {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (n : ℕ)
    {v : RealL2 surface} (hv : v ∈ degreeSpace n) : latitudeOperator b v ∈ degreeSpace n := by
  cases n with
  | zero =>
    rw [degreeSpace_zero,Submodule.mem_bot] at hv
    simp [hv]
  | succ n =>
    have h := (degreeSpace_mono (Nat.le_succ n)) (latitude_lowers_degree hb n hv)
    simpa using (degreeSpace (n+1)).add_mem h ((degreeSpace (n+1)).smul_mem ((zonalPolynomial b n).coeff n) hv)

/-- On the orthogonal degree increment, every latitude operator acts by the
top coefficient of the associated zonal polynomial. -/
theorem latitude_degree_eigen {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (n : ℕ)
    {v : RealL2 surface} (hv : v ∈ degreeSpace (n+1)) (hperp : v ∈ (degreeSpace n)ᗮ) :
    latitudeOperator b v = (zonalPolynomial b n).coeff n • v := by
  have h₁ := latitude_lowers_degree hb n hv
  have h₂ : latitudeOperator b v ∈ (degreeSpace n)ᗮ := by
    intro w hw
    rw [latitudeOperator_symmetric]
    exact hperp _ (latitude_preserves_degree hb n hw)
  have h₃ := (degreeSpace n)ᗮ.sub_mem h₂ ((degreeSpace n)ᗮ.smul_mem ((zonalPolynomial b n).coeff n) hperp)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h₃ _ h₁))

/-- The union of the degree spaces is dense in spherical L². -/
theorem degreeSpace_dense : Dense (⋃ n : ℕ, (degreeSpace n : Set (RealL2 surface))) := by
  let W := ⨆ n, degreeSpace n
  have he : (W : Set (RealL2 surface)) = ⋃ n, (degreeSpace n : Set (RealL2 surface)) :=
    Submodule.coe_iSup_of_directed degreeSpace degreeSpace_mono.directed_le
  have hmem {a : Space} {l : ℕ} : sphereToL2 (ridgePower a l) ∈ W := by
    let q : UnitSphere := if h : a = 0 then northPole else
      ⟨‖a‖⁻¹ • a, by simp [norm_smul,h]⟩
    have hq : a = ‖a‖ • (q : Space) := by
      by_cases h : a = 0
      · simp [h]
      · simp [q,h,smul_smul]
    have h : ridgePower a l = ‖a‖^l • zonalFunction q (X^l) := by
      ext x
      simp only [ridgePower,zonalFunction,ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul,
        ContinuousMap.coe_mk,eval_pow,eval_X]
      conv_lhs => rw [hq,real_inner_smul_left,mul_pow]
    rw [h,map_smul]
    exact W.smul_mem _ ((le_iSup degreeSpace (l+1)) (spherePower_mem (Nat.lt_succ_self l) q))
  have hsub : ridgeSpan ≤ W.comap sphereToL2.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,l,rfl⟩
    exact hmem
  rw [← he]
  exact ((ContinuousMap.toLp_denseRange ℝ surface ℝ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).dense_image
    sphereToL2.continuous ridgeSpan_dense).mono (by rintro _ ⟨f,hf,rfl⟩; exact hsub hf)

end Lemmata.ThreeSpaceNine
