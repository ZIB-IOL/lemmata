module

public import Lemmata.ThreeSpaceNine.DegreeSpaces

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- Chord increment of the unit-neighbor-circle mean, as a function of the frame. -/
noncomputable def angularIncrement (b : ℝ) : RealL2 surface →L[ℝ] RealL2 frameLaw :=
  ((orbitL2 northPole).toContinuousLinearMap - (orbitL2 (sphereLatitude (b,0))).toContinuousLinearMap).comp
    (latitudeOperator (1/2))

private theorem increment_cross (b : ℝ) (u v : RealL2 surface) :
    ⟪orbitL2 northPole u - orbitL2 (sphereLatitude (b,0)) u,
      orbitL2 northPole v - orbitL2 (sphereLatitude (b,0)) v⟫ =
      2 * (⟪u,v⟫ - ⟪u,latitudeOperator b v⟫) := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map,← inner_latitudeOperator]
  have h : ⟪orbitL2 (sphereLatitude (b,0)) u,orbitL2 northPole v⟫ = ⟪u,latitudeOperator b v⟫ := by
    calc
      _ = ⟪orbitL2 northPole v,orbitL2 (sphereLatitude (b,0)) u⟫ := real_inner_comm ..
      _ = ⟪v, latitudeOperator b u⟫ := (inner_latitudeOperator ..).symm
      _ = ⟪latitudeOperator b u,v⟫ := real_inner_comm ..
      _ = _ := (latitudeOperator_symmetric ..).symm
  rw [h]; ring

private theorem increment_orthogonal {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (n : ℕ)
    {u v : RealL2 surface} (hu : u ∈ degreeSpace n)
    (hv : v ∈ degreeSpace (n+1)) (hw : v ∈ (degreeSpace n)ᗮ) :
    ⟪angularIncrement b u,angularIncrement b v⟫ = 0 := by
  let T := latitudeOperator (1/2)
  change ⟪orbitL2 northPole (T u) - orbitL2 (sphereLatitude (b,0)) (T u),
    orbitL2 northPole (T v) - orbitL2 (sphereLatitude (b,0)) (T v)⟫ = _
  have hh : (1/2:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have htu := latitude_preserves_degree hh n hu
  have he := latitude_degree_eigen hh n hv hw
  change T v = _ at he
  rw [increment_cross,he,map_smul,latitude_degree_eigen hb n hv hw]
  simp [real_inner_smul_right,hw (T u) htu]

private theorem scalar_energy {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (l : ℕ) :
    (1-(zonalPolynomial b l).coeff l) * ((zonalPolynomial (1/2) l).coeff l)^2 ≤ π^2 * sqrt (2*(1-b)) := by
  let d := sqrt (2*(1-b))
  let a := (zonalPolynomial b l).coeff l
  let k := (zonalPolynomial (1/2) l).coeff l
  have ha := zonalPolynomial_diagonal_bound hb l
  change |a-1| ≤ l*d at ha
  change (1-a)*k^2 ≤ π^2*d
  by_cases hl : l = 0
  · have h : a = 1 := by rw [hl,Nat.cast_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at ha; exact ha
    rw [h,sub_self,zero_mul]; exact mul_nonneg (sq_nonneg _) (sqrt_nonneg _)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
  have hroot := Real.sq_sqrt hl'.le
  have hk := zonalPolynomial_half_bound l (Nat.pos_of_ne_zero hl)
  change |k| ≤ π / sqrt l at hk
  have hk' := (le_div_iff₀ (sqrt_pos_of_pos hl')).mp hk
  have hsq := sq_le_sq' (by linarith [pi_pos, mul_nonneg (abs_nonneg k) (sqrt_nonneg (l:ℝ))]) hk'
  rw [mul_pow,sq_abs,hroot] at hsq
  calc
    _ ≤ (l*d)*k^2 := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ha).1]) (sq_nonneg _)
    _ = (k^2*l)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg _)

private theorem increment_block_bound {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (n : ℕ)
    {v : RealL2 surface} (hv : v ∈ degreeSpace (n+1)) (hw : v ∈ (degreeSpace n)ᗮ) :
    ‖angularIncrement b v‖^2 ≤ (2 * π^2 * sqrt (2*(1-b))) * ‖v‖^2 := by
  let k := (zonalPolynomial (1/2) n).coeff n
  let a := (zonalPolynomial b n).coeff n
  have hhalf : (1/2:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  change ‖orbitL2 northPole (latitudeOperator (1/2) v) -
    orbitL2 (sphereLatitude (b,0)) (latitudeOperator (1/2) v)‖^2 ≤ _
  rw [orbit_increment_sq,latitude_degree_eigen hhalf n hv hw,map_smul,latitude_degree_eigen hb n hv hw]
  change 2*(‖k • v‖^2 - ⟪k • v,k • (a • v)⟫) ≤ _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  have H := mul_le_mul_of_nonneg_right (scalar_energy hb n) (sq_nonneg ‖v‖)
  change (1-a)*k^2*‖v‖^2 ≤ _ at H
  linarith

/-- Square-increment bound uniform in the degree and in the spherical function. -/
theorem angularIncrement_bound {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (f : RealL2 surface) :
    ‖angularIncrement b f‖^2 ≤ (2*π^2*sqrt (2*(1-b))) * ‖f‖^2 := by
  let K := 2*π^2*sqrt (2*(1-b))
  have h (n : ℕ) : ∀ v ∈ degreeSpace n, ‖angularIncrement b v‖^2 ≤ K*‖v‖^2 := by
    induction n with
    | zero =>
      intro v hv
      rw [degreeSpace_zero,Submodule.mem_bot] at hv
      simp [hv]
    | succ n ih =>
      intro v hv
      let S := degreeSpace n
      have : IsClosed (S : Set (RealL2 surface)) := degreeSpace_closed n
      let : CompleteSpace S := this.completeSpace_coe
      let u := S.starProjection v
      let w := v-u
      have hu : u ∈ S := S.starProjection_apply_mem _
      have hw : w ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal _
      have hw' : w ∈ degreeSpace (n+1) := (degreeSpace (n+1)).sub_mem hv (degreeSpace_mono (Nat.le_succ n) hu)
      have he : v = u+w := by dsimp [w]; abel
      rw [he,map_add,norm_add_sq_real,increment_orthogonal hb n hu hw' hw,
        norm_add_sq_real,hw _ hu,mul_zero,add_zero,mul_add]
      simpa only [add_zero] using add_le_add (ih _ hu) (increment_block_bound hb n hw' hw)
  have hc : IsClosed {v : RealL2 surface | ‖angularIncrement b v‖^2 ≤ K*‖v‖^2} :=
    isClosed_le ((angularIncrement b).continuous.norm.pow _) (continuous_const.mul (continuous_norm.pow _))
  apply hc.closure_subset
  apply closure_mono (t := {v : RealL2 surface | ‖angularIncrement b v‖^2 ≤ K*‖v‖^2}) _ (degreeSpace_dense f)
  intro v hv
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact h n v hn

end Lemmata.ThreeSpaceNine
