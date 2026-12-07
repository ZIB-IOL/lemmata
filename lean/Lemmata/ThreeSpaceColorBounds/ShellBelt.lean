module

public import Lemmata.ThreeSpaceColorBounds.ShellOverlap
public import Lemmata.ThreeSpaceNine.ShiftedChords

/-! # Odd unit-chord walks arbitrarily close to the common-neighbor latitude -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Shell
open Lemmata.ThreeSpaceColoring Lemmata.ThreeSpaceNine Real Metric Set Filter
open scoped ENNReal Topology Classical
noncomputable section

/-- Rational turns of odd denominator approximate every real angle. -/
private theorem odd_angles (θ : ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 θ) ∧ ∀ n, (2*n+1) • (t n : Angle) = 0 := by
  let d (n : ℕ) : ℝ := (2*n+1 : ℕ)
  let α := θ/(2*π)
  let k (n : ℕ) := ⌊d n*α⌋
  let f (n : ℕ) : ℝ := k n/d n
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have ht : Tendsto d atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop.mpr fun m => (eventually_ge_atTop m).mono fun n hn => by omega)
  have he (n) : 0 ≤ α - f n ∧ α-f n ≤ 1/d n := by
    have low : (k n : ℝ) ≤ d n*α := Int.floor_le _
    have hi : d n*α < (k n : ℝ)+1 := Int.lt_floor_add_one _
    have eq : f n * d n = (k n : ℝ) := div_mul_cancel₀ _ (hd n).ne'
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ (hd n)).mpr (by linarith))
    · apply (le_div_iff₀ (hd n)).mpr
      rw [sub_mul,eq]
      linarith
  have hh := squeeze_zero (fun n => (he n).1) (fun n => (he n).2)
    (show Tendsto (fun n => 1/d n) atTop (𝓝 0) by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht)
  have hf : Tendsto f atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).sub hh
  refine ⟨fun n => 2*π*f n,?_,?_⟩
  · convert hf.const_mul (2*π) using 2
    dsimp [α]; field_simp
  · intro n
    rw [← Angle.coe_nsmul,nsmul_eq_mul]
    have eq : ((2*n+1:ℕ):ℝ)*(2*π*f n) = (k n : ℝ)*(2*π) := by
      change d n*(2*π*((k n:ℝ)/d n)) = _
      field_simp [(hd n).ne']
    rw [eq,Angle.intCast_mul_eq_zsmul,Angle.coe_two_pi,zsmul_zero]

/-- Every open belt about the circle of unit neighbors of the north pole
contains a closed odd walk of exact unit chords. All its vertices have the
same distance from that pole, within ε of one. -/
theorem odd_walk_near_neighbor_circle {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ u : ℕ → UnitSphere, u (2*n+1) = u 0 ∧
      (∀ j, dist (u j) (u (j+1)) = 1) ∧ ∀ j, |dist northPole (u j) - 1| < ε := by
  let h (t : ℝ) := sqrt (1-1/(2*(1-cos t)))
  have den : 2*(1-cos neighborAngle) ≠ 0 := by rw [cos_neighborAngle]; norm_num
  have hc : ContinuousAt h neighborAngle := by dsimp [h]; fun_prop (disch := assumption)
  have h0 : h neighborAngle = 1/2 := by dsimp [h]; rw [cos_neighborAngle]; norm_num
  obtain ⟨t,ht,period⟩ := odd_angles neighborAngle
  have hd : Tendsto (fun n => dist northPole (sphereLatitude (h (t n),0))) atTop (𝓝 1) := by
    have hc' : Continuous (fun z : ℝ => dist northPole (sphereLatitude (z,0))) :=
      continuous_const.dist (continuous_sphereLatitude.comp (continuous_id.prodMk continuous_const))
    have HH := (hc'.tendsto _).comp (hc.tendsto.comp ht)
    rw [h0] at HH
    have hn : sphereLatitude ((1:ℝ)/2,0) = neighborCircle 0 := by
      apply Subtype.ext
      change latitude (max (-1:ℝ) (min 1 (1/2))) 0 = latitude (1/2) 0
      congr 1
      norm_num
    rw [hn,dist_north_neighbor] at HH
    exact HH
  have height := hc.tendsto.comp ht
  rw [h0] at height
  have hcos := continuous_cos.continuousAt.tendsto.comp ht
  rw [cos_neighborAngle] at hcos
  obtain ⟨n,ho,hb,hh⟩ := ((hcos.eventually (gt_mem_nhds (by norm_num : (1/3:ℝ)<1/2))).and
    ((height.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1))).and
      (hd.eventually (ball_mem_nhds 1 hε)))).exists
  let b := h (t n)
  have hb' : b ∈ Icc (-1:ℝ) 1 := ⟨hb.1.le,hb.2.le⟩
  let v (a : AngularCircle) : UnitSphere := ⟨latitude b a,latitude_mem hb' a⟩
  let δ : AngularCircle := t n
  let u (j : ℕ) := v (j • δ)
  have hper : (2*n+1) • δ = 0 := period n
  have pos : 0 < 2*(1-cos (t n)) := by change cos (t n)<1/2 at ho; linarith
  have sqb : b^2 = 1-1/(2*(1-cos (t n))) := by
    apply sq_sqrt
    change cos (t n)<1/2 at ho
    have H := (one_div_le_one_div_of_le zero_lt_one (show 1 ≤ 2*(1-cos (t n)) by linarith))
    linarith
  have hrad : latitudeRadius b * latitudeRadius b = 1-b^2 := by
    rw [latitudeRadius,Real.mul_self_sqrt]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb'.2) (show 0 ≤ b+1 by linarith [hb'.1])]
  refine ⟨n,u,by simp [u,hper],?_,?_⟩
  · intro j
    change dist (latitude b _) (latitude b _) = 1
    have H := shifted_chord_iff 0 hb' hb' (j • δ) ((j+1) • δ)
    simp only [zero_smul,zero_add] at H
    apply H.mpr
    have eq : j • δ - (j+1) • δ = -δ := by rw [succ_nsmul]; abel
    have step : Angle.cos (-δ) = cos (t n) := Angle.cos_neg (t n : Angle)
    rw [eq,step,hrad,← sq b,sqb]
    field_simp [show 1-cos (t n) ≠ 0 by linarith]
    ring
  · intro j
    have he (a : AngularCircle) : dist northPole (v a) = dist northPole (v 0) := by
      rw [← dist_rotate (axialFrame a) northPole (v 0),axial_north]
      congr 1
      apply Subtype.ext
      change latitude b a = axialMap a (latitude b 0)
      rw [axial_latitude,zero_add]
    change |dist northPole (v _) - 1| < ε
    rw [he]
    change dist (dist northPole (sphereLatitude (b,0))) 1 < ε at hh
    simpa [Real.dist_eq,v,sphereLatitude,max_eq_right hb'.1,min_eq_right hb'.2] using hh

end
end Lemmata.ThreeSpaceColorBounds.Shell
