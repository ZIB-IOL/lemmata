module

public import Lemmata.FWSharpRates.Critical

@[expose] public section

namespace Lemmata.FWSharpRates
open Set Lemmata.FrankWolfe Lemmata.FWAffineOpenLoop Lemmata.FWOpenLoop

/-- Positivity of the derivative margin on C, without continuity of the
gradient. A fixed feasible trial point tests a continuous scalar curvature
defect. Away from the unique minimizer the primal gap tests the derivative. -/
theorem nonstationary_uniform_margin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {z : E} {α L : ℝ} (hC : IsCompact C) (hconv : ConvexOn ℝ C f)
    (hd : ∀ w ∈ C, DifferentiableAt ℝ f w) (hz : z ∈ minimizers C f) (hL : 0 < L)
    (hs : IsSmoothOn C f L) (hα : 0 < α) (huc : IsUniformlyConvexSet C α 2)
    (hn : fderiv ℝ f z ≠ 0) : ∃ m > 0, ∀ x ∈ C, m ≤ ‖fderiv ℝ f x‖ := by
  by_cases sing : ∀ x ∈ C, x=z
  · exact ⟨_,norm_pos_iff.mpr hn,fun x hx => by rw [sing x hx]⟩
  push Not at sing
  obtain ⟨u,hu,huz⟩ := sing
  have hopt (y) (hy : y ∈ C) : fderiv ℝ f z z ≤ fderiv ℝ f z y := by
    have h := fderiv_le_of_slope_le (d := y-z) (f := fun s => -f s) (hd _ hz.1).neg
      (A := 0) (B := 0) (fun s hst => by
        simp only [mul_zero,sub_zero]
        apply div_nonpos_of_nonpos_of_nonneg _ hst.1.le
        linarith only [hz.2 _ (hconv.1.add_smul_sub_mem hz.1 hy ⟨hst.1.le,hst.2.le⟩)])
    rw [fderiv_fun_neg,zero_sub,neg_zero] at h
    simp only [neg_apply,map_sub] at h
    linarith
  let S := fderiv ℝ f z (u-z)
  have hS : 0 < S := by
    have hsc := uniformlyConvex_scaling huc (fderiv ℝ f z) hz.1 hopt hu
    rw [Real.rpow_two] at hsc
    exact lt_of_lt_of_le (mul_pos (mul_pos hα (norm_pos_iff.mpr hn))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huz)))) hsc
  let B := 1 + L * ‖u-z‖^2
  have hB : 0 < B := by dsimp [B]; positivity
  let t := min (1/2:ℝ) (S/B)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hS hB)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htS : t*B ≤ S := (le_div_iff₀ hB).mp (min_le_right _ _)
  let y := z + t • (u-z)
  have hy : y ∈ C := hconv.1.add_smul_sub_mem hz.1 hu ⟨ht.le,ht1⟩
  have hyz : 0 < f y - f z - L/2*‖y-z‖^2 := by
    have hfo := convexOn_add_fderiv_le hconv hz.1 (hd _ hz.1) hy
    have hdir : y-z = t • (u-z) := by simp [y]
    rw [hdir,map_smul,smul_eq_mul] at hfo
    rw [hdir,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow]
    change f z + t*S ≤ f y at hfo
    have h := mul_le_mul_of_nonneg_left htS ht.le
    dsimp only [B] at h
    nlinarith only [hfo,h,ht, mul_nonneg (mul_nonneg hL.le (sq_nonneg t)) (sq_nonneg ‖u-z‖)]
  let P := fun x : E => max (f x-f z) (f y-f x - L/2*‖y-x‖^2)
  have unq := nonstationary_unique hconv (hd _ hz.1) hz hα huc hn
  have hP (x : E) (hx : x ∈ C) : 0 < P x := by
    by_cases eq : x=z
    · subst x
      exact hyz.trans_le (le_max_right _ _)
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      apply sub_pos.mpr
      apply lt_of_le_of_ne (hz.2 _ hx)
      intro heq
      exact eq (unq _ ⟨hx,fun v hv => heq ▸ hz.2 _ hv⟩)
  have hf : ContinuousOn f C := fun w hw => (hd _ hw).continuousAt.continuousWithinAt
  have hPcont : ContinuousOn P C :=
    (hf.sub continuousOn_const).sup ((continuousOn_const.sub hf).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).norm.pow 2)))
  obtain ⟨w,hw,hmin⟩ := hC.exists_isMinOn ⟨z,hz.1⟩ hPcont
  let D := 1+Metric.diam C
  have hD : 0 < D := by dsimp [D]; linarith [Metric.diam_nonneg (s := C)]
  refine ⟨P w / D,div_pos (hP _ hw) hD,fun x hx => ?_⟩
  apply (div_le_iff₀ hD).mpr
  apply (show P w ≤ P x from hmin hx).trans
  have bound (u v : E) (hu : u ∈ C) (hv : v ∈ C) : fderiv ℝ f x (u-v) ≤ ‖fderiv ℝ f x‖*D := by
    have hop := (fderiv ℝ f x).le_opNorm (u-v)
    rw [Real.norm_eq_abs] at hop
    apply ((le_abs_self _).trans hop).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    have := Metric.dist_le_diam_of_mem hC.isBounded hu hv
    dsimp [D]; linarith
  apply max_le
  · have h := convexOn_add_fderiv_le hconv hx (hd _ hx) hz.1
    have hlin : fderiv ℝ f x (z-x) = - fderiv ℝ f x (x-z) := by rw [← map_neg,neg_sub]
    rw [hlin] at h
    linarith only [h,bound x z hx hz.1]
  · linarith only [hs x hx y hy,bound y x hy hx]

/-- The canonical critical geometric rate for the quadratic smoothness inequality on the set. Apply in the affine hull when using its intrinsic norm. -/
theorem fw_geometric_critical_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x v : ℕ → E} {z : E} {L μ α : ℝ}
    (hC : IsCompact C) (hconv : ConvexOn ℝ C f) (hd : ∀ w ∈ C, DifferentiableAt ℝ f w)
    (hz : z ∈ minimizers C f) (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hs : IsSmoothOn C f L) (huc : IsUniformlyConvexSet C α 2)
    (heb : IsHolderErrorBound C f μ (1/2))
    (hrun : IsFWRun C (fderiv ℝ f) x v (fun t => 2/((t:ℝ)+2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ, ∀ t ≥ T, f (x t)-f z ≤ K / ((t:ℝ)+1)^2 := by
  by_cases hstat : ∀ w ∈ minimizers C f, fderiv ℝ f w = 0
  · obtain ⟨K,hK,h⟩ := fw_stationary_critical hC hconv hd hz hL hμ hα hs huc heb hstat hrun
    refine ⟨K,hK,2,fun t ht => (h _ ht).trans ?_⟩
    apply div_le_div_of_nonneg_left hK (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  push Not at hstat
  obtain ⟨w,hw,hn⟩ := hstat
  obtain ⟨m,hm,hmin⟩ := nonstationary_uniform_margin hC hconv hd hw hL hs hα huc hn
  have hs1 := Lemmata.FWAffineOpenLoop.Proof.uniform_strong_growth C f α 2 L m hconv.1 huc
    hα (by norm_num) hL.le hm hs hmin
  norm_num1 at hs1
  let M' := L * (α*m)^(-(1:ℝ))
  have hp : 0 < M' := by dsimp [M']; positivity
  have hg1 : IsStrongGrowth C f M' 1 := by simpa only [M'] using hs1
  have hr : IsFWRun C (fderiv ℝ f) x v (fun t => eta 2 t) := by
    simpa only [eta,Int.cast_natCast] using hrun
  have hpd := (Lemmata.FWAffineOpenLoop.Proof.pd_rate_strong_one C f M' 2 x v z hconv hd hz
    hp (by norm_num) hg1 hr).1
  let S : ℕ := max 1 ⌈(2:ℝ)*M'/2-2⌉₊
  let A := pdGap f x v S * Real.exp (M' * 2^2 / (2*S)) / (eta 2 ((S:ℤ)-1))^2
  have ha : 0 ≤ A := by
    dsimp only [A]
    have := pd_nonneg hconv hd hz hr S
    positivity
  refine ⟨4*A,by positivity,S,?_⟩
  intro t ht
  have h := (pd_ge_subopt hconv hd hz hr t).trans (hpd t ht)
  apply h.trans
  change pdGap f x v S * (eta 2 ((t:ℤ)-1)/eta 2 ((S:ℤ)-1))^2 *
      Real.exp (M' * 2^2 / (2*S)) ≤ _
  have het : eta 2 ((t:ℤ)-1) = 2/((t:ℝ)+1) := by unfold eta; push_cast; ring
  rw [het]
  apply le_of_eq
  dsimp only [A]
  simp only [div_pow]
  ring

end Lemmata.FWSharpRates
