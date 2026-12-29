module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerGeometry

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A sharper check on the parameter convention in `thm:perflower`. The paper
supplies `1+s` as a bound. The least feasible-set Lipschitz constant is attained
on the extra pair and is strictly smaller for positive `s`. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s t : ℝ}

omit [DecidableEq ι] in
/-- Sum the completed square on each disjoint directed pair. -/
lemma matching_shear (M : Matching ι) (x : ι → ℝ) (hs : 0 ≤ s)
    (ht : 0 < t) (he : t ^ 2 = 1 + s * t) :
    l2 (x + s • M.apply x) ≤ t * l2 x := by
  have pair (a b : ℝ) : 2 * (b * a) + s * a ^ 2 ≤ t * (b ^ 2 + a ^ 2) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [sq_nonneg (a - t * b), congrArg (fun r => r * a ^ 2) he]
  have sum : 2 * dot x (M.apply x) + s * dot (M.apply x) (M.apply x) ≤ t * dot x x := by
    rw [M.dot_apply', M.dot_apply_apply, mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum (fun i _ => pair (x (M.s i)) (x i))).trans ?_
    rw [← mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ ht.le
    simpa only [dot, sq] using
      M.sum_targets_add_sum_sources_le (fun i => x i ^ 2) (fun _ => sq_nonneg _)
  rw [l2_le_iff (mul_nonneg ht.le (l2_nonneg _)), mul_pow, l2_sq, he,
    dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_left,
    dot_smul_right, dot_smul_right, dot_comm (M.apply x) x]
  linarith only [mul_le_mul_of_nonneg_left sum hs]

/-- The extra square realizes the largest singular value. Take the coordinate
difference proportional to `(t,1)`, so the image is proportional to `(t,t²)`. -/
theorem sensitivity_exact {P : Set (ι → ℝ)} (hne : P.Nonempty) (θ : ℝ) {D : ℝ}
    (hD : 0 < D) (M : Matching ι) (hs : 0 < s) :
    sensitivity (dom P θ D) M s = Real.sqrt (1 + s ^ 2 / 4) + s / 2 ∧
    sensitivity (dom P θ D) M s < 1 + s := by
  let t := Real.sqrt (1 + s ^ 2 / 4) + s / 2
  have ht1 : 1 ≤ t := by
    have hh := Real.one_le_sqrt.mpr (show 1 ≤ 1 + s ^ 2 / 4 by nlinarith)
    unfold t
    linarith
  have ht : 0 < t := by linarith
  have he : t ^ 2 = 1 + s * t := by
    unfold t
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 / 4 by positivity)]
  let S := {L : ℝ | ∀ x ∈ dom P θ D, ∀ y ∈ dom P θ D,
    l2 (datum M s x - datum M s y) ≤ L * l2 (x - y)}
  have upper : t ∈ S := by
    intro x _ y _
    have sub : datum M s x - datum M s y = (x - y) + s • (ext M).apply (x - y) := by
      unfold datum
      rw [Matching.apply_sub, smul_sub]
      abel
    rw [sub]
    exact matching_shear _ _ hs.le ht he
  have lower : ∀ L ∈ S, t ≤ L := by
    intro L hL
    obtain ⟨u, hu⟩ := hne
    let d := D / 2 / t
    have hd : 0 < d := by unfold d; positivity
    have hw : t * d = D / 2 := mul_div_cancel₀ _ ht.ne'
    let w : Fin 2 → ℝ := ![t * d, d]
    let x := joinPoint θ u w
    let y := joinPoint θ u 0
    have hx : x ∈ dom P θ D := by
      apply join_mem hu
      intro i
      fin_cases i
      · exact ⟨mul_pos ht hd |>.le, hw.le⟩
      · exact ⟨hd.le, div_le_self (half_pos hD).le ht1⟩
    have hy : y ∈ dom P θ D := join_mem hu fun _ => ⟨le_rfl, (half_pos hD).le⟩
    have hx0 : res (x - y) = 0 := sub_self (θ • u)
    have hξ : res (datum M s x - datum M s y) = 0 := by
      funext i
      simp only [res, Pi.sub_apply, datum, Pi.add_apply, Pi.smul_apply, ext_apply_inl]
      exact sub_self _
    have hn : l2 (x - y) ^ 2 = (t * d) ^ 2 + d ^ 2 := by
      rw [l2_sq, dot_sum_type, hx0]
      simp [x, y, joinPoint, w, dot, sq]
    have hn' : 0 < l2 (x - y) := by nlinarith [l2_nonneg (x - y), sq_nonneg (t * d)]
    apply le_of_mul_le_mul_right _ hn'
    refine le_trans ?_ (hL x hx y hy)
    apply (pow_le_pow_iff_left₀ (by positivity) (l2_nonneg _) two_ne_zero).mp
    rw [mul_pow, hn, l2_sq, dot_sum_type, hξ]
    have hw' : d + s * (t * d) = t ^ 2 * d := by rw [he]; ring
    simp [datum, ext_apply_inr0, ext_apply_inr1, x, y, joinPoint, w, dot, hw']
    exact le_of_eq (by ring)
  have eq : sensitivity (dom P θ D) M s = t :=
    le_antisymm (csInf_le ⟨_, lower⟩ upper) (le_csInf ⟨_, upper⟩ lower)
  refine ⟨eq, ?_⟩
  rw [eq]
  unfold t
  have hh : Real.sqrt (1 + s ^ 2 / 4) < 1 + s / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

end Lemmata.PolyhedralPPAD.Performative
