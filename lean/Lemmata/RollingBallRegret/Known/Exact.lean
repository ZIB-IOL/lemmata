module

public import Lemmata.RollingBallRegret.Known.Rounded
public import Mathlib.Tactic

/-! A pair of opposite endpoints fixes the diameter. A uniform gap at
one endpoint supplies a second supporting normal there, so adding a
ball gives exactly the chosen maximum rolling radius. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known.Spindle.Data
open Unknown
open scoped RealInnerProductSpace
variable {n : ℕ} {S A δ D r : ℝ} {F : Set (Space n)} {p q f e : Space n}
  (H : Data F A S δ) (hd : 2 * A + 2 * r = D) (hr : 0 ≤ r)

include H in
theorem nonneg : 0 ≤ A := (norm_nonneg _).trans (H.bound 0 H.zero)

theorem diameter (hf : ‖f‖ = 1) (hp : A • f ∈ F) (hn : -(A • f) ∈ F) :
    Metric.diam (H.body hd hr).carrier = D := by
  have hD : 0 ≤ D := by linarith [H.nonneg]
  have hb : ‖r • f‖ ≤ r := by simp [norm_smul,hf,abs_of_nonneg hr]
  have h₁ : (A + r) • f ∈ (H.body hd hr).carrier :=
    ⟨_,subset hp,r • f,by simpa [Metric.mem_closedBall] using hb,(add_smul A r f).symm⟩
  have h₂ : -((A + r) • f) ∈ (H.body hd hr).carrier :=
    ⟨_,subset hn,-(r • f),by simpa [Metric.mem_closedBall] using hb,by
      change -_ + -_ = -_; rw [← neg_add,add_smul]⟩
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hD fun x hx y hy => ?_) ?_
  · rw [dist_eq_norm]
    exact (H.body hd hr).diameter x hx y hy
  have hi := Metric.dist_le_diam_of_mem (H.body hd hr).compact.isBounded h₁ h₂
  rwa [dist_eq_norm, sub_neg_eq_add, ← add_smul, show A + r + (A + r) = D by linarith,
    norm_smul, hf, Real.norm_eq_abs, abs_of_nonneg hD, mul_one] at hi

include H in
theorem exposed (hq : ‖q‖ = 1) (hp : p ∈ F)
    (gap : ∀ y ∈ F, y ≠ p → ⟪q,y⟫ + δ ≤ ⟪q,p⟫) : Contact S F q p := by
  refine ⟨hq, subset hp, ?_⟩
  intro y hy
  by_cases he : y = p
  · rw [he, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, hq,
      Real.norm_eq_abs, abs_of_pos H.pos, mul_one]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) H.pos.le
  rw [distance_identity hq]
  linarith only [H.diameter_sq (subset hy) (subset hp),
    mul_le_mul_of_nonneg_left (gap y hy he) H.pos.le]

include H in
theorem corner (hf : ‖f‖ = 1) (he : ‖e‖ = 1) (hperp : ⟪f,e⟫ = 0)
    (hp : A • f ∈ F) (hδ : 0 < δ)
    (gap : ∀ y ∈ F, y ≠ A • f → ⟪f,y⟫ + 2 * δ ≤ A) :
    ∃ w, f ≠ w ∧ Contact S F w (A • f) := by
  let t := δ / (A + δ)
  let v := f + t • e
  have hA := H.nonneg
  have ht : 0 < t := by unfold t; positivity
  have hsize : t * (A + δ) = δ := div_mul_cancel₀ _ (by positivity)
  have hv : ⟪v,e⟫ = t := by simp [v,inner_add_left,hperp,real_inner_smul_left,he]
  have hn : v ≠ 0 := by intro hz; rw [hz,inner_zero_left] at hv; exact ht.ne hv
  have hv' : ‖v‖ ≤ 1 + t := (norm_add_le ..).trans_eq (by
    rw [norm_smul, hf, he, Real.norm_eq_abs, abs_of_pos ht, mul_one])
  refine ⟨unitDirection v, ?_, H.exposed (norm_unitDirection hn) hp ?_⟩
  · intro h
    have hh : ⟪unitDirection v,e⟫ = 0 := h ▸ hperp
    rw [unitDirection, real_inner_smul_left, hv] at hh
    exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) ht).ne' hh
  intro y hy hn'
  have hy' := (real_inner_le_norm e y).trans (by rw [he,one_mul]; exact H.bound y hy : ‖e‖ * ‖y‖ ≤ A)
  have ha : ⟪v,A • f⟫ = A := by
    simp [v, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm f e, hperp, hf]
  rw [unitDirection, real_inner_smul_left, real_inner_smul_left, ha,
    ← le_sub_iff_add_le', ← mul_sub, le_inv_mul_iff₀ (norm_pos_iff.mpr hn)]
  rw [show v = f + t • e from rfl, inner_add_left, real_inner_smul_left]
  linarith only [gap y hy hn', hsize, mul_le_mul_of_nonneg_left hy' ht.le,
    mul_le_mul_of_nonneg_left hv' hδ.le]

theorem maximum (hf : ‖f‖ = 1) (he : ‖e‖ = 1) (hperp : ⟪f,e⟫ = 0)
    (hp : A • f ∈ F) (hδ : 0 < δ)
    (gap : ∀ y ∈ F, y ≠ A • f → ⟪f,y⟫ + 2 * δ ≤ A) :
    MaximumRadius (H.body hd hr) := by
  obtain ⟨w,hne,hw⟩ := H.corner hf he hperp hp hδ gap
  intro b B hb
  refine radius_le_of_two_normals hw.mem hf hw.unit hne ?_ (fun _ => hw.score) hr B hb
  intro y hy
  apply (real_inner_le_norm ..).trans
  simpa [real_inner_smul_right,hf] using H.core_bound hy

end Lemmata.RollingBallRegret.Known.Spindle.Data
