module

public import Lemmata.RollingBallRegret.Known.Contact
public import Mathlib.Tactic

/-! Adding the rolling ball preserves the exposed point, including
the exact response to a query made before more generators are added. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known.Spindle
open Unknown
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {S A δ D r : ℝ} {F G : Set (Space n)} {p q x : Space n}

theorem Contact.offset_unique (h : Contact S F q p) (hr : 0 ≤ r)
    (hx : x ∈ core S F + Metric.closedBall 0 r) (he : ⟪q,p + r • q⟫ ≤ ⟪q,x⟫) :
    x = p + r • q := by
  obtain ⟨y,hy,b,hb,rfl⟩ := hx
  have hn : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall] using hb
  have hu := (real_inner_le_norm q b).trans (by rw [h.unit,one_mul]; exact hn : ‖q‖ * ‖b‖ ≤ r)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h.unit] at he
  rw [h.unique hy (by linarith), support_ball_eq hr h.unit hn (by linarith [h.score hy])]

theorem Contact.offset_mem (h : Contact S F q p) (hr : 0 ≤ r) :
    p + r • q ∈ core S F + Metric.closedBall 0 r :=
  ⟨_,h.mem,_,by simp [Metric.mem_closedBall, norm_smul, h.unit, abs_of_nonneg hr],rfl⟩

namespace Data
variable (H : Data F A S δ) (hd : 2 * A + 2 * r = D) (hr : 0 ≤ r)

def body : Body (0 : Space n) D r :=
  Body.parallel _ (Spindle.compact H.bound H.radius) (convex S F) hr
    (fun x hx y hy => by linarith [H.core_bound hx, H.core_bound hy, norm_sub_le x y])
    ⟨0, subset H.zero, 0, by simpa using hr, zero_add _⟩

private theorem eq_offset (hq : q ≠ 0) (h : Contact S F (-unitDirection q) p)
    (hx : x ∈ (H.body hd hr).carrier)
    (hm : ∀ y ∈ (H.body hd hr).carrier, ⟪q,x⟫ ≤ ⟪q,y⟫) :
    x = p + r • (-unitDirection q) := by
  apply h.offset_unique hr hx
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, unitDirection, real_inner_smul_left,
    real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hm _ (h.offset_mem hr)) (inv_pos.mpr (norm_pos_iff.mpr hq)).le

theorem unique : UniqueMin (H.body hd hr) := by
  intro q hq x hx y hy hm hm'
  obtain ⟨p,hp,_⟩ := H.contact (q := -unitDirection q) (by rw [norm_neg,norm_unitDirection hq])
  exact (H.eq_offset hd hr hq hp hx hm).trans (H.eq_offset hd hr hq hp hy hm').symm

def oracle := (H.body hd hr).oracle_nonempty.some

theorem measurable : Measurable (H.oracle hd hr).answer :=
  (H.unique hd hr).measurable _

/-- All fixed selectors agree, even if they were chosen independently. -/
theorem answer_stable (J : Data G A S δ) (O : Oracle (H.body hd hr))
    (O' : Oracle (J.body hd hr)) (sub : F ⊆ G)
    (gap : q ≠ 0 → ∀ y ∈ G, y ∉ F →
      ∃ z ∈ F, ⟪-unitDirection q,y⟫ + δ ≤ ⟪-unitDirection q,z⟫) :
    O'.answer q = O.answer q := by
  by_cases hq : q = 0
  · rw [hq, O.at_zero, O'.at_zero]
  obtain ⟨p,hp,_⟩ := H.contact (q := -unitDirection q) (by rw [norm_neg,norm_unitDirection hq])
  have hg := H.stable sub J.bound hp (gap hq)
  exact (J.eq_offset hd hr hq hg (O'.feasible q) (O'.minimizes q)).trans
    (H.eq_offset hd hr hq hp (O.feasible q) (O.minimizes q)).symm

/-- A bound on the generators suffices even for an arbitrary feasible
play on a truncated body. The query vector may have any norm. -/
theorem reward_le {b : ℝ} (hb : ∀ y ∈ F, ⟪q,y⟫ ≤ b) (hx : x ∈ (H.body hd hr).carrier) :
    ⟪q,x⟫ ≤ b + (δ + r) * ‖q‖ := by
  by_cases hz : q = 0
  · simpa [hz] using hb 0 H.zero
  obtain ⟨p,hp,y,hy,he⟩ := H.contact (norm_unitDirection hz)
  obtain ⟨z,hz',u,hu,rfl⟩ := hx
  have hs := (hp.score hz').trans he
  rw [unitDirection, real_inner_smul_left, real_inner_smul_left] at hs
  have hc : ⟪q,z⟫ ≤ ⟪q,y⟫ + δ * ‖q‖ := by
    have := norm_pos_iff.mpr hz
    field_simp at hs
    linarith
  have hball := (real_inner_le_norm q u).trans (mul_le_mul_of_nonneg_left
    (by simpa [Metric.mem_closedBall] using hu : ‖u‖ ≤ r) (norm_nonneg q))
  rw [inner_add_right]
  linarith only [hc, hb y hy, hball]

end Data
end Lemmata.RollingBallRegret.Known.Spindle
end
