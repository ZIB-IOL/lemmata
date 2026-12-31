module

public import Lemmata.RollingBallRegret.Known.Spindle
public import Mathlib.Tactic

/-! A supporting ball controls the support error and survives adding
any collection of sufficiently low-scoring points. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known.Spindle
open scoped RealInnerProductSpace
variable {n : ℕ} {S A δ : ℝ} {F G : Set (Space n)} {p q x : Space n}

/-- The preprint uses A = 2 and S = 8/δ. Keeping A free also
allows the generators to be given in physical units. -/
structure Data (F : Set (Space n)) (A S δ : ℝ) : Prop where
  compact : IsCompact F
  zero : 0 ∈ F
  bound : ∀ y ∈ F, ‖y‖ ≤ A
  radius : A ≤ S
  pos : 0 < S
  error : 2 * A ^ 2 ≤ S * δ

structure Contact (S : ℝ) (F : Set (Space n)) (q p : Space n) : Prop where
  unit : ‖q‖ = 1
  mem : p ∈ core S F
  center : p - S • q ∈ centers S F

theorem Contact.score (h : Contact S F q p) (hx : x ∈ core S F) : ⟪q,x⟫ ≤ ⟪q,p⟫ := by
  have hh := (real_inner_le_norm q _).trans (mul_le_mul_of_nonneg_left (hx _ h.center) (norm_nonneg q))
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h.unit] at hh
  linarith

theorem Contact.unique (h : Contact S F q p) (hx : x ∈ core S F)
    (he : ⟪q,p⟫ ≤ ⟪q,x⟫) : x = p := by
  have hb := hx _ h.center
  have hh := support_ball_eq ((norm_nonneg _).trans hb) h.unit hb (by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.unit]
    linarith)
  exact sub_eq_iff_eq_add.mp hh |>.trans (by abel)

theorem distance_identity (hq : ‖q‖ = 1) (p x : Space n) :
    ‖p - S • q - x‖ ^ 2 = ‖p - x‖ ^ 2 - 2 * S * (⟪q,p⟫ - ⟪q,x⟫) + S ^ 2 := by
  rw [sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hq, real_inner_smul_right, real_inner_comm q (p - x), inner_sub_right]
  ring

namespace Data
variable (H : Data F A S δ)
include H

theorem core_bound (hx : x ∈ core S F) : ‖x‖ ≤ A :=
  bounded H.zero H.bound H.radius hx

theorem diameter_sq (hx : x ∈ core S F) (hp : p ∈ core S F) :
    ‖p - x‖ ^ 2 ≤ 2 * S * δ := by
  have h : ‖p - x‖ ≤ 2 * A := by linarith [norm_sub_le p x, H.core_bound hx, H.core_bound hp]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, H.error]

theorem contact (hq : ‖q‖ = 1) :
    ∃ p, Contact S F q p ∧ ∃ y ∈ F, ⟪q,p⟫ ≤ ⟪q,y⟫ + δ := by
  obtain ⟨c,hc,hm⟩ := (compact_centers (S := S) H.zero).exists_isMinOn
    ⟨0, zero_center H.bound H.radius⟩ (f := fun z => ⟪q,z⟫) (by fun_prop)
  have hmin := isMinOn_iff.mp hm
  let p := c + S • q
  have he : p - S • q = c := add_sub_cancel_right ..
  have hp : p ∈ core S F := tangent H.compact H.zero hq hc hmin
  obtain ⟨y,hy,hy'⟩ := farthest H.compact H.zero hq hmin hc
  rw [sub_self, inner_zero_right] at hy'
  have hab : ‖p - S • q - y‖ = S := by rw [he]; exact le_antisymm (hc y hy) (by linarith)
  have hid := distance_identity (S := S) hq p y
  rw [hab] at hid
  refine ⟨p, ⟨hq,hp,by rwa [he]⟩, y,hy,?_⟩
  apply le_of_mul_le_mul_left _ H.pos
  linarith only [hid, H.diameter_sq (subset hy) hp]

/-- Every new generator may have a different witness in the old set.
The weak inequality includes equality at the deletion threshold. -/
theorem extend_contact (hsub : F ⊆ G) (hg : ∀ y ∈ G, ‖y‖ ≤ A)
    (h : Contact S F q p) (gap : ∀ y ∈ G, y ∉ F → ⟪q,y⟫ + δ ≤ ⟪q,p⟫) :
    Contact S G q p := by
  refine ⟨h.unit, mono hsub h.mem, ?_⟩
  intro y hy
  by_cases old : y ∈ F
  · exact h.center y old
  have hd : ‖p - y‖ ≤ 2 * A := by linarith [H.core_bound h.mem, hg y hy, norm_sub_le p y]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) H.pos.le
  rw [distance_identity h.unit]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2, H.error,
    mul_le_mul_of_nonneg_left (gap y hy old) H.pos.le]

theorem stable (hsub : F ⊆ G) (hg : ∀ y ∈ G, ‖y‖ ≤ A)
    (h : Contact S F q p) (gap : ∀ y ∈ G, y ∉ F → ∃ z ∈ F, ⟪q,y⟫ + δ ≤ ⟪q,z⟫) :
    Contact S G q p := by
  apply H.extend_contact hsub hg h
  intro y hy hn
  obtain ⟨z,hz,hgap⟩ := gap y hy hn
  exact hgap.trans (h.score (subset hz))

end Data

theorem preprint_data (hf : F.Finite) (h₀ : 0 ∈ F) (hF : ∀ y ∈ F, ‖y‖ ≤ 2)
    (hδ : 0 < δ) (hδ' : δ < 1) : Data F 2 (8 / δ) δ :=
  ⟨hf.isCompact,h₀,hF,(le_div_iff₀ hδ).mpr (by linarith),by positivity,
    by rw [div_mul_cancel₀ _ hδ.ne']; norm_num⟩

end Lemmata.RollingBallRegret.Known.Spindle
