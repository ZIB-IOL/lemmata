module

public import Lemmata.RollingBallRegret.Unknown.LowerReduction
public import Lemmata.RollingBallRegret.Unknown.UniqueBaseline
public import Mathlib.Tactic

/-! Scale the promised interaction and every body consistent with it.
The same learner seed and fixed selector work throughout the simulation. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open MeasureTheory Minimax Strategy Finset
open scoped RealInnerProductSpace
variable {n T m : ℕ} {D L r b d l : ℝ} {S : Type*} [MeasurableSpace S]
  {μ : Measure S} {A : RandomStrategy S n m}

theorem UniqueMin.dilate_body {C : Body (0 : Space n) D r} (h : UniqueMin C)
    (hd : 0 < d) : UniqueMin (dilate C hd) := by
  rintro q hq _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h₁ h₂
  apply congrArg (d • ·)
  apply h q hq x hx y hy <;> intro z hz
  · have hh := h₁ _ ((dilate_mem hd).mpr hz)
    rwa [real_inner_smul_right, real_inner_smul_right, mul_le_mul_iff_right₀ hd] at hh
  have hh := h₂ _ ((dilate_mem hd).mpr hz)
  rwa [real_inner_smul_right, real_inner_smul_right, mul_le_mul_iff_right₀ hd] at hh

namespace Unique

theorem CertifiedAE.pullback (hd : 0 < d) (hl : 0 < l)
    (h : CertifiedAE μ A T (d * D) (l * L)) : CertifiedAE μ (pullback A d l) T D L := by
  intro r hr e he t ht
  filter_upwards [h _ (mul_pos hd hr) (e.scale hd hl) (he.dilate_body hd) t ht] with s hs b hb B hB F hc
  simp only [Unknown.pullback] at hc
  have hc' := lift_consistent (P := A.policy s) (l := l) hd hc
  rw [← e.scale_trace (A.policy s) hd hl] at hc'
  have hx := hs _ (mul_pos hd hb) _ (hB.dilate_body hd) (dilateOracle F hd) hc'
  change ((e.game m).run ((A.policy s).rescale d⁻¹ l⁻¹) t).play ∈ B.carrier
  rw [e.scale_play _ hd hl, ← dilate_mem hd, smul_inv_smul₀ hd.ne']
  exact hx

theorem LowerAt.scale {dim : ℕ} (h : LowerAt T m D L r dim b) (hd : 0 < d) (hl : 0 < l) :
    LowerAt T m (d * D) (l * L) (d * r) dim (d * l * b) := by
  obtain ⟨n, hn, hn', I, fi, ne, E, geom, hard⟩ := h
  refine ⟨n, hn, hn', I, fi, ne, fun i => (E i).scale hd hl,
    fun i => ⟨(geom i).1.scale hd hl, (geom i).2.dilate_body hd⟩, ?_⟩
  intro S ms μ prob A cert
  have avg := hard S ms μ (pullback A d l) (cert.pullback hd hl)
  simp only [Oblivious.expected, Oblivious.scale_regret, integral_const_mul, ← mul_sum]
  simp only [Oblivious.expected, pullback] at avg
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left avg (mul_nonneg hd.le hl.le)

theorem family : LowerFamily LowerAt :=
  ⟨fun ht => baseline_lower _ ht, fun h => h.mono, fun h => h.scale⟩

end Unique
end Lemmata.RollingBallRegret.Unknown
