module

public import Lemmata.LinearOracleStronglyConvex.Proof.Halfspace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma diameter_pair {S : Set E} (hK : IsCompact S) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ z ∈ S, ‖x-z‖=Metric.diam S := by
  obtain ⟨⟨x,z⟩,⟨hx,hz⟩,hm⟩ := (hK.prod hK).exists_isMaxOn (hn.prod hn)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨x,hx,z,hz,le_antisymm ?_ ?_⟩
  · simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hK.isBounded hx hz
  · apply Metric.diam_le_of_forall_dist_le (norm_nonneg _) ; intro a ha b hb
    have h : dist a b ≤ dist x z := hm (show (a,b) ∈ S ×ˢ S from ⟨ha,hb⟩)
    simpa only [dist_eq_norm] using h

lemma diam_curvature {S : Set E} {α : ℝ} (hK : IsCompact S) (hs : Curved S α) (ha : 0 < α)
    (hn : S.Nonempty) : Metric.diam S ≤ 2*α⁻¹ := by
  obtain ⟨x,hx,z,hz,he⟩ := diameter_pair hK hn
  by_cases heq : x=z
  · rw [heq,sub_self,norm_zero] at he; rw [← he]; positivity
  let v := x-z; let n := ‖v‖⁻¹ • v
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hunit : ‖n‖=1 := by simp [n,norm_smul,hv.ne']
  have hnv : ⟪n,v⟫_ℝ = ‖v‖ := by dsimp [n]; rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp
  have hm : Supports S n x := by
    refine ⟨hx,fun w hw => ?_⟩
    have h₁ := real_inner_le_norm n (w-z)
    have h₂ := Metric.dist_le_diam_of_mem hK.isBounded hw hz
    rw [dist_eq_norm,← he] at h₂; rw [hunit,one_mul,inner_sub_right] at h₁
    dsimp only [v] at hnv; rw [inner_sub_right] at hnv; linarith
  have hb := support_inequality ha hs hunit hm hz
  rw [hnv] at hb
  change α/2*‖v‖^2 ≤ ‖v‖ at hb
  have h' := (mul_le_mul_iff_left₀ hv).mp (show (α*‖v‖)*‖v‖ ≤ 2*‖v‖ by nlinarith only [hb])
  rw [← div_eq_mul_inv,le_div_iff₀ ha,← he]; linarith only [h']

lemma inball_diam {S : Set E} (hK : IsCompact S) {r : ℝ} (hr : 0 < r) {u c : E}
    (hu : ‖u‖=1) (hball : Metric.closedBall c r ⊆ S) : 2*r ≤ Metric.diam S := by
  have hm (v : E) (hv : ‖v‖=1) : c+r • v ∈ S := by
    apply hball; simp [Metric.mem_closedBall,dist_eq_norm,norm_smul,abs_of_nonneg hr.le,hv]
  have he := Metric.dist_le_diam_of_mem hK.isBounded (hm u hu) (hm (-u) (by simpa using hu))
  rwa [dist_eq_norm,show c+r • u-(c+r • (-u))=(2*r) • u by module,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*r),hu,mul_one] at he
end Lemmata.LinearOracleStronglyConvex.Proof
