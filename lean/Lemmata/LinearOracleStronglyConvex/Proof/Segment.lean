module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverDefs
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit clamped segment minimization (including coincident endpoints). -/
theorem segment_spec (y c s : E) :
    (∃ θ ∈ Set.Icc (0:ℝ) 1, segProj y c s = c+θ • (s-c)) ∧
    ∀ θ ∈ Set.Icc (0:ℝ) 1, qval y (segProj y c s) ≤ qval y (c+θ • (s-c)) := by
  let d := s-c; let n := ‖d‖^2; let b := ⟪y-c,d⟫_ℝ; let k := min 1 (max 0 (b/n))
  refine ⟨⟨k,⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩,rfl⟩,?_⟩
  intro θ hθ
  by_cases hsc : s=c
  · simp [hsc,segProj]
  have hn : 0 < n := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsc))
  have hsign : 0 ≤ (θ-k)*(k*n-b) := by
    by_cases h0 : b/n ≤ 0
    · have hk : k=0 := by simp [k,max_eq_left h0]
      rw [hk]; have hb : b ≤ 0 := by simpa using (div_le_iff₀ hn).mp h0
      simpa using mul_nonneg hθ.1 (neg_nonneg.mpr hb)
    by_cases h1 : 1 ≤ b/n
    · have hk : k=1 := by simp [k,max_eq_right (le_of_not_ge h0), min_eq_left h1]
      rw [hk,one_mul]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hθ.2)
        (sub_nonpos.mpr ((one_le_div hn).mp h1))
    · have hk : k=b/n := by simp [k,max_eq_right (le_of_not_ge h0),min_eq_right (le_of_not_ge h1)]
      simp [hk,hn.ne']
  have val (a : ℝ) : qval y (c+a • d) = (‖c-y‖^2-2*a*b+a^2*n)/2 := by
    unfold qval; rw [show c+a • d-y=(c-y)+a • d by abel,norm_add_sq_real,
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← neg_sub y c,inner_neg_left]
    dsimp [b,n]; ring
  change qval y (c+k • d) ≤ qval y (c+θ • d)
  rw [val,val]; nlinarith only [hsign,mul_nonneg (sq_nonneg (θ-k)) hn.le]

lemma seg_mem {S : Set E} (hc : Convex ℝ S) (y : E) {c s : E} (hc₀ : c ∈ S) (hs : s ∈ S) : segProj y c s ∈ S := by
  obtain ⟨θ,hθ,hx⟩ := (segment_spec y c s).1
  rw [hx,show c+θ • (s-c)=(1-θ) • c+θ • s by module]
  exact hc hc₀ hs (sub_nonneg.mpr hθ.2) hθ.1 (by ring)

lemma seg_right (y c s : E) : qval y (segProj y c s) ≤ qval y s := by
  simpa only [one_smul,add_sub_cancel] using (segment_spec y c s).2 1 ⟨zero_le_one,le_rfl⟩
end Lemmata.LinearOracleStronglyConvex.Proof
