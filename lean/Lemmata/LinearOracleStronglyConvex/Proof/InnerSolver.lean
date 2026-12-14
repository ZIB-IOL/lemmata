module

public import Lemmata.LinearOracleStronglyConvex.Proof.Levels
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma last_level_spec {D cut : ℝ} (hD : 0 < D) (hc : 0 < cut) (hcd : cut ≤ D) :
    height D (lastLevel D cut) ≤ cut ∧ cut/2 < height D (lastLevel D cut) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D/cut) (by norm_num : (1:ℝ) < 2)
  have hne : {j | height D j ≤ cut}.Nonempty := by
    refine ⟨n,(div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).2 ?_⟩
    simpa [mul_comm] using ((div_lt_iff₀ hc).mp hn).le
  refine ⟨Nat.sInf_mem hne,?_⟩
  cases he : lastLevel D cut with
  | zero => rw [height_zero]; linarith
  | succ m =>
    have hprev : cut < height D m := by
      by_contra! hc'
      have hle : lastLevel D cut ≤ m := Nat.sInf_le (s:={j | height D j ≤ cut}) hc'
      omega
    linarith only [hprev,height_halves D m]

lemma last_level_cost {R D e χ : ℝ} (hR : 0<R) (hD : 0<D) (hDR : D ≤ 2*R)
    (he : 0<e) (heD : e ≤ D) (hχ : 2 ≤ χ) :
    let J := lastLevel D (e/(χ*(χ+2)))
    (∑ j ∈ Finset.range (J+1), (stageLength (1+R/height D j):ℝ)) ≤
      256*(1+χ)*Real.sqrt (R/e) := by
  let cut := e/(χ*(χ+2)); let J := lastLevel D cut
  have hχ' : 0<χ := by linarith
  have hden : 1 ≤ χ*(χ+2) := by nlinarith [sq_nonneg χ]
  have hcut : 0 < cut := by dsimp [cut]; positivity
  have hcut' : cut ≤ D := (div_le_self he.le hden).trans heD
  have hJ := (last_level_spec hD hcut hcut').2
  change cut/2 < height D J at hJ
  have hg : (∑ j ∈ Finset.range (J+1), (stageLength (1+R/height D j):ℝ)) ≤
      128*Real.sqrt (R/D)*(Real.sqrt 2)^J := by
    simpa only [height, stageLength, div_div_eq_mul_div,div_mul_eq_mul_div] using inner_work hR hD hDR J
  have hfinal : e ≤ 4*(1+χ)^2*height D J := by
    have hh : cut ≤ 2*height D J := by linarith only [hJ]
    have hmult := (div_le_iff₀ (by positivity : 0<χ*(χ+2))).mp hh
    nlinarith only [hmult, mul_nonneg (sq_nonneg χ) (height_pos hD J).le,
      mul_nonneg hχ'.le (height_pos hD J).le,height_pos hD J]
  have hleft : (Real.sqrt (R/D)*(Real.sqrt 2)^J)^2 = R/height D J := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hR.le hD.le), ← pow_mul,Nat.mul_comm J 2,
      pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),height,div_div_eq_mul_div,div_mul_eq_mul_div]
  have hratio : R/height D J ≤ 4*(1+χ)^2*(R/e) := by
    rw [mul_div_assoc',div_le_div_iff₀ (height_pos hD J) he]
    nlinarith only [mul_le_mul_of_nonneg_left hfinal hR.le]
  have hsqr : Real.sqrt (R/D)*(Real.sqrt 2)^J ≤ 2*(1+χ)*Real.sqrt (R/e) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [hleft,mul_pow,Real.sq_sqrt (div_nonneg hR.le he.le)]; nlinarith only [hratio]
  change _ ≤ _; linarith only [hg,hsqr]

/-- Proposition `prop:model`, including the counter of Algorithm 2 with all its warm starts.
The inball is supplied (as in the proposition); `D` is the actual compact-set diameter.
This exact-real algorithm calls only `atom`; optimization witnesses in the proof are not inputs. -/
theorem inner_solver_bound {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    {α D r e : ℝ} (ha : 0<α) (hS : Curved S α) (ho : SupportOracle S atom)
    (y c x : E) (hx : x ∈ S) (hr : 0<r) (hball : Metric.closedBall c r ⊆ S)
    (hdiam : Metric.diam S=D) (he : 0<e) (heD : e ≤ D) :
    let out := innerSolve atom y c x r D α e
    out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v + e^2/2) ∧
      (out.2:ℝ) ≤ 256*(1+D/r)*Real.sqrt (α⁻¹/e) := by
  classical
  have hcc : c ∈ S := hball (Metric.mem_closedBall_self hr.le)
  have hD := he.trans_le heD
  by_cases heq : y=c
  · simp only [innerSolve,ite_eq_left heq,hcc,true_and,Nat.cast_zero]; constructor
    · intro v hv; subst y; simp [qval]; positivity
    · positivity
  let u := ‖y-c‖⁻¹ • (y-c); let χ := D/r; let cut := e/(χ*(χ+2)); let J := lastLevel D cut
  let h := height D J
  let out := levels atom y c x u α⁻¹ D J
  have hh : 0<h := height_pos hD _
  have hℓ : 0 < ‖y-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hu : ‖u‖=1 := by simp [u,norm_smul,hℓ.ne']
  have hy : y-c=‖y-c‖ • u := by simp [u,smul_smul,hℓ.ne']
  have hχ : 2 ≤ χ := (le_div_iff₀ hr).2 ((inball_diam hK hr hu hball).trans_eq hdiam)
  have hχ' : 0 < χ := by linarith
  have hden : 1 ≤ χ*(χ+2) := by nlinarith [sq_nonneg χ]
  have hJ : h ≤ cut := (last_level_spec hD (show 0<cut by dsimp [cut]; positivity)
    ((div_le_self he.le hden).trans heD)).1
  have hstop : χ*(χ+2)*h ≤ e := by simpa [mul_comm] using (le_div_iff₀ (by positivity : 0<χ*(χ+2))).mp hJ
  obtain ⟨p,_,hp⟩ := half_opt_exists hK hc hS ha ho y u hu hh
  have hdist (v : E) (hv : v∈S) : ‖v-c‖ ≤ D := by
    simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hv hcc
  have hang := opt_angle ho hu hy hr hh hball hdist hp
  obtain ⟨hm,_,_,hd,hgap,hcnt⟩ := levels_bound ha hr hD hK hc hS ho y c x u hu hy hx hball hdiam J p hp
  simp only [innerSolve,ite_eq_right heq]; change segProj y c out.1.avg ∈ S ∧ _
  refine ⟨seg_mem hc y hcc hm,?_,?_⟩
  · intro v hv
    have hb := level_primal ho hu hy hℓ hh hχ hang hd hgap v hv
    exact hb.trans (by linarith only [(sq_le_sq₀ (by positivity) he.le).2 hstop])
  · change (out.2:ℝ) ≤ _; rw [hcnt,Nat.cast_sum]
    exact last_level_cost (inv_pos.mpr ha) hD ((hdiam ▸ diam_curvature hK hS ha ⟨x,hx⟩)) he heD hχ
end Lemmata.LinearOracleStronglyConvex.Proof
