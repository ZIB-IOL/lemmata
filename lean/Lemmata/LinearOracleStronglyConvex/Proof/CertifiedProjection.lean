module

public import Lemmata.LinearOracleStronglyConvex.Proof.CompactDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.InnerSolver
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma after_probe_eq (atom : E → E) (y c u p₀ : E) (h : ℝ) {B : ℝ} (hB : 0<B) (i : ℕ) :
    stageAfterProbe atom y c u p₀ (atom p₀) h B i = stageRun atom y c u p₀ h B i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [stageAfterProbe,stageRun,ih]; cases i with
    | zero => simp [stageRun,mass,hB.ne']
    | succ i => simp

lemma probes_next (atom : E → E) (y c u : E) {D α : ℝ} (hD : 0<D) (ha : 0<α) (j : ℕ) :
    let st := levels atom y c c u α⁻¹ D j
    probes atom y c u D α (j+1) = ⟨segProj y c st.1.avg,st.1.w,st.2⟩ := by
  induction j with
  | zero =>
    simp only [probes,levels,height_zero,zero_add]
    rw [after_probe_eq atom y c u _ _ (by positivity : 0<1+α⁻¹/D)]
  | succ j ih =>
    let h := height D (j+1); have hh : 0<h := height_pos hD _
    rw [probes,ih,after_probe_eq atom y c u _ _ (show 0<1+α⁻¹/h by positivity)]; rfl

/-- Stable identity used by the floating-point implementation: no subtraction of two
nearly equal primal/dual objective values is required. -/
lemma proj_cert_stable (y z p s : E) : projCert y z p s =
    min (qval y z) (‖(z-y)+p‖^2/2+⟪s-z,p⟫_ℝ) := by
  unfold projCert; congr 1
  rw [norm_add_sq_real]; unfold qval atomModel; simp only [inner_sub_left]; ring

/-- A radius-free stopping rule for actual warm-started stages. The inball witnesses
termination and cost, not a parameter passed to `certSolve`. -/
theorem certified_projection_bound {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    {α D r e : ℝ} (ha : 0<α) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c : E) (hr : 0<r) (hb : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S=D)
    (he : 0<e) (heD : e≤D) :
    let out := certSolve atom y c D α e
    out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v+e^2/2) ∧
      (out.2:ℝ) ≤ 1+256*(1+D/r)*Real.sqrt (α⁻¹/e) := by
  classical
  have hcc := hb (Metric.mem_closedBall_self hr.le); have hD := he.trans_le heD
  by_cases heq : y=c
  · simp only [certSolve,ite_eq_left heq,hcc,true_and,Nat.cast_zero]; constructor
    · intro v _; subst y; simp [qval]; positivity
    · positivity
  let u := ‖y-c‖⁻¹ • (y-c); let χ := D/r; let cut := e/(χ*(χ+2)); let J := lastLevel D cut
  let seq := probes atom y c u D α
  let good := {j : ℕ | projCert y (seq j).point (seq j).dir (atom (seq j).dir) ≤ e^2/2}
  let j := sInf good
  have hℓ : 0<‖y-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hu : ‖u‖=1 := by simp [u,norm_smul,hℓ.ne']
  have hy : y-c=‖y-c‖ • u := by simp [u,smul_smul,hℓ.ne']
  have hχ : 2≤χ := (le_div_iff₀ hr).2 ((inball_diam hK hr hu hb).trans_eq hdiam)
  have hχ' : 0<χ := by linarith
  have hden : 1 ≤ χ*(χ+2) := by nlinarith [sq_nonneg χ]
  have hJ := (last_level_spec hD (show 0<cut by dsimp [cut]; positivity) ((div_le_self he.le hden).trans heD)).1
  have hstop : χ*(χ+2)*height D J ≤ e := by simpa [mul_comm] using (le_div_iff₀ (by positivity : 0<χ*(χ+2))).mp hJ
  let N := fun i => stageLength (1+α⁻¹/height D i)
  have seq_prop (i : ℕ) : (seq (i+1)).point∈S ∧
      projCert y (seq (i+1)).point (seq (i+1)).dir (atom (seq (i+1)).dir) ≤ (χ*(χ+2)*height D i)^2/2 ∧
      (seq (i+1)).spent = ∑ t ∈ Finset.range (i+1), N t := by
    have hh := height_pos hD i
    obtain ⟨p,_,hp⟩ := half_opt_exists hK hc hs ha ho y u hu hh
    have hdist (v : E) (hv : v∈S) : ‖v-c‖ ≤ D := by
      simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hv hcc
    have hang := opt_angle ho hu hy hr hh hb hdist hp
    obtain ⟨hm,_,_,hd,hgap,hcnt⟩ := levels_bound ha hr hD hK hc hs ho y c c u hu hy hcc hb hdiam i p hp
    dsimp only [seq]; rw [probes_next atom y c u hD ha]; exact
      ⟨seg_mem hc y hcc hm,level_certificate hu hy hℓ hh hχ hang hd hgap,hcnt⟩
  have hgood : J+1∈good := (seq_prop J).2.1.trans (by
    have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) (height_pos hD J).le : 0≤χ*(χ+2)*height D J) he.le).2 hstop
    linarith only [hsq])
  have hj : j ≤ J+1 := Nat.sInf_le hgood
  have hsuccess : j∈good := Nat.sInf_mem ⟨_,hgood⟩
  simp only [certSolve,ite_eq_right heq]; change (seq j).point ∈ S ∧ (∀ v∈S, qval y (seq j).point ≤ qval y v+e^2/2) ∧ (((seq j).spent+1:ℕ):ℝ) ≤ _
  refine ⟨?_,fun v hv => (cert_sound ho y (seq j).point (seq j).dir hv).trans (add_le_add_right hsuccess _),?_⟩
  · cases hj' : j with
    | zero => exact hcc
    | succ i => exact (seq_prop i).1
  · have hprefix : (seq j).spent = ∑ t ∈ Finset.range j, N t := by
      cases j with
      | zero => simp [seq,probes]
      | succ i => exact (seq_prop i).2.2
    rw [Nat.cast_add,hprefix,Nat.cast_one,Nat.cast_sum]
    have hsub : (∑ t ∈ Finset.range j, (N t:ℝ)) ≤ ∑ t ∈ Finset.range (J+1), (N t:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => Nat.cast_nonneg _)
    have hcost := last_level_cost (inv_pos.mpr ha) hD (hdiam ▸ diam_curvature hK hs ha ⟨c,hcc⟩) he heD hχ
    change (∑ t ∈ Finset.range (J+1), (N t:ℝ)) ≤ _ at hcost
    linarith only [hsub,hcost]
end Lemmata.LinearOracleStronglyConvex.Proof
