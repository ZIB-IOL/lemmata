module

public import Lemmata.LinearOracleStronglyConvex.Proof.StageCertificate
public import Lemmata.LinearOracleStronglyConvex.Proof.Movement
public import Lemmata.LinearOracleStronglyConvex.Proof.Diameter
public import Lemmata.LinearOracleStronglyConvex.Proof.Segment
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma height_zero (D : ℝ) : height D 0=D := by simp [height]
lemma height_halves (D : ℝ) (j : ℕ) : 2*height D (j+1)=height D j := by unfold height; rw [pow_succ]; ring
lemma height_pos {D : ℝ} (hD : 0<D) (j : ℕ) : 0 < height D j := by unfold height; positivity

/-- The actual warm-started sequence. In addition to both radii, its counter is exactly the
sum of every stage length including the current stage. No optimality certificates are inputs. -/
theorem levels_bound {S : Set E} {atom : E → E} {α D r ℓ : ℝ} (ha : 0 < α) (hr : 0 < r)
    (hD : 0 < D) (hK : IsCompact S) (hc : Convex ℝ S) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c x u : E) (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hx : x ∈ S)
    (hball : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S=D) (j : ℕ)
    (p : E) (hp : p=halfProj u (height D j) (y-atom p)) :
    let h := height D j; let χ := D/r
    let out := levels atom y c x u α⁻¹ D j; let st := out.1
    let ps := halfProj u h (y-st.avg)
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ ‖st.w-p‖ ≤ χ*h ∧ ‖ps-p‖ ≤ χ*h ∧
      2*(dualValue atom y st.w-atomModel y ps st.avg) ≤ (χ*h)^2 ∧
      out.2 = ∑ i ∈ Finset.range (j+1), stageLength (1+α⁻¹/height D i) := by
  let χ := D/r
  have hχ : 2 ≤ χ := (le_div_iff₀ hr).2 ((inball_diam hK hr hu hball).trans_eq hdiam)
  have hχ₀ : 0 < χ := by linarith
  have hcc : c ∈ S := hball (Metric.mem_closedBall_self hr.le)
  have hdist (z : E) (hz : z ∈ S) (w : E) (hw : w ∈ S) : ‖z-w‖ ≤ D := by
    simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hz hw
  induction j generalizing p with
  | zero =>
    rw [height_zero] at hp
    let p₀ := halfProj u D (y-x)
    have hd : ‖p₀-p‖ ≤ D := by
      calc _ = ‖halfProj u D (y-x)-halfProj u D (y-atom p)‖ := congrArg (fun z => ‖p₀-z‖) hp
           _ ≤ ‖(y-x)-(y-atom p)‖ := half_proj_lip hu ..
           _ = ‖atom p-x‖ := by congr 1; abel
           _ ≤ D := hdist _ (ho p).1 x hx
    have hi := stage_radius ha hD hc hs ho y c u p₀ p hu hcc (half_proj_mem hu ..) hp
      (show 0 ≤ χ*D by positivity) (by nlinarith only [hd,mul_le_mul_of_nonneg_right hχ hD.le,hD.le])
    obtain ⟨hm,hw,hn,h₁,h₂,h₃⟩ := hi
    simp only [height_zero,levels, Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    exact ⟨hm,hw,h₁,h₂,h₃,hn⟩
  | succ j ih =>
    let h := height D (j+1); let H := height D j
    let prev := levels atom y c x u α⁻¹ D j
    have rel : 2*h=H := height_halves D j
    have hh : 0 < h := height_pos hD _
    obtain ⟨q,_,hq⟩ := half_opt_exists hK hc hs ha ho y u hu (height_pos hD j)
    obtain ⟨_,hw',hwq,_,_,hcnt⟩ := ih q hq
    have hq' : q=halfProj u (2*h) (y-atom q) := rel.symm ▸ hq
    have hm := opt_movement ho hu hy hr hh hD.le hball (fun v hv => hdist v hv c hcc) hp hq'
    change ‖q-p‖ ≤ 4*χ*h at hm; change ‖prev.1.w-q‖ ≤ χ*H at hwq
    have hin : ‖prev.1.w-p‖ ≤ 7*(χ*h) := by
      rw [← rel] at hwq
      nlinarith only [hwq,hm,norm_sub_le_norm_sub_add_norm_sub prev.1.w q p,mul_nonneg hχ₀.le hh.le]
    have hw : prev.1.w ∈ halfSet u h := (show h ≤ H by linarith).trans (show H ≤ ⟪u,prev.1.w⟫_ℝ from hw')
    obtain ⟨hm',hw'',hn,h₁,h₂,h₃⟩ := stage_radius ha hh hc hs ho y c u prev.1.w p hu hcc hw hp (by positivity) hin
    refine ⟨hm',hw'',h₁,h₂,h₃,?_⟩; change prev.2 + _ = _
    rw [Finset.sum_range_succ,hcnt,hn]

/-- Weak duality and nonnegativity give two computable upper bounds on primal error. -/
lemma cert_sound {S : Set E} {atom : E → E} (ho : SupportOracle S atom) (y z p : E) {v : E} (hv : v ∈ S) :
    qval y z ≤ qval y v + min (qval y z) (qval y z + dualValue atom y p) := by
  have hq : 0 ≤ qval y v := by unfold qval; positivity
  have hd := atom_le_dual ho y p hv
  rw [atom_square] at hd
  have hm : qval y z-qval y v ≤ min (qval y z) (qval y z+dualValue atom y p) :=
    le_min (by linarith) (by linarith only [hd,sq_nonneg ‖p-(y-v)‖])
  linarith only [hm]

/-- At every level the observable certificate of the actual segment point is small:
use the dual bound on the free branch and the primal residual on the active branch. -/
lemma level_certificate {atom : E → E} {y c u p w s : E}
    {h ℓ χ : ℝ} (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hℓ : 0 < ℓ) (hh : 0 < h) (hχ : 2 ≤ χ)
    (hangle : ‖p‖ ≤ χ*⟪u,p⟫_ℝ)
    (hd : ‖halfProj u h (y-s)-p‖ ≤ χ*h)
    (he : 2*(dualValue atom y w-atomModel y (halfProj u h (y-s)) s) ≤ (χ*h)^2) :
    let z := segProj y c s
    min (qval y z) (qval y z+dualValue atom y w) ≤ (χ*(χ+2)*h)^2/2 := by
  have hχ' : 0 ≤ χ := by linarith
  by_cases hfree : y-s ∈ halfSet u h
  · rw [half_proj_of_mem hfree,atom_square,sub_self,norm_zero] at he
    apply (min_le_right ..).trans
    have hs := seg_right y c s
    have hco : χ*h ≤ χ*(χ+2)*h := by nlinarith only [mul_nonneg hχ' hh.le,mul_nonneg (sq_nonneg χ) hh.le]
    have hsq := (sq_le_sq₀ (mul_nonneg hχ' hh.le) (by positivity)).2 hco
    nlinarith only [he,hs,hsq]
  · apply (min_le_left ..).trans
    let ps := halfProj u h (y-s)
    have ha := half_proj_active hu hfree
    have hu' : ⟪u,p⟫_ℝ ≤ h+χ*h := by
      have hcs := real_inner_le_norm u (p-ps)
      rw [inner_sub_right,hu,one_mul,norm_sub_rev p ps] at hcs
      change ⟪u,ps⟫_ℝ = h at ha; change ‖ps-p‖ ≤ χ*h at hd; linarith only [hcs,ha,hd]
    have hb : ‖ps‖ ≤ χ*(χ+2)*h := by
      have htr := norm_add_le (ps-p) p; rw [sub_add_cancel] at htr
      change ‖ps-p‖ ≤ χ*h at hd; nlinarith only [hd,hangle,htr,mul_le_mul_of_nonneg_left hu' hχ']
    obtain ⟨θ,hθ,hseg⟩ := segment_recovery y c s u hℓ (le_max_right (h-⟪u,y-s⟫_ℝ) 0) hy
    have hm := (segment_spec y c s).2 θ hθ
    exact (hm.trans hseg).trans (by
      change ‖ps‖^2/2 ≤ _
      have h₂ := (sq_le_sq₀ (norm_nonneg ps) (by positivity)).2 hb
      linarith only [h₂])

lemma level_primal {S : Set E} {atom : E → E} (ho : SupportOracle S atom) {y c u p w s : E}
    {h ℓ χ : ℝ} (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hℓ : 0 < ℓ) (hh : 0 < h) (hχ : 2 ≤ χ)
    (hangle : ‖p‖ ≤ χ*⟪u,p⟫_ℝ) (hd : ‖halfProj u h (y-s)-p‖ ≤ χ*h)
    (he : 2*(dualValue atom y w-atomModel y (halfProj u h (y-s)) s) ≤ (χ*h)^2)
    (v : E) (hv : v ∈ S) : qval y (segProj y c s) ≤ qval y v + (χ*(χ+2)*h)^2/2 :=
  (cert_sound ho y _ w hv).trans (add_le_add_right (level_certificate hu hy hℓ hh hχ hangle hd he) _)
end Lemmata.LinearOracleStronglyConvex.Proof
