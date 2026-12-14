module

public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingBudget
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma init_inball {S : Set E} {atom : E → E} {D α : ℝ} (hK : IsCompact S) (ha : 0<α)
    (hs : Curved S α) (ho : SupportOracle S atom) (hdiam : Metric.diam S=D) (hD : 0<D)
    {v : E} (hv : v ≠ 0) :
    let a := atom (-v); let b := atom v; let c := (1/2:ℝ) • a + (1/2:ℝ) • b; let r := α*‖b-a‖^2/8
    0<r ∧ Metric.closedBall c r ⊆ S ∧ D/r ≤ 128/(α*D)^3 := by
  obtain ⟨x,hx,z,hz,hd⟩ := diameter_pair hK ⟨_,(ho v).1⟩
  let n := ‖v‖⁻¹ • v; have hn := norm_pos_iff.mpr hv
  have hu : ‖n‖=1 := by simp [n,norm_smul,hn.ne']
  have hscale (p : E) : Supports S (‖v‖⁻¹ • p) (atom p) := by
    refine ⟨(ho p).1,fun w hw => ?_⟩; simp only [real_inner_smul_left]; gcongr; exact (ho p).2 w hw
  have hmin : Supports S (-n) (atom (-v)) := by simpa only [n,smul_neg] using hscale (-v)
  obtain ⟨hb,hr⟩ := two_atom_inball ha hs hx hz (hd.trans hdiam) hu (hscale v) hmin
  let r := α*‖atom v-atom (-v)‖^2/8
  change α^3*D^4/128 ≤ r at hr
  have hr' := lt_of_lt_of_le (by positivity : 0<α^3*D^4/128) hr
  refine ⟨hr',by simpa only [add_comm] using hb,?_⟩
  change D/r ≤ _
  rw [div_le_div_iff₀ hr' (by positivity)]; nlinarith only [hr]

/-- Theorem `thm:upper`. Global Lipschitz gradient and strong convexity are the analytic
inputs; no algorithmic certificate, optimizer, inball, nonzero gradient, or cost bound is
assumed. Comparisons with every feasible point include the optimum. Bounds count both
setup and possible early returns, in arbitrary real Hilbert spaces with compact feasible set. -/
theorem upper_bound [CompleteSpace E] {S : Set E} (f : E → ℝ) (g atom : E → E)
    {L μ α D ε : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hD : 0<D) (hε : 0<ε)
    (hg : ∀ x, HasGradientAt f (g x) x) (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖)
    (hlower : ∀ x z, model f g μ x z ≤ f z) (hK : IsCompact S) (hc : Convex ℝ S)
    (hs : Curved S α) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom) (xin : E) (hx : xin ∈ S) :
    let κ := L/μ; let out := slidingSolve atom g xin L μ α D ε
    out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z+ε) ∧
      (out.atoms:ℝ)+out.grads ≤ 5+2080*(1+128/(α*D)^3)*κ*fourth (κ*L/(α^2*ε)) ∧
      (out.grads:ℝ) ≤ 3+2*κ*Real.log (2+L*D^2/ε) := by
  classical
  let κ := L/μ; let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  let M := 2080*(1+128/(α*D)^3)*κ*fourth (κ*L/(α^2*ε))
  let P := 2*κ*Real.log (2+L*D^2/ε)
  have hLp := hμ.trans_le hL; have hκ : 0<κ := div_pos hLp hμ
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η];linarith only [(div_le_one hLp).2 hL]
  have hH : 0<H := by dsimp [H];positivity
  have hM : 0 ≤ M := mul_nonneg (by positivity) (fourth_nonneg _)
  have hP : 0 ≤ P := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0 ≤ L*D^2/ε by positivity]))
  have hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v := fun _ _ _ _ => hlower _ _
  have hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v := fun _ _ _ _ => smooth_model f g hg hLip _ _
  have early {x : E} (hm : x∈S) (hz : g x=0) (v : E) (hv : v∈S) : f x ≤ f v+ε :=
    (stationary_le hμ hl hm hz hv).trans (le_add_of_nonneg_right hε.le)
  by_cases hz : g xin=0
  · simp only [slidingSolve,ite_eq_left hz,Nat.cast_zero,Nat.cast_one,zero_add]
    change xin∈S ∧ _ ∧ (1:ℝ) ≤ 5+M ∧ 1 ≤ 3+P
    exact ⟨hx,early hx hz,by linarith only [hM],by linarith only [hP]⟩
  let a := atom (-g xin); let b := atom (g xin); let c := (1/2:ℝ) • a+(1/2:ℝ) • b
  let r := α*‖b-a‖^2/8
  obtain ⟨hr,hb,hχ⟩ := init_inball hK ha hs ho hdiam hD hz
  change 0<r at hr; change Metric.closedBall c r ⊆ S at hb; change D/r ≤ _ at hχ
  have hcc := hb (Metric.mem_closedBall_self hr.le)
  by_cases hz' : g c=0
  · have hey : slidingSolve atom g xin L μ α D ε=⟨c,2,2,true⟩ := by
      unfold slidingSolve; simp only [ite_eq_right hz]; change (if g c=0 then _ else _)=_; rw [ite_eq_left hz']
    rw [hey]
    change c∈S ∧ _ ∧ (2:ℝ)+2 ≤ 5+M ∧ 2 ≤ 3+P
    exact ⟨hcc,early hcc hz',by linarith only [hM],by linarith only [hP]⟩
  let x₀ := segProj (c-L⁻¹ • g c) c (atom (-g c)); let K := outerLength H τ ε
  let st := slidingRun atom g c x₀ r L η α D K
  have hey : slidingSolve atom g xin L μ α D ε=st := by
    unfold slidingSolve; simp only [ite_eq_right hz]; change (if g c=0 then _ else st)=st; rw [ite_eq_right hz']
  rw [hey]; change st.point∈S ∧ _ ∧ (st.atoms:ℝ)+st.grads ≤ 5+M ∧ (st.grads:ℝ) ≤ 3+P
  obtain ⟨h₀,hinit⟩ := init_shortstep hμ hLp hc hK hdiam ho hl hu c hcc
  obtain ⟨hfin,_,hgap,hgrad,hwork⟩ := sliding_run_bound atom g f hμ hL ha hD hr hc hK hs hdiam ho hl hu c x₀ hb h₀ hinit K
  have hstop : H*τ^K ≤ ε := (outer_length_spec hH (by dsimp [τ];linarith : τ<1) hε).1
  refine ⟨hfin,fun v hv => (hgap v hv).trans (add_le_add (le_refl (f v)) hstop),?_,?_⟩
  · have hDR := hdiam ▸ diam_curvature hK hs ha ⟨xin,hx⟩
    have hw := total_outer_work hμ hL ha hD hDR hr hε
    have hsum := hwork.trans (add_le_add (le_refl (5:ℝ)) hw)
    apply hsum.trans
    dsimp [M]; gcongr; exact fourth_nonneg _
  · have h₁ := outer_grad_work hH hη hη' hε
    have hpow : η⁻¹=2*κ := by dsimp [η,κ];field_simp
    rw [hpow,show 2*H=L*D^2 by dsimp [H];ring] at h₁
    change (K:ℝ) ≤ 1+P at h₁
    have hh : (st.grads:ℝ) ≤ 2+(K:ℝ) := by exact_mod_cast hgrad
    linarith only [hh,h₁]
end Lemmata.LinearOracleStronglyConvex.Proof
