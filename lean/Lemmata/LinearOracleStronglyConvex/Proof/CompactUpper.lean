module

public import Lemmata.LinearOracleStronglyConvex.Proof.CertifiedProjection
public import Lemmata.LinearOracleStronglyConvex.Proof.UpperTheorem
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma nearer_spec {S : Set E} (y : E) {x z : E} (hx : x∈S) (hz : z∈S) :
    let x' := if qval y z < qval y x then z else x
    x'∈S ∧ qval y x' ≤ qval y z ∧ qval y x' ≤ qval y x := by
  split_ifs with h
  · exact ⟨hz,le_rfl,h.le⟩
  · exact ⟨hx,le_of_not_gt h,le_rfl⟩

lemma compact_run_bound {S : Set E} (atom g : E → E) (f : E → ℝ) {μ L D r α : ℝ}
    (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hD : 0<D) (hr : 0<r)
    (hc : Convex ℝ S) (hK : IsCompact S) (hs : Curved S α) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom)
    (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v) (hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v)
    (c start : E) (hb : Metric.closedBall c r ⊆ S) (h₀ : start∈S)
    (hinit : ∀ v∈S, f start ≤ f v+L*D^2/2) (k : ℕ) :
    let η := μ/L/2; let H := L*D^2/2; let st := compactRun atom g c start L η α D k
    st.point∈S ∧ (st.halted=true → g st.point=0) ∧
    (∀ v∈S, f st.point ≤ f v+H*(1-η)^k) ∧ st.grads ≤ 1+k ∧
    (st.atoms:ℝ)+st.grads ≤ 3+∑ j ∈ Finset.range k, (2+256*(1+D/r)*Real.sqrt (α⁻¹/outerTol D η j)) := by
  classical
  let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  let C := fun j => 2+256*(1+D/r)*Real.sqrt (α⁻¹/outerTol D η j)
  have hLp := hμ.trans_le hL
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η]; linarith only [(div_le_one hLp).2 hL]
  have hτ : 0<τ := by dsimp [τ];linarith
  have hH : 0<H := by dsimp [H];positivity
  induction k with
  | zero => simpa [compactRun] using And.intro h₀ (And.intro hinit (by norm_num : (2:ℝ)+1 ≤ 3))
  | succ k ih =>
    let st := compactRun atom g c start L η α D k; let next := compactStep atom g c L η α D k st
    change st.point∈S ∧ (st.halted=true → g st.point=0) ∧ (∀ v∈S, f st.point ≤ f v+H*τ^k) ∧
      st.grads ≤ 1+k ∧ (st.atoms:ℝ)+st.grads ≤ 3+∑ j ∈ Finset.range k, C j at ih
    obtain ⟨hm,hhalt,hgap,hgrad,hwork⟩ := ih
    change next.point∈S ∧ (next.halted=true → g next.point=0) ∧ (∀ v∈S, f next.point ≤ f v+H*τ^(k+1)) ∧
      next.grads ≤ 1+(k+1) ∧ (next.atoms:ℝ)+next.grads ≤ 3+∑ j ∈ Finset.range (k+1), C j
    rw [Finset.sum_range_succ]
    have add0 : 2 ≤ C k := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
    have early (hz : g st.point=0) (v : E) (hv : v∈S) : f st.point ≤ f v+H*τ^(k+1) :=
      (stationary_le hμ hl hm hz hv).trans (le_add_of_nonneg_right (by positivity))
    by_cases halted : st.halted=true
    · have he : next=st := by simp [next,compactStep,halted]
      rw [he]; exact ⟨hm,hhalt,early (hhalt halted),by omega,by linarith only [hwork,add0]⟩
    by_cases hz : g st.point=0
    · simp only [next,compactStep,ite_eq_right halted,ite_eq_left hz,Nat.cast_add,Nat.cast_one]
      exact ⟨hm,fun _ => hz,early hz,by omega,by linarith only [hwork,add0]⟩
    let x := st.point; let y := x-L⁻¹ • g x; let e := outerTol D η k
    let out := certSolve atom y c D α e; let z := if qval y out.1 < qval y x then out.1 else x
    obtain ⟨he,heD,heSq⟩ := outer_tol_spec hD hη hη' k
    obtain ⟨hout,hacc,hcnt⟩ := certified_projection_bound hK hc ha hs ho y c hr hb hdiam he heD
    obtain ⟨hzm,hq,_⟩ := nearer_spec y hm hout
    have hnext : next=⟨z,st.atoms+out.2,st.grads+1,false⟩ := by simp [next,compactStep,halted,hz,x,y,z,out,e]
    rw [hnext]; simp only [Nat.cast_add,Nat.cast_one,Bool.false_eq_true,false_implies,true_and]
    refine ⟨hzm,fun v hv => ?_,by omega,?_⟩
    · obtain ⟨t,ht,hmodel⟩ := model_contract hμ hL hc hl hm hv
      have hqp := hq.trans (hacc t ht)
      have hmod : model f g L x z ≤ model f g L x t+L*e^2/2 := by
        rw [model_shift f g hLp x z, model_shift f g hLp x t]; change qval y z ≤ qval y t+e^2/2 at hqp
        nlinarith only [mul_le_mul_of_nonneg_left hqp hLp.le]
      have hmul : 0≤1-μ/L := sub_nonneg.mpr ((div_le_one hLp).2 hL)
      have heq : L*e^2/2=H*η*τ^k := by change L*(outerTol D η k)^2/2=_;rw [heSq];dsimp [H,τ];ring
      have hrec := mul_le_mul_of_nonneg_left (hgap v hv) hmul
      change model f g L x t ≤ _ at hmodel
      change z∈S at hzm; have hu' := hu x hm z hzm
      change f z ≤ f v+H*τ^(k+1)
      rw [pow_succ]; dsimp only [η,τ] at hrec heq ⊢; dsimp only [x] at hmod hu' hmodel
      nlinarith only [hu',hmod,hmodel,hrec,heq]
    · change (out.2:ℝ) ≤ _ at hcnt; dsimp only [C] at *; linarith only [hwork,hcnt]

/-- Compact variant of Theorem 2.2: two shared setup atoms, one setup gradient,
no separately purchased short step per outer iteration, no input radius, and all
successful and failed certificate probes included in the oracle budget. -/
theorem compact_upper_bound [CompleteSpace E] {S : Set E} (f : E → ℝ) (g atom : E → E)
    {L μ α D ε : ℝ} (hμ : 0<μ) (hL : μ≤L) (ha : 0<α) (hD : 0<D) (hε : 0<ε)
    (hg : ∀ x, HasGradientAt f (g x) x) (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖)
    (hlower : ∀ x z, model f g μ x z ≤ f z) (hK : IsCompact S) (hc : Convex ℝ S)
    (hs : Curved S α) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom) (xin : E) (hx : xin∈S) :
    let κ := L/μ; let out := compactSolve atom g xin L μ α D ε
    out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z+ε) ∧
      (out.atoms:ℝ)+out.grads ≤ 3+2080*(1+128/(α*D)^3)*κ*fourth (κ*L/(α^2*ε)) ∧
      (out.grads:ℝ) ≤ 2+2*κ*Real.log (2+L*D^2/ε) := by
  classical
  let κ := L/μ; let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  let M := 2080*(1+128/(α*D)^3)*κ*fourth (κ*L/(α^2*ε)); let P := 2*κ*Real.log (2+L*D^2/ε)
  have hLp := hμ.trans_le hL; have hκ : 0<κ := div_pos hLp hμ
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η]; linarith only [(div_le_one hLp).2 hL]
  have hH : 0<H := by dsimp [H];positivity
  have hM : 0≤M := mul_nonneg (by positivity) (fourth_nonneg _)
  have hP : 0≤P := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0≤L*D^2/ε by positivity]))
  have hl : ∀ x∈S, ∀ v∈S, model f g μ x v ≤ f v := fun _ _ _ _ => hlower _ _
  have hu : ∀ x∈S, ∀ v∈S, f v ≤ model f g L x v := fun _ _ _ _ => smooth_model f g hg hLip _ _
  by_cases hz : g xin=0
  · simp only [compactSolve,ite_eq_left hz,Nat.cast_zero,Nat.cast_one,zero_add]
    change xin∈S ∧ _ ∧ (1:ℝ) ≤ 3+M ∧ 1 ≤ 2+P
    exact ⟨hx,fun v hv => (stationary_le hμ hl hx hz hv).trans (le_add_of_nonneg_right hε.le),by linarith only [hM],by linarith only [hP]⟩
  let a := atom (-g xin); let b := atom (g xin); let c := (1/2:ℝ) • a+(1/2:ℝ) • b
  let r := α*‖b-a‖^2/8
  obtain ⟨hr,hb,hχ⟩ := init_inball hK ha hs ho hdiam hD hz
  change 0<r at hr; change Metric.closedBall c r⊆S at hb; change D/r ≤ 128/(α*D)^3 at hχ
  let x₀ := segProj (xin-L⁻¹ • g xin) xin a; let K := outerLength H τ ε
  let st := compactRun atom g c x₀ L η α D K
  have hey : compactSolve atom g xin L μ α D ε=st := by unfold compactSolve;simp only [ite_eq_right hz];rfl
  rw [hey]; change st.point∈S ∧ _ ∧ (st.atoms:ℝ)+st.grads ≤ 3+M ∧ (st.grads:ℝ) ≤ 2+P
  obtain ⟨h₀,hinit⟩ := init_shortstep hμ hLp hc hK hdiam ho hl hu xin hx
  obtain ⟨hfin,_,hgap,hgrad,hwork⟩ := compact_run_bound atom g f hμ hL ha hD hr hc hK hs hdiam ho hl hu c x₀ hb h₀ hinit K
  have hstop : H*τ^K ≤ ε := (outer_length_spec hH (by dsimp [τ];linarith : τ<1) hε).1
  refine ⟨hfin,fun v hv => (hgap v hv).trans (add_le_add (le_refl (f v)) hstop),?_,?_⟩
  · have hDR := hdiam ▸ diam_curvature hK hs ha ⟨xin,hx⟩
    have hw := total_outer_work hμ hL ha hD hDR hr hε
    exact (hwork.trans (add_le_add (le_refl (3:ℝ)) hw)).trans (by dsimp [M];gcongr;exact fourth_nonneg _)
  · have h₁ := outer_grad_work hH hη hη' hε
    have hpow : η⁻¹=2*κ := by dsimp [η,κ];field_simp
    rw [hpow,show 2*H=L*D^2 by dsimp [H];ring] at h₁
    change (K:ℝ) ≤ 1+P at h₁
    have hh : (st.grads:ℝ) ≤ 1+(K:ℝ) := by exact_mod_cast hgrad
    linarith only [hh,h₁]
end Lemmata.LinearOracleStronglyConvex.Proof
