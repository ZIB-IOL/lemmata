module

public import Lemmata.LinearOracleStronglyConvex.Proof.InnerSolver
public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.SmoothModel
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma model_shift (f : E → ℝ) (g : E → E) {L : ℝ} (hL : 0<L) (x v : E) :
    model f g L x v = f x+L*qval (x-L⁻¹ • g x) v-L/2*‖L⁻¹ • g x‖^2 := by
  unfold model qval; rw [show v-(x-L⁻¹ • g x)=(v-x)+L⁻¹ • g x by abel,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm (g x) (v-x)]
  field_simp; ring

lemma stationary_le {S : Set E} {f : E → ℝ} {g : E → E} {μ : ℝ} (hμ : 0<μ)
    (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v) {x v : E} (hx : x ∈ S) (hg : g x=0) (hv : v ∈ S) : f x ≤ f v := by
  have he := hl x hx v hv; simp [model,hg] at he
  nlinarith only [he,mul_nonneg hμ.le (sq_nonneg ‖v-x‖)]

lemma model_contract {S : Set E} {f : E → ℝ} {g : E → E} {μ L : ℝ} (hμ : 0<μ) (hL : μ ≤ L)
    (hc : Convex ℝ S) (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v)
    {x v : E} (hx : x ∈ S) (hv : v ∈ S) :
    ∃ z ∈ S, model f g L x z ≤ (1-μ/L)*f x + μ/L*f v := by
  let θ := μ/L; have hLp := hμ.trans_le hL; have hθ : 0 ≤ θ := div_nonneg hμ.le hLp.le
  let z := (1-θ) • x+θ • v
  have hθ' : θ ≤ 1 := (div_le_one hLp).2 hL
  refine ⟨z,hc hx hv (sub_nonneg.mpr hθ') hθ (by ring),?_⟩
  have he : L*θ=μ := by dsimp [θ];field_simp
  have hd : z-x=θ • (v-x) := by dsimp [z];module
  have h := hl x hx v hv; unfold model at h ⊢
  rw [hd,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ,mul_pow]
  change _ ≤ (1-θ)*f x+θ*f v
  nlinarith only [mul_le_mul_of_nonneg_left h hθ,congrArg (fun a : ℝ => a*θ*‖v-x‖^2) he]

lemma init_shortstep {S : Set E} {f : E → ℝ} {g atom : E → E} {μ L D : ℝ} (hμ : 0<μ)
    (hLp : 0<L) (hc : Convex ℝ S) (hK : IsCompact S) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom)
    (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v) (hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v)
    (c : E) (hc' : c ∈ S) :
    let x := segProj (c-L⁻¹ • g c) c (atom (-g c))
    x ∈ S ∧ ∀ v ∈ S, f x ≤ f v+L*D^2/2 := by
  let s := atom (-g c); let x := segProj (c-L⁻¹ • g c) c s
  have hsm : s ∈ S := (ho _).1
  have hxm : x ∈ S := seg_mem hc _ hc' hsm
  refine ⟨hxm,fun v hv => ?_⟩
  have hcomp : model f g L c x ≤ model f g L c s := by
    rw [model_shift f g hLp c x,model_shift f g hLp c s]; gcongr; exact seg_right ..
  have hlv := hl c hc' v hv; have huv := hu c hc' x hxm
  have hs := (ho (-g c)).2 v hv; simp only [inner_neg_left] at hs
  have hdist : ‖s-c‖ ≤ D := by simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hsm hc'
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hdist)).2 hdist
  change f x ≤ _; unfold model at *; simp only [inner_sub_right] at *; dsimp only [s] at *
  nlinarith only [hlv,huv,hcomp,hs,mul_le_mul_of_nonneg_left hsq hLp.le,mul_nonneg hμ.le (sq_nonneg ‖v-c‖)]

lemma outer_tol_spec {D η : ℝ} (hD : 0<D) (hp : 0<η) (hη : η ≤ 1/2) (k : ℕ) :
    0 < outerTol D η k ∧ outerTol D η k ≤ D ∧ (outerTol D η k)^2 = D^2*η*(1-η)^k := by
  have hτ : 0 < 1-η := by linarith
  have hτ' : 1-η ≤ 1 := by linarith
  have he := Real.sq_sqrt (mul_nonneg hp.le (pow_nonneg hτ.le k))
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) hτ.le hτ') hp.le
  unfold outerTol
  refine ⟨by positivity,mul_le_of_le_one_right hD.le ?_,by rw [mul_pow,he];ring⟩
  nlinarith only [he,hh,hη]

/-- The full sequence after the two-atom initialization, including every zero-gradient return.
The counter inequality is in *total calls*, with a separate exact upper count for gradients. -/
theorem sliding_run_bound {S : Set E} (atom g : E → E) (f : E → ℝ) {μ L D r α : ℝ}
    (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hD : 0<D) (hr : 0<r)
    (hc : Convex ℝ S) (hK : IsCompact S) (hS : Curved S α) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom)
    (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v) (hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v)
    (c start : E) (hb : Metric.closedBall c r ⊆ S) (h₀ : start ∈ S)
    (hinit : ∀ v ∈ S, f start ≤ f v+L*D^2/2) (k : ℕ) :
    let η := μ/L/2; let H := L*D^2/2; let st := slidingRun atom g c start r L η α D k
    st.point ∈ S ∧ (st.halted=true → g st.point=0) ∧
    (∀ v ∈ S, f st.point ≤ f v+H*(1-η)^k) ∧ st.grads ≤ 2+k ∧
    (st.atoms:ℝ)+st.grads ≤ 5+∑ j ∈ Finset.range k, (2+256*(1+D/r)*Real.sqrt (α⁻¹/outerTol D η j)) := by
  classical
  let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  let C := fun j => 2+256*(1+D/r)*Real.sqrt (α⁻¹/outerTol D η j)
  have hLp := hμ.trans_le hL
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η]; linarith only [(div_le_one hLp).2 hL]
  have hτ : 0<τ := by dsimp [τ];linarith
  have hH : 0<H := by dsimp [H];positivity
  induction k with
  | zero => simpa [slidingRun] using And.intro h₀ (And.intro hinit (by norm_num : (3:ℝ)+2 ≤ 5))
  | succ k ih =>
    let st := slidingRun atom g c start r L η α D k
    let next := slidingStep atom g c r L η α D k st
    change st.point∈S ∧ (st.halted=true → g st.point=0) ∧ (∀ v ∈ S, f st.point ≤ f v+H*τ^k) ∧
      st.grads ≤ 2+k ∧ (st.atoms:ℝ)+st.grads ≤ 5+∑ j ∈ Finset.range k, C j at ih
    obtain ⟨hmem,hhalt,hgap,hgrad,hwork⟩ := ih
    change next.point∈S ∧ (next.halted=true → g next.point=0) ∧ (∀ v ∈ S, f next.point ≤ f v+H*τ^(k+1)) ∧
      next.grads ≤ 2+(k+1) ∧ (next.atoms:ℝ)+next.grads ≤ 5+∑ j ∈ Finset.range (k+1), C j
    rw [Finset.sum_range_succ]
    have add0 : 2 ≤ C k := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
    have hearly (hz : g st.point=0) (v : E) (hv : v∈S) : f st.point ≤ f v+H*τ^(k+1) :=
      (stationary_le hμ hl hmem hz hv).trans (le_add_of_nonneg_right (by positivity))
    by_cases halted : st.halted=true
    · have he : next=st := by simp [next,slidingStep,halted]
      rw [he]; exact ⟨hmem,hhalt,hearly (hhalt halted),by omega,by linarith only [hwork,add0]⟩
    by_cases hz : g st.point=0
    · simp only [next,slidingStep,ite_eq_right halted,ite_eq_left hz,Nat.cast_add,Nat.cast_one]
      exact ⟨hmem,fun _ => hz,hearly hz,by omega,by linarith only [hwork,add0]⟩
    let x := st.point; let y := x-L⁻¹ • g x
    let xt := segProj y x (atom (-g x)); let e := outerTol D η k
    let out := innerSolve atom y c xt r D α e; let z := segProj y xt out.1
    obtain ⟨he₀,heD,heSq⟩ := outer_tol_spec hD hη hη' k
    have hxt : xt∈S := seg_mem hc y hmem (ho _).1
    obtain ⟨hout,hs',hcnt⟩ := inner_solver_bound hK hc ha hS ho y c xt hxt hr hb hdiam he₀ heD
    have hzmem := seg_mem hc y hxt hout
    have hnext : next=⟨z,st.atoms+1+out.2,st.grads+1,false⟩ := by simp [next,slidingStep,halted,hz,x,y,xt,e,out,z]
    rw [hnext]; simp only [Nat.cast_add,Nat.cast_one,Bool.false_eq_true, false_implies,true_and]
    refine ⟨hzmem,fun v hv => ?_,by omega,?_⟩
    · obtain ⟨t,ht,hmodel⟩ := model_contract hμ hL hc hl hmem hv
      have hqp := (seg_right y xt out.1).trans (hs' t ht)
      have hm : model f g L x z ≤ model f g L x t+L*e^2/2 := by
        rw [model_shift f g hLp x z,model_shift f g hLp x t]
        change qval y z ≤ qval y t+e^2/2 at hqp
        nlinarith only [mul_le_mul_of_nonneg_left hqp hLp.le]
      have hmul : 0 ≤ 1-μ/L := sub_nonneg.mpr ((div_le_one hLp).2 hL)
      have heq : L*e^2/2 = H*η*τ^k := by change L*(outerTol D η k)^2/2=_;rw [heSq]; dsimp [H,τ];ring
      change f z ≤ f v+H*τ^(k+1)
      have hrec := mul_le_mul_of_nonneg_left (hgap v hv) hmul
      change model f g L x t ≤ _ at hmodel
      have hu' := hu x hmem z hzmem
      rw [pow_succ]; dsimp only [η,τ] at hrec heq ⊢; dsimp only [x] at hm hu' hmodel
      nlinarith only [hu',hm,hmodel,hrec,heq]
    · change (out.2:ℝ) ≤ _ at hcnt
      dsimp only [C] at *; linarith only [hwork,hcnt]
end Lemmata.LinearOracleStronglyConvex.Proof
