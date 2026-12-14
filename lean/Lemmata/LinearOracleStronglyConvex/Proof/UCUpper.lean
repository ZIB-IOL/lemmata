module

public import Lemmata.LinearOracleStronglyConvex.Proof.UCGeometry
public import Lemmata.LinearOracleStronglyConvex.Proof.UCInner
public import Lemmata.LinearOracleStronglyConvex.Proof.UpperTheorem
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! **The upper bound for `(α, q)`-uniformly convex sets.** Algorithm 2 with the stage constants
of `UCInner` is an approximate projection with work `ucInnerK · (D/e)^{2(q-1)/(q+2)}`
(`uc_inner_solver_bound`); the outer loop is the projected gradient loop of `thm:upper`, written
for an arbitrary inner routine (`slidingRunG`, `sliding_run_boundG`); `ucSlidingSolve` is the
whole method and `uc_upper_bound` its guarantee. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open Lemmata.FrankWolfe (IsUniformlyConvexSet)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual of the projection onto an `(α, q)`-uniformly convex set satisfies the inexact model
with the stage constants `ucB`, `ucDelta` on every halfspace `Q_h`. -/
theorem uc_dual_model {S : Set E} {atom : E → E} {α q : ℝ} (ha : 0 < α) (hq : 2 ≤ q)
    (hS : IsUniformlyConvexSet S α q) (ho : SupportOracle S atom) (y u : E) (hu : ‖u‖ = 1)
    {h : ℝ} (hh : 0 < h) : DualModel atom y u h (ucB q α h) (ucDelta q α h) := by
  intro p hp t
  have := uc_half_dual_upper ha hq hh (ucRho_pos (q := q) ha hh) hS ho hu y p t hp
  simpa only [ucB, ucDelta] using this

/-- `prop:model` for `(α, q)`-uniformly convex sets: Algorithm 2 with the stage constants `ucB`
returns a feasible point with projection error at most `e²/2` after at most
`ucInnerK · (D/e)^{2(q-1)/(q+2)}` linear minimizations. -/
theorem uc_inner_solver_bound {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    {α q D r e : ℝ} (ha : 0 < α) (hq : 2 ≤ q) (hS : IsUniformlyConvexSet S α q)
    (ho : SupportOracle S atom) (y c x : E) (hx : x ∈ S) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S = D) (he : 0 < e) (heD : e ≤ D) :
    let out := innerSolveG atom y c x r D e (ucB q α)
    out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v + e^2/2) ∧
      (out.2 : ℝ) ≤ ucInnerK q α D (D/r) * (D/e)^(ucBeta2 q) := by
  have hD := he.trans_le heD
  have hcc : c ∈ S := hball (Metric.mem_closedBall_self hr.le)
  obtain ⟨x₁, hx₁, z₁, hz₁, hxz⟩ := diameter_pair hK ⟨c, hcc⟩
  have hne : x₁ - z₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero, hdiam] at hxz; linarith
  have hunit : ‖‖x₁ - z₁‖⁻¹ • (x₁ - z₁)‖ = 1 := by
    simp [norm_smul, norm_ne_zero_iff.2 hne]
  have hχ : 2 ≤ D/r := (le_div_iff₀ hr).2 ((inball_diam hK hr hunit hball).trans_eq hdiam)
  have huniq : ∀ p x, p ≠ 0 → Supports S p x → x = atom p :=
    fun p x hp hx => uc_support_unique ha (by linarith) hS hp hx (ho p)
  have herr : ∀ j : ℕ, (ucLength (ucB q α (height D j)):ℝ) * ucDelta q α (height D j) ≤
      (D/r*height D j)^2/8 := by
    intro j
    have hh := height_pos hD j
    have h1 := uc_stage_error (q := q) ha hq hh
    have h2 : (height D j)^2/2 ≤ (D/r*height D j)^2/8 := by
      have : (2*height D j)^2 ≤ (D/r*height D j)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hχ hh.le) 2
      nlinarith
    linarith
  obtain ⟨hm, hacc, hcnt⟩ := innerSolveG_bound hK hc huniq ho (ucB q α) (ucDelta q α)
    (fun j => ucB_pos ha (height_pos hD j)) (fun j => ucDelta_nonneg ha (height_pos hD j))
    (fun y u hu j => uc_dual_model ha hq hS ho y u hu (height_pos hD j)) herr y c x hx hr hball hdiam he heD
  exact ⟨hm, hacc, hcnt.trans (uc_inner_cost ha hq hD he heD hχ)⟩



/-- `sliding_run_bound` for an arbitrary inner routine with a feasibility, accuracy and cost
guarantee. -/
theorem sliding_run_boundG {S : Set E} (atom g : E → E) (f : E → ℝ) (inner : E → E → ℝ → E × ℕ)
    (cost : ℝ → ℝ) {μ L D : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (hD : 0<D)
    (hc : Convex ℝ S) (ho : SupportOracle S atom)
    (hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v) (hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v)
    (hinner : ∀ y xt, xt ∈ S → ∀ e, 0 < e → e ≤ D → (inner y xt e).1 ∈ S ∧
      (∀ v ∈ S, qval y (inner y xt e).1 ≤ qval y v + e^2/2) ∧ ((inner y xt e).2 : ℝ) ≤ cost e)
    (hcost : ∀ e, 0 < e → e ≤ D → 0 ≤ cost e)
    (start : E) (h₀ : start ∈ S) (hinit : ∀ v ∈ S, f start ≤ f v+L*D^2/2) (k : ℕ) :
    let η := μ/L/2; let H := L*D^2/2; let st := slidingRunG atom g inner start L η D k
    st.point ∈ S ∧ (st.halted=true → g st.point=0) ∧
    (∀ v ∈ S, f st.point ≤ f v+H*(1-η)^k) ∧ st.grads ≤ 2+k ∧
    (st.atoms:ℝ)+st.grads ≤ 5+∑ j ∈ Finset.range k, (2+cost (outerTol D η j)) := by
  classical
  let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  let C := fun j => 2+cost (outerTol D η j)
  have hLp := hμ.trans_le hL
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η]; linarith only [(div_le_one hLp).2 hL]
  have hτ : 0<τ := by dsimp [τ];linarith
  have hH : 0<H := by dsimp [H];positivity
  induction k with
  | zero => simpa [slidingRunG] using And.intro h₀ (And.intro hinit (by norm_num : (3:ℝ)+2 ≤ 5))
  | succ k ih =>
    let st := slidingRunG atom g inner start L η D k
    let next := slidingStepG atom g inner L η D k st
    change st.point∈S ∧ (st.halted=true → g st.point=0) ∧ (∀ v ∈ S, f st.point ≤ f v+H*τ^k) ∧
      st.grads ≤ 2+k ∧ (st.atoms:ℝ)+st.grads ≤ 5+∑ j ∈ Finset.range k, C j at ih
    obtain ⟨hmem,hhalt,hgap,hgrad,hwork⟩ := ih
    change next.point∈S ∧ (next.halted=true → g next.point=0) ∧ (∀ v ∈ S, f next.point ≤ f v+H*τ^(k+1)) ∧
      next.grads ≤ 2+(k+1) ∧ (next.atoms:ℝ)+next.grads ≤ 5+∑ j ∈ Finset.range (k+1), C j
    rw [Finset.sum_range_succ]
    obtain ⟨he₀,heD,heSq⟩ := outer_tol_spec hD hη hη' k
    have add0 : 2 ≤ C k := by dsimp [C]; linarith [hcost (outerTol D η k) he₀ heD]
    have hearly (hz : g st.point=0) (v : E) (hv : v∈S) : f st.point ≤ f v+H*τ^(k+1) :=
      (stationary_le hμ hl hmem hz hv).trans (le_add_of_nonneg_right (by positivity))
    by_cases halted : st.halted=true
    · have he : next=st := by simp [next,slidingStepG,halted]
      rw [he]; exact ⟨hmem,hhalt,hearly (hhalt halted),by omega,by linarith only [hwork,add0]⟩
    by_cases hz : g st.point=0
    · simp only [next,slidingStepG,ite_eq_right halted,ite_eq_left hz,Nat.cast_add,Nat.cast_one]
      exact ⟨hmem,fun _ => hz,hearly hz,by omega,by linarith only [hwork,add0]⟩
    let x := st.point; let y := x-L⁻¹ • g x
    let xt := segProj y x (atom (-g x)); let e := outerTol D η k
    let out := inner y xt e; let z := segProj y xt out.1
    have hxt : xt∈S := seg_mem hc y hmem (ho _).1
    obtain ⟨hout,hs',hcnt⟩ := hinner y xt hxt e he₀ heD
    have hzmem := seg_mem hc y hxt hout
    have hnext : next=⟨z,st.atoms+1+out.2,st.grads+1,false⟩ := by
      simp [next,slidingStepG,halted,hz,x,y,xt,e,out,z]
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




lemma ucInnerK_mono {q α D χ χ' : ℝ} (hq : 2 ≤ q) (hD : 0 < D) (hχ : 0 ≤ χ) (hχχ : χ ≤ χ') :
    ucInnerK q α D χ ≤ ucInnerK q α D χ' := by
  unfold ucInnerK
  have hβ := ucBeta2_pos hq
  have hr : 1 < (2:ℝ)^(ucBeta2 q) := Real.one_lt_rpow (by norm_num) hβ
  have h1 : 0 ≤ 33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-ucBeta2 q)) := by
    have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK1 q α^(q-2)))) (Real.rpow_nonneg hD.le (-ucBeta1 q))
    have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK2 q α^(q-2)))) (Real.rpow_nonneg hD.le (-ucBeta2 q))
    unfold ucC1 ucC2; positivity
  have h2 : 0 ≤ (2:ℝ)^(ucBeta2 q)/((2:ℝ)^(ucBeta2 q) - 1) := div_nonneg (by positivity) (by linarith)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1 h2)
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) hβ.le

/-- The outer sum `∑_k (D/e_k)^β ≤ (2/γ) κ (κ L D²/ε)^γ`, `γ = β/2 ≤ 1`, over the executed outer
iterations. -/
lemma uc_outer_sum {μ L D ε β : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (hD : 0<D) (hε : 0<ε)
    (hβ : 0 < β) (hβ2 : β ≤ 2) :
    let η := μ/L/2; let κ := L/μ; let K := outerLength (L*D^2/2) (1-η) ε
    (∑ j ∈ Finset.range K, (D/outerTol D η j)^β) ≤ (2/(β/2))*κ*(κ*(L*D^2/ε))^(β/2) := by
  intro η κ K
  set γ := β/2 with hγ
  set H := L*D^2/2
  have hLp := hμ.trans_le hL
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η]; linarith only [(div_le_one hLp).2 hL]
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by linarith
  have hH : 0 < H := by positivity
  have hκ : 0 < κ := div_pos hLp hμ
  have hτ : 0 < 1-η := by linarith
  set ρ := ((1-η)^γ)⁻¹
  have hpowγ : 0 < (1-η)^γ := Real.rpow_pos_of_pos hτ γ
  -- Bernoulli: (1-η)^γ ≤ 1 - γη
  have hbern : (1-η)^γ ≤ 1 - γ*η := by
    have := rpow_one_add_le_one_add_mul_self (s := -η) (by linarith) hγ0.le hγ1
    simpa [sub_eq_add_neg, mul_neg] using this
  have hρ1 : 1 < ρ := by
    have : (1-η)^γ < 1 := by nlinarith
    exact one_lt_inv_iff₀.2 ⟨hpowγ, this⟩
  -- the terms
  have hcomm (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : (x^j)^γ = (x^γ)^j := by
    rw [← Real.rpow_natCast x j, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]
  have hterm (j : ℕ) : (D/outerTol D η j)^β = (η⁻¹)^γ * ρ^j := by
    obtain ⟨he, _, heSq⟩ := outer_tol_spec hD hη hη' j
    have hsq : (D/outerTol D η j)^2 = η⁻¹ * ((1-η)^j)⁻¹ := by
      rw [div_pow, heSq]; field_simp
    rw [show β = 2*γ by rw [hγ]; ring, Real.rpow_mul (by positivity), Real.rpow_two, hsq,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity), hcomm _ hτ.le, inv_pow]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hfinal : (η⁻¹)^γ * (H/ε)^γ = (κ*(L*D^2/ε))^γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; dsimp [η, κ, H]; field_simp
  cases hK : K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    positivity
  | succ k =>
    have hkK : k < K := by rw [hK]; omega
    have hspec := (outer_length_spec hH (by linarith : 1-η < 1) hε).2 k hkK
    have hgeo := geom_le hρ1 k
    -- ρ^k ≤ (H/ε)^γ
    have hρk : ρ^k ≤ (H/ε)^γ := by
      have h1 : ε/H < (1-η)^k := by rw [div_lt_iff₀ hH]; linarith
      have h2 : (ε/H)^γ ≤ ((1-η)^k)^γ := Real.rpow_le_rpow (by positivity) h1.le hγ0.le
      have h3 : ρ^k = (((1-η)^k)^γ)⁻¹ := by
        simp only [ρ]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (1-η) k,
          ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le, mul_comm]
      rw [h3, show (H/ε)^γ = ((ε/H)^γ)⁻¹ by rw [← Real.inv_rpow (by positivity), inv_div]]
      exact inv_anti₀ (by positivity) h2
    -- ρ/(ρ-1) ≤ 1/(γη)
    have hfrac : ρ/(ρ-1) ≤ 1/(γ*η) := by
      have hρ' : ρ/(ρ-1) = 1/(1-(1-η)^γ) := by
        simp only [ρ]; field_simp
      rw [hρ']
      apply one_div_le_one_div_of_le (by positivity); linarith
    calc (η⁻¹)^γ * ∑ j ∈ Finset.range (k+1), ρ^j
        ≤ (η⁻¹)^γ * (ρ^k * (ρ/(ρ-1))) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ (η⁻¹)^γ * ((H/ε)^γ * (1/(γ*η))) := by
          gcongr
      _ = (1/γ)*η⁻¹ * ((η⁻¹)^γ * (H/ε)^γ) := by field_simp
      _ = (2/(β/2))*κ*(κ*(L*D^2/ε))^γ := by
          rw [hfinal]; dsimp [η, κ]; rw [hγ]; field_simp


lemma ucInnerK_nonneg {q α D χ : ℝ} (hq : 2 ≤ q) (hD : 0 < D) (hχ : 0 ≤ χ) : 0 ≤ ucInnerK q α D χ := by
  unfold ucInnerK
  have hβ := ucBeta2_pos hq
  have hr : 1 < (2:ℝ)^(ucBeta2 q) := Real.one_lt_rpow (by norm_num) hβ
  have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK1 q α^(q-2)))) (Real.rpow_nonneg hD.le (-ucBeta1 q))
  have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK2 q α^(q-2)))) (Real.rpow_nonneg hD.le (-ucBeta2 q))
  have h2 : 0 ≤ (2:ℝ)^(ucBeta2 q)/((2:ℝ)^(ucBeta2 q) - 1) := div_nonneg (by positivity) (by linarith)
  unfold ucC1 ucC2
  have := Real.rpow_nonneg (show (0:ℝ) ≤ 2*χ*(χ+2) by positivity) (ucBeta2 q)
  positivity

/-- **The upper bound for `(α, q)`-uniformly convex sets** (Algorithm 1 with the stage
constants `ucB`). With `γ = (q-1)/(q+2)` (`= 1/4` for `q = 2`), the output is feasible and
`ε`-accurate after at most `7 + 4κ log(2+LD²/ε) + C κ (κ L D²/ε)^γ` oracle calls, where `C`
depends only on `q`, `α` and `D` (through `αD^{q-1}`), and at most `3 + 2κ log(2+LD²/ε)` of
them are gradient evaluations. -/
theorem uc_upper_bound [CompleteSpace E] {S : Set E} (f : E → ℝ) (g atom : E → E)
    {L μ α q D ε : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hq : 2 ≤ q) (hD : 0<D) (hε : 0<ε)
    (hg : ∀ x, HasGradientAt f (g x) x) (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖)
    (hlower : ∀ x z, model f g μ x z ≤ f z) (hK : IsCompact S) (hc : Convex ℝ S)
    (hs : IsUniformlyConvexSet S α q) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom)
    (xin : E) (hx : xin ∈ S) :
    let κ := L/μ; let out := ucSlidingSolve atom g xin L μ α q D ε
    out.point ∈ S ∧ (∀ z ∈ S, f out.point ≤ f z+ε) ∧
      (out.atoms:ℝ)+out.grads ≤ 7 + 4*κ*Real.log (2+L*D^2/ε) +
        ucUpperK q α D * κ * (κ*(L*D^2/ε))^((q-1)/(q+2)) ∧
      (out.grads:ℝ) ≤ 3+2*κ*Real.log (2+L*D^2/ε) := by
  classical
  intro κ out
  let η := μ/L/2; let H := L*D^2/2; let τ := 1-η
  set γ := (q-1)/(q+2) with hγdef
  have hLp := hμ.trans_le hL; have hκ : 0<κ := div_pos hLp hμ
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1/2 := by dsimp [η];linarith only [(div_le_one hLp).2 hL]
  have hH : 0<H := by dsimp [H];positivity
  have hγ0 : 0 < γ := by rw [hγdef]; apply div_pos <;> linarith
  have hlog : 0 ≤ Real.log (2+L*D^2/ε) := Real.log_nonneg (by linarith [show 0 ≤ L*D^2/ε by positivity])
  have hχm : 0 ≤ ucChiMax q α D := by unfold ucChiMax; positivity
  have hUK : 0 ≤ ucUpperK q α D := by
    unfold ucUpperK; exact mul_nonneg (ucInnerK_nonneg hq hD hχm) (by positivity)
  have hmain0 : 0 ≤ ucUpperK q α D * κ * (κ*(L*D^2/ε))^γ := by
    have := Real.rpow_nonneg (show 0 ≤ κ*(L*D^2/ε) by positivity) γ; positivity
  have hl : ∀ x ∈ S, ∀ v ∈ S, model f g μ x v ≤ f v := fun _ _ _ _ => hlower _ _
  have hu : ∀ x ∈ S, ∀ v ∈ S, f v ≤ model f g L x v := fun _ _ _ _ => smooth_model f g hg hLip _ _
  have early {x : E} (hm : x∈S) (hz : g x=0) (v : E) (hv : v∈S) : f x ≤ f v+ε :=
    (stationary_le hμ hl hm hz hv).trans (le_add_of_nonneg_right hε.le)
  by_cases hz : g xin=0
  · have hey : out = ⟨xin,0,1,true⟩ := by
      simp only [out, ucSlidingSolve, ite_eq_left hz]
    rw [hey]
    refine ⟨hx, early hx hz, ?_, ?_⟩
    · simp only [Nat.cast_zero, Nat.cast_one, zero_add]; nlinarith
    · simp only [Nat.cast_one]; nlinarith
  let a := atom (-g xin); let b := atom (g xin); let c := (1/2:ℝ) • a+(1/2:ℝ) • b
  let r := α*‖b-a‖^q/4
  obtain ⟨hb, hrlow, _⟩ := uc_two_atom_inball ha (by linarith) hK hc hs ho (hdiam ▸ hD) hz
  rw [hdiam] at hrlow
  change Metric.closedBall c r ⊆ S at hb; change α*(α*D^q/2)^q/4 ≤ r at hrlow
  have hr0 : 0 < α*(α*D^q/2)^q/4 := by positivity
  have hr : 0 < r := hr0.trans_le hrlow
  have hχ : D/r ≤ ucChiMax q α D := by
    unfold ucChiMax
    rw [div_le_div_iff₀ hr (by positivity)]
    nlinarith [hrlow, hD]
  have hcc := hb (Metric.mem_closedBall_self hr.le)
  by_cases hz' : g c=0
  · have hey : out = ⟨c,2,2,true⟩ := by
      simp only [out, ucSlidingSolve, ite_eq_right hz]
      change (if g c=0 then _ else _)=_; rw [ite_eq_left hz']
    rw [hey]
    refine ⟨hcc, early hcc hz', ?_, ?_⟩
    · simp only [Nat.cast_ofNat]; nlinarith
    · simp only [Nat.cast_ofNat]; nlinarith
  let x₀ := segProj (c-L⁻¹ • g c) c (atom (-g c)); let Kn := outerLength H τ ε
  let inner := fun y xt e => innerSolveG atom y c xt r D e (ucB q α)
  let st := slidingRunG atom g inner x₀ L η D Kn
  have hey : out = st := by
    simp only [out, ucSlidingSolve, ite_eq_right hz]
    change (if g c=0 then _ else st)=st; rw [ite_eq_right hz']
  rw [hey]
  obtain ⟨h₀,hinit⟩ := init_shortstep hμ hLp hc hK hdiam ho hl hu c hcc
  let cost := fun e : ℝ => ucInnerK q α D (D/r) * (D/e)^(ucBeta2 q)
  have hinner : ∀ y xt, xt ∈ S → ∀ e, 0 < e → e ≤ D → (inner y xt e).1 ∈ S ∧
      (∀ v ∈ S, qval y (inner y xt e).1 ≤ qval y v + e^2/2) ∧ ((inner y xt e).2 : ℝ) ≤ cost e :=
    fun y xt hxt e he heD => uc_inner_solver_bound hK hc ha hq hs ho y c xt hxt hr hb hdiam he heD
  have hDr : 0 ≤ D/r := by positivity
  have hcost : ∀ e, 0 < e → e ≤ D → 0 ≤ cost e := fun e he _ =>
    mul_nonneg (ucInnerK_nonneg hq hD hDr) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨hfin,_,hgap,hgrad,hwork⟩ := sliding_run_boundG atom g f inner cost hμ hL hD hc ho hl hu
    hinner hcost x₀ h₀ hinit Kn
  have hstop : H*τ^Kn ≤ ε := (outer_length_spec hH (by dsimp [τ];linarith : τ<1) hε).1
  have hKn := outer_grad_work hH hη hη' hε
  have hpow : η⁻¹=2*κ := by dsimp [η,κ];field_simp
  rw [hpow,show 2*H=L*D^2 by dsimp [H];ring] at hKn
  change (Kn:ℝ) ≤ 1+2*κ*Real.log (2+L*D^2/ε) at hKn
  refine ⟨hfin,fun v hv => (hgap v hv).trans (add_le_add (le_refl (f v)) hstop),?_,?_⟩
  · have hβ := ucBeta2_pos hq
    have hβ2 : ucBeta2 q ≤ 2 := by
      unfold ucBeta2; rw [div_le_iff₀ (by linarith)]; linarith
    have hsum := uc_outer_sum hμ hL hD hε hβ hβ2
    change (∑ j ∈ Finset.range Kn, (D/outerTol D η j)^(ucBeta2 q)) ≤ _ at hsum
    have hγ2 : ucBeta2 q / 2 = γ := by rw [hγdef]; unfold ucBeta2; ring
    rw [hγ2] at hsum
    have hsplit : (∑ j ∈ Finset.range Kn, (2 + cost (outerTol D η j))) =
        2*Kn + ucInnerK q α D (D/r) * ∑ j ∈ Finset.range Kn, (D/outerTol D η j)^(ucBeta2 q) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [cost, mul_comm]
    rw [hsplit] at hwork
    have hmono := ucInnerK_mono (α := α) hq hD hDr hχ
    have hS0 : 0 ≤ ∑ j ∈ Finset.range Kn, (D/outerTol D η j)^(ucBeta2 q) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by
        have := (outer_tol_spec hD hη hη' j).1; positivity) _
    have hX : 0 ≤ (2/γ)*κ*(κ*(L*D^2/ε))^γ := by
      have := Real.rpow_nonneg (show 0 ≤ κ*(L*D^2/ε) by positivity) γ; positivity
    have hprod : ucInnerK q α D (D/r) * ∑ j ∈ Finset.range Kn, (D/outerTol D η j)^(ucBeta2 q) ≤
        ucUpperK q α D * κ * (κ*(L*D^2/ε))^γ := by
      calc _ ≤ ucInnerK q α D (ucChiMax q α D) * ((2/γ)*κ*(κ*(L*D^2/ε))^γ) :=
            mul_le_mul hmono hsum hS0 (ucInnerK_nonneg hq hD hχm)
        _ = _ := by unfold ucUpperK; rw [hγdef]; ring
    linarith
  · have hh : (st.grads:ℝ) ≤ 2+(Kn:ℝ) := by exact_mod_cast hgrad
    linarith

/-! ### The constant depends on `α` and `D` only through `α D^{q-1}` -/

section Scaling
variable {q α D : ℝ}

lemma ucChiMax_normalize (hα : 0 < α) (hD : 0 < D) :
    ucChiMax q α D = ucChiMax q (α * D ^ (q - 1)) 1 := by
  unfold ucChiMax
  have hDq1 : 0 < D ^ (q - 1) := Real.rpow_pos_of_pos hD _
  have hDq : D ^ q = D ^ (q - 1) * D := by
    rw [← Real.rpow_add_one hD.ne']; ring_nf
  have h1 : (α * D ^ q / 2) ^ q = (α * D ^ (q - 1) / 2) ^ q * D ^ q := by
    rw [hDq, show α * (D ^ (q - 1) * D) / 2 = (α * D ^ (q - 1) / 2) * D by ring,
      Real.mul_rpow (by positivity) hD.le, ← hDq]
  rw [h1, Real.one_rpow, mul_one]
  have hX : 0 < (α * D ^ (q - 1) / 2) ^ q := Real.rpow_pos_of_pos (by positivity) _
  rw [hDq]
  field_simp

lemma ucC1_normalize (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) :
    ucC1 q α * D ^ (-ucBeta1 q) = ucC1 q (α * D ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hDq1 : 0 < D ^ (q - 1) := Real.rpow_pos_of_pos hD _
  have hk : 0 < ucK1 q α := Real.rpow_pos_of_pos (by positivity) _
  have hk' : 0 < ucK1 q (α * D ^ (q - 1)) := Real.rpow_pos_of_pos (by positivity) _
  have hkq : 0 < ucK1 q α ^ (q - 2) := Real.rpow_pos_of_pos hk _
  have hkq' : 0 < ucK1 q (α * D ^ (q - 1)) ^ (q - 2) := Real.rpow_pos_of_pos hk' _
  have hL : 0 < ucC1 q α * D ^ (-ucBeta1 q) := by
    unfold ucC1; exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hD _)
  have hR : 0 < ucC1 q (α * D ^ (q - 1)) := by
    unfold ucC1; exact Real.sqrt_pos.2 (by positivity)
  apply Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR)
  have hlogk : ∀ a : ℝ, 0 < a → Real.log (ucK1 q a) = -(1 / q) * (Real.log 132 + Real.log a) := by
    intro a ha
    unfold ucK1
    rw [Real.log_rpow (by positivity), one_div (132 * a), Real.log_inv,
      Real.log_mul (by norm_num) ha.ne']
    ring
  have hlogC : ∀ a : ℝ, 0 < a → Real.log (ucC1 q a) =
      -(1 / 2) * (Real.log 2 + Real.log a + (q - 2) * Real.log (ucK1 q a)) := by
    intro a ha
    have hka : 0 < ucK1 q a := Real.rpow_pos_of_pos (by positivity) _
    have hkaq : 0 < ucK1 q a ^ (q - 2) := Real.rpow_pos_of_pos hka _
    unfold ucC1
    rw [Real.log_sqrt (by positivity), one_div (2 * a * ucK1 q a ^ (q - 2)), Real.log_inv,
      Real.log_mul (by positivity) hkaq.ne', Real.log_mul (by norm_num) ha.ne',
      Real.log_rpow hka]
    ring
  rw [Real.log_mul (by unfold ucC1; exact (Real.sqrt_pos.2 (by positivity)).ne')
      (Real.rpow_pos_of_pos hD _).ne', Real.log_rpow hD, hlogC α hα,
    hlogC (α * D ^ (q - 1)) (by positivity), hlogk α hα, hlogk (α * D ^ (q - 1)) (by positivity),
    Real.log_mul hα.ne' hDq1.ne', Real.log_rpow hD]
  unfold ucBeta1
  field_simp
  ring

lemma ucC2_normalize (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) :
    ucC2 q α * D ^ (-ucBeta2 q) = ucC2 q (α * D ^ (q - 1)) := by
  have hq2 : 0 < q + 2 := by linarith
  have hDq1 : 0 < D ^ (q - 1) := Real.rpow_pos_of_pos hD _
  have hbase : ∀ a : ℝ, 0 < a → 0 < Real.sqrt 2 / (132 * Real.sqrt a) := fun a ha =>
    div_pos (Real.sqrt_pos.2 (by norm_num)) (mul_pos (by norm_num) (Real.sqrt_pos.2 ha))
  have hkpos : ∀ a : ℝ, 0 < a → 0 < ucK2 q a := fun a ha => Real.rpow_pos_of_pos (hbase a ha) _
  have hL : 0 < ucC2 q α * D ^ (-ucBeta2 q) := by
    have := Real.rpow_pos_of_pos (hkpos α hα) (q - 2)
    unfold ucC2; exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hD _)
  have hR : 0 < ucC2 q (α * D ^ (q - 1)) := by
    have := Real.rpow_pos_of_pos (hkpos (α * D ^ (q - 1)) (by positivity)) (q - 2)
    unfold ucC2; exact Real.sqrt_pos.2 (by positivity)
  apply Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR)
  have hlogk : ∀ a : ℝ, 0 < a → Real.log (ucK2 q a) =
      2 / (q + 2) * (Real.log 2 / 2 - Real.log 132 - Real.log a / 2) := by
    intro a ha
    unfold ucK2
    rw [Real.log_rpow (hbase a ha), Real.log_div (Real.sqrt_pos.2 (by norm_num)).ne'
        (mul_pos (by norm_num) (Real.sqrt_pos.2 ha)).ne',
      Real.log_mul (by norm_num) (Real.sqrt_pos.2 ha).ne', Real.log_sqrt (by norm_num),
      Real.log_sqrt ha.le]
    ring
  have hlogC : ∀ a : ℝ, 0 < a → Real.log (ucC2 q a) =
      -(1 / 2) * (Real.log 2 + Real.log a + (q - 2) * Real.log (ucK2 q a)) := by
    intro a ha
    have hka := hkpos a ha
    have hkaq : 0 < ucK2 q a ^ (q - 2) := Real.rpow_pos_of_pos hka _
    unfold ucC2
    rw [Real.log_sqrt (by positivity), one_div (2 * a * ucK2 q a ^ (q - 2)), Real.log_inv,
      Real.log_mul (by positivity) hkaq.ne', Real.log_mul (by norm_num) ha.ne',
      Real.log_rpow hka]
    ring
  have hC2pos : 0 < ucC2 q α := by
    have := Real.rpow_pos_of_pos (hkpos α hα) (q - 2)
    unfold ucC2; exact Real.sqrt_pos.2 (by positivity)
  rw [Real.log_mul hC2pos.ne' (Real.rpow_pos_of_pos hD _).ne', Real.log_rpow hD, hlogC α hα,
    hlogC (α * D ^ (q - 1)) (by positivity), hlogk α hα, hlogk (α * D ^ (q - 1)) (by positivity),
    Real.log_mul hα.ne' hDq1.ne', Real.log_rpow hD]
  unfold ucBeta2
  field_simp
  ring

/-- The constant of `uc_upper_bound` depends on `α` and `D` only through `α D^{q-1}`. -/
theorem ucUpperK_normalize (hα : 0 < α) (hq : 2 ≤ q) (hD : 0 < D) :
    ucUpperK q α D = ucUpperK q (α * D ^ (q - 1)) 1 := by
  unfold ucUpperK ucInnerK
  rw [← ucChiMax_normalize hα hD, ucC1_normalize hα hq hD, ucC2_normalize hα hq hD,
    Real.one_rpow, Real.one_rpow, mul_one, mul_one]

end Scaling

end Lemmata.LinearOracleStronglyConvex.Proof
