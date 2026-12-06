module

public import Lemmata.FWSharpRates.Quadratic

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- The asymptotic longitudinal decrement of the selected scaled quadratic orbit. -/
theorem Tracked.radial_law {p u₀ : ℝ} {u y : ℕ → ℝ} (R : Tracked p u₀ u y) (hp : 1 < p) :
    Tendsto (fun t => (u t-u (t+1))/(u t * u t^(2*((p-1)/p)))) atTop (𝓝 (2*cP p^2)) := by
  have hS : SeqHyp u y (cP p) :=
    ⟨fun t => (R.radial t).1,R.ulim,fun t => (R.transverse t).1,R.ylim,cP_pos hp⟩
  have denp := Real.rpow_pos_of_pos (cP_pos hp) (2*conj p-2)
  have e := ((hS.nN_lim hp).div (hS.dDen_lim hp) denp.ne').mul (hS.dD_lim (p := p))
  have hA : 1-cP p^conj p/p = (cP p^conj p*((p-1)/p)+1)/2 := by
    rw [cP_rpow hp]
    have z : p ≠ 0 := by linarith
    have w : p+1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hA] at e
  have hK : (cP p^conj p*((p-1)/p)+1)/cP p^(2*conj p-2) *
      ((cP p^conj p*((p-1)/p)+1)/2) = 2*cP p^2 := by
    calc _ = ((cP p^conj p*((p-1)/p)+1)^2/cP p^(2*conj p-2))/2 := by ring
         _ = _ := by rw [R0_eq hp]; ring
  rw [hK] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply]
  rw [R.nextU,eta,gam]
  have ht := (R.radial t).1
  have hd := dDen_pos hp ht (R.transverse t).1
  have hpow := Real.rpow_pos_of_pos ht (2*((p-1)/p))
  field_simp
  ring

/-- The sign really changes on the original quadratic segment when its longitudinal
direction is positive and the updated radial coordinate stays positive. -/
theorem quadratic_sign_flip {p u w : ℝ} (hp : 1 < p) (hu : 0 < u) (hw : w ≠ 0)
    (hd : 0 < dOne p u w) (hU : 0 < u-gammaStar p u w*dOne p u w) :
    w*(w+gammaStar p u w*dTwo p u w)<0 := by
  have hn := numer_identity hp hu w
  have hden := denom_pos hp hu w
  have orth : (w+gammaStar p u w*dTwo p u w)*dTwo p u w =
      (u-gammaStar p u w*dOne p u w)*dOne p u w := by
    unfold gammaStar
    rw [← hn]
    field_simp
    ring
  have pos : 0 < (w+gammaStar p u w*dTwo p u w)*dTwo p u w := orth ▸ mul_pos hU hd
  have hM := mQ_pos hp hu w
  have B : 0 ≤ |w|^(conj p-1)/(mQ p u w)^(conj p-1) := by positivity
  rcases lt_or_gt_of_ne hw with neg|plus
  · have d : 0 < dTwo p u w := by
      unfold dTwo vTwo; rw [Real.sign_of_neg neg]; linarith
    exact mul_neg_of_neg_of_pos neg (pos_of_mul_pos_left pos d.le)
  · have d : dTwo p u w < 0 := by
      unfold dTwo vTwo; rw [Real.sign_of_pos plus]; linarith
    exact mul_neg_of_pos_of_neg plus (neg_of_mul_pos_left pos d.le)

/-- Every feasible initializer has a genuine exact-line-search run on this instance. -/
theorem exists_els (n : ℕ) {p : ℝ} (hp : 1 < p) (x₀ : EuclideanSpace ℝ (Fin (n+2)))
    (hf : x₀ ∈ lpBall p (n+2)) :
    ∃ x v γ, IsELSRun (lpBall p (n+2)) (projObj n) x v γ ∧ x 0 = x₀ := by
  classical
  let E := EuclideanSpace ℝ (Fin (n+2))
  have oracle (x : E) : ∃ v ∈ lpBall p (n+2), ∀ z ∈ lpBall p (n+2),
      fderiv ℝ (projObj n) x v ≤ fderiv ℝ (projObj n) x z := by
    by_cases hx : x = e1 n
    · exact ⟨e1 n,e1_mem_lpBall (by linarith),fun z _ => by simp [hx,fderiv_projObj_apply]⟩
    · obtain ⟨hv,-,hm,-⟩ := lmo_closed_form _ p hp (x-e1 n) (sub_ne_zero.mpr hx)
      exact ⟨_,hv, fun z hz => by
        rw [fderiv_projObj_apply,fderiv_projObj_apply]
        linarith [hm z hz]⟩
  choose V hm hl using oracle
  have lines (x : E) : ∃ g ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      projObj n (x+g • (V x-x)) ≤ projObj n (x+s • (V x-x)) := by
    have f : Continuous (fun s : ℝ => projObj n (x+s • (V x-x))) := by unfold projObj; fun_prop
    obtain ⟨g,hg,H⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) f.continuousOn
    exact ⟨g,hg,isMinOn_iff.mp H⟩
  choose G hg hline using lines
  let step (x : E) := x+G x • (V x-x)
  let X (t : ℕ) := step^[t] x₀
  exact ⟨X,fun t => V (X t),fun t => G (X t),
    ⟨⟨hf,fun t => ⟨hm _,hl _,hg _,Function.iterate_succ_apply' ..⟩⟩,fun t => hline _⟩,rfl⟩

/-- The concrete fixed-L short step (the upstream sufficient-decrease predicate is broader). -/
def FixedShortRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : E → ℝ) (L : ℝ) (x v : ℕ → E) (γ : ℕ → ℝ) : Prop :=
  Lemmata.FrankWolfe.IsFWRun C (fderiv ℝ f) x v γ ∧ ∀ t,
    γ t = min 1 (fderiv ℝ f (x t) (x t-v t)/(L*‖x t-v t‖^2))

theorem short_two_is_els {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin (n+2)))}
    {x v : ℕ → EuclideanSpace ℝ (Fin (n+2))} {γ : ℕ → ℝ}
    (run : FixedShortRun C (projObj n) 2 x v γ) : IsELSRun C (projObj n) x v γ := by
  refine ⟨run.1,fun t s hs => ?_⟩
  by_cases h : x t = v t
  · simp [h]
  · have hg := (run.1.2 t).2.2.1.1
    have hn : 0 < 2*‖x t-v t‖^2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr h); positivity
    rw [run.2 t,le_min_iff] at hg
    have gap : 0 ≤ fderiv ℝ (projObj n) (x t) (x t-v t) := by
      simpa using (le_div_iff₀ hn).mp hg.2
    rw [run.2 t]
    exact (short_step_exact n _ _ h gap).1 s hs

/-- Existence with a single trajectory obeying both concrete rules. -/
theorem exists_both (n : ℕ) {p : ℝ} (hp : 1 < p) (x₀ : EuclideanSpace ℝ (Fin (n+2)))
    (hf : x₀ ∈ lpBall p (n+2)) :
    ∃ x v γ, IsELSRun (lpBall p (n+2)) (projObj n) x v γ ∧
      FixedShortRun (lpBall p (n+2)) (projObj n) 2 x v γ ∧ x 0 = x₀ := by
  obtain ⟨x,v,γ,run,init⟩ := exists_els n hp x₀ hf
  have cv : Convex ℝ (lpBall p (n+2)) := by
    intro x hx v hv s c hs hc hsc
    change ∑ i, |(s • x+c • v) i|^p ≤ 1
    calc _ ≤ ∑ i, (s*|x i|^p+c*|v i|^p) := Finset.sum_le_sum fun i _ => by
           simpa using (abs_rpow_convex hp.le (a := x i) (b := v i) hs hc hsc)
         _ = s*(∑ i, |x i|^p)+c*(∑ i, |v i|^p) := by
           rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
         _ ≤ 1 := by
           change ∑ i, |x i|^p ≤ 1 at hx
           change ∑ i, |v i|^p ≤ 1 at hv
           linarith [mul_le_mul_of_nonneg_left hx hs,mul_le_mul_of_nonneg_left hv hc]
  have feas (t : ℕ) : x t ∈ lpBall p (n+2) := by
    induction t with
    | zero => exact run.1.1
    | succ t ih =>
      obtain ⟨hv,-,hg,up⟩ := run.1.2 t
      rw [up,show x t+γ t • (v t-x t) = (1-γ t) • x t + γ t • v t by module]
      exact cv ih hv (sub_nonneg.mpr hg.2) hg.1 (by ring)
  let gap (t : ℕ) := fderiv ℝ (projObj n) (x t) (x t-v t)
  let g (t : ℕ) := min 1 (gap t/(2*‖x t-v t‖^2))
  have non (t : ℕ) : 0 ≤ gap t := by
    dsimp [gap]
    rw [map_sub]
    exact sub_nonneg.mpr ((run.1.2 t).2.1 _ (feas t))
  have bg (t : ℕ) : g t ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (non t) (by positivity)),min_le_left _ _⟩
  have ss : FixedShortRun (lpBall p (n+2)) (projObj n) 2 x v g := by
    refine ⟨⟨run.1.1,fun t => ?_⟩,fun _ => rfl⟩
    obtain ⟨hv,hm,hγ,up⟩ := run.1.2 t
    refine ⟨hv,hm,bg t,?_⟩
    by_cases h : x t = v t
    · simpa [h] using up
    · have eqn := (short_step_exact n _ _ h (non t)).2 (γ t) hγ (run.2 t _ (bg t))
      change γ t = g t at eqn
      rwa [← eqn]
  exact ⟨x,v,g,short_two_is_els ss,ss,init⟩

/-- Both concrete rules, in any dimension at least two, with a feasible seed and a
realized ELS trajectory in addition to the universal conclusion over runs. -/
theorem quadratic_both_rules (n : ℕ) {p : ℝ} (hp : 2 ≤ p) (h3 : p < 3) :
    ∃ cap > 0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ y₀ > 0,
      point n p u₀ y₀ ∈ lpBall p (n+2) ∧
      (∃ x v γ, IsELSRun (lpBall p (n+2)) (projObj n) x v γ ∧
        FixedShortRun (lpBall p (n+2)) (projObj n) 2 x v γ ∧ x 0 = point n p u₀ y₀) ∧
      ∀ x v γ, (IsELSRun (lpBall p (n+2)) (projObj n) x v γ ∨
        FixedShortRun (lpBall p (n+2)) (projObj n) 2 x v γ) → x 0 = point n p u₀ y₀ →
        Tendsto (fun t : ℕ => projObj n (x t)*(t:ℝ)^(p/(p-1))) atTop (𝓝 (lbConst p)) ∧
        ∃ c > 0, ∀ t : ℕ, 1 ≤ t → c*(t:ℝ)^(-(p/(p-1))) ≤ projObj n (x t) := by
  obtain ⟨cap,hcap,H⟩ := quadratic_lower_bound n hp h3
  refine ⟨cap,hcap,fun u₀ hu₀ => ?_⟩
  obtain ⟨y,hy,hfeas,all⟩ := H u₀ hu₀
  exact ⟨y,hy,hfeas,exists_both n (by linarith) _ hfeas,fun x v γ h =>
    all x v γ (h.elim id short_two_is_els)⟩

end Lemmata.FWSharpRates
