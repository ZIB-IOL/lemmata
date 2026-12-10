module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of public parameters in (shape). No uniqueness required. -/
theorem shape_exists {m c : ℝ} (hm : 0 < m) (hm' : m < 1) (hc : 0 < c) :
    let η := min (1-m) (m/c)/2
    ∃ b ∈ Set.Ioo (0:ℝ) 1, η*c*Real.sqrt (1-b^2)+(1-η)*b=m := by
  let η := min (1-m) (m/c)/2
  let F := fun b : ℝ => η*c*Real.sqrt (1-b^2)+(1-η)*b
  have h₀ : F 0 < m := by
    have hη : η ≤ (m/c)/2 := by dsimp [η]; gcongr; exact min_le_right ..
    have he : m/c*c=m := div_mul_cancel₀ _ hc.ne'
    simp [F]; nlinarith [mul_le_mul_of_nonneg_right hη hc.le]
  have h₁ : m < F 1 := by
    have hη : η ≤ (1-m)/2 := by dsimp [η]; gcongr; exact min_le_left ..
    simp [F]; linarith
  have hF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (a:=0) (b:=1) zero_le_one hF.continuousOn
    (show m ∈ Set.Icc (F 0) (F 1) from ⟨h₀.le,h₁.le⟩)
  refine ⟨b, ⟨lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2 ?_⟩,he⟩
  · rintro rfl; exact h₀.ne he
  · rintro rfl; exact h₁.ne he.symm

/-- Linear minimizations separate over weighted Minkowski averages. -/
theorem mix_support {S P : Set E} {n x y : E} {η : ℝ} (hη : η ∈ Set.Icc 0 1)
    (hx : Supports S n x) (hy : Supports P n y) :
    Supports (mixSet η S P) n (η • x+(1-η) • y) := by
  refine ⟨⟨x,hx.1,y,hy.1,rfl⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  simp only [inner_add_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 u hu) hη.1)
    (mul_le_mul_of_nonneg_left (hy.2 v hv) (sub_nonneg.mpr hη.2))

/-- Minkowski averaging preserves the actual ball-inclusion modulus, not just
convexity. Works at both endpoints of the mixing interval as well. -/
theorem mix_curved {S P : Set E} {η α : ℝ} (hη : η ∈ Set.Icc 0 1) (ha : 0 ≤ α)
    (hS : Curved S α) (hP : Curved P α) : Curved (mixSet η S P) α := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨z,hz,w,hw,rfl⟩ θ hθ t ht
  let X := (1-θ) • x+θ • z
  let Y := (1-θ) • y+θ • w
  let k := α/2*θ*(1-θ)
  let v := t-(η • X+(1-η) • Y)
  let d₁ := x-z; let d₂ := y-w
  have hη' := sub_nonneg.mpr hη.2
  have hk : 0 ≤ k := by dsimp [k]; positivity [hθ.1,sub_nonneg.mpr hθ.2]
  let r₁ := k*‖d₁‖^2; let r₂ := k*‖d₂‖^2
  let r := η*r₁+(1-η)*r₂
  have hr₁ : 0 ≤ r₁ := mul_nonneg hk (sq_nonneg _)
  have hr₂ : 0 ≤ r₂ := mul_nonneg hk (sq_nonneg _)
  have hm : (1-θ) • (η • x+(1-η) • y)+θ • (η • z+(1-η) • w) = η • X+(1-η) • Y := by
    dsimp [X,Y]; module
  have hd : (η • x+(1-η) • y)-(η • z+(1-η) • w) = η • d₁+(1-η) • d₂ := by
    dsimp [d₁,d₂]; module
  rw [Metric.mem_closedBall,dist_eq_norm,hm,hd] at ht
  have hh := norm_add_le (η • d₁) ((1-η) • d₂)
  simp only [norm_smul, Real.norm_eq_abs,abs_of_nonneg hη.1,abs_of_nonneg hη'] at hh
  have hJ : ‖η • d₁+(1-η) • d₂‖^2 ≤ η*‖d₁‖^2+(1-η)*‖d₂‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity [hη.1])).2 hh
    nlinarith only [h,mul_nonneg (mul_nonneg hη.1 hη') (sq_nonneg (‖d₁‖-‖d₂‖))]
  have hv : ‖v‖ ≤ r := by
    calc ‖v‖ ≤ k*‖η • d₁+(1-η) • d₂‖^2 := ht
         _ ≤ k*(η*‖d₁‖^2+(1-η)*‖d₂‖^2) := mul_le_mul_of_nonneg_left hJ hk
         _ = r := by dsimp [r,r₁,r₂];ring
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by by_cases h : v=0 <;> simp [u,h,norm_smul]
  have hru (s : ℝ) (hs : 0 ≤ s) : ‖s • u‖ ≤ s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]; exact mul_le_of_le_one_right hs hu
  have hr : 0 ≤ r := (norm_nonneg _).trans hv
  let γ := ‖v‖/r
  have hγ : 0 ≤ γ := div_nonneg (norm_nonneg _) hr
  have hγ' : γ ≤ 1 := div_le_one_of_le₀ hv hr
  have he : (γ*r) • u = v := by
    by_cases h : r = 0
    · have h0 : v=0 := norm_eq_zero.mp (le_antisymm (hv.trans_eq h) (norm_nonneg _))
      simp [h0,u]
    · dsimp [γ,u]; rw [div_mul_cancel₀ _ h,smul_smul]; by_cases h0 : v=0 <;> simp [h0]
  refine ⟨X+(γ*r₁) • u, hS x hx z hz θ hθ ?_,Y+(γ*r₂) • u,hP y hy w hw θ hθ ?_,?_⟩
  · change dist (X+(γ*r₁) • u) X ≤ r₁
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (hru _ (mul_nonneg hγ hr₁)).trans (mul_le_of_le_one_left hr₁ hγ')
  · change dist (Y+(γ*r₂) • u) Y ≤ r₂
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (hru _ (mul_nonneg hγ hr₂)).trans (mul_le_of_le_one_left hr₂ hγ')
  · calc t = η • X+(1-η) • Y+v := by dsimp [v]; abel
         _ = _ := by rw [← he]; dsimp [r]; module
end Lemmata.LinearOracleStronglyConvex.Proof
