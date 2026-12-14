module

public import Lemmata.LinearOracleStronglyConvex.Proof.Halfspace
public import Lemmata.LinearOracleStronglyConvex.Proof.Inner
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma mass_succ (B : ℝ) (i : ℕ) : mass B (i+1) = mass B i+((i:ℝ)+1)/(2*B) := by
  by_cases hb : B=0 <;> simp [mass,hb]; ring

private noncomputable def pot (y p₀ s : E) (A : ℝ) (t : E) := qval p₀ t+A*atomModel y t s

private lemma pot_mix (y p₀ s new : E) {A a : ℝ} (hs : A+a ≠ 0) (t : E) :
    pot y p₀ ((A/(A+a)) • s + (a/(A+a)) • new) (A+a) t =
    pot y p₀ s A t + a*atomModel y t new := by
  simp only [pot,atomModel,inner_sub_left,inner_add_left,real_inner_smul_left]
  field_simp; ring

private lemma pot_growth {u : E} (hu : ‖u‖=1) (h : ℝ) (y p₀ s : E) (A : ℝ) (hA : 0 ≤ A)
    (t : E) (ht : t ∈ halfSet u h) :
    let z := halfProj u h ((1+A)⁻¹ • (p₀+A • (y-s)))
    pot y p₀ s A z + (1+A)/2*‖t-z‖^2 ≤ pot y p₀ s A t := by
  let v := (1+A)⁻¹ • (p₀+A • (y-s))
  let z := halfProj u h v
  change pot y p₀ s A z + _ ≤ _
  have hz := half_proj_vi hu h v t ht
  have hpos : 0 < 1+A := by linarith
  have he : (1+A) • (z-v) = (z-p₀) + A • (z+s-y) := by
    dsimp [v]; rw [smul_sub,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]; module
  have hlin := mul_nonneg hpos.le hz
  change 0 ≤ (1+A)*⟪z-v,t-z⟫_ℝ at hlin
  rw [← real_inner_smul_left,he,inner_add_left,real_inner_smul_left] at hlin
  simp only [pot,qval]; rw [quad_expand p₀ z t,atom_expand y z t s]
  nlinarith only [hlin]

private lemma prox_model {u : E} (hu : ‖u‖=1) (h : ℝ) {B : ℝ} (hB : 0 < B) (p g v : E)
    (hv : v ∈ halfSet u h) :
    let w := halfProj u h (p-B⁻¹ • g)
    ⟪g,w-p⟫_ℝ+B/2*‖w-p‖^2 ≤ ⟪g,v-p⟫_ℝ+B/2*‖v-p‖^2 := by
  let x := p-B⁻¹ • g
  let w := halfProj u h x
  have hw := half_proj_growth hu h x v hv
  change ‖w-x‖^2+‖v-w‖^2 ≤ ‖v-x‖^2 at hw
  rw [quad_expand x p w,quad_expand x p v,show p-x=B⁻¹ • g by dsimp [x]; abel,
    real_inner_smul_left,real_inner_smul_left] at hw
  have he : 2*(B⁻¹*⟪g,w-p⟫_ℝ)+‖w-p‖^2 ≤ 2*(B⁻¹*⟪g,v-p⟫_ℝ)+‖v-p‖^2 := by linarith [sq_nonneg ‖v-w‖]
  field_simp [hB.ne'] at he
  change ⟪g,w-p⟫_ℝ+B/2*‖w-p‖^2 ≤ _; linarith only [he]

/-- Full estimate-sequence invariant of the *recursively defined stage*. Each projected step
and both quadratic models are justified from set curvature and the support oracle. -/
theorem stage_invariant {S : Set E} {atom : E → E} {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hc : Convex ℝ S) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c u p₀ : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h) (i : ℕ) :
    let B := 1+α⁻¹/h
    let st := stageRun atom y c u p₀ h B i
    let A := mass B i
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ st.z ∈ halfSet u h ∧ st.calls=i ∧
    st.z = halfProj u h ((1+A)⁻¹ • (p₀+A • (y-st.avg))) ∧
    ∀ t ∈ halfSet u h, A*dualValue atom y st.w ≤ qval p₀ t + A*atomModel y t st.avg := by
  let B := 1+α⁻¹/h
  have hB : 0 < B := by dsimp [B]; positivity
  induction i with
  | zero =>
    simp only [stageRun,mass,Nat.cast_zero,zero_mul,zero_div,add_zero,inv_one,zero_smul,one_smul,
      half_proj_of_mem hp₀,hc₀,hp₀, true_and]
    intro t _; unfold qval; positivity
  | succ i ih =>
    let A := mass B i; let a := ((i:ℝ)+1)/(2*B)
    let st := stageRun atom y c u p₀ h B i
    let p := (A/(A+a)) • st.w+(a/(A+a)) • st.z
    let s := atom p; let g := p+s-y
    let w := halfProj u h (p-B⁻¹ • g)
    let m := (A/(A+a)) • st.avg + (a/(A+a)) • s
    let z := halfProj u h ((1+(A+a))⁻¹ • (p₀+(A+a) • (y-m)))
    have hA : 0 ≤ A := by dsimp [A,mass]; positivity
    have ha' : 0 < a := by dsimp [a]; positivity
    have hab := add_pos_of_nonneg_of_pos hA ha'
    have htot : mass B (i+1)=A+a := mass_succ B i
    have hsum : A/(A+a)+a/(A+a)=1 := by rw [← add_div,div_self hab.ne']
    obtain ⟨hm₀,hw₀,hz₀,hc',hz',hprev⟩ := ih
    have mix {C : Set E} (hC : Convex ℝ C) {x₁ x₂ : E} (h₁ : x₁ ∈ C) (h₂ : x₂ ∈ C) :
        (A/(A+a)) • x₁+(a/(A+a)) • x₂ ∈ C := hC h₁ h₂ (div_nonneg hA hab.le) (div_nonneg ha'.le hab.le) hsum
    have hp : p ∈ halfSet u h := mix (half_convex ..) hw₀ hz₀
    change m ∈ S ∧ w ∈ halfSet u h ∧ z ∈ halfSet u h ∧ st.calls+1=i+1 ∧
      z = halfProj u h ((1+mass B (i+1))⁻¹ • (p₀+mass B (i+1) • (y-m))) ∧ _
    refine ⟨mix hc hm₀ (ho p).1,half_proj_mem hu ..,half_proj_mem hu ..,congrArg (·+1) hc',by rw [htot],?_⟩
    intro t ht
    change mass B (i+1)*dualValue atom y w ≤ pot y p₀ m (mass B (i+1)) t
    rw [htot,pot_mix _ _ _ _ hab.ne',atom_expand y p t s]
    apply estimate_step (half_convex u h) (dualValue atom y) (pot y p₀ st.avg A) st.w st.z p g w hw₀
      hA ha' (stage_weights B hB i).1 rfl
    · intro v hv
      have he := pot_growth hu h y p₀ st.avg A hA v hv
      change st.z = _ at hz'
      rw [← hz'] at he
      exact (add_le_add (hprev st.z hz₀) (le_refl _)).trans he
    · have he := atom_le_dual ho y st.w (ho p).1
      rw [atom_expand y p st.w] at he
      change atomModel y p s + ⟪p+s-y,st.w-p⟫_ℝ ≤ _
      linarith only [he,sq_nonneg ‖st.w-p‖]
    · intro v hv
      have he := half_dual_upper ha hh hs ho hu y p w hp
      have hv' := prox_model hu h hB p g v hv
      change ⟪g,w-p⟫_ℝ + _ ≤ _ at hv'
      change dualValue atom y w ≤ dualValue atom y p+⟪g,w-p⟫_ℝ + B/2*‖w-p‖^2 at he
      linarith only [he,hv']
    · exact ht
end Lemmata.LinearOracleStronglyConvex.Proof
