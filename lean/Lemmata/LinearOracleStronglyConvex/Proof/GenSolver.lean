module

public import Lemmata.LinearOracleStronglyConvex.Proof.InnerSolver
public import Lemmata.LinearOracleStronglyConvex.Proof.UCDefs
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-! Algorithm 2 with an inexact dual model. If on every halfspace `Q_h` the dual satisfies the
upper model with constants `B` and additive error `δ` (`DualModel`), stages of length
`⌈32√B⌉` with accumulated error `⌈32√B⌉ δ ≤ (χh)²/8` keep the guarantees of the exact case.
Support points need only be unique (strict convexity in the support sense); no strong convexity
is assumed. Used for uniformly convex sets. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



lemma ucLength_mass {B : ℝ} (hB : 0 < B) : 256 ≤ mass B (ucLength B) := by
  have hn : 32 * Real.sqrt B ≤ (ucLength B : ℝ) := Nat.le_ceil _
  have hh := (sq_le_sq₀ (by positivity : 0 ≤ 32 * Real.sqrt B) (by positivity)).2 hn
  unfold mass
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [Real.sq_sqrt hB.le, show (0:ℝ) ≤ ucLength B by positivity]

lemma ucLength_le {B : ℝ} (hB : 1 ≤ B) : (ucLength B : ℝ) ≤ 33 * Real.sqrt B := by
  have h1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have := Nat.ceil_lt_add_one (show 0 ≤ 32 * Real.sqrt B by positivity)
  unfold ucLength; linarith

/-- `estimate_step` with an additive error `δ` in the upper model. -/
theorem estimate_step_err {Q : Set E} (hc : Convex ℝ Q) (G Ψ : E → ℝ)
    (w z p grad w' : E) (hw : w ∈ Q) {A a B δ : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hweight : B*a^2 ≤ (1+A)*(A+a))
    (hp : p = (A/(A+a)) • w + (a/(A+a)) • z)
    (hprev : ∀ t ∈ Q, A*G w + (1+A)/2*‖t-z‖^2 ≤ Ψ t)
    (hconv : G p + ⟪grad,w-p⟫_ℝ ≤ G w)
    (hprox : ∀ v ∈ Q, G w' ≤ G p + ⟪grad,v-p⟫_ℝ + B/2*‖v-p‖^2 + δ)
    (t : E) (ht : t ∈ Q) :
    (A+a)*G w' ≤ Ψ t + a*(G p + ⟪grad,t-p⟫_ℝ + ‖t-p‖^2/2) + (A+a)*δ := by
  have hs : 0 < A+a := by linarith
  let v := (A/(A+a)) • w + (a/(A+a)) • t
  have hsum : A/(A+a)+a/(A+a) = 1 := by rw [← add_div, div_self hs.ne']
  have hγ := div_nonneg ha.le hs.le
  have hv : v ∈ Q := hc hw ht (div_nonneg hA hs.le) hγ hsum
  have hdiff : v-p = (a/(A+a)) • (t-z) := by rw [hp]; dsimp [v]; module
  have hlin : (A+a)*⟪grad,v-p⟫_ℝ = A*⟪grad,w-p⟫_ℝ + a*⟪grad,t-p⟫_ℝ := by
    dsimp [v]; simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    field_simp; ring
  have hquad : (A+a)*B*(a/(A+a))^2 ≤ 1+A := by
    field_simp [hs.ne']; nlinarith only [hweight]
  have hquad' := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖t-z‖)
  have hnorm : ‖v-p‖^2 = (a/(A+a))^2 * ‖t-z‖^2 := by
    rw [hdiff, norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ,mul_pow]
  have he := mul_le_mul_of_nonneg_left (hprox v hv) hs.le
  rw [hnorm] at he
  nlinarith only [he,hlin,hquad',hprev t ht,mul_le_mul_of_nonneg_left hconv hA,
    mul_nonneg ha.le (sq_nonneg ‖t-p‖)]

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



/-- Estimate-sequence invariant of a stage under the inexact model: the error after `i` steps
is at most `A_i · i · δ`. -/
theorem stage_invariant_err {S : Set E} {atom : E → E} {h B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hc : Convex ℝ S) (ho : SupportOracle S atom)
    (y c u p₀ : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h)
    (hmodel : DualModel atom y u h B δ) (i : ℕ) :
    let st := stageRun atom y c u p₀ h B i
    let A := mass B i
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ st.z ∈ halfSet u h ∧ st.calls=i ∧
    st.z = halfProj u h ((1+A)⁻¹ • (p₀+A • (y-st.avg))) ∧
    ∀ t ∈ halfSet u h, A*dualValue atom y st.w ≤ qval p₀ t + A*atomModel y t st.avg + A*(i*δ) := by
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
    change mass B (i+1)*dualValue atom y w ≤ qval p₀ t + mass B (i+1)*atomModel y t m +
      mass B (i+1)*(((i+1:ℕ):ℝ)*δ)
    have hstep := estimate_step_err (δ := δ) (half_convex u h) (dualValue atom y)
      (fun t => pot y p₀ st.avg A t + A*(i*δ)) st.w st.z p g w hw₀
      hA ha' (stage_weights B hB i).1 rfl
      (by
        intro v hv
        have he := pot_growth hu h y p₀ st.avg A hA v hv
        change st.z = _ at hz'
        rw [← hz'] at he
        have hpv := hprev st.z hz₀
        change A*dualValue atom y st.w ≤ pot y p₀ st.avg A st.z + A*(i*δ) at hpv
        show A*dualValue atom y st.w + (1+A)/2*‖v-st.z‖^2 ≤ pot y p₀ st.avg A v + A*(i*δ)
        linarith only [hpv, he])
      (by
        have he := atom_le_dual ho y st.w (ho p).1
        rw [atom_expand y p st.w] at he
        change atomModel y p s + ⟪p+s-y,st.w-p⟫_ℝ ≤ _
        linarith only [he,sq_nonneg ‖st.w-p‖])
      (by
        intro v hv
        have he := hmodel p hp w
        have hv' := prox_model hu h hB p g v hv
        change ⟪g,w-p⟫_ℝ + B/2*‖w-p‖^2 ≤ _ at hv'
        change dualValue atom y w ≤ dualValue atom y p+⟪g,w-p⟫_ℝ + B/2*‖w-p‖^2 + δ at he
        linarith only [he,hv'])
      t ht
    have hmix := pot_mix y p₀ st.avg s hab.ne' t
    rw [htot, Nat.cast_succ]
    change (A+a)*dualValue atom y w ≤ pot y p₀ m (A+a) t + (A+a)*(((i:ℝ)+1)*δ)
    rw [hmix, atom_expand y p t s]
    have hi : A*(i*δ) ≤ (A+a)*(i*δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change (A+a)*dualValue atom y w ≤ pot y p₀ st.avg A t + A*(i*δ) +
      a*(atomModel y p s + ⟪p+s-y,t-p⟫_ℝ + ‖t-p‖^2/2) + (A+a)*δ at hstep
    have hexp : (A+a)*(((i:ℝ)+1)*δ) = (A+a)*(i*δ) + (A+a)*δ := by ring
    linarith only [hstep, hi, hexp]


/-- A stage of length `N` with `√(mass) ≥ 16`, started within `7b` of the stage optimum and with
accumulated model error `N δ ≤ b²/8`, ends within `b` (both iterates) with gap at most `b²/2`. -/
lemma stage_radius_err {S : Set E} {atom : E → E} {h B δ b : ℝ} {N : ℕ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hc : Convex ℝ S) (ho : SupportOracle S atom)
    (y c u p₀ pstar : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h)
    (hmodel : DualModel atom y u h B δ)
    (hstar : pstar=halfProj u h (y-atom pstar)) (hb : 0 ≤ b) (hinit : ‖p₀-pstar‖ ≤ 7*b)
    (hlen : 256 ≤ mass B N) (herr : (N:ℝ)*δ ≤ b^2/8) :
    let st := stageRun atom y c u p₀ h B N
    let ps := halfProj u h (y-st.avg)
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ st.calls=N ∧ ‖st.w-pstar‖ ≤ b ∧ ‖ps-pstar‖ ≤ b ∧
    2*(dualValue atom y st.w-atomModel y ps st.avg) ≤ b^2 := by
  intro st ps
  set A := mass B N
  have hAp : 0 < A := by linarith
  have hsm : pstar ∈ halfSet u h := hstar ▸ half_proj_mem hu h (y-atom pstar)
  obtain ⟨havg,hw,_,hcalls,_,hi⟩ := stage_invariant_err hB hδ hc ho y c u p₀ hu hc₀ hp₀ hmodel N
  change st.avg ∈ S at havg; change st.w ∈ halfSet u h at hw
  change ∀ t ∈ halfSet u h, A*dualValue atom y st.w ≤ qval p₀ t + A*atomModel y t st.avg +
    A*(N*δ) at hi
  have hg := dual_growth ho hu hstar st.w hw
  have h₁ := hi pstar hsm; have h₂ := hi ps (half_proj_mem hu ..)
  have hBnd := atom_le_dual ho y pstar havg
  unfold qval at h₁ h₂
  rw [norm_sub_rev pstar p₀] at h₁
  have hd2 : ‖p₀-pstar‖^2 ≤ 49*b^2 := by nlinarith [norm_nonneg (p₀-pstar)]
  have hNδ : A*(N*δ) ≤ A*(b^2/8) := mul_le_mul_of_nonneg_left herr hAp.le
  -- the iterate
  have hwsq : A*‖st.w-pstar‖^2 ≤ ‖p₀-pstar‖^2 + 2*A*(N*δ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hg hAp.le, mul_le_mul_of_nonneg_left hBnd hAp.le, h₁]
  have hw' : ‖st.w-pstar‖ ≤ b := by
    have : ‖st.w-pstar‖^2 ≤ b^2 := by
      by_contra hc'; push Not at hc'
      nlinarith only [hwsq, hd2, hNδ, hlen, hc', sq_nonneg b, mul_le_mul_of_nonneg_left hc'.le hAp.le]
    exact (sq_le_sq₀ (norm_nonneg _) hb).1 this
  -- the gap
  set gap := dualValue atom y st.w-atomModel y ps st.avg
  have hproj := half_proj_growth hu h (y-st.avg) pstar hsm
  change ‖ps-(y-st.avg)‖^2+‖pstar-ps‖^2 ≤ _ at hproj
  have h₃ : atomModel y ps st.avg + ‖ps-pstar‖^2/2 ≤ atomModel y pstar st.avg := by
    rw [atom_square,atom_square,norm_sub_rev ps pstar]; linarith only [hproj]
  have hlow : ‖ps-pstar‖^2 ≤ 2*gap := by
    simp only [gap]; nlinarith only [h₃,hBnd,hg,sq_nonneg ‖st.w-pstar‖]
  have hgap : A*(2*gap) ≤ ‖ps-p₀‖^2 + 2*A*(N*δ) := by simp only [gap]; nlinarith only [h₂]
  have htr : ‖ps-p₀‖ ≤ ‖ps-pstar‖ + ‖p₀-pstar‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub ps pstar p₀
    rwa [norm_sub_rev pstar p₀] at this
  set G := 2*gap
  have hG0 : 0 ≤ G := (sq_nonneg _).trans hlow
  set sG := Real.sqrt G
  have hsG : sG^2 = G := Real.sq_sqrt hG0
  have hps : ‖ps-pstar‖ ≤ sG := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by rw [hsG]; exact hlow)
  have hsq : ‖ps-p₀‖ ≤ sG + 7*b := by linarith only [htr, hps, hinit]
  have hsq2 : ‖ps-p₀‖^2 ≤ (sG + 7*b)^2 := pow_le_pow_left₀ (norm_nonneg _) hsq 2
  have hsGb : sG ≤ b := by
    by_contra hc'; push Not at hc'
    have h8 : (sG + 7*b)^2 ≤ 64*sG^2 := by nlinarith only [hc', hb]
    have hpos : 0 < sG := hb.trans_lt hc'
    have hb2 : b^2 ≤ sG^2 := pow_le_pow_left₀ hb hc'.le 2
    have hGpos : 0 < G := by rw [← hsG]; positivity
    have hA1 : A*G ≤ 64*G + A*b^2/4 := by
      rw [hsG] at h8; linarith only [hgap, hsq2, h8, hNδ]
    have hA2 : A*b^2 ≤ A*G := mul_le_mul_of_nonneg_left (by rw [← hsG]; exact hb2) hAp.le
    have h3 : (3/4*A)*G ≤ 64*G := by linarith only [hA1, hA2]
    have h4 : 3/4*A ≤ 64 := le_of_mul_le_mul_right h3 hGpos
    linarith only [h4, hlen]
  refine ⟨havg,hw,hcalls,hw',hps.trans hsGb,?_⟩
  rw [← hsG]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsGb 2

/-- **`lem:uc-stage`** in the form of the manuscript: under the hypotheses of `stage_radius_err`,
with `E = G(w_N) - g(p_s, s̄_N)`, the stage ends with `‖w_N - p⋆‖ ≤ b` and
`‖p_s - p⋆‖ ≤ √(2E) ≤ b`. -/
theorem stage_with_error {S : Set E} {atom : E → E} {h B δ b : ℝ} {N : ℕ} (hB : 0 < B)
    (hδ : 0 ≤ δ) (hc : Convex ℝ S) (ho : SupportOracle S atom)
    (y c u p₀ pstar : E) (hu : ‖u‖=1) (hc₀ : c ∈ S) (hp₀ : p₀ ∈ halfSet u h)
    (hmodel : DualModel atom y u h B δ)
    (hstar : pstar=halfProj u h (y-atom pstar)) (hb : 0 ≤ b) (hinit : ‖p₀-pstar‖ ≤ 7*b)
    (hlen : 256 ≤ mass B N) (herr : (N:ℝ)*δ ≤ b^2/8) :
    let st := stageRun atom y c u p₀ h B N
    let ps := halfProj u h (y-st.avg)
    let gap := dualValue atom y st.w-atomModel y ps st.avg
    st.avg ∈ S ∧ st.calls=N ∧ ‖st.w-pstar‖ ≤ b ∧ ‖ps-pstar‖ ≤ Real.sqrt (2*gap) ∧
      Real.sqrt (2*gap) ≤ b := by
  intro st ps gap
  obtain ⟨havg,hw,hcalls,h₁,-,h₃⟩ := stage_radius_err hB hδ hc ho y c u p₀ pstar hu hc₀ hp₀
    hmodel hstar hb hinit hlen herr
  change st.avg ∈ S at havg; change st.w ∈ halfSet u h at hw
  have hsm : pstar ∈ halfSet u h := hstar ▸ half_proj_mem hu h (y-atom pstar)
  have hg := dual_growth ho hu hstar st.w hw
  have hBnd := atom_le_dual ho y pstar havg
  have hproj := half_proj_growth hu h (y-st.avg) pstar hsm
  change ‖ps-(y-st.avg)‖^2+‖pstar-ps‖^2 ≤ _ at hproj
  have h₃' : atomModel y ps st.avg + ‖ps-pstar‖^2/2 ≤ atomModel y pstar st.avg := by
    rw [atom_square,atom_square,norm_sub_rev ps pstar]; linarith only [hproj]
  have hlow : ‖ps-pstar‖^2 ≤ 2*gap := by
    simp only [gap]; nlinarith only [h₃',hBnd,hg,sq_nonneg ‖st.w-pstar‖]
  exact ⟨havg,hcalls,h₁,Real.le_sqrt_of_sq_le hlow,Real.sqrt_le_iff.2 ⟨hb,h₃⟩⟩

/-- `half_opt_exists` without strong convexity: uniqueness of the support point in every nonzero
direction suffices. -/
theorem half_opt_exists_of_unique {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    (huniq : ∀ p x, p ≠ 0 → Supports S p x → x = atom p) (ho : SupportOracle S atom)
    (y u : E) (hu : ‖u‖=1) {h : ℝ} (hh : 0 < h) : ∃ p ∈ halfSet u h, p=halfProj u h (y-atom p) := by
  let P := fun s : E => halfProj u h (y-s)
  let F := fun s : E => atomModel y (P s) s
  have hF : Continuous F := by dsimp [F,P,halfProj,atomModel]; fun_prop
  obtain ⟨s,hsm,hmax⟩ := hK.exists_isMaxOn ⟨atom 0,(ho 0).1⟩ hF.continuousOn
  let p := P s
  have hp : p ∈ halfSet u h := half_proj_mem hu ..
  have support : Supports S p s := by
    refine ⟨hsm,fun z hz => ?_⟩
    by_contra! hlt
    let d := z-s
    let k := ⟪p,d⟫_ℝ
    have hk : 0 < k := by dsimp [k,d]; rw [inner_sub_right]; linarith
    let θ := min 1 (k/(2*(‖d‖^2+1)))
    have hden : 0 < 2*(‖d‖^2+1) := by positivity
    have hθ : 0 < θ := lt_min zero_lt_one (div_pos hk hden)
    have hθ' : θ*(2*(‖d‖^2+1)) ≤ k := (le_div_iff₀ hden).mp (min_le_right ..)
    let t := s+θ • d
    have ht : t ∈ S := by
      have ht := hc hsm hz (sub_nonneg.mpr (min_le_left ..) : 0 ≤ 1-θ) hθ.le (by ring)
      convert ht using 1; dsimp [t,d]; module
    have hdiff : t-s=θ • d := by dsimp [t]; abel
    have hlip : ‖p-P t‖ ≤ ‖t-s‖ := by
      simpa only [show (y-s)-(y-t)=t-s by abel] using half_proj_lip hu h (y-s) (y-t)
    have hlb := half_proj_growth hu h (y-s) (P t) (half_proj_mem hu h (y-t))
    change ‖p-(y-s)‖^2+‖P t-p‖^2 ≤ _ at hlb
    have hmin : atomModel y p s ≤ atomModel y (P t) s := by
      rw [atom_square,atom_square]; linarith [sq_nonneg ‖P t-p‖]
    have hx := hmax ht
    change atomModel y (P t) t ≤ atomModel y p s at hx
    have hident : atomModel y (P t) t = atomModel y (P t) s+⟪P t,t-s⟫_ℝ := by
      unfold atomModel; rw [inner_sub_right,inner_sub_left,inner_sub_left,
        real_inner_comm t (P t),real_inner_comm s (P t)]; ring
    rw [hident] at hx
    have hCS := real_inner_le_norm (p-P t) (t-s)
    have hb := mul_le_mul_of_nonneg_right hlip (norm_nonneg (t-s))
    rw [inner_sub_left] at hCS
    have hh' : ⟪p,t-s⟫_ℝ ≤ ‖t-s‖^2 := by nlinarith only [hCS,hb,hx,hmin]
    rw [hdiff,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.le] at hh'
    have hsmall : k ≤ θ*‖d‖^2 := (mul_le_mul_iff_right₀ hθ).mp (by nlinarith only [hh'] : θ*k ≤ θ*(θ*‖d‖^2))
    linarith [show 0 ≤ θ*‖d‖^2 by positivity]
  have hn : 0 < ‖p‖ := hh.trans_le ((show h ≤ ⟪u,p⟫_ℝ from hp).trans (by simpa [hu] using real_inner_le_norm u p))
  have he' : s = atom p := huniq p s (norm_pos_iff.1 hn) support
  exact ⟨p,hp,by rw [← he']⟩






theorem levelsG_bound {S : Set E} {atom : E → E} {D r ℓ : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hK : IsCompact S) (hc : Convex ℝ S)
    (huniq : ∀ p x, p ≠ 0 → Supports S p x → x = atom p) (ho : SupportOracle S atom)
    (Bf δf : ℝ → ℝ) (hB : ∀ j : ℕ, 0 < Bf (height D j)) (hδ : ∀ j : ℕ, 0 ≤ δf (height D j))
    (y c x u : E) (hu : ‖u‖=1) (hy : y-c=ℓ • u) (hx : x ∈ S)
    (hball : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S=D)
    (hmodel : ∀ j : ℕ, DualModel atom y u (height D j) (Bf (height D j)) (δf (height D j)))
    (herr : ∀ j : ℕ, (ucLength (Bf (height D j)):ℝ) * δf (height D j) ≤ (D/r*height D j)^2/8)
    (j : ℕ) (p : E) (hp : p=halfProj u (height D j) (y-atom p)) :
    let h := height D j; let χ := D/r
    let out := levelsG atom y c x u D Bf j; let st := out.1
    let ps := halfProj u h (y-st.avg)
    st.avg ∈ S ∧ st.w ∈ halfSet u h ∧ ‖st.w-p‖ ≤ χ*h ∧ ‖ps-p‖ ≤ χ*h ∧
      2*(dualValue atom y st.w-atomModel y ps st.avg) ≤ (χ*h)^2 ∧
      out.2 = ∑ i ∈ Finset.range (j+1), ucLength (Bf (height D i)) := by
  let χ := D/r
  have hχ : 2 ≤ χ := (le_div_iff₀ hr).2 ((inball_diam hK hr hu hball).trans_eq hdiam)
  have hχ₀ : 0 < χ := by linarith
  have hcc : c ∈ S := hball (Metric.mem_closedBall_self hr.le)
  have hdist (z : E) (hz : z ∈ S) (w : E) (hw : w ∈ S) : ‖z-w‖ ≤ D := by
    simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hz hw
  induction j generalizing p with
  | zero =>
    have hp' : p = halfProj u D (y-atom p) := by rw [height_zero] at hp; exact hp
    let p₀ := halfProj u D (y-x)
    have hd : ‖p₀-p‖ ≤ D := by
      calc _ = ‖halfProj u D (y-x)-halfProj u D (y-atom p)‖ := congrArg (fun z => ‖p₀-z‖) hp'
           _ ≤ ‖(y-x)-(y-atom p)‖ := half_proj_lip hu ..
           _ = ‖atom p-x‖ := by congr 1; abel
           _ ≤ D := hdist _ (ho p).1 x hx
    have hB0 := hB 0; have hδ0 := hδ 0; have hm0 := hmodel 0; have he0 := herr 0
    simp only [height_zero] at hB0 hδ0 hm0 he0
    have hi := stage_radius_err (N := ucLength (Bf D)) hB0 hδ0 hc ho y c u p₀ p hu hcc
      (half_proj_mem hu ..) hm0 hp' (show 0 ≤ χ*D by positivity)
      (by nlinarith only [hd,mul_le_mul_of_nonneg_right hχ hD.le,hD.le])
      (ucLength_mass hB0) he0
    obtain ⟨hm,hw,hn,h₁,h₂,h₃⟩ := hi
    simp only [height_zero,levelsG, Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    exact ⟨hm,hw,h₁,h₂,h₃,hn⟩
  | succ j ih =>
    let h := height D (j+1); let H := height D j
    let prev := levelsG atom y c x u D Bf j
    have rel : 2*h=H := height_halves D j
    have hh : 0 < h := height_pos hD _
    obtain ⟨q,_,hq⟩ := half_opt_exists_of_unique hK hc huniq ho y u hu (height_pos hD j)
    obtain ⟨_,hw',hwq,_,_,hcnt⟩ := ih q hq
    have hq' : q=halfProj u (2*h) (y-atom q) := rel.symm ▸ hq
    have hm := opt_movement ho hu hy hr hh hD.le hball (fun v hv => hdist v hv c hcc) hp hq'
    change ‖q-p‖ ≤ 4*χ*h at hm; change ‖prev.1.w-q‖ ≤ χ*H at hwq
    have hin : ‖prev.1.w-p‖ ≤ 7*(χ*h) := by
      rw [← rel] at hwq
      nlinarith only [hwq,hm,norm_sub_le_norm_sub_add_norm_sub prev.1.w q p,mul_nonneg hχ₀.le hh.le]
    have hw : prev.1.w ∈ halfSet u h := (show h ≤ H by linarith).trans (show H ≤ ⟪u,prev.1.w⟫_ℝ from hw')
    obtain ⟨hm',hw'',hn,h₁,h₂,h₃⟩ := stage_radius_err (N := ucLength (Bf h)) (hB (j+1)) (hδ (j+1))
      hc ho y c u prev.1.w p hu hcc hw (hmodel (j+1)) hp (by positivity) hin
      (ucLength_mass (hB (j+1))) (herr (j+1))
    refine ⟨hm',hw'',h₁,h₂,h₃,?_⟩; change prev.2 + _ = _
    rw [Finset.sum_range_succ,hcnt,hn]

/-- Accuracy and work of the inexact-model inner solver. -/
theorem innerSolveG_bound {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    (huniq : ∀ p x, p ≠ 0 → Supports S p x → x = atom p) (ho : SupportOracle S atom)
    {D r e : ℝ} (Bf δf : ℝ → ℝ) (hB : ∀ j : ℕ, 0 < Bf (height D j)) (hδ : ∀ j : ℕ, 0 ≤ δf (height D j))
    (hmodel : ∀ (y u : E), ‖u‖=1 → ∀ j : ℕ,
      DualModel atom y u (height D j) (Bf (height D j)) (δf (height D j)))
    (herr : ∀ j : ℕ, (ucLength (Bf (height D j)):ℝ) * δf (height D j) ≤ (D/r*height D j)^2/8)
    (y c x : E) (hx : x ∈ S) (hr : 0<r) (hball : Metric.closedBall c r ⊆ S)
    (hdiam : Metric.diam S=D) (he : 0<e) (heD : e ≤ D) :
    let out := innerSolveG atom y c x r D e Bf
    out.1 ∈ S ∧ (∀ v ∈ S, qval y out.1 ≤ qval y v + e^2/2) ∧
      (out.2:ℝ) ≤ ∑ j ∈ Finset.range (lastLevel D (e/(D/r*(D/r+2)))+1),
        (ucLength (Bf (height D j)):ℝ) := by
  classical
  have hcc : c ∈ S := hball (Metric.mem_closedBall_self hr.le)
  have hD := he.trans_le heD
  by_cases heq : y=c
  · simp only [innerSolveG,ite_eq_left heq,hcc,true_and,Nat.cast_zero]; constructor
    · intro v hv; subst y; simp [qval]; positivity
    · positivity
  let u := ‖y-c‖⁻¹ • (y-c); let χ := D/r; let cut := e/(χ*(χ+2)); let J := lastLevel D cut
  let h := height D J
  let out := levelsG atom y c x u D Bf J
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
  obtain ⟨p,_,hp⟩ := half_opt_exists_of_unique hK hc huniq ho y u hu hh
  have hdist (v : E) (hv : v∈S) : ‖v-c‖ ≤ D := by
    simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hv hcc
  have hang := opt_angle ho hu hy hr hh hball hdist hp
  obtain ⟨hm,_,_,hd,hgap,hcnt⟩ := levelsG_bound hr hD hK hc huniq ho Bf δf hB hδ y c x u hu hy hx
    hball hdiam (hmodel y u hu) herr J p hp
  simp only [innerSolveG,ite_eq_right heq]; change segProj y c out.1.avg ∈ S ∧ _
  refine ⟨seg_mem hc y hcc hm,?_,?_⟩
  · intro v hv
    have hb := level_primal ho hu hy hℓ hh hχ hang hd hgap v hv
    exact hb.trans (by linarith only [(sq_le_sq₀ (by positivity) he.le).2 hstop])
  · change (out.2:ℝ) ≤ _; rw [hcnt,Nat.cast_sum]

end Lemmata.LinearOracleStronglyConvex.Proof
