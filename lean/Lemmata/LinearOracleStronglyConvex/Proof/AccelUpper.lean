module

public import Lemmata.LinearOracleStronglyConvex.Proof.AccelDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.CompactUpper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Certified projections with a dual witness -/

lemma cert_pair_eq (atom : E → E) (y c : E) (D α e : ℝ) :
    (certPair atom y c D α e).1=(certSolve atom y c D α e).1 ∧
      (certPair atom y c D α e).2.2=(certSolve atom y c D α e).2 := by
  classical
  by_cases h : y=c
  · simp [certPair,certSolve,h]
  · simp [certPair,certSolve,h]

/-- The observable test of `certSolve` succeeds at some probe (the first passing probe
exists); this is the part of `certified_projection_bound` that locates it. -/
lemma cert_index_good {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    {α D r e : ℝ} (ha : 0<α) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c : E) (hr : 0<r) (hb : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S=D)
    (he : 0<e) (heD : e≤D) (heq : y ≠ c) :
    ∃ j, projCert y (probes atom y c (‖y-c‖⁻¹ • (y-c)) D α j).point
      (probes atom y c (‖y-c‖⁻¹ • (y-c)) D α j).dir
      (atom (probes atom y c (‖y-c‖⁻¹ • (y-c)) D α j).dir) ≤ e^2/2 := by
  classical
  have hcc := hb (Metric.mem_closedBall_self hr.le); have hD := he.trans_le heD
  let u := ‖y-c‖⁻¹ • (y-c); let χ := D/r; let cut := e/(χ*(χ+2)); let J := lastLevel D cut
  have hℓ : 0<‖y-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hu : ‖u‖=1 := by simp [u,norm_smul,hℓ.ne']
  have hy : y-c=‖y-c‖ • u := by simp [u,smul_smul,hℓ.ne']
  have hχ : 2≤χ := (le_div_iff₀ hr).2 ((inball_diam hK hr hu hb).trans_eq hdiam)
  have hχ' : 0<χ := by linarith
  have hden : 1 ≤ χ*(χ+2) := by nlinarith [sq_nonneg χ]
  have hJ := (last_level_spec hD (show 0<cut by dsimp [cut]; positivity)
    ((div_le_self he.le hden).trans heD)).1
  have hstop : χ*(χ+2)*height D J ≤ e := by
    simpa [mul_comm] using (le_div_iff₀ (by positivity : 0<χ*(χ+2))).mp hJ
  have hh := height_pos hD J
  obtain ⟨p,_,hp⟩ := half_opt_exists hK hc hs ha ho y u hu hh
  have hdist (v : E) (hv : v∈S) : ‖v-c‖ ≤ D := by
    simpa only [dist_eq_norm,hdiam] using Metric.dist_le_diam_of_mem hK.isBounded hv hcc
  have hang := opt_angle ho hu hy hr hh hb hdist hp
  obtain ⟨_,_,_,hd,hgap,_⟩ := levels_bound ha hr hD hK hc hs ho y c c u hu hy hcc hb hdiam J p hp
  refine ⟨J+1,?_⟩
  change projCert y (probes atom y c u D α (J+1)).point (probes atom y c u D α (J+1)).dir
    (atom (probes atom y c u D α (J+1)).dir) ≤ e^2/2
  rw [probes_next atom y c u hD ha]
  refine (level_certificate hu hy hℓ hh hχ hang hd hgap).trans ?_
  have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) hh.le : 0≤χ*(χ+2)*height D J) he.le).2 hstop
  linarith only [hsq]

/-- The certified projection returns a feasible point and a dual witness whose
primal–dual certificate is at most `e²/2`, with the cost of `certSolve`. -/
lemma cert_pair_spec {S : Set E} {atom : E → E} (hK : IsCompact S) (hc : Convex ℝ S)
    {α D r e : ℝ} (ha : 0<α) (hs : Curved S α) (ho : SupportOracle S atom)
    (y c : E) (hr : 0<r) (hb : Metric.closedBall c r ⊆ S) (hdiam : Metric.diam S=D)
    (he : 0<e) (heD : e≤D) :
    (certPair atom y c D α e).1 ∈ S ∧
      qval y (certPair atom y c D α e).1+dualValue atom y (certPair atom y c D α e).2.1 ≤ e^2/2 ∧
      ((certPair atom y c D α e).2.2:ℝ) ≤ 1+256*(1+D/r)*Real.sqrt (α⁻¹/e) := by
  classical
  obtain ⟨h1,h2⟩ := cert_pair_eq atom y c D α e
  obtain ⟨hm,_,hcnt⟩ := certified_projection_bound hK hc ha hs ho y c hr hb hdiam he heD
  refine ⟨h1 ▸ hm,?_,h2 ▸ hcnt⟩
  by_cases heq : y=c
  · subst heq
    simp [certPair,qval,dualValue,atomModel]
    positivity
  · obtain ⟨j₀,hj₀⟩ := cert_index_good hK hc ha hs ho y c hr hb hdiam he heD heq
    let seq := probes atom y c (‖y-c‖⁻¹ • (y-c)) D α
    let good := {j : ℕ | projCert y (seq j).point (seq j).dir (atom (seq j).dir) ≤ e^2/2}
    have hj : sInf good ∈ good := Nat.sInf_mem ⟨j₀,hj₀⟩
    let j := sInf good
    let P := (seq j).point; let p := (seq j).dir
    have hcert : min (qval y P) (qval y P+atomModel y p (atom p)) ≤ e^2/2 := hj
    have hgoal : certPair atom y c D α e=(P,(if qval y P ≤ qval y P+atomModel y p (atom p) then 0 else p),
        (seq j).spent+1) := by
      unfold certPair; rw [ite_eq_right heq]
    rw [hgoal]; dsimp only
    split_ifs with hmin
    · rw [min_eq_left hmin] at hcert
      simp only [dualValue,atomModel,norm_zero,inner_zero_right]; linarith only [hcert]
    · rw [min_eq_right (le_of_not_ge hmin)] at hcert
      unfold dualValue; linarith only [hcert]

/-- The certificate gives an exact three-point inequality with center `y-p`. -/
lemma cert_three_point {S : Set E} {atom : E → E} (ho : SupportOracle S atom) (y z p : E)
    {x : E} (hx : x ∈ S) :
    qval y z+‖x-(y-p)‖^2/2 ≤ qval y x+(qval y z+dualValue atom y p) := by
  have hd := atom_le_dual ho y p hx
  rw [atom_square] at hd
  have he : ‖x-(y-p)‖=‖p-(y-x)‖ := by congr 1; abel
  rw [he]; linarith only [hd]

/-- `β` times the model of a gradient-shifted target. -/
lemma qval_shift (v w q : E) {β : ℝ} (hβ : 0<β) :
    β*qval (v-β⁻¹ • q) w=β/2*‖w-v‖^2+⟪q,w-v⟫_ℝ+‖q‖^2/(2*β) := by
  unfold qval
  rw [show w-(v-β⁻¹ • q)=(w-v)+β⁻¹ • q by abel,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hβ),real_inner_comm (w-v) q]
  field_simp

/-! ### One accelerated step -/

/-- The scalar recursion of one step, for any feasible comparator `x`: smoothness at
the gradient point, convexity toward `y` and `x`, and the certified three-point
inequality with additive error `δ`. -/
lemma acc_step_ineq {f : E → ℝ} {g : E → E} {L γ β δ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hβ : 0<β) (hLγ : L*γ ≤ β)
    (hu : ∀ x z, f z ≤ model f g L x z) (hcv : ∀ x z, f x+⟪g x,z-x⟫_ℝ ≤ f z)
    (y v x x' v' z : E) (hz : z=(1-γ) • y+γ • v)
    (hcert : qval (v-β⁻¹ • g z) x'+‖x-v'‖^2/2 ≤ qval (v-β⁻¹ • g z) x+δ) :
    f ((1-γ) • y+γ • x')-f x ≤ (1-γ)*(f y-f x)+γ*β/2*(‖x-v‖^2-‖x-v'‖^2)+γ*β*δ := by
  have h1 := hu z ((1-γ) • y+γ • x')
  unfold model at h1
  have hyz : (1-γ) • y+γ • x'-z=γ • (x'-v) := by rw [hz]; module
  rw [hyz,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ0,mul_pow] at h1
  have h2 := hcv z y
  have h3 := hcv z x
  have hrel : (1-γ)*⟪g z,y-z⟫_ℝ+γ*⟪g z,v-z⟫_ℝ=0 := by
    have h0 : (1-γ) • (y-z)+γ • (v-z)=0 := by rw [hz]; module
    have h := congrArg (fun q => ⟪g z,q⟫_ℝ) h0
    simpa only [inner_add_right,real_inner_smul_right,inner_zero_right] using h
  have hq1 := qval_shift v x' (g z) hβ
  have hq2 := qval_shift v x (g z) hβ
  have hc' := mul_le_mul_of_nonneg_left hcert hβ.le
  have hxv : ⟪g z,x-v⟫_ℝ=⟪g z,x-z⟫_ℝ-⟪g z,v-z⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hD : β/2*‖x'-v‖^2+⟪g z,x'-v⟫_ℝ+β/2*‖x-v'‖^2 ≤
      β/2*‖x-v‖^2+(⟪g z,x-z⟫_ℝ-⟪g z,v-z⟫_ℝ)+β*δ := by
    rw [mul_add,mul_add,hq1,hq2,hxv] at hc'; linarith only [hc']
  have p1 := mul_le_mul_of_nonneg_left hD hγ0
  have p2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hγ1)
  have p3 := mul_le_mul_of_nonneg_left h3 hγ0
  have p4 : 0 ≤ (β-L*γ)*γ*‖x'-v‖^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hLγ) hγ0) (sq_nonneg _)
  nlinarith only [h1,p1,p2,p3,p4,hrel]

/-- One step of a phase, for a feasible comparator `x`: feasibility, oracle counts,
and the potential `k(k+1)/2·(f y-f x)+L‖x-v‖²` grows by at most `L e²`. -/
lemma acc_step_bound {S : Set E} {f : E → ℝ} {g atom : E → E} {L α D r e : ℝ}
    (hLp : 0<L) (hK : IsCompact S) (hc : Convex ℝ S) (ha : 0<α) (hs : Curved S α)
    (ho : SupportOracle S atom) (hdiam : Metric.diam S=D)
    (hu : ∀ x z, f z ≤ model f g L x z) (hcv : ∀ x z, f x+⟪g x,z-x⟫_ℝ ≤ f z)
    {c : E} (hr : 0<r) (hb : Metric.closedBall c r ⊆ S) (he : 0<e) (heD : e≤D)
    (k : ℕ) (st : AccState E) (hy : st.y ∈ S) {x : E} (hx : x ∈ S) :
    let nx := accStep atom g c L α D e k st
    nx.y ∈ S ∧ nx.grads=st.grads+1 ∧
      (nx.atoms:ℝ) ≤ st.atoms+(1+256*(1+D/r)*Real.sqrt (α⁻¹/e)) ∧
      ((k:ℝ)+1)*((k:ℝ)+2)/2*(f nx.y-f x)+L*‖x-nx.v‖^2 ≤
        (k:ℝ)*((k:ℝ)+1)/2*(f st.y-f x)+L*‖x-st.v‖^2+L*e^2 := by
  intro nx
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  let γ : ℝ := 2/((k:ℝ)+2); let β : ℝ := 2*L/((k:ℝ)+1)
  let z := (1-γ) • st.y+γ • st.v; let t := st.v-β⁻¹ • g z
  obtain ⟨hxm,hcert,hcnt⟩ := cert_pair_spec hK hc ha hs ho t c hr hb hdiam he heD
  have hny : nx.y=(1-γ) • st.y+γ • (certPair atom t c D α e).1 := rfl
  have hnv : nx.v=t-(certPair atom t c D α e).2.1 := rfl
  have hna : nx.atoms=st.atoms+(certPair atom t c D α e).2.2 := rfl
  have hng : nx.grads=st.grads+1 := rfl
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by
    change 2/((k:ℝ)+2) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hβ : 0<β := by positivity
  have hLγ : L*γ ≤ β := by
    change L*(2/((k:ℝ)+2)) ≤ 2*L/((k:ℝ)+1)
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 := cert_three_point ho t (certPair atom t c D α e).1 (certPair atom t c D α e).2.1 hx
  have hstar := acc_step_ineq hγ0 hγ1 hβ hLγ hu hcv st.y st.v x (certPair atom t c D α e).1
    (t-(certPair atom t c D α e).2.1) z rfl
    (by linarith only [h3,hcert] : qval t (certPair atom t c D α e).1
      +‖x-(t-(certPair atom t c D α e).2.1)‖^2/2 ≤ qval t x+e^2/2)
  refine ⟨?_,hng,?_,?_⟩
  · rw [hny]; exact hc hy hxm (sub_nonneg.mpr hγ1) hγ0 (by ring)
  · rw [hna]; push_cast; linarith only [hcnt]
  · rw [hny,hnv]
    have hW : 0 ≤ ((k:ℝ)+1)*((k:ℝ)+2)/2 := by positivity
    have e1 : ((k:ℝ)+1)*((k:ℝ)+2)/2*(1-γ)=(k:ℝ)*((k:ℝ)+1)/2 := by
      change _*(1-2/((k:ℝ)+2))=_; field_simp; ring
    have e2 : ((k:ℝ)+1)*((k:ℝ)+2)/2*(γ*β)=2*L := by
      change _*(2/((k:ℝ)+2)*(2*L/((k:ℝ)+1)))=_; field_simp
    have hmul := mul_le_mul_of_nonneg_left hstar hW
    set d := ‖x-st.v‖^2; set d' := ‖x-(t-(certPair atom t c D α e).2.1)‖^2
    have key : ((k:ℝ)+1)*((k:ℝ)+2)/2*((1-γ)*(f st.y-f x)+γ*β/2*(d-d')+γ*β*(e^2/2))
        =(k:ℝ)*((k:ℝ)+1)/2*(f st.y-f x)+L*(d-d')+L*e^2 := by
      linear_combination (f st.y-f x)*e1+((d-d')/2+e^2/2)*e2
    linarith only [hmul,key]

/-! ### Phases and restarts -/

lemma acc_phase_bound {S : Set E} {f : E → ℝ} {g atom : E → E} {L α D r e : ℝ}
    (hLp : 0<L) (hK : IsCompact S) (hc : Convex ℝ S) (ha : 0<α) (hs : Curved S α)
    (ho : SupportOracle S atom) (hdiam : Metric.diam S=D)
    (hu : ∀ x z, f z ≤ model f g L x z) (hcv : ∀ x z, f x+⟪g x,z-x⟫_ℝ ≤ f z)
    {c : E} (hr : 0<r) (hb : Metric.closedBall c r ⊆ S) (he : 0<e) (heD : e≤D)
    (st₀ : AccState E) (hy : st₀.y ∈ S) {x : E} (hx : x ∈ S) (k : ℕ) :
    let st := accPhase atom g c L α D e st₀ k
    st.y ∈ S ∧ st.grads=st₀.grads+k ∧
      (st.atoms:ℝ) ≤ st₀.atoms+k*(1+256*(1+D/r)*Real.sqrt (α⁻¹/e)) ∧
      (k:ℝ)*((k:ℝ)+1)/2*(f st.y-f x)+L*‖x-st.v‖^2 ≤ L*‖x-st₀.v‖^2+k*(L*e^2) := by
  induction k with
  | zero => simp [accPhase,hy]
  | succ k ih =>
    obtain ⟨hy',hg',ha',hp'⟩ := ih
    obtain ⟨hy'',hg'',ha'',hp''⟩ := acc_step_bound hLp hK hc ha hs ho hdiam hu hcv hr hb he heD k
      (accPhase atom g c L α D e st₀ k) hy' hx
    refine ⟨hy'',?_,?_,?_⟩
    · change (accStep atom g c L α D e k (accPhase atom g c L α D e st₀ k)).grads=_
      rw [hg'',hg']; ring
    · change ((accStep atom g c L α D e k (accPhase atom g c L α D e st₀ k)).atoms:ℝ) ≤ _
      push_cast; linarith only [ha',ha'']
    · change ((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1)/2*(f (accStep atom g c L α D e k
        (accPhase atom g c L α D e st₀ k)).y-f x)+L*‖x-(accStep atom g c L α D e k
        (accPhase atom g c L α D e st₀ k)).v‖^2 ≤ _
      have h2 : ((k:ℝ)+1+1)=(k:ℝ)+2 := by ring
      push_cast; rw [h2]; linarith only [hp',hp'']

lemma acc_length_spec {κ : ℝ} (hκ : 1 ≤ κ) :
    1 ≤ accLength κ ∧ 16*κ ≤ (accLength κ:ℝ)*((accLength κ:ℝ)+1) ∧
      (accLength κ:ℝ) ≤ 5*Real.sqrt κ := by
  have hs1 : 1 ≤ Real.sqrt κ := by rw [Real.one_le_sqrt]; exact hκ
  have hsq : Real.sqrt κ^2=κ := Real.sq_sqrt (by linarith)
  have hge : 4*Real.sqrt κ ≤ (accLength κ:ℝ) := Nat.le_ceil _
  have hlt : (accLength κ:ℝ) < 4*Real.sqrt κ+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_,?_,by linarith⟩
  · have : (0:ℝ) < accLength κ := by linarith
    exact_mod_cast this
  · nlinarith [hge,hsq]

lemma acc_tol_spec {L D H : ℝ} (hL : 0<L) (hD : 0<D) (hH : 0<H) (N s : ℕ) :
    0 < accTol L D H N s ∧ accTol L D H N s ≤ D ∧
      accTol L D H N s^2 ≤ ((N:ℝ)+1)*(H/2^s)/(8*L) := by
  have hq : 0 < ((N:ℝ)+1)*(H/2^s)/(8*L) := by positivity
  unfold accTol
  refine ⟨lt_min hD (Real.sqrt_pos.mpr hq),min_le_left _ _,?_⟩
  have h0 : 0 ≤ min D (Real.sqrt (((N:ℝ)+1)*(H/2^s)/(8*L))) :=
    le_min hD.le (Real.sqrt_nonneg _)
  calc min D (Real.sqrt (((N:ℝ)+1)*(H/2^s)/(8*L)))^2
      ≤ Real.sqrt (((N:ℝ)+1)*(H/2^s)/(8*L))^2 :=
        pow_le_pow_left₀ h0 (min_le_right _ _) 2
    _ = _ := Real.sq_sqrt hq.le

/-- Every completed phase halves the gap to the minimizer `xs`. -/
lemma acc_run_bound {S : Set E} {f : E → ℝ} {g atom : E → E} {L μ α D r : ℝ}
    (hμ : 0<μ) (hL : μ≤L) (hD : 0<D) (hK : IsCompact S) (hc : Convex ℝ S) (ha : 0<α)
    (hs : Curved S α) (ho : SupportOracle S atom) (hdiam : Metric.diam S=D)
    (hu : ∀ x z, f z ≤ model f g L x z) (hcv : ∀ x z, f x+⟪g x,z-x⟫_ℝ ≤ f z)
    {c : E} (hr : 0<r) (hb : Metric.closedBall c r ⊆ S)
    {xs : E} (hxs : xs ∈ S) (hsc : ∀ p ∈ S, μ/2*‖xs-p‖^2 ≤ f p-f xs)
    (start : E) (h₀ : start ∈ S) (hinit : f start-f xs ≤ L*D^2/2) (s : ℕ) :
    let N := accLength (L/μ); let H := L*D^2/2; let st := accRun atom g c L α D H N start s
    st.y ∈ S ∧ f st.y-f xs ≤ H/2^s ∧ st.grads=1+N*s ∧
      (st.atoms:ℝ) ≤ 2+∑ i ∈ Finset.range s,
        (N:ℝ)*(1+256*(1+D/r)*Real.sqrt (α⁻¹/accTol L D H N i)) := by
  intro N H
  have hLp := hμ.trans_le hL
  have hH : 0<H := by positivity
  have hκ : 1 ≤ L/μ := (one_le_div hμ).2 hL
  obtain ⟨hN1,hN16,_⟩ := acc_length_spec hκ
  change 1 ≤ N at hN1; change 16*(L/μ) ≤ (N:ℝ)*((N:ℝ)+1) at hN16
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hN1
  induction s with
  | zero =>
    refine ⟨h₀,?_,?_,?_⟩
    · change f start-f xs ≤ H/2^0; simpa using hinit
    · change 1=1+N*0; ring
    · change ((2:ℕ):ℝ) ≤ 2+∑ i ∈ Finset.range 0, _; simp
  | succ s ih =>
    obtain ⟨hy,hgap,hgr,hat⟩ := ih
    set prev := accRun atom g c L α D H N start s with hprev
    obtain ⟨he,heD,he2⟩ := acc_tol_spec hLp hD hH N s
    set e := accTol L D H N s with hedef
    obtain ⟨hy',hg',ha',hp'⟩ := acc_phase_bound hLp hK hc ha hs ho hdiam hu hcv hr hb he heD
      ⟨prev.y,prev.y,prev.atoms,prev.grads⟩ hy hxs N
    set st := accPhase atom g c L α D e ⟨prev.y,prev.y,prev.atoms,prev.grads⟩ N with hst
    have hrun : accRun atom g c L α D H N start (s+1)=⟨st.y,st.y,st.atoms,st.grads⟩ := rfl
    rw [hrun]
    refine ⟨hy',?_,?_,?_⟩
    · -- gap halving
      set Δ := H/2^s
      have hd0 : μ/2*‖xs-prev.y‖^2 ≤ Δ := (hsc prev.y hy).trans hgap
      have hd0' : L*‖xs-prev.y‖^2 ≤ 2*(L/μ)*Δ := by
        have : ‖xs-prev.y‖^2 ≤ 2*Δ/μ := by
          rw [le_div_iff₀ hμ]; linarith only [hd0]
        calc L*‖xs-prev.y‖^2 ≤ L*(2*Δ/μ) := mul_le_mul_of_nonneg_left this hLp.le
          _ = 2*(L/μ)*Δ := by ring
      have hP : 0 < (N:ℝ)*((N:ℝ)+1)/2 := by positivity
      have hΔ : 0 ≤ Δ := by positivity
      have he2' : (N:ℝ)*(L*e^2) ≤ (N:ℝ)*((N:ℝ)+1)*Δ/8 := by
        have h1 : L*e^2 ≤ ((N:ℝ)+1)*Δ/8 := by
          have := mul_le_mul_of_nonneg_left he2 hLp.le
          calc L*e^2 ≤ L*(((N:ℝ)+1)*Δ/(8*L)) := this
            _ = ((N:ℝ)+1)*Δ/8 := by field_simp
        calc (N:ℝ)*(L*e^2) ≤ (N:ℝ)*(((N:ℝ)+1)*Δ/8) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      have hκΔ : 2*(L/μ)*Δ ≤ (N:ℝ)*((N:ℝ)+1)*Δ/8 := by nlinarith only [hN16,hΔ]
      have hnorm : 0 ≤ L*‖xs-st.v‖^2 := by positivity
      have hsum : (N:ℝ)*((N:ℝ)+1)/2*(f st.y-f xs) ≤ (N:ℝ)*((N:ℝ)+1)/2*(Δ/2) := by
        nlinarith only [hp',hd0',he2',hκΔ,hnorm]
      have hfin := le_of_mul_le_mul_left hsum hP
      change f st.y-f xs ≤ H/2^(s+1)
      rw [pow_succ]; change f st.y-f xs ≤ Δ/2 at hfin
      calc f st.y-f xs ≤ Δ/2 := hfin
        _ = H/(2^s*2) := by ring
    · change st.grads=1+N*(s+1); rw [hg',hgr]; ring
    · change (st.atoms:ℝ) ≤ _
      rw [Finset.sum_range_succ]
      calc (st.atoms:ℝ) ≤ prev.atoms+N*(1+256*(1+D/r)*Real.sqrt (α⁻¹/e)) := ha'
        _ ≤ _ := by linarith only [hat]

/-! ### Oracle counts -/

lemma fourth_mul {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) : fourth (a*b)=fourth a*fourth b := by
  unfold fourth; rw [Real.sqrt_mul ha,Real.sqrt_mul (Real.sqrt_nonneg a)]

lemma fourth_mono {a b : ℝ} (h : a ≤ b) : fourth a ≤ fourth b :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma fourth_two_pow (n : ℕ) : fourth ((2:ℝ)^n)=fourth 2^n := by
  induction n with
  | zero => simp [fourth]
  | succ n ih => rw [pow_succ,fourth_mul (by positivity) (by norm_num),ih,pow_succ]

lemma fourth_pow_four {a : ℝ} (ha : 0 ≤ a) : fourth (a^4)=a := by
  unfold fourth
  rw [show a^4=(a^2)^2 by ring,Real.sqrt_sq (by positivity),Real.sqrt_sq ha]

lemma fourth_le_of_pow {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b^4) : fourth a ≤ b := by
  calc fourth a ≤ fourth (b^4) := fourth_mono h
    _ = b := fourth_pow_four hb

lemma sqrt_div_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a/Real.sqrt b)=fourth (a^2/b) := by
  unfold fourth; congr 1
  rw [Real.sqrt_div' _ hb,Real.sqrt_sq ha]

/-- Cost of a request in phase `s`: the cap at `D` and the phase-dependent part. -/
lemma acc_tol_cost {L D H α : ℝ} (hL : 0<L) (hH : 0<H) (ha : 0<α) (N s : ℕ) :
    Real.sqrt (α⁻¹/accTol L D H N s) ≤
      Real.sqrt (α⁻¹/D)+fourth (8*L/(α^2*((N:ℝ)+1)*H))*fourth 2^s := by
  have hq : 0 < ((N:ℝ)+1)*(H/2^s)/(8*L) := by positivity
  have h4 : 0 ≤ fourth (8*L/(α^2*((N:ℝ)+1)*H))*fourth 2^s :=
    mul_nonneg (fourth_nonneg _) (pow_nonneg (fourth_nonneg _) _)
  unfold accTol
  rcases le_or_gt D (Real.sqrt (((N:ℝ)+1)*(H/2^s)/(8*L))) with hle | hlt
  · rw [min_eq_left hle]; linarith only [h4]
  · rw [min_eq_right hlt.le,sqrt_div_sqrt (by positivity) hq.le,← fourth_two_pow,
      ← fourth_mul (by positivity) (by positivity)]
    have heq : (α⁻¹)^2/(((N:ℝ)+1)*(H/2^s)/(8*L))=8*L/(α^2*((N:ℝ)+1)*H)*2^s := by
      field_simp
    rw [heq]; linarith only [Real.sqrt_nonneg (α⁻¹/D)]

lemma fourth_two_ge : (1.189:ℝ) ≤ fourth 2 := by
  have h := fourth_pow (show (0:ℝ) ≤ 2 by norm_num)
  exact (pow_le_pow_iff_left₀ (by norm_num) (fourth_nonneg 2) (by decide : 4 ≠ 0)).mp
    (by rw [h]; norm_num)

/-- Backward geometric sum over the executed phases: the last phase had `H/2^(S-1) > ε`. -/
lemma acc_geom_sum {c ε H : ℝ} (hc : 0 ≤ c) (hε : 0<ε) (hH : 0<H) :
    fourth c*∑ i ∈ Finset.range (outerLength H (1/2) ε), fourth 2^i ≤
      fourth 2/(fourth 2-1)*fourth (c*H/ε) := by
  have hq := fourth_two_ge
  have hq1 : 0 < fourth 2-1 := by linarith
  have hR : 0 ≤ fourth 2/(fourth 2-1)*fourth (c*H/ε) :=
    mul_nonneg (div_nonneg (by linarith) hq1.le) (fourth_nonneg _)
  have hspec := (outer_length_spec hH (by norm_num : (1/2:ℝ)<1) hε).2
  cases hS : outerLength H (1/2) ε with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,mul_zero]; exact hR
  | succ m =>
    have hlast : ε < H*(1/2)^m := hspec m (by omega)
    have h2m : (2:ℝ)^m ≤ H/ε := by
      rw [le_div_iff₀ hε]; rw [one_div_pow] at hlast
      have := (lt_div_iff₀ (by positivity : (0:ℝ)<2^m)).mp (by simpa [div_eq_mul_inv] using hlast)
      linarith only [this]
    rw [geom_sum_eq (by linarith : fourth 2 ≠ 1)]
    have hgeom : (fourth 2^(m+1)-1)/(fourth 2-1) ≤ fourth 2^(m+1)/(fourth 2-1) :=
      div_le_div_of_nonneg_right (by linarith) hq1.le
    have hmono : fourth c*fourth 2^m ≤ fourth (c*H/ε) := by
      rw [← fourth_two_pow,← fourth_mul hc (by positivity)]
      exact fourth_mono (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2m hc)
    calc fourth c*((fourth 2^(m+1)-1)/(fourth 2-1)) ≤ fourth c*(fourth 2^(m+1)/(fourth 2-1)) :=
          mul_le_mul_of_nonneg_left hgeom (fourth_nonneg _)
      _ = fourth 2/(fourth 2-1)*(fourth c*fourth 2^m) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (div_nonneg (by linarith) hq1.le)

/-- `N·(N+1)^{-1/4} ≤ N^{3/4} ≤ 125^{1/4}κ^{3/8}` for `N ≤ 5√κ`. -/
lemma acc_N_fourth {κ : ℝ} (hκ : 1 ≤ κ) {N : ℕ} (hN : (N:ℝ) ≤ 5*Real.sqrt κ) :
    (N:ℝ)*fourth (1/((N:ℝ)+1)) ≤ fourth 125*fourth (κ*Real.sqrt κ) := by
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : Real.sqrt κ^2=κ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have h1 : (N:ℝ)^4*(1/((N:ℝ)+1)) ≤ (N:ℝ)^3 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]; nlinarith [pow_nonneg hN0 3]
  have h2 : (N:ℝ)^3 ≤ 125*(κ*Real.sqrt κ) := by
    have := pow_le_pow_left₀ hN0 hN 3
    calc (N:ℝ)^3 ≤ (5*Real.sqrt κ)^3 := this
      _ = 125*(Real.sqrt κ^2*Real.sqrt κ) := by ring
      _ = 125*(κ*Real.sqrt κ) := by rw [hsq]
  calc (N:ℝ)*fourth (1/((N:ℝ)+1)) = fourth ((N:ℝ)^4)*fourth (1/((N:ℝ)+1)) := by
        rw [fourth_pow_four hN0]
    _ = fourth ((N:ℝ)^4*(1/((N:ℝ)+1))) := (fourth_mul (by positivity) (by positivity)).symm
    _ ≤ fourth (125*(κ*Real.sqrt κ)) := fourth_mono (h1.trans h2)
    _ = fourth 125*fourth (κ*Real.sqrt κ) := fourth_mul (by norm_num) (by positivity)

/-- The closed form of the total number of calls. -/
lemma acc_total_closed {L μ α D ε r : ℝ} (hμ : 0<μ) (hL : μ ≤ L) (ha : 0<α) (hD : 0<D)
    (hε : 0<ε) (hr : 0<r) (hχ : D/r ≤ 128/(α*D)^3) (hαD : α*D ≤ 2) :
    let κ := L/μ; let N := accLength κ; let H := L*D^2/2; let S := outerLength H (1/2) ε
    2*(N:ℝ)*S+256*(1+D/r)*N*∑ i ∈ Finset.range S, Real.sqrt (α⁻¹/accTol L D H N i) ≤
      (1+128/(α*D)^3)*(4500*Real.sqrt (κ/(α*D))*Real.log (2+L*D^2/ε)
        +9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
  intro κ N H S
  have hLp := hμ.trans_le hL
  have hκ : 1 ≤ κ := (one_le_div hμ).2 hL
  have hH : 0<H := by positivity
  obtain ⟨_,_,hN5⟩ := acc_length_spec hκ
  change (N:ℝ) ≤ 5*Real.sqrt κ at hN5
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg S
  set χ := D/r with hχdef
  set X := 128/(α*D)^3 with hXdef
  have hχ0 : 0 ≤ χ := by positivity
  have hX : 0 ≤ X := by positivity
  set A := Real.sqrt (α⁻¹/D) with hAdef
  set c := 8*L/(α^2*((N:ℝ)+1)*H) with hcdef
  set q := fourth 2 with hqdef
  set lg := Real.log (2+L*D^2/ε) with hlgdef
  -- request costs
  have hsum : ∑ i ∈ Finset.range S, Real.sqrt (α⁻¹/accTol L D H N i) ≤
      (S:ℝ)*A+fourth c*∑ i ∈ Finset.range S, q^i := by
    calc ∑ i ∈ Finset.range S, Real.sqrt (α⁻¹/accTol L D H N i)
        ≤ ∑ i ∈ Finset.range S, (A+fourth c*q^i) :=
          Finset.sum_le_sum (fun i _ => acc_tol_cost hLp hH ha N i)
      _ = (S:ℝ)*A+fourth c*∑ i ∈ Finset.range S, q^i := by
          rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.mul_sum]
  have hgeom := acc_geom_sum (by positivity : 0 ≤ c) hε hH
  change fourth c*∑ i ∈ Finset.range S, q^i ≤ q/(q-1)*fourth (c*H/ε) at hgeom
  -- constants
  have hq := fourth_two_ge; change (1.189:ℝ) ≤ q at hq
  have hq1 : 0 < q-1 := by linarith
  have hqq : q/(q-1) ≤ 6.3 := by rw [div_le_iff₀ hq1]; linarith
  have h8 : fourth 8 ≤ 1.682 := fourth_le_of_pow (by norm_num) (by norm_num)
  have h125 : fourth 125 ≤ 3.344 := fourth_le_of_pow (by norm_num) (by norm_num)
  have hcH : c*H/ε=8*((1/((N:ℝ)+1))*(L/(α^2*ε))) := by
    rw [hcdef]; field_simp
  have hF : (N:ℝ)*fourth (c*H/ε) ≤ fourth 8*(fourth 125*fourth (κ*Real.sqrt κ))*fourth (L/(α^2*ε)) := by
    rw [hcH,fourth_mul (by norm_num) (by positivity),fourth_mul (by positivity) (by positivity)]
    have hNf := acc_N_fourth hκ hN5
    have h0 : 0 ≤ fourth (L/(α^2*ε)) := fourth_nonneg _
    have h8' : 0 ≤ fourth 8 := fourth_nonneg _
    calc (N:ℝ)*(fourth 8*(fourth (1/((N:ℝ)+1))*fourth (L/(α^2*ε))))
        = fourth 8*((N:ℝ)*fourth (1/((N:ℝ)+1)))*fourth (L/(α^2*ε)) := by ring
      _ ≤ fourth 8*(fourth 125*fourth (κ*Real.sqrt κ))*fourth (L/(α^2*ε)) := by gcongr
  -- term two
  have hT2 : 256*(1+χ)*N*(fourth c*∑ i ∈ Finset.range S, q^i) ≤
      (1+X)*(9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
    have hk0 : 0 ≤ fourth (κ*Real.sqrt κ) := fourth_nonneg _
    have hl0 : 0 ≤ fourth (L/(α^2*ε)) := fourth_nonneg _
    have hc0 : 0 ≤ fourth c*∑ i ∈ Finset.range S, q^i :=
      mul_nonneg (fourth_nonneg _) (Finset.sum_nonneg (fun i _ => pow_nonneg (fourth_nonneg _) i))
    have hqd : 0 ≤ q/(q-1) := div_nonneg (by linarith) hq1.le
    have step1 : 256*(1+χ)*N*(fourth c*∑ i ∈ Finset.range S, q^i) ≤
        256*(1+X)*(q/(q-1))*((N:ℝ)*fourth (c*H/ε)) := by
      have h_a : 256*(1+χ)*(N:ℝ) ≤ 256*(1+X)*N := by gcongr
      calc 256*(1+χ)*N*(fourth c*∑ i ∈ Finset.range S, q^i)
          ≤ 256*(1+X)*N*(q/(q-1)*fourth (c*H/ε)) :=
            mul_le_mul h_a hgeom hc0 (by positivity)
        _ = 256*(1+X)*(q/(q-1))*((N:ℝ)*fourth (c*H/ε)) := by ring
    have step2 : 256*(1+X)*(q/(q-1))*((N:ℝ)*fourth (c*H/ε)) ≤
        256*(1+X)*6.3*(1.682*(3.344*fourth (κ*Real.sqrt κ))*fourth (L/(α^2*ε))) := by
      have hm1 : fourth 125*fourth (κ*Real.sqrt κ) ≤ 3.344*fourth (κ*Real.sqrt κ) :=
        mul_le_mul_of_nonneg_right h125 hk0
      have hm2 : fourth 8*(fourth 125*fourth (κ*Real.sqrt κ)) ≤ 1.682*(3.344*fourth (κ*Real.sqrt κ)) :=
        mul_le_mul h8 hm1 (mul_nonneg (fourth_nonneg _) hk0) (by norm_num)
      have hF' : (N:ℝ)*fourth (c*H/ε) ≤ 1.682*(3.344*fourth (κ*Real.sqrt κ))*fourth (L/(α^2*ε)) :=
        hF.trans (mul_le_mul_of_nonneg_right hm2 hl0)
      have hNF : 0 ≤ (N:ℝ)*fourth (c*H/ε) := mul_nonneg hN0 (fourth_nonneg _)
      have hX1 : 0 ≤ 256*(1+X) := by positivity
      calc 256*(1+X)*(q/(q-1))*((N:ℝ)*fourth (c*H/ε))
          ≤ 256*(1+X)*6.3*((N:ℝ)*fourth (c*H/ε)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq hX1) hNF
        _ ≤ _ := mul_le_mul_of_nonneg_left hF' (by positivity)
    calc _ ≤ _ := step1.trans step2
      _ ≤ (1+X)*(9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
          have hp : 0 ≤ (1+X)*(fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by positivity
          nlinarith only [hp]
  -- term one
  have hA : 0.7 ≤ A := by
    rw [hAdef,Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ hD]
    have : α*D*α⁻¹ = D := by field_simp
    nlinarith [inv_pos.mpr ha]
  have hlg : 0.69 ≤ lg := by
    have h2 := Real.log_two_gt_d9
    have hm := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [show 0 ≤ L*D^2/ε by positivity] :
      (2:ℝ) ≤ 2+L*D^2/ε)
    linarith only [h2,hm]
  have hS1 : (S:ℝ) ≤ 1+2*lg := by
    have h := outer_grad_work hH (by norm_num : (0:ℝ)<1/2) (le_refl (1/2:ℝ)) hε
    have h12 : (1:ℝ)-1/2=1/2 := by norm_num
    rw [h12] at h
    have h2H : 2*H/ε=L*D^2/ε := by rw [show H=L*D^2/2 from rfl]; ring
    rw [h2H,show ((1:ℝ)/2)⁻¹=2 by norm_num] at h
    exact h
  have hS2 : (S:ℝ) ≤ 3.45*lg := by nlinarith only [hS1,hlg]
  have hY : 2+256*(1+χ)*A ≤ 259*(1+X)*A := by nlinarith only [hA,hχ,hχ0,hX]
  have hκA : Real.sqrt κ*A=Real.sqrt (κ/(α*D)) := by
    rw [hAdef,← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hT1 : 2*(N:ℝ)*S+256*(1+χ)*N*((S:ℝ)*A) ≤ (1+X)*(4500*Real.sqrt (κ/(α*D))*lg) := by
    have hNS : (N:ℝ)*S ≤ 5*Real.sqrt κ*(3.45*lg) := mul_le_mul hN5 hS2 hS0 (by positivity)
    have hY0 : 0 ≤ 2+256*(1+χ)*A := by positivity
    have hprod := mul_le_mul hNS hY (by positivity) (by positivity)
    have hlg0 : 0 ≤ lg := by linarith
    have hfin : 5*Real.sqrt κ*(3.45*lg)*(259*(1+X)*A) ≤ (1+X)*(4500*Real.sqrt (κ/(α*D))*lg) := by
      rw [← hκA]
      have hp : 0 ≤ (1+X)*(Real.sqrt κ*A*lg) := by positivity
      nlinarith only [hp]
    calc 2*(N:ℝ)*S+256*(1+χ)*N*((S:ℝ)*A) = (N:ℝ)*S*(2+256*(1+χ)*A) := by ring
      _ ≤ _ := hprod
      _ ≤ _ := hfin
  have hfac : 256*(1+χ)*N*∑ i ∈ Finset.range S, Real.sqrt (α⁻¹/accTol L D H N i) ≤
      256*(1+χ)*N*((S:ℝ)*A)+256*(1+χ)*N*(fourth c*∑ i ∈ Finset.range S, q^i) := by
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 256*(1+χ)*N)
    linarith only [this]
  have hexp : (1+X)*(4500*Real.sqrt (κ/(α*D))*lg+9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε)))
      =(1+X)*(4500*Real.sqrt (κ/(α*D))*lg)+(1+X)*(9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
    ring
  rw [hexp]; linarith only [hT1,hT2,hfac]

lemma phases_le_logb {H ε : ℝ} (hH : 0<H) (hε : 0<ε) :
    outerLength H (1/2) ε ≤ ⌈Real.logb 2 (H/ε)⌉₊ := by
  apply Nat.sInf_le
  change H*(1/2)^⌈Real.logb 2 (H/ε)⌉₊ ≤ ε
  set n := ⌈Real.logb 2 (H/ε)⌉₊
  have hpos : 0 < H/ε := div_pos hH hε
  have h1 : H/ε ≤ (2:ℝ)^n := by
    have hlog : Real.logb 2 (H/ε) ≤ (n:ℝ) := Nat.le_ceil _
    calc H/ε = (2:ℝ)^(Real.logb 2 (H/ε)) := (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2:ℝ)^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2:ℝ)^n := Real.rpow_natCast 2 n
  rw [div_le_iff₀ hε] at h1
  rw [one_div_pow,mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [h1]

/-- Section 5.4, `prop:accelerated`, for the actual algorithm `accSolve`: the restarted
accelerated outer loop of Lan and Zhou driven by the certified projections of
`certSolve`. Same hypotheses and setup as `compact_upper_bound`. The output is
feasible and `ε`-accurate against every feasible point; at most
`1+⌈4√κ⌉⌈log₂(LD²/(2ε))⌉₊` gradients are used, and the total number of gradients
and linear minimizations obeys the closed form, with `fourth (κ*√κ) = κ^{3/8}`. -/
theorem accelerated_upper_bound [CompleteSpace E] {S : Set E} (f : E → ℝ) (g atom : E → E)
    {L μ α D ε : ℝ} (hμ : 0<μ) (hL : μ≤L) (ha : 0<α) (hD : 0<D) (hε : 0<ε)
    (hg : ∀ x, HasGradientAt f (g x) x) (hLip : ∀ x z, ‖g x-g z‖ ≤ L*‖x-z‖)
    (hlower : ∀ x z, model f g μ x z ≤ f z) (hK : IsCompact S) (hc : Convex ℝ S)
    (hs : Curved S α) (hdiam : Metric.diam S=D) (ho : SupportOracle S atom) (xin : E) (hx : xin∈S) :
    let κ := L/μ; let out := accSolve atom g xin L μ α D ε
    out.y ∈ S ∧ (∀ z ∈ S, f out.y ≤ f z+ε) ∧
      (out.grads:ℝ) ≤ 1+(⌈4*Real.sqrt κ⌉₊:ℝ)*⌈Real.logb 2 (L*D^2/(2*ε))⌉₊ ∧
      (out.atoms:ℝ)+out.grads ≤ 3+(1+128/(α*D)^3)*
        (4500*Real.sqrt (κ/(α*D))*Real.log (2+L*D^2/ε)
          +9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
  classical
  intro κ out
  have hLp := hμ.trans_le hL
  have hu : ∀ x z, f z ≤ model f g L x z := smooth_model f g hg hLip
  have hcv : ∀ x z, f x+⟪g x,z-x⟫_ℝ ≤ f z := by
    intro x z; have h := hlower x z; unfold model at h
    nlinarith only [h,mul_nonneg hμ.le (sq_nonneg ‖z-x‖)]
  have hl : ∀ x∈S, ∀ v∈S, model f g μ x v ≤ f v := fun _ _ _ _ => hlower _ _
  have hu' : ∀ x∈S, ∀ v∈S, f v ≤ model f g L x v := fun _ _ _ _ => hu _ _
  have hlog0 : 0 ≤ Real.log (2+L*D^2/ε) :=
    Real.log_nonneg (by linarith [show 0 ≤ L*D^2/ε by positivity])
  have hR0 : 0 ≤ (1+128/(α*D)^3)*(4500*Real.sqrt (κ/(α*D))*Real.log (2+L*D^2/ε)
      +9100*fourth (κ*Real.sqrt κ)*fourth (L/(α^2*ε))) := by
    have h1 := fourth_nonneg (κ*Real.sqrt κ); have h2 := fourth_nonneg (L/(α^2*ε))
    positivity
  have hG0 : (0:ℝ) ≤ (⌈4*Real.sqrt κ⌉₊:ℝ)*⌈Real.logb 2 (L*D^2/(2*ε))⌉₊ := by positivity
  by_cases hz : g xin=0
  · have hout : out=⟨xin,xin,0,1⟩ := by simp [out,accSolve,hz]
    rw [hout]
    refine ⟨hx,fun v hv => (stationary_le hμ hl hx hz hv).trans (le_add_of_nonneg_right hε.le),?_,?_⟩
    · push_cast; linarith only [hG0]
    · push_cast; linarith only [hR0]
  -- setup: the inball of two opposite atoms and the forward short step
  let a := atom (-g xin); let b := atom (g xin); let c := (1/2:ℝ) • a+(1/2:ℝ) • b
  let r := α*‖b-a‖^2/8
  obtain ⟨hr,hb,hχ⟩ := init_inball hK ha hs ho hdiam hD hz
  change 0<r at hr; change Metric.closedBall c r⊆S at hb; change D/r ≤ 128/(α*D)^3 at hχ
  let x₀ := segProj (xin-L⁻¹ • g xin) xin a
  obtain ⟨h₀,hinit⟩ := init_shortstep hμ hLp hc hK hdiam ho hl hu' xin hx
  -- a minimizer, first-order optimality and strong convexity at it (proof only)
  obtain ⟨xs,hxs,hmin⟩ :=
    hK.exists_isMinOn ⟨xin,hx⟩ (fun x _ => (hg x).continuousAt.continuousWithinAt)
  have hopt : ∀ p ∈ S, 0 ≤ ⟪g xs,p-xs⟫_ℝ := by
    intro p hp
    have hcone := sub_mem_posTangentConeAt_of_segment_subset (hc.segment_subset hxs hp)
    exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (hg xs).hasFDerivAt.hasFDerivWithinAt hcone
  have hsc : ∀ p ∈ S, μ/2*‖xs-p‖^2 ≤ f p-f xs := by
    intro p hp; have h := hlower xs p; unfold model at h
    rw [norm_sub_rev]; linarith only [h,hopt p hp]
  -- the run
  let N := accLength κ; let H := L*D^2/2; let Sph := outerLength H (1/2) ε
  have hH : 0<H := by positivity
  have hout : out=accRun atom g c L α D H N x₀ Sph := by
    change accSolve atom g xin L μ α D ε=_
    unfold accSolve; rw [ite_eq_right hz]
  obtain ⟨hy,hgap,hgr,hat⟩ := acc_run_bound hμ hL hD hK hc ha hs ho hdiam hu hcv hr hb hxs hsc x₀ h₀
    (by linarith only [hinit xs hxs]) Sph
  rw [hout]
  refine ⟨hy,?_,?_,?_⟩
  · intro z hz'
    have hstop : H*(1/2)^Sph ≤ ε := (outer_length_spec hH (by norm_num) hε).1
    have hpow : H/2^Sph=H*(1/2)^Sph := by rw [one_div_pow,mul_one_div]
    have hfz : f xs ≤ f z := hmin hz'
    change f (accRun atom g c L α D H N x₀ Sph).y-f xs ≤ H/2^Sph at hgap
    linarith only [hgap,hstop,hpow,hfz]
  · change (accRun atom g c L α D H N x₀ Sph).grads=1+N*Sph at hgr
    rw [hgr]; push_cast
    have hS := phases_le_logb hH hε
    have hHε : H/ε=L*D^2/(2*ε) := by change L*D^2/2/ε=_; field_simp
    rw [hHε] at hS
    have hmul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS : (Sph:ℝ) ≤ _)
      (Nat.cast_nonneg (α:=ℝ) N)
    change ((⌈4*Real.sqrt κ⌉₊:ℕ):ℝ)*Sph ≤ ((⌈4*Real.sqrt κ⌉₊:ℕ):ℝ)*_ at hmul
    change (1:ℝ)+((⌈4*Real.sqrt κ⌉₊:ℕ):ℝ)*Sph ≤ _
    linarith only [hmul]
  · have hαD : α*D ≤ 2 := by
      have hd := diam_curvature hK hs ha ⟨xin,hx⟩
      rw [hdiam] at hd
      have := mul_le_mul_of_nonneg_left hd ha.le
      rwa [show α*(2*α⁻¹)=2 by field_simp] at this
    have hclosed := acc_total_closed hμ hL ha hD hε hr hχ hαD
    change (accRun atom g c L α D H N x₀ Sph).grads=1+N*Sph at hgr
    change ((accRun atom g c L α D H N x₀ Sph).atoms:ℝ) ≤ 2+∑ i ∈ Finset.range Sph,
      (N:ℝ)*(1+256*(1+D/r)*Real.sqrt (α⁻¹/accTol L D H N i)) at hat
    change 2*(N:ℝ)*Sph+256*(1+D/r)*N*∑ i ∈ Finset.range Sph, Real.sqrt (α⁻¹/accTol L D H N i) ≤ _
      at hclosed
    have hsplit : ∑ i ∈ Finset.range Sph, (N:ℝ)*(1+256*(1+D/r)*Real.sqrt (α⁻¹/accTol L D H N i))
        =(N:ℝ)*Sph+256*(1+D/r)*N*∑ i ∈ Finset.range Sph, Real.sqrt (α⁻¹/accTol L D H N i) := by
      calc ∑ i ∈ Finset.range Sph, (N:ℝ)*(1+256*(1+D/r)*Real.sqrt (α⁻¹/accTol L D H N i))
          = ∑ i ∈ Finset.range Sph, ((N:ℝ)+256*(1+D/r)*N*Real.sqrt (α⁻¹/accTol L D H N i)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i ∈ Finset.range Sph, (N:ℝ)
              +∑ i ∈ Finset.range Sph, 256*(1+D/r)*N*Real.sqrt (α⁻¹/accTol L D H N i) :=
            Finset.sum_add_distrib
        _ = _ := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]; ring
    rw [hgr]; push_cast
    linarith only [hat,hsplit,hclosed]
end Lemmata.LinearOracleStronglyConvex.Proof
