module

public import Lemmata.FWSharpRates.HEBMap
public import Lemmata.FWSharpRates.Transfer

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

noncomputable def hebGamma (short : Bool) (p a L u y : ℝ) :=
  u^(a-2/p)*hebMultiplier short p a (2/L) u y

noncomputable def hebIterate (p a : ℝ) (u y : ℕ → ℝ) (n : ℕ) : Plane :=
  hebPoint (u n) ((-1:ℝ)^n*y n*u n^(a-1/p))

noncomputable def hebRunAtom (p a : ℝ) (u y : ℕ → ℝ) (n : ℕ) : Plane :=
  hebAtom p a (u n) ((-1:ℝ)^n*y n*u n^(a-1/p))

/-- Purely scalar, unsigned recurrence and interior-strip conditions. No LMO,
line-minimality, vector update or derivative condition is assumed. -/
structure HEBRecurrence (short : Bool) (p a L : ℝ) (u y : ℕ → ℝ) : Prop where
  upos : ∀ n, 0 < u n
  ypos : ∀ n, 0 < y n
  normal : ∀ n, 0 < dD p (u n) (y n)
  gamma : ∀ n, hebGamma short p a L (u n) (y n) ∈ Ioo (0:ℝ) 1
  nextU : ∀ n, u (n+1) = u n*(1-hebGamma short p a L (u n) (y n)*dD p (u n) (y n))
  nextY : ∀ n, y (n+1) = hebPhi short p a (2/L) (u n) (y n)
  bracket : short = false → ∀ n,
    let b := u n^(a-2/p)*rootTop (y n) (dD p (u n) (y n)) (hebD p (a-2/p) (u n) (y n))
    b*dD p (u n) (y n) < 1 ∧ b < 1

private theorem sign_alt (n : ℕ) : (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n h => rcases h with h|h <;> simp [pow_succ,h]

/-- Normalized iterates satisfying the interior recurrence lift to actual FW runs
with alternating signs and the stipulated exact rule. -/
theorem HEBRecurrence.realizes {short : Bool} {p a L : ℝ} {u y : ℕ → ℝ}
    (R : HEBRecurrence short p a L u y) (hp : 1 < p) (ha : 2 ≤ a)
    (init : hebIterate p a u y 0 ∈ lpBall p 2) :
    let X := hebIterate p a u y
    let V := hebRunAtom p a u y
    let γ := fun n => hebGamma short p a L (u n) (y n)
    if short then FixedShortRun (lpBall p 2) (anisotropic a) L X V γ
    else Lemmata.FWCurvatureLB.IsELSRun (lpBall p 2) (anisotropic a) X V γ := by
  let X := hebIterate p a u y
  let V := hebRunAtom p a u y
  let γ := fun n => hebGamma short p a L (u n) (y n)
  have up (n : ℕ) : X (n+1) = X n+γ n • (V n-X n) := by
    let U := u n
    let Y := y n
    let A := dD p U Y
    let D := hebD p (a-2/p) U Y
    let g := hebMultiplier short p a (2/L) U Y
    let s := a-1/p
    obtain ⟨x0,x1⟩ := heb_segment (a := a) (g := g) hp (R.upos n) (R.ypos n) (sign_alt n)
    change 1-(X n+γ n • (V n-X n)) 0 = U*(1-γ n*A) at x0
    change (X n+γ n • (V n-X n)) 1 = (-1:ℝ)^n*(U^s)*(Y-g*D) at x1
    have rad : u (n+1) = U*(1-γ n*A) := R.nextU n
    have pos : 0 < 1-γ n*A := pos_of_mul_pos_right (rad ▸ R.upos (n+1)) (R.upos n).le
    have trans : y (n+1) = (g*D-Y)/(1-γ n*A)^s := R.nextY n
    ext i
    fin_cases i
    · change (hebPoint (u (n+1)) _) 0 = (X n+γ n • (V n-X n)) 0
      rw [hebPoint,pt_apply0]; linarith
    · change (hebPoint (u (n+1)) _) 1 = (X n+γ n • (V n-X n)) 1
      rw [hebPoint,pt_apply1,x1,pow_succ,rad,trans]
      change _ * (U*(1-γ n*A))^s = _
      rw [Real.mul_rpow (R.upos n).le pos.le]
      have nz := (Real.rpow_pos_of_pos pos s).ne'
      field_simp
      ring
  have fr : Lemmata.FrankWolfe.IsFWRun (lpBall p 2) (fderiv ℝ (anisotropic a)) X V γ := by
    refine ⟨init,fun n => ?_⟩
    obtain ⟨h₁,h₂,-⟩ := anisotropic_oracle hp (by linarith : 0 < a) (R.upos n)
      ((-1:ℝ)^n*y n*u n^(a-1/p))
    exact ⟨h₁,h₂,⟨(R.gamma n).1.le,(R.gamma n).2.le⟩,up n⟩
  cases short with
  | true =>
    refine ⟨fr,fun n => ?_⟩
    have H := heb_short_step (L := L) (a := a) hp (by linarith) (R.upos n) (R.ypos n) (sign_alt n)
    change _ = min 1 (hebGamma true p a L (u n) (y n)) at H
    exact ((H.trans (min_eq_right (R.gamma n).2.le))).symm
  | false =>
    refine ⟨fr,fun n s _ => ?_⟩
    obtain ⟨h₁,h₂⟩ := R.bracket rfl n
    exact (heb_exact_step (a := a) hp ha (R.upos n) (R.ypos n) (sign_alt n) (R.normal n) h₁ h₂).2 s

/-- The only asymptotic hypotheses are the actual two tracking limits. The normalized
radial law is derived from the rule. The output is the original-coordinate primal error. -/
theorem HEBRecurrence.objective_limit {short : Bool} {p a L C : ℝ} {u y : ℕ → ℝ}
    (R : HEBRecurrence short p a L u y) (hp : 1 < p) (ha : 2 ≤ a)
    (hL : 0 < L) (hC : 0 < C) (hA : 0 < 1-C^conj p/p)
    (ul : Tendsto u atTop (𝓝 0)) (yl : Tendsto y atTop (𝓝 C)) :
    let m := a-2/p
    let B := if short then 2/L else 1
    let A := 1-C^conj p/p
    let K := B*rootTop C A (C^(conj p-1))*A
    Tendsto (fun n : ℕ => anisotropic a (hebIterate p a u y n)*(n:ℝ)^(a/m))
      atTop (𝓝 ((2/a)*(m*K)^(-(a/m)))) := by
  let m := a-2/p
  let A := 1-C^conj p/p
  let B := if short then 2/L else 1
  let K := B*rootTop C A (C^(conj p-1))*A
  have hm : 0 < m := by
    have := (div_lt_iff₀ (by linarith : 0<p)).mpr (by linarith : 2<2*p)
    dsimp [m]; linarith
  have hB : 0 < B := by dsimp [B]; split <;> positivity
  have hK : 0 < K := by
    dsimp [K,rootTop]
    have hp' := Real.rpow_pos_of_pos hC (conj p-1)
    change 0 < B*((C*C^(conj p-1)+A)/(C^(conj p-1))^2)*A
    have hA' : 0 < A := hA
    positivity
  have S : SeqHyp u y C := ⟨R.upos,ul,R.ypos,yl,hC⟩
  have law : Tendsto (fun n => (u n-u (n+1))/(u n*u n^m)) atTop (𝓝 K) := by
    have H := (hebMultiplier_limit (β := 2/L) S hp ha hA short).mul (S.dD_lim (p := p))
    apply H.congr' (Eventually.of_forall fun n => ?_)
    rw [R.nextU n]
    change _ * _ = (u n-u n*(1-u n^m*_ * _))/(u n*u n^m)
    have hu := (R.upos n).ne'
    have hm' := (Real.rpow_pos_of_pos (R.upos n) m).ne'
    field_simp
    ring
  have down (n : ℕ) : u (n+1) < u n := by
    rw [R.nextU n]
    nlinarith [mul_pos (R.upos n) (mul_pos (R.gamma n).1 (R.normal n))]
  apply (anisotropic_rate_of_tracking hm hK R.upos down ul yl law (a := a)).congr'
  refine Eventually.of_forall fun n => ?_
  change _ = anisotropic a (hebPoint (u n) _) * _
  rw [anisotropic,hebPoint,pt_apply0,pt_apply1,sub_sub_cancel,abs_of_pos (R.upos n)]
  have alt : ((-1:ℝ)^n)^2=1 := (sign_alt n).elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
  have ex : (u n^(a-1/p))^2 = u n^a*u n^m := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (R.upos n).le,← Real.rpow_add (R.upos n)]
    congr 1; dsimp [m]; ring
  rw [mul_pow,mul_pow,alt,ex]
  ring

end Lemmata.FWSharpRates
