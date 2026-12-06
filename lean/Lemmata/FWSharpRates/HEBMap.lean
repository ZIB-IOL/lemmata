module

public import Lemmata.FWSharpRates.HEBGeometry

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Filter Topology Set

/-- Short step before multiplying by u^m and clipping. -/
noncomputable def hebShort (p m β u y : ℝ) : ℝ :=
  let A := dD p u y
  let D := hebD p m u y
  β*(A+y*D)/(D^2+u^(2-2/p)*A^2)

/-- The two exact scalar multipliers. The beta argument is the effective short-step factor. -/
noncomputable def hebMultiplier (short : Bool) (p a β u y : ℝ) : ℝ :=
  let m := a-2/p
  if short then hebShort p m β u y else hebRoot a (u^m) y (dD p u y) (hebD p m u y)

/-- The signed scaled transverse update; positivity of this quantity records a sign flip. -/
noncomputable def hebPhi (short : Bool) (p a β u y : ℝ) :=
  let m := a-2/p
  let g := hebMultiplier short p a β u y
  (g*hebD p m u y-y)/(1-u^m*g*dD p u y)^(a-1/p)

private theorem positive_powers {p a : ℝ} (hp : 1 < p) (ha : 2 ≤ a) :
    0 < 2-2/p ∧ 0 < a-2/p := by
  have x := (div_lt_iff₀ (by linarith : 0 < p)).mpr (by linarith : 2 < 2*p)
  constructor <;> linarith

theorem hebMultiplier_limit {p a β : ℝ} {u y : ℕ → ℝ} {Y : ℝ} (S : SeqHyp u y Y)
    (hp : 1 < p) (ha : 2 ≤ a) (hA : 0 < 1-Y^conj p/p) (short : Bool) :
    Tendsto (fun i => hebMultiplier short p a β (u i) (y i)) atTop
      (𝓝 ((if short then β else 1)*rootTop Y (1-Y^conj p/p) (Y^(conj p-1)))) := by
  obtain ⟨hk,hm⟩ := positive_powers hp ha
  cases short with
  | false => simpa [hebMultiplier] using hebRoot_limit S (by linarith : 1 ≤ a) hm hA
  | true =>
    let A₀ := 1-Y^conj p/p
    let D₀ := Y^(conj p-1)
    have hd : 0 < D₀ := Real.rpow_pos_of_pos S.y0pos _
    have hD := hebD_limit (p := p) S hm
    have hden := (hD.pow 2).add ((S.ur hk).mul ((S.dD_lim (p := p)).pow 2))
    simp only [zero_mul,add_zero] at hden
    have hnum := tendsto_const_nhds (x := β).mul ((S.dD_lim (p := p)).add (S.ylim.mul hD))
    have H := tendsto_div' hnum hden (pow_ne_zero _ hd.ne')
    simpa only [hebMultiplier,ite_true,hebShort,rootTop,Pi.mul_apply, Pi.add_apply,
      mul_div_assoc,add_comm (1-Y^conj p/p)] using H

theorem hebPhi_limit {p a β : ℝ} {u y : ℕ → ℝ} {Y : ℝ} (S : SeqHyp u y Y)
    (hp : 1 < p) (ha : 2 ≤ a) (hA : 0 < 1-Y^conj p/p) (short : Bool) :
    Tendsto (fun i => hebPhi short p a β (u i) (y i)) atTop
      (𝓝 (transverseMap p (if short then β else 1) Y)) := by
  let B := if short then β else 1
  have hm := (positive_powers hp ha).2
  have hG := hebMultiplier_limit (β := β) S hp ha hA short
  have hD := hebD_limit (p := p) S hm
  have hA₁ := S.dD_lim (p := p)
  have hsmall := ((S.ur hm).mul hG).mul hA₁
  simp only [zero_mul] at hsmall
  have hpow := (tendsto_const_nhds (x := (1:ℝ)).sub hsmall).rpow_const (p := a-1/p)
    (Or.inl (by norm_num))
  simp only [sub_zero, Real.one_rpow] at hpow
  have H := tendsto_div' ((hG.mul hD).sub S.ylim) hpow one_ne_zero
  simp only [div_one] at H
  change Tendsto _ atTop (𝓝 (transverseMap p B Y))
  rw [← limiting_update (beta := B) S.y0pos]
  simpa only [hebPhi,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,rootTop,mul_div_assoc,B,
    add_comm (1-Y^conj p/p)] using H

theorem hebPhi_uniform {p a β : ℝ} (hp : 1 < p) (ha : 2 ≤ a) {J : Set ℝ} (hJ : IsCompact J)
    (hY : ∀ y ∈ J, 0 < y) (hA : ∀ y ∈ J, 0 < 1-y^conj p/p) (short : Bool) :
    ∀ ε > 0, ∃ cap > 0, ∀ u ∈ Ioc (0:ℝ) cap, ∀ y ∈ J,
      |hebPhi short p a β u y-transverseMap p (if short then β else 1) y| ≤ ε := by
  apply uniform_of_seq hJ hY
  · intro y hy
    have pow : ContinuousAt (fun z : ℝ => z^(1-conj p)) y :=
      continuousAt_id.rpow_const (Or.inl (hY _ hy).ne')
    exact ((continuousAt_const.mul pow).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  · intro u y Y S _ h₀
    exact hebPhi_limit S hp ha (hA _ h₀) short

/-- The actual fixed-L short step is uniformly unclipped on every regular compact strip. -/
theorem hebShort_unclipped {p a L : ℝ} (hp : 1 < p) (ha : 2 ≤ a) {J : Set ℝ} (hJ : IsCompact J)
    (hY : ∀ y ∈ J, 0 < y) (hA : ∀ y ∈ J, 0 < 1-y^conj p/p) :
    ∃ cap > 0, ∀ u ∈ Ioc (0:ℝ) cap, ∀ y ∈ J, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      let w := σ*y*u^(a-1/p)
      let v := hebAtom p a u w
      let x := hebPoint u w
      min 1 (fderiv ℝ (anisotropic a) x (x-v)/(L*‖x-v‖^2)) =
        u^(a-2/p)*hebShort p (a-2/p) (2/L) u y := by
  let γ := fun u y => u^(a-2/p)*hebShort p (a-2/p) (2/L) u y
  have lim : ∀ (u y : ℕ → ℝ) (Y : ℝ), SeqHyp u y Y → (∀ i, y i ∈ J) → Y ∈ J →
      Tendsto (fun i => γ (u i) (y i)) atTop (𝓝 0) := by
    intro u y Y S _ h₀
    have L := (S.ur (positive_powers hp ha).2).mul (hebMultiplier_limit (β := 2/L) S hp ha (hA _ h₀) true)
    simpa [γ,hebMultiplier] using L
  obtain ⟨cap,hcap,H⟩ := uniform_of_seq hJ hY γ (fun _ => 0) continuousOn_const lim
    (1/2) (by norm_num)
  refine ⟨cap,hcap,fun u hu y hy σ hs => ?_⟩
  dsimp only
  rw [heb_short_step (L := L) hp (by linarith : 0 < a) hu.1 (hY _ hy) hs]
  change min 1 (γ u y) = γ u y
  have b := (abs_le.mp (show |γ u y| ≤ 1/2 by simpa using H u hu y hy)).2
  exact min_eq_right (by linarith)

end Lemmata.FWSharpRates
