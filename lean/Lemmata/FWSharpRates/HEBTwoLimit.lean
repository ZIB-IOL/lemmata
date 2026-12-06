module

public import Lemmata.FWSharpRates.HEBSafe

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- The signed-map two-step composition converges jointly, including the drift in u. -/
theorem heb_twice_limit {p a L : ℝ} {u y : ℕ → ℝ} {Y : ℝ}
    (short : Bool) (hp : 1<p) (ha : 2≤a) (S : SeqHyp u y Y)
    (hA : 0<1-Y^conj p/p)
    (hF : 0<transverseMap p (if short then 2/L else 1) Y)
    (hAF : 0<1-(transverseMap p (if short then 2/L else 1) Y)^conj p/p) :
    let R := fun u y => u*(1-hebGamma short p a L u y*dD p u y)
    let P := hebPhi short p a (2/L)
    let F := transverseMap p (if short then 2/L else 1)
    Tendsto (fun i => P (R (u i) (y i)) (P (u i) (y i))) atTop (𝓝 (F (F Y))) := by
  let G := hebMultiplier short p a (2/L)
  let R := fun u y => u*(1-hebGamma short p a L u y*dD p u y)
  let P := hebPhi short p a (2/L)
  let F := transverseMap p (if short then 2/L else 1)
  have hm : 0 < a-2/p := by
    have := (div_lt_iff₀ (by linarith : 0<p)).mpr (by linarith : 2<2*p)
    linarith
  have hG := hebMultiplier_limit (β := 2/L) S hp ha hA short
  have η := ((S.ur hm).mul hG).mul (S.dD_lim (p := p))
  simp only [zero_mul] at η
  have hη : Tendsto (fun i => 1-hebGamma short p a L (u i) (y i)*dD p (u i) (y i)) atTop (𝓝 1) := by
    simpa only [sub_zero,hebGamma,Pi.mul_apply,Pi.sub_apply] using (tendsto_const_nhds (x := (1:ℝ)).sub η)
  have ul : Tendsto (fun i => R (u i) (y i)) atTop (𝓝 0) := by
    simpa [R] using S.ulim.mul hη
  have yl : Tendsto (fun i => P (u i) (y i)) atTop (𝓝 (F Y)) := hebPhi_limit S hp ha hA short
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((hη.eventually (lt_mem_nhds zero_lt_one)).and (yl.eventually (lt_mem_nhds hF)))
  have sl : SeqHyp (fun i => R (u (i+N)) (y (i+N))) (fun i => P (u (i+N)) (y (i+N))) (F Y) :=
    ⟨fun i => mul_pos (S.upos _) (hn _ (by omega)).1,
      ul.comp (tendsto_add_atTop_nat N),fun i => (hn _ (by omega)).2,yl.comp (tendsto_add_atTop_nat N),hF⟩
  exact (tendsto_add_atTop_iff_nat N).mp (hebPhi_limit (β := 2/L) sl hp ha hAF short)

theorem heb_twice_uniform {p a L : ℝ} {J : Set ℝ} (short : Bool) (hp : 1<p)
    (ha : 2≤a) (hc : IsCompact J) (hy : ∀ y ∈ J, 0<y)
    (hA : ∀ y ∈ J, 0<1-y^conj p/p)
    (hF : ∀ y ∈ J, 0<transverseMap p (if short then 2/L else 1) y)
    (hAF : ∀ y ∈ J, 0<1-(transverseMap p (if short then 2/L else 1) y)^conj p/p) :
    let R := fun u y => u*(1-hebGamma short p a L u y*dD p u y)
    let P := hebPhi short p a (2/L)
    let F := transverseMap p (if short then 2/L else 1)
    ∀ ε>0, ∃ cap>0, ∀ u∈Ioc (0:ℝ) cap, ∀ y∈J, |P (R u y) (P u y)-F (F y)|≤ε := by
  apply uniform_of_seq hc hy
  · intro y H
    let F := transverseMap p (if short then 2/L else 1)
    have cont (x : ℝ) (hx : 0<x) : ContinuousAt F x :=
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))).sub
        (continuousAt_const.mul continuousAt_id)
    exact ((cont (F y) (hF y H)).comp (cont y (hy y H))).continuousWithinAt
  · intro u y Y S _ hY
    exact heb_twice_limit short hp ha S (hA Y hY) (hF Y hY) (hAF Y hY)

end Lemmata.FWSharpRates
