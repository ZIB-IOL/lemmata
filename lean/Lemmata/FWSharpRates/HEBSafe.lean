module

public import Lemmata.FWSharpRates.HEBRun

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Sequential testing of a property near (0,C) from the positive side. -/
theorem heb_local_test {P : ℝ → ℝ → Prop} {C : ℝ} (hC : 0 < C)
    (H : ∀ (u y : ℕ → ℝ), SeqHyp u y C → ∀ᶠ n in atTop, P (u n) (y n)) :
    ∃ r > 0, ∀ u ∈ Ioc (0:ℝ) r, ∀ y > 0, |y-C| ≤ r → P u y := by
  by_contra neg
  push Not at neg
  let rad (n : ℕ) := 1/((n:ℝ)+1)
  have hbad (n : ℕ) := neg (rad n) (by dsimp [rad]; positivity)
  choose u hu y hy hcap hfail using hbad
  have rad0 : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ul := squeeze_zero (fun n => (hu n).1.le) (fun n => (hu n).2) rad0
  have yl : Tendsto y atTop (𝓝 C) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun n => abs_nonneg _) hcap rad0
  have ok := H u y ⟨fun n => (hu n).1,ul,hy,yl,hC⟩
  obtain ⟨n,hn⟩ := ok.exists
  exact hfail n hn

theorem heb_uniform_safe {p a L C : ℝ} (hp : 1 < p) (ha : 2 ≤ a) (hL : 0 < L)
    (hC : 0 < C) (hA₀ : 0 < 1-C^conj p/p) (short : Bool) :
    ∃ r > 0, ∃ k > 0, ∀ u ∈ Ioc (0:ℝ) r, ∀ y > 0, |y-C| ≤ r →
      0 < dD p u y ∧ hebGamma short p a L u y ∈ Ioo (0:ℝ) 1 ∧
      hebGamma short p a L u y*dD p u y < 1 ∧
      k ≤ hebMultiplier short p a (2/L) u y*dD p u y ∧
      (u^(a-2/p)*rootTop y (dD p u y) (hebD p (a-2/p) u y)*dD p u y < 1 ∧
        u^(a-2/p)*rootTop y (dD p u y) (hebD p (a-2/p) u y) < 1) := by
  let A₀ := 1-C^conj p/p
  let D₀ := C^(conj p-1)
  let B := if short then 2/L else 1
  have hB : 0 < B := by dsimp [B]; split <;> positivity
  have hD : 0 < D₀ := Real.rpow_pos_of_pos hC _
  let G₀ := B*rootTop C A₀ D₀
  have hG₀ : 0 < G₀ := by
    have hA' : 0 < A₀ := hA₀
    dsimp only [G₀,rootTop]
    positivity
  let k := G₀*A₀/2
  have hk : 0 < k := div_pos (mul_pos hG₀ hA₀) two_pos
  have hk' : k < G₀*A₀ := by dsimp [k]; linarith [mul_pos hG₀ hA₀]
  suffices H : ∃ r > 0, ∀ u ∈ Ioc (0:ℝ) r, ∀ y > 0, |y-C| ≤ r →
      0 < dD p u y ∧ hebGamma short p a L u y ∈ Ioo (0:ℝ) 1 ∧
      hebGamma short p a L u y*dD p u y < 1 ∧ k ≤ hebMultiplier short p a (2/L) u y*dD p u y ∧
      (u^(a-2/p)*rootTop y (dD p u y) (hebD p (a-2/p) u y)*dD p u y < 1 ∧
        u^(a-2/p)*rootTop y (dD p u y) (hebD p (a-2/p) u y) < 1) by
    obtain ⟨r,hr,H⟩ := H
    exact ⟨r,hr,k,hk,H⟩
  apply heb_local_test hC
  intro u y S
  let m := a-2/p
  let g := fun i => hebMultiplier short p a (2/L) (u i) (y i)
  let A := fun i => dD p (u i) (y i)
  let D := fun i => hebD p m (u i) (y i)
  let t := fun i => u i^m
  let M := fun i => rootTop (y i) (A i) (D i)
  have hm : 0 < m := by
    have := (div_lt_iff₀ (by linarith : 0<p)).mpr (by linarith : 2<2*p)
    dsimp [m]; linarith
  have G : Tendsto g atTop (𝓝 G₀) := hebMultiplier_limit S hp ha hA₀ short
  have AA : Tendsto A atTop (𝓝 A₀) := S.dD_lim
  have DD : Tendsto D atTop (𝓝 D₀) := hebD_limit S hm
  have T : Tendsto t atTop (𝓝 0) := S.ur hm
  have topM : Tendsto M atTop (𝓝 (rootTop C A₀ D₀)) :=
    ((S.ylim.mul DD).add AA).div (DD.pow 2) (pow_ne_zero _ hD.ne')
  have tg : Tendsto (fun i => t i*g i) atTop (𝓝 0) := by simpa using T.mul G
  have tM : Tendsto (fun i => t i*M i) atTop (𝓝 0) := by simpa using T.mul topM
  have tga : Tendsto (fun i => t i*g i*A i) atTop (𝓝 0) := by simpa using tg.mul AA
  have tMa : Tendsto (fun i => t i*M i*A i) atTop (𝓝 0) := by simpa using tM.mul AA
  filter_upwards [AA.eventually (lt_mem_nhds hA₀),G.eventually (lt_mem_nhds hG₀),
      tg.eventually (gt_mem_nhds zero_lt_one),tga.eventually (gt_mem_nhds zero_lt_one),
      (G.mul AA).eventually (lt_mem_nhds hk'),tMa.eventually (gt_mem_nhds zero_lt_one),
      tM.eventually (gt_mem_nhds zero_lt_one)] with i h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1,⟨mul_pos (Real.rpow_pos_of_pos (S.upos i) _) h2,h3⟩,h4,h5.le,h6,h7⟩

theorem heb_center_interior {p β : ℝ} (hp : 2 ≤ p) (hb : 0 < β) (hb1 : β ≤ 1) :
    let C := transverseFixed p β
    0 < C ∧ C < 1 ∧ 0 < 1-C^conj p/p ∧ C^conj p = β/(2-β+β/p) := by
  let C := transverseFixed p β
  have q := conj_gt_one (by linarith : 1<p)
  have βp : 0 < β/p := div_pos hb (by linarith)
  have dp : 0 < 2-β+β/p := by linarith
  have less : β/(2-β+β/p)<1 := (div_lt_one dp).mpr (by linarith)
  have co : 0<C := Real.rpow_pos_of_pos (div_pos hb dp) _
  have cq : C^conj p = β/(2-β+β/p) := by
    dsimp [C,transverseFixed]
    rw [← Real.rpow_mul (div_pos hb dp).le,one_div_mul_cancel (by linarith),Real.rpow_one]
  change 0 < C ∧ C < 1 ∧ 0 < 1-C^conj p/p ∧ _
  have c1 : C<1 := by
    by_contra! bad
    have H := Real.rpow_le_rpow (zero_le_one' ℝ) bad (by linarith : 0≤conj p)
    rw [Real.one_rpow,cq] at H
    linarith
  refine ⟨co,c1,?_,cq⟩
  rw [cq]
  have := (div_lt_one (by linarith : 0 < p)).mpr (by linarith : β/(2-β+β/p)<p)
  linarith

/-- Every sufficiently small normal coordinate with a fixed ordinate below one is feasible. -/
theorem heb_seed_feasible {p a u y : ℝ} (hp : 2 ≤ p) (ha : 2 ≤ a)
    (hu : 0 < u) (hu1 : u ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    hebPoint u (y*u^(a-1/p)) ∈ lpBall p 2 := by
  have hp1 : 1<p := by linarith
  have hpow := Real.rpow_pos_of_pos hu (a-2)
  have hpow1 := Real.rpow_le_one hu.le hu1 (sub_nonneg.mpr ha)
  have feas := point_feasible 0 hp1 hu hu1 (mul_pos hy hpow) (le_trans (mul_le_mul_of_nonneg_right hy1 hpow.le) (by simpa using hpow1))
  have ex : u^(a-1/p) = u^(a-2)*u^(1+(p-1)/p) := by
    rw [← Real.rpow_add hu]
    congr 1
    field_simp
    ring
  simpa only [hebPoint,point,ex,mul_assoc] using feas

end Lemmata.FWSharpRates
