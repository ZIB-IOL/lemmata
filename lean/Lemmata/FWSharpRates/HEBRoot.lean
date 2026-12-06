module

public import Lemmata.FWSharpRates.Anisotropic

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Scaled tangential displacement of the anisotropic oracle segment. -/
noncomputable def hebD (p m u y : ℝ) :=
  y^(conj p-1)*bB p u y + y*u^m

/-- Upper bracket for the exact normalized line-search root. -/
noncomputable def rootTop (y A D : ℝ) := (y*D+A)/D^2

noncomputable def rootResidual (a t y A D g : ℝ) := D^2*g-y*D-A*(1-t*g*A)^(a-1)

theorem heb_root_unique {a t y A D : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (hy : 0 < y) (hA : 0 < A) (hD : 0 < D)
    (hsmall : t*rootTop y A D*A < 1) :
    ∃! g, g ∈ Icc 0 (rootTop y A D) ∧ rootResidual a t y A D g = 0 := by
  let M := rootTop y A D
  let R := rootResidual a t y A D
  have hM : 0 < M := div_pos (by positivity) (by positivity)
  have hMA : ∀ g ∈ Icc 0 M, 0 < 1-t*g*A := by
    intro g hg
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 ht.le) hA.le
    linarith
  have cont : ContinuousOn R (Icc 0 M) := by
    intro g hg
    have hh : ContinuousAt (fun z : ℝ => (1-t*z*A)^(a-1)) g :=
      (by fun_prop : ContinuousAt (fun z : ℝ => 1-t*z*A) g).rpow_const (Or.inl (hMA _ hg).ne')
    exact ((((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sub
      (continuousAt_const.mul hh)) : ContinuousAt R g).continuousWithinAt
  have h0 : R 0 ≤ 0 := by
    simp [R,rootResidual]
    linarith [mul_pos hy hD]
  have h1 : 0 ≤ R M := by
    have hbase := hMA M ⟨hM.le,le_rfl⟩
    have hle := Real.rpow_le_one hbase.le (by nlinarith [mul_pos (mul_pos ht hM) hA])
      (sub_nonneg.mpr ha)
    have id : D^2*M = y*D+A := by dsimp [M,rootTop]; field_simp
    dsimp [R,rootResidual]
    rw [id]
    nlinarith [mul_le_mul_of_nonneg_left hle hA.le]
  obtain ⟨g,hg,hr⟩ := intermediate_value_Icc hM.le cont (show 0 ∈ Icc (R 0) (R M) from ⟨h0,h1⟩)
  refine ⟨g,⟨hg,hr⟩,fun x hx => ?_⟩
  have mono : StrictMonoOn R (Icc 0 M) := by
    intro x hx z hz hlt
    have hlin := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hD)
    have hpow := Real.rpow_le_rpow (hMA z hz).le
      (sub_le_sub_left ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlt.le ht.le) hA.le)) 1) (sub_nonneg.mpr ha)
    dsimp [R,rootResidual]
    linarith [mul_le_mul_of_nonneg_left hpow hA.le]
  exact mono.injOn hx.1 hg (hx.2.trans hr.symm)

/-- The totalized multiplier agrees with the unique positive-branch root where the bracket applies. -/
noncomputable def hebRoot (a t y A D : ℝ) : ℝ := by
  classical
  exact if H : ∃ g, g ∈ Icc 0 (rootTop y A D) ∧ rootResidual a t y A D g = 0
    then H.choose else rootTop y A D

theorem hebRoot_spec {a t y A D : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (hy : 0 < y) (hA : 0 < A) (hD : 0 < D)
    (hsmall : t*rootTop y A D*A < 1) :
    hebRoot a t y A D ∈ Icc 0 (rootTop y A D) ∧
      rootResidual a t y A D (hebRoot a t y A D) = 0 := by
  classical
  obtain H := (heb_root_unique ha ht hy hA hD hsmall).exists
  simpa only [hebRoot,dite_eq_left H] using H.choose_spec

theorem hebD_limit {p m : ℝ} {u y : ℕ → ℝ} {Y : ℝ} (S : SeqHyp u y Y) (hm : 0 < m) :
    Tendsto (fun i => hebD p m (u i) (y i)) atTop (𝓝 (Y^(conj p-1))) := by
  simpa [hebD] using ((S.yr (conj p-1)).mul (S.bB_lim (p := p))).add (S.ylim.mul (S.ur hm))

/-- Along arbitrary sequences approaching the limiting strip, the genuine normalized root
converges. Existence and the shrinking bracket are obtained internally from the coefficients. -/
theorem hebRoot_limit {p m a : ℝ} {u y : ℕ → ℝ} {Y : ℝ} (S : SeqHyp u y Y)
    (ha : 1 ≤ a) (hm : 0 < m) (hA0 : 0 < 1-Y^conj p/p) :
    Tendsto (fun i => hebRoot a (u i^m) (y i) (dD p (u i) (y i)) (hebD p m (u i) (y i)))
      atTop (𝓝 (rootTop Y (1-Y^conj p/p) (Y^(conj p-1)))) := by
  let A := fun i => dD p (u i) (y i)
  let D := fun i => hebD p m (u i) (y i)
  let t := fun i => u i^m
  let M := fun i => rootTop (y i) (A i) (D i)
  let g := fun i => hebRoot a (t i) (y i) (A i) (D i)
  let A₀ := 1-Y^conj p/p
  let D₀ := Y^(conj p-1)
  have hd : 0 < D₀ := Real.rpow_pos_of_pos S.y0pos _
  have hA : Tendsto A atTop (𝓝 A₀) := S.dD_lim
  have hD : Tendsto D atTop (𝓝 D₀) := hebD_limit S hm
  have ht : Tendsto t atTop (𝓝 0) := S.ur hm
  have hM : Tendsto M atTop (𝓝 (rootTop Y A₀ D₀)) :=
    ((S.ylim.mul hD).add hA).div (hD.pow 2) (pow_ne_zero _ hd.ne')
  have hsmall : Tendsto (fun i => t i * M i * A i) atTop (𝓝 0) := by
    simpa using (ht.mul hM).mul hA
  have hspec : ∀ᶠ i in atTop, g i ∈ Icc 0 (M i) ∧ rootResidual a (t i) (y i) (A i) (D i) (g i) = 0 := by
    filter_upwards [hA.eventually (lt_mem_nhds hA0),hD.eventually (lt_mem_nhds hd),
      hsmall.eventually (gt_mem_nhds zero_lt_one)] with i hAi hDi hi
    exact hebRoot_spec ha (Real.rpow_pos_of_pos (S.upos i) _) (S.ypos i) hAi hDi hi
  have tg : Tendsto (fun i => t i*g i) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [hspec] with i hi
      exact mul_nonneg (Real.rpow_pos_of_pos (S.upos i) _).le hi.1.1
    · filter_upwards [hspec] with i hi
      exact mul_le_mul_of_nonneg_left hi.1.2 (Real.rpow_pos_of_pos (S.upos i) _).le
    · simpa using ht.mul hM
  have htga : Tendsto (fun i => t i*g i*A i) atTop (𝓝 0) := by simpa using tg.mul hA
  have hrad : Tendsto (fun i => (1-t i*g i*A i)^(a-1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)).sub htga).rpow_const (p := a-1)
      (Or.inl (by norm_num))
  have H := tendsto_div' ((S.ylim.mul hD).add (hA.mul hrad)) (hD.pow 2) (pow_ne_zero _ hd.ne')
  change Tendsto g atTop (𝓝 (rootTop Y A₀ D₀))
  apply (show Tendsto (fun i => (y i*D i+A i*(1-t i*g i*A i)^(a-1))/D i^2) atTop
    (𝓝 (rootTop Y A₀ D₀)) by simpa [rootTop,Pi.add_apply,Pi.mul_apply] using H).congr'
  filter_upwards [hspec,hD.eventually (lt_mem_nhds hd)] with i hi hDi
  apply (div_eq_iff (pow_ne_zero _ hDi.ne')).mpr
  have eq := hi.2
  dsimp [rootResidual] at eq
  linarith

/-- Uniform root convergence on any compact positive set with positive limiting normal direction. -/
theorem hebRoot_uniform {p m a : ℝ} {J : Set ℝ} (hJ : IsCompact J)
    (hY : ∀ y ∈ J, 0 < y) (hA : ∀ y ∈ J, 0 < 1-y^conj p/p) (ha : 1 ≤ a) (hm : 0 < m) :
    ∀ ε > 0, ∃ cap > 0, ∀ u ∈ Ioc (0:ℝ) cap, ∀ y ∈ J,
      |hebRoot a (u^m) y (dD p u y) (hebD p m u y) -
        rootTop y (1-y^conj p/p) (y^(conj p-1))| ≤ ε := by
  apply uniform_of_seq hJ hY
  · intro y hy
    have Y := hY y hy
    have hh (r : ℝ) : ContinuousAt (fun z : ℝ => z^r) y :=
      continuousAt_id.rpow_const (Or.inl Y.ne')
    exact (((continuousAt_id.mul (hh _)).add (continuousAt_const.sub
      ((hh _).div_const p))).div ((hh _).pow 2) (pow_ne_zero _ (Real.rpow_pos_of_pos Y _).ne')).continuousWithinAt
  · intro u y Y S _ hY₀
    exact hebRoot_limit S ha hm (hA Y hY₀)

end Lemmata.FWSharpRates
