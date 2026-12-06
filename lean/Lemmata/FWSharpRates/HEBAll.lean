module

public import Lemmata.FWSharpRates.HEBRepel
public import Lemmata.FWSharpRates.HEBLower
public import Lemmata.FWSharpRates.HEBTwoLocal
public import Lemmata.FWSharpRates.NeutralMap

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- A single tracked orbit for each small radial initialization, for every parameter
pair. The neutral case uses a covered two-step band and exact signed drift. -/
theorem heb_all_tracked {p a L : ℝ} (hp : 2≤p) (ha : 2≤a) (hL : 2≤L) (short : Bool) :
    let C := transverseFixed p (if short then 2/L else 1)
    ∃ cap>0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ u y : ℕ → ℝ,
      u 0=u₀ ∧ 0<y 0 ∧ y 0<1 ∧ HEBRecurrence short p a L u y ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 C) := by
  let B := if short then 2/L else 1
  let C := transverseFixed p B
  let d := 1-2*conj p+B
  have hp' : 1<p := by linarith
  have hL' : 0<L := by linarith
  have hB : 0<B := by dsimp [B]; split <;> positivity
  have hB1 : B≤1 := by
    dsimp [B]; split
    · exact (div_le_one hL').mpr hL
    · exact le_rfl
  obtain ⟨co,c1,hA,-⟩ := heb_center_interior hp hB hB1
  obtain ⟨-,fix,der⟩ := transverse_fixed_deriv hp hB hB1
  rcases lt_trichotomy d (-1) with repel|neutral|attract
  · exact heb_repelling_tracked hp' ha hL' co c1 hA fix der repel
  · have side (y : ℝ) (hy : 0<y) (hFy : 0<hebF short p L y) :=
      neutral_transverse_sides (β := B) hp hB hB1 neutral hy hFy
    obtain ⟨l,r,cap,k,hl,hr,band⟩ := heb_neutral_band (C := C) (short := short)
      hp' ha hL' co c1 hA fix side
    refine ⟨cap,band.hcap,fun u₀ h₀ => ?_⟩
    obtain ⟨u,y,init,inside,R,ul,yl⟩ := heb_neutral_tracked band hp' ha co hA fix u₀ h₀
    exact ⟨u,y,init,hl.trans_le inside.1,inside.2.trans_lt hr,R,ul,yl⟩
  · have stab : |d|<1 := abs_lt.mpr ⟨attract,by dsimp [d]; linarith [conj_gt_one hp']⟩
    obtain ⟨cap,hcap,H⟩ := heb_attracting_tracked (C := C) (short := short)
      hp' ha hL' co hA fix der stab
    refine ⟨cap,hcap,fun u₀ h₀ => ?_⟩
    obtain ⟨u,y,init,seed,R,ul,yl⟩ := H u₀ h₀
    exact ⟨u,y,init,seed.symm ▸ co,seed.symm ▸ c1,R,ul,yl⟩

/-- The anisotropic sharp lower bound for the original-coordinate objectives and
actual exact-line-search or fixed-Euclidean-short-step trajectories on the planar
ell-p ball. A single initialization suffices for all times and the leading constant
is explicit. A priori L at least 2 includes all valid global smoothness choices. -/
theorem anisotropic_all_lower {p a L : ℝ} (hp : 2≤p) (ha : 2≤a) (hL : 2≤L) (short : Bool) :
    let B := if short then 2/L else 1
    let C := transverseFixed p B
    let m := a-2/p
    let K := 2*C^(2-conj p)*(1-C^conj p/p)
    ∃ cap>0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ y₀∈Ioo (0:ℝ) 1, ∃ X V γ,
      X 0 = hebPoint u₀ (y₀*u₀^(a-1/p)) ∧
      (if short then FixedShortRun (lpBall p 2) (anisotropic a) L X V γ
        else Lemmata.FWCurvatureLB.IsELSRun (lpBall p 2) (anisotropic a) X V γ) ∧
      Tendsto (fun n : ℕ => (anisotropic a (X n)-anisotropic a (e1 0))*(n:ℝ)^(a/m))
        atTop (𝓝 ((2/a)*(m*K)^(-(a/m)))) := by
  let B := if short then 2/L else 1
  have hB : 0<B := by dsimp [B]; split <;> positivity
  have hB1 : B≤1 := by
    dsimp [B]; split
    · exact (div_le_one (by linarith)).mpr hL
    · exact le_rfl
  obtain ⟨co,_,hA,_⟩ := heb_center_interior hp hB hB1
  obtain ⟨-,fix,-⟩ := transverse_fixed_deriv hp hB hB1
  obtain ⟨r,hr,H⟩ := heb_all_tracked hp ha hL short
  refine ⟨min r 1,lt_min hr zero_lt_one,fun u₀ hu => ?_⟩
  obtain ⟨u,y,init,ypos,ylt,R,ul,yl⟩ := H u₀ ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have initial : hebIterate p a u y 0 = hebPoint u₀ (y 0*u₀^(a-1/p)) := by simp [hebIterate,init]
  have feas := heb_seed_feasible hp ha hu.1 (hu.2.trans (min_le_right _ _)) ypos ylt.le
  have run := R.realizes (by linarith) ha (initial ▸ feas)
  refine ⟨y 0,⟨ypos,ylt⟩,_,_,_,initial,run,?_⟩
  have law := R.objective_limit (by linarith) ha (by linarith) co hA ul yl
  dsimp only at law
  rw [heb_fixed_coefficient co fix] at law
  have zero : anisotropic a (e1 0) = 0 := by
    simp [anisotropic,e1_apply,Real.zero_rpow (by linarith : a ≠ 0)]
  simp only [zero,sub_zero]
  exact law

end Lemmata.FWSharpRates
