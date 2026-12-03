module

public import Lemmata.ThreeSpaceColoring.Statement
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Plancherel for the integral Fourier transform on three-space -/

public section

namespace Lemmata.ThreeSpaceColoring

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap ContDiff

/-- On integrable square-integrable functions the integral Fourier transform
represents the Hilbert-space transform almost everywhere. -/
theorem fourier_ae_eq_L2 {f : Space → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 volume) := by
  let F : Lp ℂ 2 volume := 𝓕 (h2.toLp f)
  apply ae_eq_of_integral_contDiff_smul_eq
    (show Continuous (𝓕 f) from VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1).locallyIntegrable ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro g hg hc
  let φ := (hc.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have he := congrArg (fun T : 𝓢'(Space, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  change (𝓕 (h2.toLp f : 𝓢'(Space, ℂ))) φ = (F : 𝓢'(Space, ℂ)) φ at he
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  have he' : (∫ x, (𝓕 φ) x • f x) = ∫ x, φ x • F x := by
    refine Eq.trans ?_ he
    exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => congrArg (fun z => (𝓕 φ) x • z) hx.symm)
  have swap : (∫ x, φ x • 𝓕 f x) = ∫ x, (𝓕 φ) x • f x := by
    symm
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Space) Real.continuous_fourierChar continuous_inner φ.integrable h1
  simpa [φ] using swap.trans he'

/-- The integral of squared norms is preserved by the integral Fourier transform. -/
theorem integral_sq_norm_fourier {f : Space → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have energy (u : Lp ℂ 2 (volume : Measure Space)) : (∫ x, ‖u x‖^2) = ‖u‖^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    calc
      _ = inner ℂ u u := by
        rw [L2.inner_def]
        simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      _ = _ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 volume) x‖^2 :=
      integral_congr_ae ((fourier_ae_eq_L2 h1 h2).mono fun _ he => congrArg (fun z => ‖z‖^2) he)
    _ = ‖h2.toLp f‖^2 := by rw [energy, Lp.norm_fourier_eq]
    _ = ∫ x, ‖f x‖^2 := (energy _).symm.trans <| integral_congr_ae
      (h2.coeFn_toLp.mono fun _ he => congrArg (fun z => ‖z‖^2) he)

theorem integrable_sq_norm_fourier {f : Space → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖^2) := by
  have h : MemLp (𝓕 f) 2 := (memLp_congr_ae (fourier_ae_eq_L2 h1 h2)).mpr (Lp.memLp _)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

end Lemmata.ThreeSpaceColoring
