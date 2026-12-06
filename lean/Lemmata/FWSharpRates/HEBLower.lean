module

public import Lemmata.FWSharpRates.HEBAttract

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- Conversion of the multiplier-form coefficient to the fixed-point closed form. -/
theorem heb_fixed_coefficient {p B C : ℝ} (hC : 0<C)
    (hf : transverseMap p B C = C) :
    B*rootTop C (1-C^conj p/p) (C^(conj p-1))*(1-C^conj p/p) =
      2*C^(2-conj p)*(1-C^conj p/p) := by
  have eq := limiting_update (p := p) (beta := B) hC
  rw [hf] at eq
  let D := C^(conj p-1)
  have hd : 0 < D := Real.rpow_pos_of_pos hC _
  let A := 1-C^conj p/p
  have cg : B*rootTop C A D*D-C=C := by
    simpa only [A,D,rootTop,mul_div_assoc,add_comm (1-C^conj p/p)] using eq
  have iso : B*rootTop C A D=2*C/D := by apply (eq_div_iff hd.ne').mpr; linarith
  have power : C/D = C^(2-conj p) := by
    dsimp [D]
    conv_lhs => lhs; rw [← Real.rpow_one C]
    rw [← Real.rpow_sub hC]
    congr 1; ring
  change B*rootTop C A D*A = 2*C^(2-conj p)*A
  rw [iso,mul_div_assoc,power]

/-- End-to-end anisotropic fixed-trajectory lower bound in the attracting range.
Both rule predicates are upstream FW predicates with the concrete Euclidean short-step denominator. -/
theorem anisotropic_attracting_lower {p a L : ℝ} (hp : 2 ≤ p) (ha : 2 ≤ a) (hL : 2 ≤ L)
    (short : Bool)
    (hstab : |1-2*conj p+(if short then 2/L else 1)| < 1) :
    let B := if short then 2/L else 1
    let C := transverseFixed p B
    let m := a-2/p
    let K := 2*C^(2-conj p)*(1-C^conj p/p)
    ∃ cap > 0, ∀ u₀ ∈ Ioc (0:ℝ) cap, ∃ X V γ,
      X 0 = hebPoint u₀ (C*u₀^(a-1/p)) ∧
      (if short then FixedShortRun (lpBall p 2) (anisotropic a) L X V γ
        else Lemmata.FWCurvatureLB.IsELSRun (lpBall p 2) (anisotropic a) X V γ) ∧
      Tendsto (fun n : ℕ => anisotropic a (X n)*(n:ℝ)^(a/m))
        atTop (𝓝 ((2/a)*(m*K)^(-(a/m)))) := by
  let B := if short then 2/L else 1
  let C := transverseFixed p B
  have hB : 0 < B := by dsimp [B]; split <;> positivity
  have hB1 : B ≤ 1 := by
    dsimp [B]
    split
    · exact (div_le_one (by linarith)).mpr hL
    · exact le_rfl
  obtain ⟨co,c1,A,-⟩ := heb_center_interior hp hB hB1
  obtain ⟨-,fix,der⟩ := transverse_fixed_deriv hp hB hB1
  obtain ⟨r,hr,good⟩ := heb_attracting_tracked (C := C) (p := p) (a := a) (L := L)
    (short := short) (by linarith) ha (by linarith) co A fix der hstab
  refine ⟨min r 1,lt_min hr zero_lt_one,fun u₀ hu => ?_⟩
  obtain ⟨u,y,initU,initY,R,ul,yl⟩ := good u₀ ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have initial : hebIterate p a u y 0 = hebPoint u₀ (C*u₀^(a-1/p)) := by
    simp [hebIterate,initU,initY]
  have feas := heb_seed_feasible hp ha hu.1 (hu.2.trans (min_le_right _ _)) co c1.le
  have run := R.realizes (by linarith) ha (initial ▸ feas)
  refine ⟨_,_,_,initial,run,?_⟩
  have H := R.objective_limit (by linarith) ha (by linarith) co A ul yl
  dsimp only at H
  rw [heb_fixed_coefficient co fix] at H
  exact H

end Lemmata.FWSharpRates
