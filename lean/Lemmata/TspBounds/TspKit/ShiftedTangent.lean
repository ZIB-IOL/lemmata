module

public import Lemmata.TspBounds.TspKit.ShiftedSlope

@[expose] public section

namespace Lemmata.TspBounds

/-! A supporting line in log H gives a bound for any finite law
whose expected log H dominates the original value. -/
noncomputable section
namespace TspKit.Shifted
open LogChord Real Set
set_option maxHeartbeats 1300000
variable {D E F x z : ℝ}

def gap (D E F x z : ℝ) :=
  log (poly D E F z) - slope D E F x * log (H z)

lemma Shape.derive (s : Shape D E F) (x : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (gap D E F x) ((slope D E F z - slope D E F x)/(z+1/4)) z := by
  have hp : HasDerivAt (poly D E F) (E+2*F*z) z := by
    have hu := ((hasDerivAt_const z D).add ((hasDerivAt_id' z).const_mul E)).add
      (((hasDerivAt_id' z).pow 2).const_mul F)
    convert hu using 1
    · rfl
    norm_num
    ring
  have hh : HasDerivAt H (4/5) z := by
    have hu := ((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id' z).const_mul 4)).div_const 5
    convert hu using 1
    · rfl
    norm_num
  have ht := (hp.log (s.pos hz).ne').sub ((hh.log (H_pos hz).ne').const_mul (slope D E F x))
  convert ht using 1
  · rfl
  have h₀ : 0 < 1+4*z := by positivity
  have h₁ : 0 < z+1/4 := by positivity
  have h₂ := s.pos hz
  rw [show slope D E F z = (z+1/4)*(E+2*F*z)/poly D E F z from rfl,H]
  field_simp
  ring

lemma Shape.support (s : Shape D E F) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    gap D E F x x ≤ gap D E F x z := by
  have hd {l u : ℝ} (hl : 0 ≤ l) (t : ℝ) (ht : t ∈ Icc l u) :=
    s.derive x (hl.trans ht.1)
  rcases le_total x z with he|he
  · have hm : MonotoneOn (gap D E F x) (Icc x z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hd hx.1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd hx.1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have hh := interior_subset ht
      rw [(hd hx.1 t hh).deriv]
      exact div_nonneg (sub_nonneg.mpr (s.compare hx.1 (hh.2.trans hz.2) hh.1))
        (by linarith only [hx.1,hh.1])
    exact hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  have hm : AntitoneOn (gap D E F x) (Icc z x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd hz.1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd hz.1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hh := interior_subset ht
    rw [(hd hz.1 t hh).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (s.compare (hz.1.trans hh.1) hx.2 hh.2))
      (by linarith only [hz.1,hh.1])
  exact hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he

theorem Shape.integral {A : Type} [Fintype A] {v : A → ℝ} {p : Law A}
    (s : Shape D E F) (hx : x ∈ Icc (0:ℝ) 1) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (h : Dominates (H x) (H ∘ v) p) :
    log (poly D E F x) ≤ p.integrate (fun i => log (poly D E F (v i))) := by
  have he := (log_le_iff_le_exp (H_pos hx.1)).mpr h.bound
  have hh (i : A) : gap D E F x x + slope D E F x * log (H (v i)) ≤
      log (poly D E F (v i)) := le_sub_iff_add_le.mp (s.support hx (hv i))
  have hi := p.integrate_le hh
  rw [Law.integrate_add,Law.const_integrate,Law.integrate_mul,gap] at hi
  simp only [Function.comp_apply] at he
  linarith only [hi,mul_le_mul_of_nonneg_left he (s.nn hx.1)]

end TspKit.Shifted
