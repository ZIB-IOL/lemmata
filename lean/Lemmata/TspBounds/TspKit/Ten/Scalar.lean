module

public import Lemmata.TspBounds.TspKit.Ten.Corner
public import Lemmata.TspBounds.TspKit.PrismStrataCases

@[expose] public section

namespace Lemmata.TspBounds

/-! Transfer from the conditional certificate to the original dichotomy.
The range, four correction modes and thresholds are unchanged. -/
noncomputable section
namespace Prism.Strata.Shared
open TspKit TspKit.Directed Real Finset
open Tensor.Pack (A C T U)
open Tensor.Pack.Ten
open Tensor.Pack.Quad (s PairLaw priceTable)
open Chart (Input Menu)
open Scalar (Label)
open Stage (charge valid_base log_ok evaluation)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {L : Type} [Fintype L] [Nonempty L]

theorem at_label {d : Stage} (ok : Chart.Divide.Complete accept Chart.root) (hd : d ≠ .plain) (v : Label) :
    ∃ k : PairLaw, (∀ t, Tensor.Joint.cost s v + k.integrate priceTable ≤ t →
        Warp.Suitable t v k) ∧
      (Tensor.Joint.cost s v + charge v d) + k.integrate (rate (phase d)) ≤ (menu d).bound := by
  obtain ⟨r,hr,hf⟩ := ok v (Chart.root_within v)
  obtain ⟨p,hx,hh⟩ := Chart.coordinates hr
  have ht := accepted hd hf
  obtain ⟨k,m⟩ := Menu.mix_corners (data d) ht p
  have hv : Stage.valid r.input d = true := by
    simp only [Menu.accepted,Bool.and_eq_true] at ht
    exact ht.1.1.1.1
  have h := Chart.covers_of_valid hx hh (valid_base d hv)
  have ht := Tensor.price_ok v
  have hb := Tensor.Joint.common_ok s v
  refine ⟨k,fun t hk => ⟨⟨(Warp.moment_pos ht).le,fun a => Warp.moment_pos
    (Tensor.Pack.T_ok a),?_⟩,⟨?_,fun j => Chart.Y_pos j,?_⟩,hk⟩,?_⟩
  · rw [Law.left_integrate]
    exact (log_ok h).trans (exp_le_exp.mpr ((div_le_iff₀ Qpos).mpr (by rw [mul_comm];exact m.x)))
  · rw [LogChord.outside]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1 + Tensor.Joint.common s v by
      linarith only [hb.1])]
  · rw [Law.right_integrate]
    exact h.exterior m.y
  apply le_of_mul_le_mul_left _ Qpos
  rw [mul_add]
  exact (add_le_add (evaluation d h hv).below le_rfl).trans m.cost

theorem scalar {d : Stage} (ok : Chart.Divide.Complete accept Chart.root) (hd : d ≠ .plain)
    {W} (h : Tensor.Pack.Aligned W) (hc0 : CoversFees) (w : L → Label) :
    base w + (𝔼 i, charge (w i) d) ≤ (menu d).bound := by
  choose g hg hc using fun i => at_label ok hd (w i)
  let f (i : L) := Tensor.Joint.cost s (w i) + (g i).integrate priceTable
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  have he := Warp.grid_many Warp.conditions w g
    (fun i => hg i m (hm (Set.mem_range_self i)))
  have hp := polynomial_bound h hc0 (phase d) (Law.mix g)
  have hh := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/15)).trans hp
  have hv := (expect_le_expect (fun i (_ : i ∈ (univ : Finset L)) => hc i)).trans_eq
    (Fintype.expect_const _)
  rw [expect_add_distrib,expect_add_distrib] at hv
  change _ ≤ (Law.mix g).integrate (rate (phase d)) at hh
  rw [Law.integrate_mix] at hh
  unfold base
  linarith only [hh,hv]

theorem sufficient (ok : Chart.Divide.Complete accept Chart.root)
    {W} (h : Tensor.Pack.Aligned W) (hc0 : CoversFees) (w : L → Label) : Enough w := by
  by_cases hb : base w ≤ target
  · exact Or.inl hb
  apply Or.inr
  have hb' : -0.045676 < base w := lt_of_not_ge hb
  refine ⟨⟨?_,fun j => ⟨?_,?_⟩⟩,?_⟩
  · have hh := scalar (d := .internal) ok (by simp) h hc0 w
    have hc : (menu .internal).bound = -0.045676 := by
      norm_num [menu,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  · have hh := scalar (d := (.lo j)) ok (by simp) h hc0 w
    have hc : (menu (.lo j)).bound = -0.045676 := by
      norm_num [menu,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  · have hh := scalar (d := (.hi j)) ok (by simp) h hc0 w
    have hc : (menu (.hi j)).bound = -0.045676 := by
      norm_num [menu,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  have hh := scalar (d := .marked) ok (by simp) h hc0 w
  have hc : (menu .marked).bound = target := by
    norm_num [menu,Chart.Menu.bound,target]
  simpa only [Stage.charge,expect_neg_distrib,← mul_expect,hc,sub_eq_add_neg] using hh

end Prism.Strata.Shared
