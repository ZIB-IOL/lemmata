module

public import Lemmata.TspBounds.TspKit.PrismStrataScalar

@[expose] public section

namespace Lemmata.TspBounds

/-! A dichotomy for every finite population of labels. A large untilted
score forces both physical correction modes and the internal second
moment into the box for the correlation test. -/
noncomputable section
namespace Prism.Strata
open TspKit Real Finset
open Scalar (Label)
open Tensor.Pack (Aligned)
open Tensor.Pack.Quad (Valid)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L]

structure Range (w : L → Label) : Prop where
  inside : 0.405 ≤ 𝔼 i, tau (w i)
  outside : ∀ j, (𝔼 i, nu j (w i)) ∈ Set.Icc (0.29:ℝ) 0.46

structure Prices : Prop where
  inside : Stage.Checked .internal
  lo : ∀ j, Stage.Checked (.lo j)
  hi : ∀ j, Stage.Checked (.hi j)
  marked : Stage.Checked .marked

def target : ℝ := -0.045676

def Enough (w : L → Label) :=
  base w ≤ target ∨ (Range w ∧ base w - 0.14*(𝔼 i, cap (w i)^2) ≤ target)

theorem dichotomy (p : Prices) {W D} (h : Aligned W) (e : Valid D)
    (cf : Tensor.Pack.Quad.Rebate.Confirmed D) (w : L → Label) : Enough w := by
  by_cases hb : base w ≤ target
  · exact Or.inl hb
  apply Or.inr
  have hb' : -0.045676 < base w := lt_of_not_ge hb
  refine ⟨⟨?_,fun j => ⟨?_,?_⟩⟩,?_⟩
  · have hh := Stage.scalar p.inside h e cf w
    have hc : (Stage.menu .internal).bound = -0.045676 := by
      norm_num [Stage.menu,Stage.goal,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  · have hh := Stage.scalar (p.lo j) h e cf w
    have hc : (Stage.menu (.lo j)).bound = -0.045676 := by
      norm_num [Stage.menu,Stage.goal,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  · have hh := Stage.scalar (p.hi j) h e cf w
    have hc : (Stage.menu (.hi j)).bound = -0.045676 := by
      norm_num [Stage.menu,Stage.goal,Chart.Menu.bound]
    simp only [Stage.charge,← mul_expect,expect_sub_distrib,Fintype.expect_const,hc] at hh
    linarith only [hh,hb']
  have hh := Stage.scalar p.marked h e cf w
  have hc : (Stage.menu .marked).bound = target := by
    norm_num [Stage.menu,Stage.goal,Chart.Menu.bound,target]
  simpa only [Stage.charge,expect_neg_distrib,← mul_expect,hc,sub_eq_add_neg] using hh

end Prism.Strata
