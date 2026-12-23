module

public import Lemmata.TspBounds.TspKit.PrismStrataRates
public import Lemmata.TspBounds.TspKit.PrismStrataMoments
public import Lemmata.TspBounds.TspKit.PrismWarpConditions

@[expose] public section

namespace Lemmata.TspBounds

/-! Any of the price trees gives an estimate for arbitrary finite label
populations. The empirical second moments enter as separate charges. -/
noncomputable section
namespace Prism.Strata
open TspKit TspKit.Directed Real Finset
open Tensor.Pack (A C T U)
open Tensor.Pack.Quad (s PairLaw Valid priceTable)
open Chart (Input Menu)
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L]

def base (w : L → Label) : ℝ :=
  (𝔼 i, Tensor.Joint.cost s (w i)) +
    2/15*Tensor.mean (Tensor.price ∘ w) (Tensor.Joint.common s ∘ w)

namespace Stage

def Checked (d : Stage) := Chart.Divide.Proof d.menu.accepted Chart.root

theorem at_label {d : Stage} (ok : d.Checked) (v : Label) :
    ∃ k : PairLaw, (∀ t, Tensor.Joint.cost s v + k.integrate priceTable ≤ t →
        Warp.Suitable t v k) ∧
      (Tensor.Joint.cost s v + charge v d) + k.integrate d.rate ≤ d.menu.bound := by
  obtain ⟨i,p,k,hx,hh,hv,m⟩ := Menu.on_labels d.data ok v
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

theorem scalar {d : Stage} (ok : d.Checked) {W D} (h : Tensor.Pack.Aligned W) (e : Valid D)
    (cf : Tensor.Pack.Quad.Rebate.Confirmed D) (w : L → Label) :
    base w + (𝔼 i, charge (w i) d) ≤ d.menu.bound := by
  choose g hg hc using fun i => at_label ok (w i)
  let f (i : L) := Tensor.Joint.cost s (w i) + (g i).integrate priceTable
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  have he := Warp.grid_many Warp.conditions w g
    (fun i => hg i m (hm (Set.mem_range_self i)))
  have hp := Tensor.Pack.Quad.Rebate.polynomial h e
    (Tensor.Pack.Quad.Rebate.supports cf d.slope) (Law.mix g)
  have hh := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/15)).trans hp
  have hv := (expect_le_expect (fun i (_ : i ∈ (univ : Finset L)) => hc i)).trans_eq
    (Fintype.expect_const _)
  rw [expect_add_distrib,expect_add_distrib] at hv
  change _ ≤ (Law.mix g).integrate d.rate at hh
  rw [Law.integrate_mix] at hh
  unfold base
  linarith only [hh,hv]

theorem plain_bound (ok : Checked .plain) {W D} (h : Tensor.Pack.Aligned W) (e : Valid D)
    (cf : Tensor.Pack.Quad.Rebate.Confirmed D) : Tensor.Pack.Quad.ListBound (-0.045549) := by
  intro I _ _ w
  have he := scalar ok h e cf w
  simp only [charge,Fintype.expect_const,add_zero] at he
  have ht : (menu .plain).bound = -0.045549 := by norm_num [menu,goal,Menu.bound]
  rw [ht] at he
  exact (Tensor.Joint.corrected (by norm_num [s] : 0 ≤ s) w).trans he

end Stage
end Prism.Strata
