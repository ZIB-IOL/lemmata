module

public import Lemmata.TspBounds.TspKit.PrismPolar

@[expose] public section

namespace Lemmata.TspBounds

/-! A negative column of a signed-square certificate may pay a linear
adjustment on the joint law. This works with any selected column and
any tangent slope, separately at each histogram pair. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad.Rebate
open TspKit Finset FiniteCheck Bernstein
open scoped BigOperators
set_option maxHeartbeats 1300000

abbrev Price := A × C → ℝ
def Supports (D : Data) (f : Price) :=
  ∀ x : X5, ∀ y : Y2, ∃ l : Col, positive (D.v x y) l = false ∧
    ∃ t : ℝ, ∀ v, t^2/2 + (-t)*coupled (D.v x y) l v ≤ f v

lemma retain {z : ℕ} (k : PairLaw) {l : Col} (h : positive z l = false) :
    (∑ j : Col, polarity z j * (k.integrate (coupled z j))^2) +
      (k.integrate (coupled z l))^2 ≤ k.integrate (charge z) := by
  let c (j : Col) := if j = l then (k.integrate (coupled z j))^2 else 0
  have hc : (k.integrate (coupled z l))^2 = ∑ j : Col, c j := by simp [c]
  unfold charge
  rw [hc,← sum_add_distrib,Law.integrate_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = l
  · subst j
    simp [c,polarity,h,Law.const_integrate]
  simp only [c,ite_eq_right hj,add_zero,polarity]
  cases positive z j
  · simp only [Bool.false_eq_true,ite_false,neg_one_mul,Law.const_integrate]
    exact neg_nonpos.mpr (sq_nonneg _)
  simp only [ite_true,one_mul]
  exact k.integrate_sq _

lemma matrix {D : Data} (h : Valid D) {f} (hf : Supports D f) (k : PairLaw)
    (x : X5) (y : Y2) :
    form D k x y ≤ 2*(dueMean k + adjustment + k.integrate f) + 4*matrixError := by
  let z := D.v x y
  have he : matrixTest D x y = true := atFin (TspKit.FiniteCheck.finish h.grams x) y
  rw [matrixTest,Bool.and_eq_true,Bool.and_eq_true] at he
  have hA (i j : A) : liftedA D x y i j ≤ Tgram z i j + matrixError :=
    entry_le (atFin (atFin he.1.1 i) j)
  have hB (i : A) (j : C) : liftedB D x y i j ≤ Bgram z i j + matrixError :=
    entry_le ((Bool.and_eq_true _ _).mp (atFin (atFin he.1.2 i) j)).1
  have hC (i j : C) : liftedC D x y i j ≤ Cgram z i j + matrixError :=
    entry_le (atFin (atFin he.2 i) j)
  obtain ⟨l,hl,t,ht⟩ := hf x y
  have hh := positive_le z k (fun i j =>
    ((Bool.and_eq_true _ _).mp (atFin (atFin he.1.2 i) j)).2)
  have hr := retain k hl
  have hv := k.integrate_le ht
  rw [Law.integrate_add,Law.const_integrate,Law.integrate_mul] at hv
  rw [form]
  linarith only [hh,hr,hv,sq_nonneg (k.integrate (coupled z l)-t),signed_eq z k,
    k.left.bilinear_error k.left hA,k.left.bilinear_error k.right hB,k.right.bilinear_error k.right hC]

lemma table {D : Data} (h : Valid D) {f} (hf : Supports D f) (k : PairLaw)
    (u : UnitMass x6 y3 k.left k.right) :
    tablePoly k.left k.right ≤ k.integrate line + dueMean k + adjustment +
      2*matrixError + coeffError + k.integrate f := by
  have hh := mean_le x5 y2 k.left k.right (matrix h hf k)
  rw [((u.lowerT xe6_ok).lowerC ye3_ok).const] at hh
  have he := mean_le x6 y3 k.left k.right (coefficient_le h)
  rw [mean_add,mean_add,affine_mean k u,u.const,correction_eq] at he
  unfold tablePoly
  linarith only [he,hh]

theorem polynomial {W D f} (h : Aligned W) (e : Valid D) (hf : Supports D f) :
    PolynomialBound T U (fun v => priceTable v + f v) := by
  intro k
  have he := table e hf k (h.normal _ _)
  have hc := h.bound k.left k.right
  unfold priceTable
  rw [Law.integrate_add,Law.integrate_add,Law.integrate_add,Law.const_integrate]
  change _ ≤ k.integrate line + dueMean k + margin + k.integrate f
  linarith only [he,hc,allowance]

end Prism.Tensor.Pack.Quad.Rebate
