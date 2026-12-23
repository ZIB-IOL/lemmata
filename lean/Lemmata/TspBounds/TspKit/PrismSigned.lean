module

public import Lemmata.TspBounds.TspKit.PrismBill
public import Lemmata.TspBounds.TspKit.LawBilinear

@[expose] public section

namespace Lemmata.TspBounds

/-! A signed-square certificate is valid uniformly over every
joint law, including laws with vanishing marginals. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev PairLaw := Law (A × C)
def Tgram (z : ℕ) (i j : A) := pairing z i.val j.val
def Bgram (z : ℕ) (i : A) (j : C) := pairing z i.val (8+j.val)
def Cgram (z : ℕ) (i j : C) := pairing z (8+i.val) (8+j.val)
def dueMean (k : PairLaw) := k.integrate (fun v => due v.1 v.2)

lemma coupled_eq (z l) (k : PairLaw) :
    k.integrate (coupled z l) =
      k.left.integrate (leftV z l) + k.right.integrate (rightV z l) := by
  rw [Law.left_integrate,Law.right_integrate,← Law.integrate_add]
  rfl

lemma gram_form {I J : Type} [Fintype I] [Fintype J] (z : ℕ)
    (u : I → ℕ) (v : J → ℕ) (p : Law I) (q : Law J) :
    p.bilinear q (fun i j => pairing z (u i) (v j)) =
      ∑ l : Col, polarity z l *
        p.integrate (fun i => component z (u i) l) * q.integrate (fun j => component z (v j) l) := by
  unfold pairing
  rw [Law.bilinear_sum]
  exact sum_congr rfl fun l _ =>
    Law.bilinear_rank_one p q (fun i => component z (u i) l)
      (fun j => component z (v j) l) _

lemma signed_eq (z : ℕ) (k : PairLaw) :
    k.left.bilinear k.left (Tgram z) +
      2*k.left.bilinear k.right (Bgram z) +
      k.right.bilinear k.right (Cgram z) =
    ∑ l : Col, polarity z l * (k.integrate (coupled z l))^2 := by
  unfold Tgram Bgram Cgram
  rw [gram_form,gram_form,gram_form,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [coupled_eq]
  unfold leftV rightV
  ring

lemma signed_le (z : ℕ) (k : PairLaw) :
    (∑ l : Col, polarity z l * (k.integrate (coupled z l))^2) ≤ k.integrate (charge z) := by
  unfold charge
  rw [Law.integrate_sum]
  refine sum_le_sum fun l _ => ?_
  unfold polarity
  cases positive z l
  · simp only [Bool.false_eq_true,ite_false,neg_one_mul,Law.const_integrate]
    exact neg_nonpos.mpr (sq_nonneg _)
  simp only [ite_true,one_mul]
  exact k.integrate_sq _

lemma positive_le (z : ℕ) (k : PairLaw)
    (h : ∀ i : A, ∀ j : C, billTest z i.val j.val = true) :
    k.integrate (charge z) ≤ 2*(dueMean k + adjustment) := by
  have he := k.integrate_le (fun v => bill_le (z := z) v (h _ _))
  rwa [Law.integrate_mul,Law.integrate_add,Law.const_integrate] at he

theorem signed_bound (z : ℕ) (k : PairLaw)
    (h : ∀ i : A, ∀ j : C, billTest z i.val j.val = true) :
    k.left.bilinear k.left (Tgram z) + 2*k.left.bilinear k.right (Bgram z) +
      k.right.bilinear k.right (Cgram z) ≤ 2*(dueMean k + adjustment) := by
  rw [signed_eq]
  exact (signed_le z k).trans (positive_le z k h)

end Prism.Tensor.Pack.Quad
