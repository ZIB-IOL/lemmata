module

public import Lemmata.TspBounds.TspKit.PrismMenuLaw
public import Lemmata.TspBounds.TspKit.PrismMenuTree

@[expose] public section

namespace Lemmata.TspBounds

/-! One interpolation theorem for any menu of knot prices. -/
noncomputable section
namespace Prism.Chart.Menu
open TspKit TspKit.Directed Real Finset
open Tensor.Pack.Quad (PairLaw)
set_option maxHeartbeats 1300000
variable {m : Menu} {i : Input} {X Y P : Table}

structure Majorant (m : Menu) (X Y P : Table) (i : Input) (p : Point) (k : PairLaw) : Prop where
  x : (m.internal i).up p ≤ Q*k.integrate X
  y : ∀ j, (m.external i j).up p ≤ Q*k.integrate Y
  cost : (m.fee i).up p + Q*k.integrate P ≤ Q*m.bound

lemma paid_corner (d : Data m X Y P) (h : m.accepted i = true) (a : Corner) :
    ∃ k, Paid m X Y P (m.T i (sign a.1) (sign a.2)) (m.B i (sign a.1) (sign a.2))
      (m.L i (sign a.1) (sign a.2)) k := by
  have he : m.proposal i a = true := by
    simp only [accepted,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_,h0⟩,h1⟩,h2⟩,h3⟩ := h
    rcases a with ⟨u,v⟩
    cases u <;> cases v <;> assumption
  exact ⟨ticket he,paid d he⟩

lemma mix_corners (d : Data m X Y P) (h : m.accepted i = true) (p : Point) :
    ∃ k, Majorant m X Y P i p k := by
  choose law hl using paid_corner d h
  refine ⟨(bary p).bind law,?_,?_,?_⟩
  · have hh (a) : corner (m.internal i) a ≤ Q*(law a).integrate X := by
      simpa only [corner,T,Int.cast_neg,neg_neg] using (hl a).x
    simpa only [interpolate,Law.integrate_mul,Law.integrate_bind] using (bary p).integrate_le hh
  · intro j
    have hh (a) : corner (m.external i j) a ≤ Q*(law a).integrate Y := by
      have he := (hl a).y
      simp only [B,Int.cast_neg,neg_neg,Int.cast_max] at he
      cases j
      · exact (le_max_left _ _).trans he
      exact (le_max_right _ _).trans he
    simpa only [interpolate,Law.integrate_mul,Law.integrate_bind] using (bary p).integrate_le hh
  have hh (a) : corner (m.fee i) a + Q*(law a).integrate P ≤ Q*m.bound := (hl a).cost
  have he := (bary p).integrate_le hh
  rw [Law.integrate_add,interpolate,Law.integrate_mul,Law.const_integrate] at he
  rw [Law.integrate_bind]
  exact he

theorem on_labels (d : Data m X Y P) (h : Divide.Proof m.accepted root)
    (v : Scalar.Label) :
    ∃ i : Input, ∃ p : Point, ∃ k : PairLaw, i.x.Fits p v.x ∧ i.h.Fits p v.h ∧
      m.valid i = true ∧ Majorant m X Y P i p k := by
  obtain ⟨i,p,hx,hh,ht⟩ := h.covers v
  obtain ⟨k,hk⟩ := mix_corners d ht p
  simp only [accepted,Bool.and_eq_true] at ht
  exact ⟨i,p,k,hx,hh,ht.1.1.1.1,hk⟩

end Prism.Chart.Menu
