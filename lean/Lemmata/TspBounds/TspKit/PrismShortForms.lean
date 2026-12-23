module

public import Lemmata.TspBounds.TspKit.PrismShortPolynomial

@[expose] public section

namespace Lemmata.TspBounds

/-! Completing the two short-side squares, with a proof that no
determinant vanishes even at a maximally imbalanced pool. -/
noncomputable section
namespace Prism.Strata.Short
open Saddle (a b c W J)
set_option maxHeartbeats 1300000
variable {x d : ℝ}

lemma D_pos (x) : 0 < D x := by have := Saddle.c_pos;unfold D;positivity
lemma Y_nn (hx : 0 ≤ x) : 0 ≤ Y x := by have := Saddle.c_pos;unfold Y;positivity
lemma D_y (x) : D x*Saddle.y x = Y x := mul_div_cancel₀ _ (D_pos x).ne'
lemma W_q (x) : W x*Saddle.q x = D x := mul_div_cancel₀ _ (Saddle.W_pos x).ne'
lemma column (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ first x d ∧ 0 ≤ second x d ∧ (0 < first x d ∨ 0 < second x d) := by
  have ha := mul_nonneg hx.1 (Y_nn hx.1)
  have he : x*Y x ≤ D x := by
    have hu := pow_le_pow_left₀ hx.1 hx.2 4
    unfold Y D
    linarith only [hu]
  refine ⟨sub_nonneg.mpr ((mul_le_of_le_one_right ha hd.2).trans he),
    mul_nonneg (mul_nonneg hx.1 (by linarith only [hd.1])) (D_pos _).le,?_⟩
  rcases le_or_gt d 0 with h|h
  · exact Or.inl (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha h).trans_lt (D_pos _)))
  rcases hx.1.eq_or_lt with hh|hh
  · exact Or.inl (by rw [first,← hh,zero_mul,zero_mul,sub_zero];exact D_pos _)
  exact Or.inr (mul_pos (mul_pos hh (by positivity)) (D_pos _))

lemma regular (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (-1:ℝ) 1) :
    0 < det x d ∧ 0 < adj x d := by
  obtain ⟨hs,ht,h⟩ := column hx hd
  have ha := Saddle.a_pos
  have hb := Saddle.b_pos
  have he : 0 < 1+a^2-4*b^2 := by linarith only [Word.rangeG.1]
  have hw : 0 < (first x d)^4+(second x d)^4 := by rcases h with h|h <;> positivity
  have hv : 0 < V (first x d) (second x d) := by
    unfold V;rcases h with h|h <;> positivity
  constructor
  · have eq (s t) : G s t = a*(s^4+t^4) + (1+a^2-4*b^2)*s^2*t^2 := by
      unfold G U V T;ring
    rw [det,eq]
    exact add_pos_of_pos_of_nonneg (mul_pos ha hw) (by positivity)
  have hy := Y_nn hx.1
  have hh := D_pos x
  have hu : 0 ≤ U (first x d) (second x d) := by unfold U;positivity
  have hk : 0 ≤ T (first x d) (second x d) := by unfold T;positivity
  unfold adj H
  positivity

lemma projection (x s t u v : ℝ) :
    (D x*u-Y x*v)^2 * G s t ≤ J u s v t * H x s t := by
  have he : J u s v t = U s t * u^2 + 2*T s t*u*v+V s t*v^2 := by
    unfold J U V T;ring
  rw [he,G,H]
  linarith only [sq_nonneg (u*(U s t*Y x + T s t*D x)+v*(T s t*Y x + V s t*D x))]

lemma add_two {A B P Q k u v : ℝ} (ha : 0 < A) (hb : 0 < B) (hk : 0 ≤ k)
    (hu : u^2*k ≤ P*A) (hv : v^2*k ≤ Q*B) :
    (u+v)^2*k ≤ (P+Q)*(A+B) := by
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ B*(A+B) by positivity),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ A*(A+B) by positivity),
    mul_nonneg (sq_nonneg (u*B-v*A)) hk]

lemma combine (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (u v r s : ℝ) :
    ((D x*u-Y x*v)+(D x*r-Y x*s))^2 * (det x d*det x (-d)) ≤
      (J u (first x (-d)) v (second x (-d)) + J r (first x d) s (second x d))*mix x d := by
  obtain ⟨ha,hb⟩ := regular hx (show d ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [hd.1],hd.2⟩)
  obtain ⟨hc,he⟩ := regular hx (show -d ∈ Set.Icc (-1:ℝ) 1 from
    ⟨by linarith [hd.2],by linarith [hd.1]⟩)
  rw [mix,add_comm (adj x d*det x (-d))]
  refine add_two (mul_pos he ha) (mul_pos hb hc) (mul_pos ha hc).le ?_ ?_
  · have h : (D x*u-Y x*v)^2 * det x (-d) ≤
        J u (first x (-d)) v (second x (-d)) * adj x (-d) := projection _ _ _ _ _
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  have h : (D x*r-Y x*s)^2 * det x d ≤
      J r (first x d) s (second x d) * adj x d := projection _ _ _ _ _
  linarith only [mul_le_mul_of_nonneg_right h hc.le]

end Prism.Strata.Short
