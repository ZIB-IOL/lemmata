module

public import Lemmata.TspBounds.TspKit.TypicalNormalize
public import Lemmata.TspBounds.TspKit.TypicalChords

@[expose] public section

namespace Lemmata.TspBounds

/-! One scalar contraction holds for every pair of positive unit
vectors. Multipliers at opposite ends of each short link are reciprocal. -/
noncomputable section
namespace Typical
open Real TspCount
variable {a b d e U V g h : ℝ}

lemma majority (p : Pair h U V) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hab : a^2+d^2=1) (hbe : b^2+e^2=1) (hm : d^2+e^2 ≤ a^2+b^2) :
    ∃ c t, 0 < c ∧ cost t h U V a b d e 1 c ≤ top := by
  obtain ⟨j,s,hj,hs,h₁,hn,h₂,h₃⟩ := ratio ha hb hd he hab hbe hm
  obtain ⟨c,t,hc,hct⟩ := cover hs.le h₁
  refine ⟨c,t,hc,?_⟩
  have H := normalized t p hu hv (by positivity) (by positivity) (by positivity) (by positivity)
    h₂ h₃ hs.le hc hn hct
  rwa [mul_div_cancel₀ _ hj.ne',mul_div_cancel₀ _ hj.ne',
    mul_div_cancel₀ _ (mul_pos hj hs).ne',mul_div_cancel₀ _ (mul_pos hj hs).ne'] at H

lemma flip_cost (t h U V a b d e c : ℝ) :
    cost (-t) h U V a b d e c 1 = cost t h V U d e a b 1 c := by
  simp only [cost,fee,neg_sq,fork,duo,low,high,neg_neg]
  ring

lemma direction (p : Pair h U V) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hab : a^2+d^2=1) (hbe : b^2+e^2=1) :
    ∃ c₀ c₁ t, 0 < c₀ ∧ 0 < c₁ ∧ cost t h U V a b d e c₀ c₁ ≤ top := by
  rcases le_total (d^2+e^2) (a^2+b^2) with hm|hm
  · obtain ⟨c,t,hc,hct⟩ := majority p hu hv ha hb hd he hab hbe hm
    exact ⟨1,c,t,one_pos,hc,hct⟩
  obtain ⟨c,t,hc,hct⟩ := majority p.flip hv hu hd he ha hb
    ((add_comm _ _).trans hab) ((add_comm _ _).trans hbe) hm
  exact ⟨c,1,-t,hc,one_pos,by rwa [flip_cost]⟩

lemma contraction (H : Good g h) {x y : Bool → ℝ} (hx : UnitPair x) (hy : UnitPair y) :
    ∃ c : Bool → ℝ, ∃ t, (∀ i, 0 < c i) ∧
      cost t h (left g) (right g) (x false) (y false) (x true) (y true) (c false) (c true) ≤ top := by
  obtain ⟨U,V,hu,hv,p⟩ := H
  have hi : 0 ≤ left g := by unfold left; positivity
  have hj : 0 ≤ right g := by unfold right; positivity
  obtain ⟨c₀,c₁,t,h₀,h₁,ht⟩ := direction p (hi.trans hu) (hj.trans hv) (hx.pos _) (hy.pos _)
    (hx.pos _) (hy.pos _) hx.normal hy.normal
  refine ⟨fun i => if i then c₁ else c₀,t,by intro i; cases i <;> assumption,?_⟩
  simp only [Bool.false_eq_true,ite_false,ite_true]
  have h₀x := hx.pos false
  have h₁x := hx.pos true
  have h₀y := hy.pos false
  have h₁y := hy.pos true
  have hm := fee_pos t
  have ha := low_pos t
  have hb := high_pos t
  apply le_trans _ ht
  unfold cost fork duo
  gcongr

end Typical
