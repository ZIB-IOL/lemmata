module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Shadow

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The cost of adding a label is a factor of two. Tensorize an inequality
between the expected cost and the probability that no additions are needed.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

lemma cross {x y : ℝ} (hx : x ≤ 2) (hy : y ≤ 1) (h : x*y ≤ 1) :
    3*x+7*y ≤ 10 := by
  rcases le_total x 1 with hh|hh
  · linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 7-3*x)]

lemma two_rates {p a b c d : ℝ} (hp : p ≤ 3/4)
    (ha : 0 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : c ≤ 2*d) (h : a*c ≤ 1) (h' : b*d ≤ 1) :
    ((1-p)*a+p*b)*((1-7/8)*c+7/8*d) ≤ 1 := by
  have hn : 0 ≤ (1-7/8)*c+7/8*d := by linarith
  have hu : (1-p)*a+p*b ≤ (1-3/4)*a+3/4*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb)]
  refine (mul_le_mul_of_nonneg_right hu hn).trans ?_
  have hx : b*c ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left he (ha.trans hb)]
  have hy : a*d ≤ 1 := (mul_le_mul_of_nonneg_right hb hd).trans h'
  have hxy : b*c*(a*d) ≤ 1 := by
    rw [show b*c*(a*d) = a*c*(b*d) by ring]
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (ha.trans hb) hd)).trans (by simpa)
  linarith [cross hx hy hxy]

theorem cost_bound (N : Finset V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3/4)
    (f : Finset V → ℝ) (hn : ∀ W, 0 ≤ f W)
    (hm : ∀ W x, f (insert x W) ≤ f W ∧ f W ≤ 2*f (insert x W)) :
    ber N p (fun W => test (f W ≤ 1)) * ber N (7/8) f ≤ 1 := by
  induction N using Finset.induction_on generalizing f with
  | empty =>
    simp only [ber,powerset_empty,sum_singleton,weight,card_empty,pow_zero,sdiff_empty,mul_one,one_mul]
    by_cases hh : f ∅ ≤ 1
    · rw [yes hh,one_mul]
      exact hh
    rw [no hh,zero_mul]
    exact zero_le_one
  | @insert x N hx ih =>
    rw [ber_insert hx,ber_insert hx]
    have hp'' : p ≤ 1 := by linarith
    apply two_rates hp'
    · exact ber_nonneg hp hp'' fun _ _ => test_nn _
    · exact ber_mono hp hp'' fun W _ => test_mono (fun h => (hm W x).1.trans h)
    · exact ber_nonneg (by norm_num) (by norm_num) fun W _ => hn W
    · exact ber_nonneg (by norm_num) (by norm_num) fun W _ => hn _
    · rw [← ber_scale]
      exact ber_mono (by norm_num) (by norm_num) fun W _ => (hm W x).2
    · exact ih f hn hm
    · exact ih (fun W => f (insert x W)) (fun _ => hn _) (fun W y => by
        rw [insert_comm]; exact hm (insert x W) y)

abbrev Family (V : Type) := Finset (Finset V)
def addCost (B : Family V) (h : B.Nonempty) (W : Finset V) :=
  (B.image (fun U => (U \ W).card)).min' (h.image _)

lemma cost_le {hb : B.Nonempty} {Y : Finset V} (hy : Y ∈ B) (W : Finset V) :
    addCost B hb W ≤ (Y \ W).card :=
  min'_le _ _ (mem_image_of_mem _ hy)

lemma cost_eq (hb : B.Nonempty) (W : Finset V) :
    ∃ Y ∈ B, (Y \ W).card = addCost B hb W :=
  mem_image.mp (min'_mem _ _)

lemma cost_step (hb : B.Nonempty) (W : Finset V) (x : V) :
    (2:ℝ)^addCost B hb (insert x W) ≤ 2^addCost B hb W ∧
    (2:ℝ)^addCost B hb W ≤ 2*2^addCost B hb (insert x W) := by
  constructor
  · obtain ⟨Y,hy,he⟩ := cost_eq hb W
    rw [← he]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    exact (cost_le hy _).trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)))
  · obtain ⟨Y,hy,he⟩ := cost_eq hb (insert x W)
    rw [← he,← pow_succ']
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    have hh : Y \ W ⊆ insert x (Y \ insert x W) := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      by_cases hx : z = x <;> simp [hx,hz,hn]
    exact (cost_le hy _).trans ((card_le_card hh).trans (card_insert_le _ _))

lemma enlarge {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Finset V → ℝ} (hf : ∀ W x, f W ≤ f (insert x W)) (hg : G ⊆ N) :
    ber G p f ≤ ber N p f := by
  suffices h : ∀ E : Finset V, Disjoint E G → ber G p f ≤ ber (E ∪ G) p f by
    simpa only [sdiff_union_of_subset hg] using h (N \ G) disjoint_sdiff.symm
  intro E
  induction E using Finset.induction_on with
  | empty => simp
  | @insert v E hv ih =>
    intro hd
    obtain ⟨hm,he⟩ := disjoint_insert_left.mp hd
    rw [insert_union,ber_insert (by simp [hv,hm])]
    have he' := ber_mono (G := E ∪ G) hp hp' fun W _ => hf W v
    exact (ih he).trans (by linarith [mul_le_mul_of_nonneg_left he' hp])

def absent (B : Family V) (K : ℕ) (W : Finset V) :=
  ¬∃ Y ∈ B, (Y \ W).card ≤ K

theorem distance_tail (hg : G ⊆ N) (hm : m ≤ G.card) (hg' : 0 < G.card)
    (hm' : 4*m ≤ 3*G.card) (hb : B.Nonempty) (K : ℕ) :
    density G m B * ber N (7/8) (fun R => test (absent B K R))
      ≤ (G.card+1:ℝ)*(1/2)^K := by
  let p := (m:ℝ)/G.card
  have hpos : 0 < (G.card:ℝ) := by exact_mod_cast hg'
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 3/4 := by
    have ht : 4*(m:ℝ) ≤ 3*G.card := by exact_mod_cast hm'
    unfold p
    field_simp
    linarith
  let f := fun W => (2:ℝ)^addCost B hb W
  have hf : ∀ W, 0 ≤ f W := by intro W; unfold f; positivity
  have hs : density G m B ≤ (G.card+1:ℝ)*ber N p (fun W => test (f W ≤ 1)) := by
    have hh : (G.card:ℝ)*p = m := mul_div_cancel₀ _ hpos.ne'
    refine le_trans (layer_mode hp (by linarith) hh hm (fun _ _ => test_nn _))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (ber_mono hp (by linarith : p ≤ 1) ?_)
      (enlarge hp (by linarith) (f := fun W => test (f W ≤ 1)) ?_ hg)
    · intro W _
      apply test_mono
      intro hw
      have ha : addCost B hb W = 0 := Nat.eq_zero_of_le_zero
        ((cost_le hw W).trans (by simp))
      simp [f,ha]
    · exact fun W x => test_mono fun h => (cost_step hb W x).1.trans h
  have ht : ber N (7/8) (fun R => test (absent B K R)) ≤
      (1/2:ℝ)^K*ber N (7/8) f := by
    rw [← ber_scale]
    apply ber_mono (by norm_num) (by norm_num)
    intro R _
    by_cases ha : absent B K R
    · obtain ⟨Y,hy,he⟩ := cost_eq hb R
      have hh : K ≤ addCost B hb R := by
        by_contra! hn
        exact ha ⟨Y,hy,he.le.trans hn.le⟩
      rw [yes ha,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
    · rw [no ha]
      exact mul_nonneg (by positivity) (hf R)
  have hn : 0 ≤ ber N (7/8) (fun R => test (absent B K R)) :=
    ber_nonneg (by norm_num) (by norm_num) fun _ _ => test_nn _
  have hh : 0 ≤ density G m B := layer_nonneg fun _ _ => test_nn _
  refine (mul_le_mul hs ht hn (hh.trans hs)).trans ?_
  have he := cost_bound N hp hp' f hf (cost_step hb)
  have he' := mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ (G.card+1:ℝ)*(1/2)^K)
  linarith

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
