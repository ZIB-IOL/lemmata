module

public import Lemmata.TspBounds.TspKit.PrismShortForms

@[expose] public section

namespace Lemmata.TspBounds

/-! The new coefficient estimate before dropping the short counts. -/
noncomputable section
namespace Prism.Strata.Short
open Saddle (a b c W J y q)
set_option maxHeartbeats 1500000
variable {x d u v z : ℝ}

def charge (x u v r s : ℝ) :=
  ((u-y x*v)+(r-y x*s))/2
def tax (x p p' u v r s : ℝ) :=
  J u (1-y x*p') v p' + J r (1-y x*p) s p
def bound (x z : ℝ) := q x^4*W x*(1-0.468*z^2)
def bill (x p p' u v r s : ℝ) :=
  J (1-y x*p) (1-y x*p') p p' - 0.3*tax x p p' u v r s

lemma paid {p p' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ p) (hv : 0 ≤ p') (hp : p+p' = 2*(x*q x))
    (h : W x*p = second x d) (h' : W x*p' = second x (-d)) (u v r s : ℝ)
    (hz : (charge x u v r s)^2 ≤ 1) :
    bill x p p' u v r s ≤ bound x (charge x u v r s) := by
  let z := charge x u v r s
  have hw := Saddle.W_pos x
  have hd0 := D_pos x
  have hc {e t : ℝ} (hh : W x*t = second x e) : W x*(1-y x*t) = first x e := by
    rw [mul_sub,mul_one,mul_left_comm,hh,second,first,show y x*(x*(1+e)*D x) =
      x*(1+e)*Y x by rw [← D_y x];ring,W_eq]
    ring
  have hj : joint x d = W x^4*J (1-y x*p) (1-y x*p') p p' := by
    rw [joint,← hc h,← hc h',← h,← h']
    unfold J;ring
  have hb : joint x d ≤ D x^4*W x := by
    have hh := mul_le_mul_of_nonneg_left (Saddle.balanced hx.1 hx.2 hu hv hp)
      (show 0 ≤ W x^4 by positivity)
    rw [hj,← W_q x,mul_pow]
    linarith only [hh]
  obtain ⟨ha,hb'⟩ := regular hx (show d ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [hd.1],hd.2⟩)
  obtain ⟨hf,hg⟩ := regular hx (show -d ∈ Set.Icc (-1:ℝ) 1 from
    ⟨by linarith [hd.2],by linarith [hd.1]⟩)
  have hm : 0 < mix x d := by unfold mix;positivity
  have ht := combine hx hd u v r s
  have h₁ : D x*u-Y x*v+(D x*r-Y x*s) = 2*D x*z := by
    unfold z charge
    rw [← D_y x];ring
  have h₂ : J u (first x (-d)) v (second x (-d)) + J r (first x d) s (second x d) =
      W x^2*tax x p p' u v r s := by
    rw [← hc h,← hc h',← h,← h']
    unfold tax J;ring
  rw [h₁,h₂] at ht
  have h₃ := mul_le_mul_of_nonneg_left ht (sq_nonneg (W x))
  have h₄ := mul_le_mul_of_nonneg_right (certificate hx hd) (sq_nonneg z)
  have h₅ := mul_le_mul_of_nonneg_right hb (mul_nonneg hm.le (sub_nonneg.mpr hz))
  have h₆ : joint x d - 0.3*W x^4*tax x p p' u v r s ≤
      D x^4*W x*(1-0.468*z^2) := by
    apply le_of_mul_le_mul_right _ hm
    change z^2 ≤ 1 at hz
    change joint x d*(mix x d*(1-z^2)) ≤ _ at h₅
    linarith only [h₃,h₄,h₅]
  apply le_of_mul_le_mul_left _ (pow_pos hw 4)
  rw [hj,← W_q x,mul_pow] at h₆
  unfold bill bound
  linarith only [h₆]

lemma split {p p' : ℝ} (hu : 0 ≤ p) (hv : 0 ≤ p') (hp : p+p' = 2*(x*q x)) (ho : p' ≤ p) :
    ∃ d ∈ Set.Icc (0:ℝ) 1, W x*p = second x d ∧ W x*p' = second x (-d) := by
  by_cases hz : x*q x = 0
  · have hh : p = 0 := by linarith only [hu,hv,hp,hz]
    have he : p' = 0 := by linarith only [hu,hv,hp,hz]
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [hh,he,second,second,← W_q x]
    constructor <;> linarith only [congrArg (fun r => W x*r) hz]
  have ht : 0 < x*q x := lt_of_le_of_ne (by linarith only [hu,hv,hp]) (Ne.symm hz)
  let d := (p-x*q x)/(x*q x)
  have hd : d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith only [hp,ho]) ht.le,(div_le_one ht).mpr ?_⟩
    linarith only [hp,hv]
  have h₀ : d*(x*q x) = p-x*q x := div_mul_cancel₀ _ ht.ne'
  refine ⟨d,hd,?_,?_⟩
  · rw [second,← W_q x]
    linarith only [congrArg (fun r => W x*r) h₀]
  rw [second,← W_q x]
  linarith only [congrArg (fun r => W x*r) h₀,congrArg (fun r => W x*r) hp]

theorem coefficient {p p' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ p) (hv : 0 ≤ p') (hp : p+p' = 2*(x*q x))
    (u v r s : ℝ) (hz : (charge x u v r s)^2 ≤ 1) :
    bill x p p' u v r s ≤ bound x (charge x u v r s) := by
  rcases le_total p' p with h|h
  · obtain ⟨_,hd,he,hf⟩ := split hu hv hp h
    exact paid hx hd hu hv hp he hf _ _ _ _ hz
  rw [add_comm] at hp
  obtain ⟨_,hd,he,hf⟩ := split hv hu hp h
  have hc : charge x u v r s = charge x r s u v := by rw [charge,charge,add_comm]
  have hb : bill x p p' u v r s = bill x p' p r s u v := by unfold bill tax J;ring
  rw [hb,hc]
  exact paid hx hd hv hu hp he hf _ _ _ _ (hc ▸ hz)

end Prism.Strata.Short
