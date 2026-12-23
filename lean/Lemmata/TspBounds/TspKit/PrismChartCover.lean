module

public import Lemmata.TspBounds.TspKit.PrismChartTree

@[expose] public section

namespace Lemmata.TspBounds

/-! A checked tree really covers the whole rectangle, including every
common boundary of its two children. -/
noncomputable section
namespace Prism.Chart
open TspKit.Directed TspKit.Directed.Form
open Scalar (Label)
set_option maxHeartbeats 1300000

def Within (r : Rect) (v : Label) :=
  |(Q:ℝ)*v.x-r.x| ≤ r.u ∧ |(Q:ℝ)*v.h-r.h| ≤ r.v

lemma root_within (v : Label) : Within root v := by
  norm_num [Within,root,Q,abs_le]
  have hx := v.valid.x0
  have hx' := v.valid.x1
  have hh := v.valid.h0
  have hh' := v.valid.h1
  constructor <;> constructor <;> linarith

lemma axis {x : ℝ} {a u : ℤ} (h : |x-a| ≤ (u:ℝ)) :
    ∃ t : ℝ, |t| ≤ 1 ∧ x = a+u*t := by
  have hp := (abs_nonneg _).trans h
  rcases hp.eq_or_lt with he|he
  · have hh := abs_le.mp h
    exact ⟨0,by norm_num,by linarith⟩
  refine ⟨(x-a)/u,?_,?_⟩
  · rwa [abs_div,abs_of_pos he,div_le_one he]
  rw [mul_div_cancel₀ _ he.ne',add_sub_cancel]

lemma coordinates {r v} (h : Within r v) :
    ∃ p, r.input.x.Fits p v.x ∧ r.input.h.Fits p v.h := by
  obtain ⟨u,hu,hx⟩ := axis h.1
  obtain ⟨t,ht,hy⟩ := axis h.2
  refine ⟨⟨u,t,hu,ht⟩,?_⟩
  simp [Rect.input,Fits,Close,near,lin,hx,hy]

lemma halve {x : ℝ} {a u : ℤ} (h : |x-a| ≤ (u:ℝ)) (he : 2*(u/2) = u) :
    ∃ b, |x-((a+sign b*(u/2):ℤ):ℝ)| ≤ ((u/2:ℤ):ℝ) := by
  have hh := abs_le.mp h
  have hu : 2*((u/2:ℤ):ℝ) = u := by exact_mod_cast he
  rcases le_total x a with hx|hx
  · refine ⟨false,?_⟩
    simp only [sign,Bool.false_eq_true,ite_false,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Int.cast_one,abs_le]
    constructor <;> linarith
  refine ⟨true,?_⟩
  simp only [sign,ite_true,Int.cast_add,Int.cast_mul,Int.cast_one,abs_le]
  constructor <;> linarith

lemma descend {r v d} (h : Within r v) (hd : r.can d = true) :
    ∃ b, Within (r.child d b) v := by
  cases d
  · obtain ⟨b,hb⟩ := halve h.2 (of_decide_eq_true hd)
    exact ⟨b,h.1,hb⟩
  obtain ⟨b,hb⟩ := halve h.1 (of_decide_eq_true hd)
  exact ⟨b,hb,h.2⟩

def Complete (r : Rect) := ∀ v, Within r v →
    ∃ s : Rect, Within s v ∧ s.input.accepted = true

lemma split_complete {r : Rect} {d : Bool} (hd : r.can d = true)
    (hl : Complete (r.child d false)) (hr : Complete (r.child d true)) : Complete r := by
  intro v hv
  obtain ⟨b,hb⟩ := descend hv hd
  cases b
  · exact hl v hb
  exact hr v hb

lemma Shape.complete {a : Shape} {r : Rect} {d : Bool} (h : a.check r d = true) :
    Complete r := by
  induction a generalizing r d with
  | tip => exact fun _ hv => ⟨r,hv,h⟩
  | fork l s h1 h2 =>
    simp only [check,Bool.and_eq_true] at h
    exact split_complete h.1.1 (h1 h.1.2) (h2 h.2)

lemma Verified.complete {r : Rect} (h : Verified r) : Complete r := by
  induction h with
  | block r d a hh => exact Shape.complete hh
  | join r d hd _ _ h1 h2 => exact split_complete hd h1 h2

end Prism.Chart
