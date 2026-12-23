module

public import Lemmata.TspBounds.TspKit.PrismChartJoin
public import Lemmata.TspBounds.TspKit.PrismChartCover

@[expose] public section

namespace Lemmata.TspBounds

/-! Any decidable local test can use the dyadic cover argument. -/
namespace Prism.Chart.Divide
open Scalar (Label)
variable {f : Input → Bool}

def check (test : Input → Bool) (r : Rect) (d : Bool) : Shape → Bool
  | .tip => test r.input
  | .fork a b => r.can d && check test (r.child d false) (!d) a &&
      check test (r.child d true) (!d) b

inductive Proof (test : Input → Bool) : Rect → Prop where
  | block (r : Rect) (d : Bool) (a : Shape) (h : check test r d a = true) : Proof test r
  | join (r : Rect) (d : Bool) (h : r.can d = true) (l : Proof test (r.child d false))
      (s : Proof test (r.child d true)) : Proof test r

theorem joinAt (r : Rect) (d : Bool) (h : r.can d = true) {a b : Rect}
    (l : Proof f a) (s : Proof f b)
    (ha : r.child d false = a) (hb : r.child d true = b) : Proof f r := by
  apply Proof.join r d h
  · rw [ha];exact l
  rw [hb];exact s

def Complete (test : Input → Bool) (r : Rect) := ∀ v, Within r v →
    ∃ s : Rect, Within s v ∧ test s.input = true

lemma split_complete {r : Rect} {d : Bool} (hd : r.can d = true)
    (hl : Complete f (r.child d false)) (hr : Complete f (r.child d true)) :
    Complete f r := by
  intro v hv
  obtain ⟨b,hb⟩ := descend hv hd
  cases b
  · exact hl v hb
  exact hr v hb

lemma complete {a : Shape} {r : Rect} {d : Bool} (h : check f r d a = true) :
    Complete f r := by
  induction a generalizing r d with
  | tip => exact fun _ hv => ⟨r,hv,h⟩
  | fork l s h1 h2 =>
    simp only [check,Bool.and_eq_true] at h
    exact split_complete h.1.1 (h1 h.1.2) (h2 h.2)

lemma Proof.complete {r : Rect} (h : Proof f r) : Complete f r := by
  induction h with
  | block r d a hh => exact Divide.complete hh
  | join r d hd _ _ h1 h2 => exact split_complete hd h1 h2

theorem Proof.covers (h : Proof f root) (v : Label) :
    ∃ i : Input, ∃ p : TspKit.Directed.Point, i.x.Fits p v.x ∧ i.h.Fits p v.h ∧ f i = true := by
  obtain ⟨r,hv,h⟩ := h.complete v (root_within v)
  obtain ⟨p,hx,hh⟩ := coordinates hv
  exact ⟨_,p,hx,hh,h⟩

end Prism.Chart.Divide
