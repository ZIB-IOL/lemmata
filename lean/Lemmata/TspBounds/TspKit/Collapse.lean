module

public import Lemmata.TspBounds.TspKit.Factor
public import Lemmata.TspBounds.Common.Components

@[expose] public section

namespace Lemmata.TspBounds

/-! Collapse the two arms and a selected rail of every device. Component
labels then have to agree across the selected exterior edges. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Point Segment Street tip counts)
variable {J E F C : Type} {k : ℕ}

def root (k : ℕ) (i : J) : Point k J := ((i,false),0)

def Holds (G : Road (Pin J) E) (m : E → ℕ) (f : J → C) :=
  ∀ e, 0 < m e → f (G.src e).1.1 = f (G.dst e).1.1

variable {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {q : Street k J E F → ℕ}

lemma collapse {f : Point k J → Prop} (h : (net k G H t).Stable q f)
    (hs : ∀ a, 0 < q (.inl a)) (hr : ∀ i, ∃ d, 0 < q (.inr (.inl (i,d))))
    (x : Point k J) : f x ↔ f (root k x.1.1) := by
  have ha (a) (j : Fin (k+2)) : f (a,j) ↔ f (a,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have he : f (a,j.castSucc) ↔ f (a,j.succ) := h _ (hs (a,j))
      exact he.symm.trans ih
  rcases x with ⟨⟨i,b⟩,j⟩
  refine (ha (i,b) j).trans ?_
  cases b
  · rfl
  · obtain ⟨d,hd⟩ := hr i
    have hu : f (tip k false (i,d)) ↔ f (tip k true (i,d ^^ t i)) := h _ hd
    exact (ha _ _).symm.trans (hu.symm.trans (ha _ _))

theorem all_linked (k : ℕ) (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool)
    (hc : ∀ f : J → Prop, Holds G (fun _ => 1) f → Holds H (fun _ => 1) f →
      ∀ i j, f i = f j) :
    (net k G H t).Linked (fun _ => 1) := by
  intro f h x y
  have co := collapse h (by simp) (by simp)
  have he (e) : f (root k ((net k G H t).src e).1.1) =
      f (root k ((net k G H t).dst e).1.1) :=
    propext ((co _).symm.trans ((h e Nat.zero_lt_one).trans (co _)))
  refine (co _).trans (Iff.trans (Iff.of_eq (hc (f ∘ root k) ?_ ?_ _ _)) (co _).symm)
  · exact fun e _ => he (.inr (.inr (.inl e)))
  exact fun e _ => he (.inr (.inr (.inr e)))

variable [Fintype J] (k : ℕ) (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool)
  (u : Phase J) (m : E → ℕ) (p : F → ℕ)

def cell (i : J) : Finset (Point k J) :=
  (net k G H t).part (factor k u m p) (root k i)

lemma part_cell (x : Point k J) :
    (net k G H t).part (factor k u m p) x = cell k G H t u m p x.1.1 := by
  refine part_eq.mpr fun f h => collapse h (fun a => Nat.zero_lt_one) ?_ x
  exact fun i => ⟨u i false,show 0 < bar u (i,u i false) by rw [bar_one]; decide⟩

lemma cell_link : Holds G m (cell k G H t u m p) := by
  intro e he
  have hh : (net k G H t).part (factor k u m p) (endpoint k (G.src e)) =
      (net k G H t).part (factor k u m p) (endpoint k (G.dst e)) :=
    part_edge (G := net k G H t) (m := factor k u m p) (.inr (.inr (.inl e))) he
  rw [part_cell,part_cell] at hh
  exact hh

lemma cell_check : Holds H p (cell k G H t u m p) := by
  intro e he
  have hh : (net k G H t).part (factor k u m p) (endpoint k (H.src e)) =
      (net k G H t).part (factor k u m p) (endpoint k (H.dst e)) :=
    part_edge (G := net k G H t) (m := factor k u m p) (.inr (.inr (.inr e))) he
  rw [part_cell,part_cell] at hh
  exact hh

end TspKit
