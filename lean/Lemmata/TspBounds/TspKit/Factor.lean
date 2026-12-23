module

public import Lemmata.TspBounds.TspKit.Ports

@[expose] public section

namespace Lemmata.TspBounds

/-! A clean routing chooses a phase on each arm. Exactly one external
incidence is selected per arm, and the unused contacts agree on one rail.
This works for any check graph and any partition of pins into roads. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Point Segment Street tip counts everywhere)
variable {J E F : Type} {k : ℕ}

abbrev Phase (J : Type) := J → Bool → Bool

def live (u : Phase J) (x : Pin J) := u x.1.1 x.1.2 ^^ x.2

def bar (u : Phase J) (x : End J) := (!(u x.1 false ^^ x.2)).toNat

def factor (k : ℕ) (u : Phase J) (m : E → ℕ) (p : F → ℕ) : Street k J E F → ℕ :=
  counts (fun _ => 1) (bar u) m p

lemma bar_one (u : Phase J) (i : J) : bar u (i,u i false) = 1 := by
  simp [bar]

lemma bars_total (u : Phase J) (i : J) : Weave.total (bar u) i = 1 := by
  simp only [bar,Weave.total]
  cases u i false <;> rfl

variable [DecidableEq J] [Fintype E] [Fintype F]
  {G : Road (Pin J) E} {H : Road (Pin J) F}
  {t : J → Bool} {u : Phase J} {m : E → ℕ} {p : F → ℕ}

structure Fits (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool)
    (u : Phase J) (m : E → ℕ) (p : F → ℕ) : Prop where
  twist : ∀ i, t i = (u i false ^^ u i true)
  exterior : ∀ x, G.deg m x + H.deg p x = (live u x).toNat

lemma Fits.end_degree (h : Fits G H t u m p) (x : Pin J) :
    bar u (railEnd t x) + (G.deg m x + H.deg p x) = 1 := by
  rw [h.exterior]
  rcases x with ⟨⟨i,a⟩,d⟩
  simp only [bar,railEnd,live,h.twist]
  cases a <;> cases u i false <;> cases u i true <;> cases d <;> rfl

variable [Fintype J]

theorem Fits.degree (h : Fits G H t u m p) (x : Point k J) :
    (net k G H t).deg (factor k u m p) x = 2 := by
  refine everywhere (fun z => (net k G H t).deg (factor k u m p) z = 2) ?_ ?_ x
  · rintro a ⟨i,d⟩
    change (net k G H t).deg (factor k u m p) (endpoint k ((i,a),d)) = 2
    rw [factor,TspKit.degree,h.end_degree]
  · intro i j
    rw [factor,middle]

theorem maximum (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool)
    (h : ∀ x, G.deg (fun _ => 1) x + H.deg (fun _ => 1) x ≤ 2) (x : Point k J) :
    (net k G H t).deg (fun _ => 1) x ≤ 4 := by
  have he : (fun _ : Street k J E F => 1) =
      counts (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    funext e; rcases e with _|_|_|_ <;> rfl
  refine everywhere (fun z => (net k G H t).deg (fun _ => 1) z ≤ 4) ?_ ?_ x
  · rintro a ⟨i,d⟩
    change (net k G H t).deg (fun _ => 1) (endpoint k ((i,a),d)) ≤ 4
    rw [he,degree]
    exact Nat.add_le_add_left (Nat.add_le_add_left (h _) 1) 1
  · intro i j
    rw [he,middle]
    decide

theorem Ports.maximum {X : Type} [DecidableEq X] (P : Ports J E X) (C : Road X F)
    (h : ∀ x, C.deg (fun _ => 1) x ≤ 2) (t : J → Bool) (x : Point k J) :
    (net k (links P) (checks P C) t).deg (fun _ => 1) x ≤ 4 := by
  refine TspKit.maximum _ _ _ (fun z => ?_) x
  obtain ⟨⟨e,b⟩|u,rfl⟩ := P.surjective z
  · rw [link_degree,no_check]
    decide
  rw [no_link,check_degree,zero_add]
  exact h u

end TspKit
