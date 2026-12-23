module

public import Lemmata.TspBounds.TspKit.TypicalFactor
public import Lemmata.TspBounds.TspKit.Collapse

@[expose] public section

namespace Lemmata.TspBounds

/-! Equality of component labels on short links and triangle edges.
A selected junction always pairs two distinct ordinary switches. -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {C : Type} {k n : ℕ} {σ : Route k n} {w : Wiring k n}
    {f : Node k n → C} {m : Link k n → ℕ} {p : Slot k n → ℕ} {y : Seed k n}

lemma on_link (h : Holds (links σ) m f) (v i a e) (hp : 0 < m (outgoing σ v i a e)) :
    f (.inl (v,σ v e (index k (i,a)))) = f (.inr (v,i)) := by
  have he := h _ hp
  change _ = f (attach σ (.inl (outgoing σ v i a e,true))).1.1 at he
  rw [attached] at he
  exact he

lemma on_check (h : Holds (checks σ w) p f) (i c) (hp : 0 < p (i,c)) :
    f (.inl (source w (i,c))) = f (.inl (source w (i,c+1))) := h _ hp

def liveEnd (y : Seed k n) (v : Name n) := !y (.inl v)

lemma selected_link (h : Holds (links σ) (chosen y) f) (v i a) :
    f (.inl (v,σ v (liveEnd y v) (index k (i,a)))) = f (.inr (v,i)) := by
  apply on_link h
  simp [chosen,outgoing,liveEnd]

lemma to_ordinary (h : Holds (links σ) (chosen y) f) (i : Node k n) :
    ∃ j, f (.inl j) = f i := by
  rcases i with j|⟨v,i⟩
  · exact ⟨j,rfl⟩
  exact ⟨_,selected_link h v i false⟩

lemma companion (h : Holds (links σ) (chosen y) f) (j : Switch k n) :
    ∃ b, b ≠ j ∧ b.1 = j.1 ∧ f (.inl b) = f (.inl j) := by
  rcases j with ⟨v,j⟩
  obtain ⟨⟨i,a⟩,rfl⟩ := ((index k).trans (σ v (liveEnd y v))).surjective j
  refine ⟨(v,σ v (liveEnd y v) (index k (i,!a))),?_,rfl,?_⟩
  · intro he
    have hh := (index k).injective ((σ v (liveEnd y v)).injective (congrArg Prod.snd he))
    exact (Bool.not_eq_self a).mp (congrArg Prod.snd hh)
  exact (selected_link h v i (!a)).trans (selected_link h v i a).symm

lemma around (h : Holds (checks σ w) (used w y) f)
    (i c) (hc : lit w y i c = true) (hd : lit w y i (c+1) = true) :
    f (.inl (source w (i,c))) = f (.inl (source w (i,c+1))) :=
  on_check h i c (by simp [used,hc,hd])

end Typical
