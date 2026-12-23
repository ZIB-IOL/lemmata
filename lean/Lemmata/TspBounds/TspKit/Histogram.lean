module

public import Lemmata.TspBounds.Common.Shuffle

@[expose] public section

namespace Lemmata.TspBounds

/-! The empirical histogram is a mode when drawing with replacement.
Moving one slot from a surplus letter to a deficit letter strictly
increases the number of ordered samples. -/
noncomputable section
namespace TspKit.Histogram
open Finset
variable {I J A : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq A] [Fintype A]

def hist (v : I → A) (a : A) := #(univ.filter fun i => v i = a)
def fiber (w : J → A) (h : A → ℕ) : Finset (I → J) :=
  univ.filter fun x => hist (w ∘ x) = h

def trials (w : J → A) (h : A → ℕ) (a b : A) :
    Finset (Σ _ : I → J, I × J) :=
  (fiber w h).sigma fun x => (univ.filter fun i => w (x i) = a) ×ˢ (univ.filter fun j => w j = b)

omit [DecidableEq J] in
lemma card_trials (w : J → A) (h : A → ℕ) (a b : A) :
    #(trials (I := I) w h a b) = #(fiber (I := I) w h) * (h a * hist w b) := by
  rw [trials,card_sigma]
  refine Eq.trans (sum_congr rfl (g := fun _ => h a*hist w b) ?_) ?_
  · intro x hx
    rw [card_product,← (mem_filter.mp hx).2]
    rfl
  simp

def trade (h : A → ℕ) (a b : A) := fun c =>
  h c + (if b = c then 1 else 0) - (if a = c then 1 else 0)

omit [DecidableEq J] [Fintype J] [Fintype A] in
lemma replaced (w : J → A) (x : I → J) (i : I) (j : J) :
    hist (w ∘ Function.update x i j) = trade (hist (w ∘ x)) (w (x i)) (w j) := by
  funext c
  simp only [hist,trade,card_filter,Function.comp_apply]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun u => if w (x u) = c then 1 else 0)
    (mem_univ i),Function.update_self]
  have he (u) (hu : u ∈ univ.erase i) :
      (if w (Function.update x i j u) = c then 1 else 0 : ℕ) =
      (if w (x u) = c then 1 else 0) := by rw [Function.update_of_ne (mem_erase.mp hu).1]
  rw [sum_congr rfl he]
  omega

def swap : (Σ _ : I → J, I × J) → (Σ _ : I → J, I × J)
  | ⟨x,i,j⟩ => ⟨Function.update x i j,i,x i⟩

omit [Fintype I] [DecidableEq J] [Fintype J] in
lemma swap_swap (x : Σ _ : I → J, I × J) : swap (swap x) = x := by
  rcases x with ⟨x,i,j⟩
  simp [swap]

omit [DecidableEq J] in
lemma compare (w : J → A) (h : A → ℕ) {a b : A} (hne : a ≠ b) :
    #(fiber (I := I) w h) * (h a * hist w b) ≤
    #(fiber (I := I) w (trade h a b)) * ((h b+1) * hist w a) := by
  have he : trade h a b b = h b + 1 := by simp [trade,hne]
  rw [← he,← card_trials,← card_trials]
  refine card_le_card_of_injOn swap ?_ ((Function.LeftInverse.injective swap_swap).injOn)
  rintro ⟨x,i,j⟩ hx
  simp only [trials,mem_coe,mem_sigma,fiber,mem_filter,mem_univ,true_and,mem_product] at hx ⊢
  rcases hx with ⟨hx,hi,hj⟩
  simp [swap,replaced,hx,hi,hj]

omit [DecidableEq I] in
lemma total (v : I → A) : ∑ a, hist v a = Fintype.card I := by
  rw [show (∑ a, hist v a) = _ from sum_card_fiberwise_eq_card_filter univ univ v]
  simp

end TspKit.Histogram
