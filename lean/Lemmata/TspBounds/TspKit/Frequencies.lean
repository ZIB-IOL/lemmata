module

public import Lemmata.TspBounds.TspKit.Histogram

@[expose] public section

namespace Lemmata.TspBounds

/-! A polynomial lower bound on the size of the sample class
having the prescribed histogram. -/
noncomputable section
namespace TspKit.Histogram
open Finset
variable {I J A : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq A] [Fintype A]

omit [DecidableEq A] in
lemma surplus {h u : A → ℕ} (ht : ∑ a, h a = ∑ a, u a) (hn : h ≠ u) :
    ∃ a, u a < h a := by
  by_contra! hh
  exact hn (funext fun a => (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => hh i)).mp ht a (mem_univ _))

omit [DecidableEq J] in
lemma modal {w : J → A} (hc : Fintype.card I = Fintype.card J) {h : A → ℕ}
    (hp : 0 < #(fiber (I := I) w h))
    (hm : ∀ h', #(fiber (I := I) w h') ≤ #(fiber (I := I) w h)) :
    h = hist w := by
  by_contra hn
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have ht : ∑ a, h a = ∑ a, hist w a := by rw [← (mem_filter.mp hx).2,total,total,hc]
  obtain ⟨a,ha⟩ := surplus ht hn
  obtain ⟨b,hb⟩ := surplus ht.symm (Ne.symm hn)
  have he : a ≠ b := by rintro rfl; omega
  have hg := compare (I := I) w h he
  have hlt : (h b+1)*hist w a < h a*hist w b := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
      (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right ha (by omega))
  exact (Nat.not_lt_of_le hg) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (hm _))
    (Nat.mul_lt_mul_of_pos_left hlt hp))

def idx (v : I → A) (a : A) : Fin (Fintype.card I + 1) :=
  ⟨hist v a,Nat.lt_succ_iff.mpr (card_le_univ _)⟩

omit [DecidableEq J] in
lemma area (w : J → A) (hc : Fintype.card I = Fintype.card J) [Nonempty J] :
    Fintype.card (I → J) ≤
    (Fintype.card I+1)^Fintype.card A * #(fiber (I := I) w (hist w)) := by
  obtain ⟨x,_,hx⟩ := exists_max_image (univ : Finset (I → J))
    (fun x => #(fiber (I := I) w (hist (w ∘ x)))) univ_nonempty
  have hm (h) : #(fiber (I := I) w h) ≤ #(fiber (I := I) w (hist (w ∘ x))) := by
    by_cases hz : 0 < #(fiber (I := I) w h)
    · obtain ⟨y,hy⟩ := card_pos.mp hz
      rw [← (mem_filter.mp hy).2]
      exact hx y (mem_univ y)
    omega
  have he := modal hc (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) hm
  rw [he] at hm
  let Q := A → Fin (Fintype.card I+1)
  have hn := sum_card_fiberwise_eq_card_filter (univ : Finset (I → J))
    (univ : Finset Q) (fun x => idx (w ∘ x))
  simp only [mem_univ,filter_true,card_univ] at hn
  rw [← hn]
  have hu (q : Q) : #(univ.filter fun x : I → J => idx (w ∘ x) = q) ≤
      #(fiber (I := I) w (hist w)) := by
    refine le_trans (card_le_card ?_) (hm fun a => (q a).val)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,funext fun a => ?_⟩
    exact congrArg Fin.val (congrFun (mem_filter.mp hy).2 a)
  refine le_trans (sum_le_sum (s := univ) (fun q _ => hu q)) ?_
  simp [Q]

end TspKit.Histogram
