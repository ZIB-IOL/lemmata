module

public import Lemmata.MaximumRatioAugmentation.Padding

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

def stair (n k : ℕ) : Vertex n := fun j => decide (j.val<k)
def weights (n : ℕ) (j : Fin n) : ℤ := n-(j:ℕ)
private def inc {n : ℕ} (a z : Vertex n) (j : Fin n) : ℤ := weights n j*(bit (z j)-bit (a j))
private def distBit {n : ℕ} (a z : Vertex n) (j : Fin n) : ℤ := if a j=z j then 0 else 1
private lemma sum_inc {n} (a z : Vertex n) : gain (weights n) a z = ∑ j, inc a z j := by simp [gain,objective,inc,mul_sub,sum_sub_distrib]
private lemma sum_dist {n} (a z : Vertex n) : (hamming a z:ℤ)=∑ j, distBit a z j := by simp [hamming,distBit,apply_ite]
private lemma away {n i} (j:Fin n) (h:j.val≠i) : stair n (i+1) j=stair n i j := by simp only [stair,decide_eq_decide]; omega

private lemma one_step {n i : ℕ} (hi:i<n) :
    gain (weights n) (stair n i) (stair n (i+1)) = (n:ℤ)-i ∧ hamming (stair n i) (stair n (i+1))=1 := by
  let k : Fin n := ⟨i,hi⟩
  constructor
  · rw [sum_inc,sum_eq_single k]
    · simp [k,inc,weights,stair,bit]
    · intro j _ hj; have h:j.val≠i := fun he => hj (Fin.ext he)
      simp [inc,away j h]
    · simp
  · unfold hamming; rw [sum_eq_single k]
    · simp [stair,k]
    · intro j _ hj; have h:j.val≠i := fun he => hj (Fin.ext he)
      simp [away j h]
    · simp

private lemma coord {n i : ℕ} (hi:i<n) (z : Vertex n) (j : Fin n) :
    inc (stair n i) z j ≤ ((n:ℤ)-i)*distBit (stair n i) z j ∧
    (j.val≠i → z j≠stair n i j → inc (stair n i) z j < ((n:ℤ)-i)*distBit (stair n i) z j) := by
  have := j.isLt
  by_cases h : j.val < i <;> cases hz : z j <;> simp [h,hz,inc,distBit,weights,stair,bit] <;> omega

/-- The literal full cube in the small-dimension branch, not an assumed linear lower witness. -/
theorem cube_forced (n : ℕ) : ForcedRatioRun univ (weights n) (stair n) n := by
  classical
  refine ⟨by simp,?_,?_,?_⟩
  · intro i hi j hj he
    change i≤n at hi; change j≤n at hj
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := congrFun he (⟨i,by omega⟩ : Fin n); simp [stair,h] at hh
    · have hh := congrFun he (⟨j,by omega⟩ : Fin n); simp [stair,h] at hh
  · intro i hi
    obtain ⟨hg,hd⟩ := one_step hi
    refine ⟨mem_univ _,hg ▸ (by omega),?_⟩
    intro z _ hstart hsucc
    have ex : ∃ j : Fin n, j.val≠i ∧ z j≠stair n i j := by
      by_contra! h
      let k : Fin n := ⟨i,hi⟩
      cases hz : z k with
      | false => apply hstart; funext j; by_cases eq:j=k
                 · subst j; simpa [k,stair] using hz
                 · exact h j (fun hv => eq (Fin.ext hv))
      | true => apply hsucc; funext j; by_cases eq:j=k
                · subst j; simpa [k,stair] using hz
                · have hj : j.val≠i := fun hv => eq (Fin.ext hv)
                  rw [away j hj]; exact h j hj
    obtain ⟨j,hji,hbit⟩ := ex
    rw [hd,Nat.cast_one,mul_one,hg,sum_inc,sum_dist,mul_sum]
    exact sum_lt_sum (fun _ _ => (coord hi z _).1) ⟨j,mem_univ _,(coord hi z j).2 hji hbit⟩
  · intro z _; unfold objective; apply sum_le_sum; intro j _
    have hj := j.isLt
    cases hz:z j <;> simp [stair,hj,bit,weights] <;> omega

end Lemmata.MaximumRatioAugmentation.Arithmetic
