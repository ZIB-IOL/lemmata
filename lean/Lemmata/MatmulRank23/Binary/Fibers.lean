module

public import Lemmata.MatmulRank23.Binary.Descent
public import Lemmata.MatmulRank23.Binary.Puncture

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

abbrev Label := Fin 2 → Axis → F₂

variable {I A : Type}

def label (a : PlaneRows F₂ I) (j : I) : Label := fun r i => a r i j

variable [Fintype I]

def fiber (a : PlaneRows F₂ I) (x : Label) : Finset I :=
  univ.filter (fun j => label a j = x)

@[simp] theorem mem_fiber {a : PlaneRows F₂ I} {x : Label} {j : I} :
    j ∈ fiber a x ↔ label a j = x := by simp [fiber]

def mask (s : Finset I) [DecidableEq I] (w : I → F₂) : I → F₂ :=
  fun i => if i ∈ s then w i else 0

namespace Binary

variable [Fintype A] {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Binary a b n q) (he : Fintype.card I = 15 + finrank F₂ (rows q))

include h he

theorem fiber_stable [DecidableEq I] (x : Label) {w : I → F₂} (hw : w ∈ rows q) :
    mask (fiber a x) w ∈ rows q := by
  let f (s : Finset (Fin 2 × Axis)) := fun j =>
    if ∀ p ∈ s, a p.1 p.2 j = x p.1 p.2 then w j else 0
  have hh (s : Finset (Fin 2 × Axis)) : f s ∈ rows q := by
    induction s using Finset.induction_on with
    | empty => simpa [f] using hw
    | @insert p s _ ih =>
      have hm := h.stable he p.1 p.2 ih
      have hh' : f (insert p s) =
          if x p.1 p.2 = 0 then f s - a p.1 p.2 * f s else a p.1 p.2 * f s := by
        funext j
        have bit (b : F₂) : b = 0 ∨ b = 1 := by revert b; decide
        have hf : (∀ u ∈ insert p s, a u.1 u.2 j = x u.1 u.2) ↔
            a p.1 p.2 j = x p.1 p.2 ∧ ∀ u ∈ s, a u.1 u.2 j = x u.1 u.2 := by simp
        rcases bit (a p.1 p.2 j) with hj|hj <;>
          rcases bit (x p.1 p.2) with hx|hx <;> (simp only [f,hf,hj,hx]; simp [hj])
      rw [hh']
      split
      · exact Submodule.sub_mem _ ih hm
      · exact hm
  have hf : mask (fiber a x) w = f univ := by
    funext j
    simp [mask,f,funext_iff,label]
  rw [hf]
  exact hh _

theorem fiber_orth [DecidableEq I] (x : Label) :
    puncture (rows q) (fiber a x) ≤ perp (puncture (rows n) (fiber a x)) := by
  rintro _ ⟨w,hw,rfl⟩
  rw [mem_perp]
  rintro _ ⟨v,hv,rfl⟩
  rw [restricted_dot]
  by_cases hx : (fiber a x).Nonempty
  · obtain ⟨j,hj⟩ := hx
    obtain ⟨r,i,hi⟩ := h.seen j
    have hh : x r i = 1 := by
      rw [← mem_fiber.mp hj]
      exact (show ∀ z : F₂, z ≠ 0 → z = 1 by decide) _ hi
    have hz : (a r i * mask (fiber a x) w) ⬝ᵥ v = 0 := by
      apply dot_zero_rows _ hv
      intro p
      have hq := h.fiber_stable he x hw
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hq
      rw [← hc, Finset.mul_sum, sum_dotProduct]
      simp [smul_dotProduct,h.rel]
    rw [dotProduct, ← sum_subset (subset_univ (fiber a x)) (by
      intro l _ hl
      simp only [Pi.mul_apply,mask,ite_eq_right hl,mul_zero,zero_mul])] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro l hl
    have heq : a r i l = 1 := by
      have h' := mem_fiber.mp hl
      exact (congrFun (congrFun h' r) i).trans hh
    simp only [Pi.mul_apply,mask,ite_eq_left hl,heq,mul_one,mul_comm]
  · simp [not_nonempty_iff_eq_empty.mp hx]

end Binary
end Lemmata.MatmulRank23.Binary.Code
