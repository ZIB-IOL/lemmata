module

public import Lemmata.MatmulRank23.Binary.Split

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def point (q : Axis → I → F₂) (j : I) : Vec := fun i => q i j

def group (q : Axis → I → F₂) (x : Vec) : Finset I :=
  univ.filter (fun j => point q j = x)

omit [DecidableEq I] in
@[simp] theorem mem_group {q : Axis → I → F₂} {x : Vec} {j : I} :
    j ∈ group q x ↔ point q j = x := by simp [group]

def Stable (q : Axis → I → F₂) (D : Code F₂ I) := ∀ i, ∀ w ∈ D, q i * w ∈ D

omit [DecidableEq I] in
theorem Stable.perp_stable {q : Axis → I → F₂} {D : Code F₂ I} (h : Stable q D) :
    Stable q (perp D) := by
  intro i x hx y hy
  have hh := hx _ (h i y hy)
  change (q i * y) ⬝ᵥ x = 0 at hh
  change y ⬝ᵥ (q i * x) = 0
  simpa [dotProduct,mul_left_comm,mul_assoc] using hh

theorem Stable.localize {q : Axis → I → F₂} {D : Code F₂ I} (h : Stable q D)
    (x : Vec) {w : I → F₂} (hw : w ∈ D) : mask (group q x) w ∈ D := by
  let f (s : Finset Axis) := fun j => if ∀ i ∈ s, q i j = x i then w j else 0
  have hh (s : Finset Axis) : f s ∈ D := by
    induction s using Finset.induction_on with
    | empty => simpa [f] using hw
    | @insert i s _ ih =>
      have hm := h i _ ih
      have hh' : f (insert i s) = if x i = 0 then f s - q i * f s else q i * f s := by
        funext j
        have hf : (∀ u ∈ insert i s, q u j = x u) ↔
            q i j = x i ∧ ∀ u ∈ s, q u j = x u := by simp
        rcases bits (q i j) with hj|hj <;>
          rcases bits (x i) with hx|hx <;> (simp only [f,hf,hj,hx]; simp [hj])
      rw [hh']
      split
      · exact Submodule.sub_mem _ ih hm
      · exact hm
  have hf : mask (group q x) w = f univ := by
    funext j
    simp [mask,f,funext_iff,point]
  rw [hf]
  exact hh _

omit [DecidableEq I] in
theorem constant_product {q : Axis → I → F₂} {x : Vec} {w : I → F₂}
    (hw : ∀ j ∉ group q x, w j = 0) (i : Axis) : q i * w = x i • w := by
  funext j
  by_cases hj : j ∈ group q x
  · have hh : q i j = x i := congrFun (mem_group.mp hj) i
    exact congrArg (· * w j) hh
  · simp [hw j hj]

end Lemmata.MatmulRank23.Binary.Code
