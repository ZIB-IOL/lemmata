module

public import Lemmata.MatmulRank23.Binary.Supply

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {d : Fin 2 → I → F₂}
    {b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {l : Vec} {z q : Axis → I → F₂}

namespace Supply

variable (h : Supply d b n l) (hp : Pivot z q n) (hd : Stable q (rows d)) (hn : Stable q (rows n))

include h hp hd hn

theorem private_column {x : Vec} {r : Fin 2} {j : I} (hj : j ∈ group q x) (hr : d r j ≠ 0) :
    ∀ k ∉ group q x, rectangle n l x k = 0 := by
  let f := fun y => mask (group q x) (rectangle n l y)
  let g := fun y (i : Axis) => z i ⬝ᵥ f y
  have he (y) : f y = rectangle n (g y) x := by
    apply hp.reconstruct (hn.localize x (rectangle_mem l y))
    intro k hk
    simp [mask,hk]
  have hi : Function.Injective g := by
    intro y y' hy
    have hh : f y = f y' := by rw [he y,hy,← he y']
    apply h.separates (hd.localize x (row_mem _ r)) (fun hz => hr (by
      simpa [mask,hj] using congrFun hz j))
    intro k hk
    have hkg : k ∈ group q x := by
      by_contra ht
      exact hk (by simp [mask,ht])
    simpa [f,mask,hkg] using congrFun hh k
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi l
  rw [← hy,← he y]
  intro k hk
  simp [f,mask,hk]

theorem large_group (hq : Covers q) : ∃ x, 6 ≤ (group q x).card := by
  obtain ⟨r,j,hr⟩ : ∃ r j, d r j ≠ 0 := by
    by_contra! hz
    have hh := h 0 0 0 0
    simp [show d 0 = 0 by funext i; exact hz _ _] at hh
  let x := point q j
  have hx : x ≠ 0 := by
    obtain ⟨i,hi⟩ := hq j
    exact fun he => hi (congrFun he i)
  have hc := h.private_column hp hd hn (x := x) (mem_group.mpr rfl) hr
  refine ⟨x,h.support ?_⟩
  intro t k hk
  by_contra hn'
  let y := point q k
  have hk' : k ∈ group q y := mem_group.mpr rfl
  apply hx
  apply h.separates (hd.localize y (row_mem _ t)) (fun hz => hn' (by
    simpa [mask,hk'] using congrFun hz k))
  intro i hi
  have he : i ∉ group q x := by
    intro he'
    have hiy : i ∉ group q y := fun hy => hk (mem_group.mpr ((mem_group.mp hy).symm.trans (mem_group.mp he')))
    exact hi (by simp [mask,hiy])
  rw [hc _ he]
  simp [rectangle]

end Supply
end Lemmata.MatmulRank23.Binary.Code
