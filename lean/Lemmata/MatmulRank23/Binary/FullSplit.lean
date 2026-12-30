module

public import Lemmata.MatmulRank23.Binary.Lifted

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
    {g : Grid I} {b : PlaneRows F₂ I} {n : A → I → F₂} {q : B → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} (h : Lifted g b n q u e)


omit [Fintype A] [Fintype B] in
theorem lift_split {C : Code F₂ I} {s : Finset I}
    (hs : SplitBy (gridOn g s) (puncture C s))
    (hk : LinearMap.ker (restrict F₂ s) ≤ C ∨ ∀ i ∉ s, ∀ w ∈ C, w i = 0) : SplitBy g C := by
  intro x w hw
  have he : restrict F₂ s (mask (patch g x) w) ∈ puncture C s := by
    have hh : restrict F₂ s (mask (patch g x) w) =
        mask (patch (gridOn g s) x) (restrict F₂ s w) := by
      funext i
      simp [mask,patch,restrict,show cell (gridOn g s) i = cell g i.val from rfl]
    rw [hh]
    exact hs x _ ⟨w,hw,rfl⟩
  obtain ⟨v,hv,he⟩ := he
  rcases hk with hk|hk
  · have hh : mask (patch g x) w - v ∈ C := by
      apply hk
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    simpa using C.add_mem hh hv
  · have hh : v = mask (patch g x) w := by
      funext i
      by_cases hi : i ∈ s
      · exact congrFun he ⟨i,hi⟩
      · simp [mask,hk i hi w hw,hk i hi v hv]
    rwa [← hh]

include h

theorem Lifted.bottom_kernel : LinearMap.ker (restrict F₂ (gridSet g)) ≤ baseCode g b n := by
  have he := h.toSquare.gridSet.base_dim
  rw [← h.toSquare.puncture_base,rows_onSet] at he
  apply contains_kernel
  have := h.toSquare.base_dim
  have := h.length
  have := h.exact_width
  have := h.exactQ
  unfold width at *
  omega

theorem Lifted.split : SplitBy g (rows q) ∨ SplitBy g (baseCode g b n) := by
  rcases h.toSquare.gridSet.split (grid_nonzero _) h.sharp with hq|hb
  · rw [rows_onSet] at hq
    exact Or.inl (lift_split hq (Or.inr (fun _ hi _ hw => h.zero_off hi hw)))
  · rw [← h.toSquare.puncture_base] at hb
    exact Or.inr (lift_split hb (Or.inl h.bottom_kernel))

theorem Lifted.side_preserves (hs : SplitBy g (rows q)) : Preserves (rows q) e := by
  intro w hw
  apply h.recover (by intro i hi; simp [h.zero_off hi hw])
  rw [mem_relations]
  intro r i p
  let s := univ.filter (fun j => g r i j = 1)
  have he : g r i * w ∈ rows q := by
    have hh : g r i * w = mask s w := by
      funext j
      rcases bits (g r i j) with hj|hj <;> simp [mask,s,hj]
    rw [hh]
    exact mask_union (cell g) (fun x => x r i = 1) w (fun x _ => hs x w hw)
  rw [mul_left_comm,dotProduct_comm]
  exact h.orth _ he _ (row_mem n p)

end Lemmata.MatmulRank23.Binary.Code
