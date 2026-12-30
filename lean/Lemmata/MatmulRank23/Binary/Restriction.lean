module

public import Lemmata.MatmulRank23.Binary.Projection
public import Lemmata.MatmulRank23.Binary.Puncture

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset

variable {k I A : Type} [Field k] [Fintype I]

theorem restricted_triple {s : Finset I} {x : I → k} (h : ∀ j ∉ s, x j = 0)
    (y z : I → k) :
    (restrict k s x * restrict k s y) ⬝ᵥ restrict k s z = (x*y) ⬝ᵥ z := by
  change restrict k s (x*y) ⬝ᵥ restrict k s z = _
  rw [restricted_dot]
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp [h j hj]

theorem ShortSection.on_set {m dm : Fin 2 → I → k} {w v : Axis → I → k} {n : A → I → k}
    {Q : Code k I} {u : ShortIndex → A} (h : ShortSection m dm w v n Q u)
    (s : Finset I) (hm : ∀ i j, j ∉ s → m i j = 0) (hd : ∀ i j, j ∉ s → dm i j = 0) :
    ShortSection (restrict k s ∘ m) (restrict k s ∘ dm) (restrict k s ∘ w)
      (restrict k s ∘ v) (restrict k s ∘ n) (puncture Q s) u := by
  constructor
  · intro i j p
    simp only [Function.comp_apply,restricted_triple (hm i), h.vanish]
  · rintro i _ ⟨q,hq,rfl⟩ p
    simp only [Function.comp_apply,restricted_triple (hm i), h.rel i q hq]
  · intro i j p
    simp only [Function.comp_apply,restricted_triple (hm i),restricted_triple (hd i),h.deriv]
  · rintro i _ ⟨q,hq,rfl⟩ p
    simp only [Function.comp_apply,restricted_triple (hd i),h.fixed i q hq]
  · intro i j p
    simp only [Function.comp_apply,restricted_triple (hm i),h.right]

end Lemmata.MatmulRank23.Binary.Code
