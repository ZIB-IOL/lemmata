module

public import Lemmata.MatmulRank23.Binary.Gain

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype A] in
theorem local_product {s t : Finset I} {m : A → I → F₂}
    (hm : ∀ i j, j ∉ t → m i j = 0)
    {N Q : Code F₂ I} (ho : ∀ i, ∀ x ∈ N, m i * x ∈ perp Q) :
    rows (onSet m (t \ s)) * puncture (shorten N s) (t \ s) ≤ perp (puncture Q (t \ s)) := by
  apply mul_rows_le
  rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨hn,hz⟩ := mem_shorten.mp hx
  change restrict F₂ (t \ s) y ⬝ᵥ restrict F₂ (t \ s) (m i * x) = 0
  rw [restricted_dot, sum_subset (subset_univ (t \ s)) (by
    intro j _ hj
    by_cases h : j ∈ t
    · have hjs : j ∈ s := by simpa [h] using hj
      simp [hz j hjs]
    · simp [hm i j h])]
  exact ho i x hn y hy

/-- Enlarging a section with a covering family of relations pays
for every additional dimension of either label span. -/
theorem enlarge {s t : Finset I} (hs : s ⊆ t) {m : A → I → F₂}
    (hm : ∀ i j, j ∉ t → m i j = 0) (hc : ∀ j ∈ t, ∃ i, m i j ≠ 0)
    {N Q : Code F₂ I} (ho : ∀ i, ∀ x ∈ N, m i * x ∈ perp Q) :
    width N t + width Q t + s.card ≤ width N s + width Q s + t.card := by
  have he : Covers (onSet m (t \ s)) := fun j => hc j.val (mem_sdiff.mp j.property).1
  have hl := (he.product (puncture (shorten N s) (t \ s))).trans
    (Submodule.finrank_mono (local_product hm ho))
  have hd := perp_dim (puncture Q (t \ s))
  rw [Fintype.card_coe,card_sdiff_of_subset hs] at hd
  have hq : width Q t ≤ width Q s + width Q (t \ s) := by
    have hh := width_union Q s (t \ s)
    rwa [union_sdiff_of_subset hs] at hh
  have := card_le_card hs
  rw [width_gain N hs]
  unfold width at *
  omega

end Lemmata.MatmulRank23.Binary.Code
