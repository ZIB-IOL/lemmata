module

public import Lemmata.MatmulRank23.Binary.TwoRows

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A B : Type} [Field k] [Fintype I]

theorem Covers.everywhere [Infinite k] {m : A → I → k} (h : Covers m) :
    ∃ x ∈ rows m, ∀ i, x i ≠ 0 := by
  classical
  suffices hh : ∀ s : Finset I, ∃ x ∈ rows m, ∀ i ∈ s, x i ≠ 0 by
    obtain ⟨x,hx,he⟩ := hh univ
    exact ⟨x,hx,fun i => he i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨a,ha⟩ := h i
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert i s).image (fun j => -(x j) / m a j))
    refine ⟨x + t • m a, Submodule.add_mem _ hx (Submodule.smul_mem _ t (row_mem m a)),?_⟩
    intro j hj
    change x j + t * m a j ≠ 0
    intro hz
    by_cases hn : m a j = 0
    · have hjs : j ∈ s := (mem_insert.mp hj).resolve_left (fun h => ha (h ▸ hn))
      exact he j hjs (by simpa [hn] using hz)
    apply ht
    refine mem_image.mpr ⟨j,hj,?_⟩
    rw [div_eq_iff hn]
    exact (eq_neg_of_add_eq_zero_right hz).symm

namespace Tangent

variable {m dm : A → I → k} {w v : B → I → k} {N Q W : Code k I}
    (h : Tangent m dm w v N Q W)

include h in
theorem le_J : W ≤ perp N / rows m := by
  intro z hz
  rw [mem_div]
  intro y hy n hn
  change n ⬝ᵥ (y * z) = 0
  rw [dotProduct_comm]
  exact h.orth hn _ (Submodule.mul_mem_mul hy hz)

variable {m₂ dm₂ : Fin 2 → I → k} (h₂ : Tangent m₂ dm₂ w v N Q W)
include h₂

/-- Two-row length bound, retaining the two defects at equality. -/
theorem two_cost [Infinite k] (hm : Covers m₂)
    (hw : finrank k W = 3 + finrank k Q)
    (hg : finrank k (N ⊓ LinearMap.ker (readout m₂ v) : Code k I) + 6 = finrank k N) :
    let M := rows m₂
    let J := perp N / M
    finrank k N + 5 + finrank k Q ≤ Fintype.card I ∧
    2 * (finrank k N + finrank k Q) + 9 +
      (finrank k (M * Q) - finrank k Q) + (finrank k J - finrank k W) ≤ 2 * Fintype.card I := by
  obtain ⟨hd,he,hp⟩ := h₂.chain hm.everywhere
  have := two_bound hm N
  have := mul_dim Q hm.everywhere
  have := Submodule.finrank_mono h₂.le_J
  dsimp only
  omega

end Tangent
end Lemmata.MatmulRank23.Binary.Code
