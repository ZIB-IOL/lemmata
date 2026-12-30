module

public import Lemmata.MatmulRank23.Binary.Pivot

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} [Fintype I] [DecidableEq I]

theorem dual_width {N P : Code F₂ I} (hp : N ⊓ perp P = ⊥) (s : Finset I) :
    finrank F₂ N ≤ width N sᶜ + width P s := by
  let T := N ⊓ LinearMap.ker (restrict F₂ sᶜ)
  have hz (x : I → F₂) (hx : x ∈ T) (j : I) (hj : j ∉ s) : x j = 0 :=
    congrFun (show restrict F₂ sᶜ x = 0 from hx.2) ⟨j,mem_compl.mpr hj⟩
  have he : width T s = finrank F₂ T := by
    apply width_exact
    intro x hx hh
    funext j
    by_cases hj : j ∈ s
    · exact hh _ hj
    · exact hz x hx j hj
  have hd : puncture T s ⊓ perp (puncture P s) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    rintro _ ⟨x,hx,rfl⟩ ho
    have hh : x ∈ perp P := by
      intro y hy
      have hh := ho _ (show restrict F₂ s y ∈ puncture P s from ⟨y,hy,rfl⟩)
      change y ⬝ᵥ x = 0
      change restrict F₂ s y ⬝ᵥ restrict F₂ s x = 0 at hh
      rw [restricted_dot] at hh
      rw [dotProduct, ← sum_subset (subset_univ s) (by intro j _ hj; simp [hz x hx j hj]),hh]
    have hn : x = 0 := Submodule.disjoint_def.mp (disjoint_iff.mpr hp) x hx.1 hh
    rw [hn,map_zero]
  have hl := dual_growth hd (bot_le : (⊥ : Code F₂ s) ≤ puncture P s) bot_le
  rw [finrank_bot,Nat.add_zero] at hl
  change width T s ≤ width P s at hl
  rw [he] at hl
  exact (map_dim N (restrict F₂ sᶜ)).symm.le.trans (Nat.add_le_add_left hl _)

theorem Pivot.paired {z q : Axis → I → F₂} {n : Axis × Axis → I → F₂}
    (h : Pivot z q n) (s : Finset I) : 9 ≤ width (rows n) sᶜ + 3 * width (rows q) s := by
  let L := fun p : Axis × Axis => z p.1 * q p.2
  have hh (p u) : L p ⬝ᵥ n u = if p = u then 1 else 0 := h p.1 p.2 u
  have hd : rows n ⊓ perp (rows L) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro x hx hz
    exact dual_zero hh hx fun i => hz _ (row_mem L i)
  have hw := dual_width hd s
  rw [dual_dim hh, Fintype.card_prod, Fintype.card_fin] at hw
  refine hw.trans (Nat.add_le_add_left ?_ _)
  rw [width,← rows_onSet,width,← rows_onSet]
  have hm := Submodule.finrank_map_le (assemble (onSet z s)) (copies Axis (rows (onSet q s)))
  rw [image_assemble,copies_dim, Fintype.card_fin, rows_product] at hm
  exact hm

end Lemmata.MatmulRank23.Binary.Code
