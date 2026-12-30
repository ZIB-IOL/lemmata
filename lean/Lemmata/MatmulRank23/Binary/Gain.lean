module

public import Lemmata.MatmulRank23.Binary.Pivot

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I A : Type} [Fintype I]

/-- Over the binary field, a covering family cannot shrink a code
by taking the span of its coordinatewise products. -/
theorem Covers.product [Fintype A] {m : A → I → F₂} (hm : Covers m) (D : Code F₂ I) :
    finrank F₂ D ≤ finrank F₂ (rows m * D) := by
  classical
  let _ := Fintype.ofFinite D
  let d : D → I → F₂ := Subtype.val
  have hd : D = rows d := by
    refine le_antisymm (fun x hx => row_mem d ⟨x,hx⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,rfl⟩
    exact x.property
  have he : Covers (extend ∘ m) := by
    intro j
    obtain ⟨i,hi⟩ := hm j
    exact ⟨i,by simp [extend,hi]⟩
  have h := mul_dim (rows (extend ∘ d)) he.everywhere
  rw [hd,rows_product,← extend_dim,← extend_dim (fun p : A × D => m p.1 * d p.2)]
  rw [rows_product] at h
  have hh : (extend ∘ fun p : A × D => m p.1 * d p.2) =
      fun p : A × D => (extend ∘ m) p.1 * (extend ∘ d) p.2 := by ext; simp [extend]
  rwa [hh]

variable [DecidableEq I]

abbrev shorten (N : Code F₂ I) (s : Finset I) := N ⊓ LinearMap.ker (restrict F₂ s)

omit [Fintype I] [DecidableEq I] in
theorem mem_shorten {N : Code F₂ I} {s : Finset I} {x : I → F₂} :
    x ∈ shorten N s ↔ x ∈ N ∧ ∀ j ∈ s, x j = 0 := by
  rw [shorten,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ =>
    ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j j.property⟩

theorem width_gain (N : Code F₂ I) {s t : Finset I} (hs : s ⊆ t) :
    width N t = width N s + width (shorten N s) (t \ s) := by
  have he : shorten (shorten N s) (t \ s) = shorten N t := by
    ext x
    simp only [mem_shorten,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,fun j hj => by
      by_cases hj' : j ∈ s
      · exact h.1.2 j hj'
      · exact h.2 j ⟨hj,hj'⟩⟩,
      fun h => ⟨⟨h.1,fun j hj => h.2 j (hs hj)⟩,fun j hj => h.2 j hj.1⟩⟩
  have hh (C : Code F₂ I) (u : Finset I) : width C u + finrank F₂ (shorten C u) = finrank F₂ C :=
    map_dim C (restrict F₂ u)
  have := hh N s
  have := hh N t
  have hl := hh (shorten N s) (t \ s)
  rw [he] at hl
  omega

end Lemmata.MatmulRank23.Binary.Code
