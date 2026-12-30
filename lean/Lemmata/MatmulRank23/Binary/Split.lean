module

public import Lemmata.MatmulRank23.Binary.SmallFour

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A]

omit [Fintype I] [Fintype A] in
theorem puncture_product (m : A → I → F₂) (D : Code F₂ I) (s : Finset I) :
    rows (onSet m s) * puncture D s ≤ puncture (rows m * D) s := by
  apply mul_rows_le
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨_,Submodule.mul_mem_mul (row_mem m i) hx,rfl⟩

theorem Covers.wider {m : A → I → F₂} (h : Covers m) (D : Code F₂ I) (s : Finset I) :
    width D s ≤ width (rows m * D) s := by
  have hc : Covers (onSet m s) := fun j => h j.val
  exact (hc.product (puncture D s)).trans (Submodule.finrank_mono (puncture_product m D s))

/-- If multiplication by a covering family has no dimension cost,
each binary coordinate projection preserves the original code. -/
theorem Covers.split {m : A → I → F₂} (h : Covers m) {D : Code F₂ I}
    (hd : finrank F₂ (rows m * D) ≤ finrank F₂ D) (i : A) {x : I → F₂} (hx : x ∈ D) :
    m i * x ∈ D := by
  let s := univ.filter (fun j => m i j = 0)
  let L := LinearMap.mulLeft F₂ (m i)
  have he : shorten D s ≤ D.map L := by
    intro w hw
    refine ⟨w,hw.1,?_⟩
    funext j
    change m i j * w j = w j
    rcases bits (m i j) with hj|hj
    · rw [(mem_shorten.mp hw).2 j (mem_filter.mpr ⟨mem_univ _,hj⟩),mul_zero]
    · rw [hj,one_mul]
  have hl : D.map L ≤ shorten (rows m * D) s := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_shorten.mpr ⟨Submodule.mul_mem_mul (row_mem m i) hw,
      fun j hj => mul_eq_zero_of_left (mem_filter.mp hj).2 _⟩
  have hh : shorten D s = shorten (rows m * D) s := by
    apply Submodule.eq_of_le_of_finrank_le (he.trans hl)
    have := h.wider D s
    have := map_dim D (restrict F₂ s)
    have := map_dim (rows m * D) (restrict F₂ s)
    unfold width puncture shorten at *
    omega
  have hh' : m i * x ∈ shorten (rows m * D) s := hl ⟨_,hx,rfl⟩
  rw [← hh] at hh'
  exact hh'.1

theorem Covers.equal {m : A → I → F₂} (h : Covers m) {D : Code F₂ I}
    (hd : finrank F₂ (rows m * D) ≤ finrank F₂ D) : rows m * D = D := by
  apply Submodule.eq_of_le_of_finrank_le _ (h.product D)
  exact mul_rows_le (fun i _ hx => h.split hd i hx)

end Lemmata.MatmulRank23.Binary.Code
