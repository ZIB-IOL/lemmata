module

public import Lemmata.MatmulRank23.Ternary.Nineteen

/-!
# Exclusion of four labels in a ruling
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Near

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y Z : M F₃} {P Q : Lines F₃} {s t u : Set I} {i j : I}

abbrev dirs (S : Family F₃) : Lines F₃ := leftDirs S

omit [Fintype I] in
theorem rows_of_zero (h : ∀ Y ∈ S, X * Y = 0) :
    X ∈ byRows (normal (dirs S)) := by
  have he : dirs S ≤ X.mulVecLin.ker :=
    left_min.mpr fun Y hY => cPart_le.mp (mul_zero_columns.mp (h Y hY))
  apply mem_rows.mpr
  intro i
  apply normal_mem.mpr
  intro v hv
  have hz : X *ᵥ v = 0 := he hv
  exact congrFun hz i

/-- All B inputs killed by t have their columns in a subspace Q.
At least twice the dimension of Q must be read by the complementary
A positions. -/
theorem columns_bound (h : Formula a b c) (hp : finrank F₃ P = 2)
    (hs : active a (byCols P) ⊆ s) :
    2 * finrank F₃ (dirs (perp (hull b t))) ≤ readWidth a (byCols P) (s \ t) := by
  let Q : Lines F₃ := dirs (perp (hull b t))
  have hl : byCols P ⊓ perp (hull a (s \ t)) ≤ rectangle P (normal Q) := by
    intro X hx
    refine ⟨hx.1, rows_of_zero ?_⟩
    intro Y hy
    have hX : seen a X ⊆ t := by
      intro i hi
      by_contra he
      exact hi (mem_perp_hull.mp hx.2 _ ⟨hs (seen_active a hx.1 hi),he⟩)
    have hY : seen b Y ⊆ tᶜ := fun _ hi hj => hi (mem_perp_hull.mp hy _ hj)
    simpa [hull] using h.inter_product hX hY
  have hd := Submodule.finrank_mono hl
  have he := read_sum a (byCols P) (s \ t)
  rw [rect_dim hp] at hd
  rw [cols_dim,hp] at he
  have := normal_dim Q
  change 2 * finrank F₃ Q ≤ _
  omega

theorem independent (h : Formula a b c) (hx : X.rank = 1) (hw : wt a X = 3) :
    width c (seen a X) = (seen a X).ncard := by
  unfold width
  rw [h.left_at_min (by rw [hw,hx]),cols_dim,cPart_dim,hx]
  exact hw.symm

theorem atom_columns (h : Formula a b c) (hx : X.rank = 1)
    (hw : wt a X = 3) (hi : i ∈ seen a X) : cPart (c i) = cPart X := by
  have hc : cPart (c i) ≤ cPart X := cPart_le.mpr <| by
    rw [← h.left_at_min (by rw [hw,hx])]
    exact mem_hull c hi
  have hci : c i ≠ 0 := by
    intro hi0
    have := width_drop c (Set.singleton_subset_iff.mpr hi)
    have := independent h hx hw
    have he : width c {i} = 0 := by simp [width,hull,hi0]
    have := Set.ncard_singleton i
    omega
  have hd := rank_nonzero hci
  apply Submodule.eq_of_le_of_finrank_le hc
  rw [cPart_dim,cPart_dim,hx]
  exact hd

/-- Opposite atoms meet at most once. -/
theorem atom_meet (h : Formula a b c) (hx : X.rank = 1)
    (hw : wt a X = 3) (hy : Y.rank = 1) (hu : wt b Y = 3) :
    (seen a X ∩ seen b Y).ncard ≤ 1 := by
  let t := seen a X ∩ seen b Y
  have hl : hull c t ≤ rectangle (cPart X) (rPart Y) := by
    refine le_inf ?_ ?_
    · rw [← h.left_at_min (by rw [hx,hw])]
      exact hull_mono _ Set.inter_subset_left
    · rw [← h.cycle.right_at_min (by rw [hy,hu])]
      exact hull_mono _ Set.inter_subset_right
  have ht := Submodule.finrank_mono hl
  obtain ⟨p,hp,he⟩ := line_shape ((cPart_dim X).trans hx)
  rw [he,ray_rectangle _ hp,dim_inj _ _ (dy_inj hp),rPart_dim,hy] at ht
  have := width_drop c (show t ⊆ seen a X from Set.inter_subset_left)
  have := independent h hx hw
  change t.ncard ≤ 1
  change width c t ≤ 1 at ht
  omega

omit [Fintype I] in
theorem triple (hx : X.rank = 1) (hy : Y.rank = 1) (hz : Z.rank = 1)
    (hxy : X * Y ≠ 0) (hyz : Y * Z ≠ 0) (hzx : Z * X ≠ 0) :
    trace (X * Y * Z) ≠ 0 := by
  obtain ⟨p,q,_,_,rfl⟩ := as_dy hx
  obtain ⟨r,s,_,_,rfl⟩ := as_dy hy
  obtain ⟨u,v,_,_,rfl⟩ := as_dy hz
  have hn : ∀ a b c d : V F₃, dy a b * dy c d ≠ 0 → b ⬝ᵥ c ≠ 0 := by
    intro a b c d h e
    exact h (by simp [dy,vecMulVec_mul,vecMul_vecMulVec,e])
  rw [dy,dy,dy,vecMulVec_mul,vecMul_vecMulVec,vecMulVec_smul,smul_mul_assoc,
    vecMulVec_mul,vecMul_vecMulVec,vecMulVec_smul,trace_smul,trace_smul,
    trace_vecMulVec,dotProduct_comm p v,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero (hn _ _ _ _ hxy) (mul_ne_zero (hn _ _ _ _ hyz) (hn _ _ _ _ hzx))

end

end Lemmata.MatmulRank23.Ternary.Near
