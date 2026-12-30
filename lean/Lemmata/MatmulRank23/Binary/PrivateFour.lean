module

public import Lemmata.MatmulRank23.Binary.RowRead

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable section

def multSpace {I : Type} (m : Fin 2 → I → Ext) (N : Code Ext I) :=
  rows m * (N / rows m)

variable {I A : Type} [Fintype I] [Fintype A] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} (h : Square g b n q u) {w : I → Ext} (hw : w ∈ rows (extend ∘ n))
variable {t : Ext} (hg : NonzeroGrid g) (ht : Regular t) (hr : GridRigid g b n q t)
    (he : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I)

include h hg ht hr he

theorem GridRigid.four :
    4 ≤ finrank Ext ((multSpace (slide g t) (rows (extend ∘ n))).map (topRead g b)) := by
  let m := slide g t
  let N := rows (extend ∘ n)
  let W := (rows (turn b t) ⊔ rows (extend ∘ q) : Code Ext I)
  let E := multSpace m N
  have hd : finrank Ext E = finrank Ext (N / rows m) := hr.1
  have hj : finrank Ext W ≤ finrank Ext (perp N / rows m) :=
    Submodule.finrank_mono (h.section_at t).tangent.le_J
  have hh : finrank Ext W = 3 + finrank F₂ (rows q) :=
    (h.section_at t).second_dim.trans (by rw [extend_dim])
  have hn : finrank Ext N = finrank F₂ (rows n) := extend_dim _
  have hb : (N.map (topRead g b)) = ⊤ := by
    have hu : ∀ i j p, (extend (g 0 i) * extend (b 0 j)) ⬝ᵥ extend (n (u p)) =
        if (i,j) = p then 1 else 0 := by
      intro i j p
      simp [extend_mul_dot,h.right,apply_ite (algebraMap F₂ Ext)]
    apply Submodule.eq_top_iff'.mpr
    intro x
    refine ⟨∑ p : ShortIndex, x p.1 p.2 • extend (n (u p)),Submodule.sum_mem _
      (fun p _ => Submodule.smul_mem _ _ (row_mem (extend ∘ n) _)),?_⟩
    funext i j
    change (extend (g 0 i) * extend (b 0 j)) ⬝ᵥ (∑ p : ShortIndex,
        x p.1 p.2 • extend (n (u p))) = x i j
    simp [dotProduct_sum,dotProduct_smul,hu]
  have hl := map_dim N (topRead g b)
  rw [hb,finrank_top,finrank_pi_fintype] at hl
  simp [Axis] at hl
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker (topRead g b))
    (show E ≤ N from mul_div_le _ _))
  have := map_dim E (topRead g b)
  have := two_bound (show Covers m from hg.covers ht) N
  change 4 ≤ finrank Ext (E.map (topRead g b))
  omega

end

end Lemmata.MatmulRank23.Binary.Code
