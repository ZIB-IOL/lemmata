module

public import Lemmata.MatmulRank23.Ternary.FiveSections1

/-!
# Directions through a weight-five test (2 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

section

open TightRay FiveOuter

abbrev quiet (b : I → M F₃) (s : Set I) := perp (hull b sᶜ)

/-- Positions belonging to some dependence among the indicated labels. -/
def circuit (b : I → M F₃) (D : Set I) := {i ∈ D | b i ∈ hull b (D \ {i})}

omit [Fintype I] in
theorem circuit_eq (hi : i ∈ circuit b D) : hull b (D \ {i}) = hull b D := by
  refine le_antisymm (hull_mono _ Set.sdiff_subset) (hull_le.mpr fun j hj => ?_)
  by_cases hn : j = i
  · rw [hn];exact hi.2
  exact mem_hull _ ⟨hj,hn⟩

omit [Fintype I] in
theorem alone_input (hi : i ∈ D) (hn : i ∉ circuit b D) :
    ∃ Y, i ∈ seen b Y ∧ ∀ j ∈ D, j ≠ i → j ∉ seen b Y := by
  have he : i ∈ active b (perp (hull b (D \ {i}))) := by
    by_contra ht
    rw [inactive,perp_perp] at ht
    exact hn ⟨hi,ht⟩
  obtain ⟨Y,hY,hy⟩ := he
  exact ⟨Y,hy,fun j hj hji hh => hh (mem_perp_hull.mp hY j ⟨hj,hji⟩)⟩

theorem no_circuit (hh : width b D = D.ncard) (i : I) : i ∉ circuit b D := by
  intro hi
  have he := width_le b (D \ {i})
  rw [width,circuit_eq hi,← width,Set.ncard_sdiff_singleton_of_mem hi.1] at he
  have : 0 < D.ncard := (Set.ncard_pos (s := D)).mpr ⟨i,hi.1⟩
  omega

theorem one_circuit (hh : D.ncard ≤ width b D + 1) (hj : j ∈ circuit b D) (hi : i ∈ D)
    (hne : i ≠ j) : ∃ Y, i ∈ seen b Y ∧ ∀ k ∈ D, k ≠ i → k ≠ j → k ∉ seen b Y := by
  have he : width b (D \ {j}) = (D \ {j}).ncard := by
    refine le_antisymm (width_le _ _) ?_
    rw [width,circuit_eq hj,← width,Set.ncard_sdiff_singleton_of_mem hj.1];omega
  obtain ⟨Y,hy,hh'⟩ := alone_input (D := D \ {j}) ⟨hi,hne⟩ (no_circuit he i)
  exact ⟨Y,hy,fun k hk hki hkj => hh' k ⟨hk,hkj⟩ hki⟩

theorem Formula.five_last (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5)
    (hi : i ∈ seen a X) (hj : j ∈ seen a X) (hij : i ≠ j) : Apart F₃ (c i) (c j) := by
  have hh := h.flip.five_apart hn (X := Xᵀ) (by rwa [rank_transpose])
    (by rwa [wt_transpose]) (i := j) (j := i)
    (by rwa [seen_transpose]) (by rwa [seen_transpose]) hij.symm
  refine ⟨h.cycle.cycle.live22 hn i,fun hu => hh.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hu
  exact mem_span_singleton.mpr ⟨d,by simpa [flipList] using congrArg Matrix.transpose hd⟩

/-- Deleting all the independent labels from a dependent list leaves
a dependence. Inside the support of a five it needs at least three indices. -/
theorem Formula.three_of_circuit (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5) (hd : width c D < D.ncard)
    (hs : circuit c D ⊆ seen a X) : 3 ≤ (circuit c D).ncard := by
  let C := circuit c D
  have hc : C ⊆ D := fun _ hi => hi.1
  have he := remove_independent c (show D \ C ⊆ D from Set.sdiff_subset)
    (fun _ hi hn => hi.2 ⟨hi.1,hn⟩)
  rw [Set.sdiff_sdiff_cancel_left hc] at he
  have := Set.ncard_sdiff_add_ncard_of_subset hc
  change 3 ≤ C.ncard
  by_contra! hsmall
  have hh := h.flip.five_independence hn (X := Xᵀ) (by rwa [rank_transpose])
    (by rwa [wt_transpose]) (t := C) (by rw [seen_transpose];exact hs) (by omega)
  rw [flip_width] at hh
  omega

/-- A dyadic test supported outside the chosen ruling. -/
structure FyAnchor (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) : Prop extends FiveRay a b c s P where
  p0 : p ≠ 0
  q0 : q ≠ 0
  confines : t ⊆ sᶜ
  word : seen c (dy p q) = t

namespace FyAnchor

theorem rank (h : FyAnchor a b c s P p q t) : (dy p q).rank = 1 := dy_rank h.p0 h.q0

theorem initial (h : FyAnchor a b c s P p q t) : dy p q ∈ perp (hull c s) :=
  mem_perp_hull.mpr (fun _ hk => by_contra (fun hn => h.confines (h.word.le hn) hk))

theorem in_focus (h : FyAnchor a b c s P p q t) (G : Set I) : dy p q ∈ focus c s G :=
  perp_anti (hull_mono c Set.sdiff_subset) h.initial

theorem row (h : FyAnchor a b c s P p q t) : q ∈ normal P :=
  (dy_rows_iff h.p0).mp (perp_hull_le_rows h.common h.initial)

theorem true_a (h : FyAnchor a b c s P p q t) : byRows (F₃ ∙ q) ≤ hull a t := by
  have hh := (h.formula.cycle.cycle.gives h.word.le).right_space
  rwa [rPart_dy h.p0] at hh

theorem true_b (h : FyAnchor a b c s P p q t) : byCols (F₃ ∙ p) ≤ hull b t := by
  have hh := (h.formula.cycle.cycle.gives h.word.le).left_space
  rwa [cPart_dy h.q0] at hh

end FyAnchor

structure FyEdge (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) : Prop extends FyAnchor a b c s P p q t where
  five : t.ncard = 5

namespace FyEdge

theorem weight (h : FyEdge a b c s P p q t) : wt c (dy p q) = 5 := by rw [wt,h.word,h.five]

theorem widths (h : FyEdge a b c s P p q t) : width a t = 4 ∧ width b t = 4 := by
  rw [← h.word];exact h.formula.cycle.cycle.five_width h.length h.rank h.weight

theorem distinct_a (h : FyEdge a b c s P p q t) : FiveSwap.Distinct a t :=
  fun _ hi _ hj hij => h.formula.cycle.cycle.five_apart h.length h.rank
    h.weight (h.word.ge hj) (h.word.ge hi) hij.symm

theorem count_circuit (h : FyEdge a b c s P p q t) :
    3 ≤ (circuit b t).ncard :=
  h.formula.cycle.cycle.three_of_circuit h.length h.rank h.weight
    (by rw [h.widths.2,h.five];decide) (fun _ hi => h.word.ge hi.1)

end FyEdge

structure FyDyad (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) : Prop extends FyAnchor a b c s P p q t where
  fifteen : s.ncard = 15

namespace FyDyad

theorem seven (h : FyDyad a b c s P p q t) : sᶜ.ncard = 7 := h.rest_seven h.fifteen

theorem kills (h : FyDyad a b c s P p q t) (hy : Y ∈ quiet b s) : Y *ᵥ p = 0 := by
  have hu : Y * dy p q = 0 := h.formula.cycle.product_disjoint
    (s := s) (fun _ hi => by_contra fun hn => hi (mem_perp_hull.mp hy _ hn))
    (h.word.le.trans h.confines)
  by_contra hn
  rw [dy,mul_vecMulVec] at hu
  exact dy_ne hn h.q0 hu

theorem first_bounds (h : FyDyad a b c s P p q t) :
    (t.ncard = 5 ∧ width a t = 4 ∧ width b t = 4) ∨
    (t.ncard = 7 ∧ width a t = 5 ∧ width b t = 5) := by
  have hh := h.formula.cycle.cycle.five_width h.length h.rank
  have hm := h.formula.cycle.cycle.factor_rank (dy p q)
  have he := h.caps.dyad h.formula.cycle.cycle h.length h.rank
  have hv := (h.min.any_five h.formula.cycle.cycle (dy_ne h.p0 h.q0)).1
  unfold wt at *
  rw [h.word] at hh hm he hv
  have := h.caps.side h.formula h.length (finrank_span_singleton h.q0) h.true_a
  have := h.caps.third h.formula.cycle h.length (finrank_span_singleton h.p0) h.true_b
  have := h.rank;have := h.seven;have := Set.ncard_mono h.confines;omega

theorem bounds (h : FyDyad a b c s P p q t) :
    width b sᶜ ≤ 6 ∧ 3 ≤ finrank F₃ (quiet b s) ∧ (width b sᶜ = 6 → t.ncard = 5) := by
  have := width_drop b h.confines;have := h.first_bounds;have := h.seven
  have := dim_perp_hull b sᶜ;unfold quiet;omega

end FyDyad

theorem FiveRay.anchor (h : FiveRay a b c s P) (h15 : s.ncard = 15) :
    ∃ p q t, FyDyad a b c s P p q t := by
  obtain ⟨_,_,_,_,_,hp⟩ := h.pattern h15
  have he := (hp.port hp.left).eight
  obtain ⟨Z,hz,h0⟩ := nonzero_of_dim (A := perp (hull c s))
    (by have := dim_perp_hull c s;omega)
  have hl := rPart_le.mpr (perp_hull_le_rows h.common hz)
  have hr := finrank_mono hl
  rw [rPart_dim,plane_normal h.line] at hr
  have hk := rank_nonzero h0;have hn : Z.rank ≠ 2 := h.no_two h15 hz
  obtain ⟨p,q,hp,hq,rfl⟩ := as_dy (show Z.rank = 1 by omega)
  exact ⟨_,_,_,⟨h,hp,hq,(seen_active _ hz).trans (perp_scope _ _),rfl⟩,h15⟩

section

variable {v y' v' z' m n f g u' : V F₃}

namespace FyDyad

omit [Fintype I] in
theorem reads_lower (b : I → M F₃) (D : Set I) (ht : t ⊆ G) :
    readWidth b (perp (hull b D)) G + width b t ≤ readWidth b (perp (hull b D)) t + width b G := by
  have hu := finrank_sup_add_finrank_inf_eq (hull b (D ∪ t)) (hull b G)
  rw [← hull_union_eq,show D ∪ t ∪ G = D ∪ G by grind] at hu
  have hv := finrank_mono (le_inf (hull_mono b (show t ⊆ D ∪ t from Set.subset_union_right))
    (hull_mono b ht))
  have := read_width_union b D G;have := read_width_union b D t
  unfold width at *;omega

theorem reading (_h : FyDyad a b c s P p q t) {G : Set I} :
    readWidth b (quiet b s) G + width b sᶜ = width b (sᶜ ∪ G) :=
  read_width_union b sᶜ G

theorem if_killed (H : FyPort a b c s P G) (hz : Z ∈ focus c s G)
    (hi : i ∈ s ∩ seen c Z) (hv : ∀ Y ∈ quiet b s, Y * Z = 0) :
    readWidth b (quiet b s) G ≤ 2 := by
  have ha := H.all_widths hz hi
  have he := H.residual hz hv
  have hr := reads_lower b sᶜ (H.limits hz)
  have hg := H.figures
  have hn := Set.ncard_mono (H.limits hz)
  unfold quiet;omega

end FyDyad

abbrev atValue (b : I → M F₃) (s : Set I) (v : V F₃) : Lines F₃ :=
  (quiet b s).map (evalColumn v)

structure FyThin (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t G : Set I) (v : V F₃) : Prop extends FyDyad a b c s P p q t where
  port : FyPort a b c s P G
  axes : Apart F₃ p v
  plane : leftDirs (focus c s G) = F₃ ∙ p ⊔ F₃ ∙ v

namespace FyThin

omit [Fintype I] in
theorem evaluate (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) (hz : Z ∈ byCols (F₃ ∙ p ⊔ F₃ ∙ v))
    (hy : Y *ᵥ p = 0) : Y * Z = dy (Y *ᵥ v) (m ᵥ* Z) := by
  ext i j
  change (Y *ᵥ Zᵀ j) i = (Y *ᵥ v) i * (m ⬝ᵥ Zᵀ j)
  obtain ⟨x,hx,y,hy',he⟩ := Submodule.mem_sup.mp (mem_cols.mp hz j)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hy'
  rw [← he,mulVec_add,mulVec_smul,mulVec_smul,hy,smul_zero,zero_add,dotProduct_comm,
    add_dotProduct,smul_dotProduct,smul_dotProduct,hp,hv,smul_zero,zero_add,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

theorem cols (h : FyThin a b c s P p q t G v) :
    focus c s G ≤ byCols (F₃ ∙ p ⊔ F₃ ∙ v) := left_min.mp h.plane.le

theorem projects (h : FyThin a b c s P p q t G v)
    (_hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) :
    ∃ Z ∈ focus c s G, m ᵥ* Z ≠ 0 := by
  by_contra! hno
  have he := FyPort.normal_killed hno
  rw [h.plane] at he
  exact one_ne_zero (α := F₃) (hv.symm.trans (normal_mem.mp
    (he (Submodule.mem_sup_right (mem_span_singleton_self v))) _ (mem_span_singleton_self _)))

theorem products (h : FyThin a b c s P p q t G v)
    (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) (hx : x ∈ atValue b s v)
    (hy : y ∈ (focus c s G).map (High.rowEval m)) : dy x y ∈ hull a G := by
  obtain ⟨Y,hY,rfl⟩ := hx
  obtain ⟨Z,hZ,rfl⟩ := hy
  exact (evaluate hp hv (h.cols hZ) (h.kills hY)) ▸ h.port.product hY hZ

theorem limit (h : FyThin a b c s P p q t G v) :
    finrank F₃ (atValue b s v) ≤ readWidth b (quiet b s) G := by
  obtain ⟨m,hv,hp⟩ := h.axes.symm.dual_first
  obtain ⟨Z,hZ,hz⟩ := h.projects hp hv
  have he : quiet b s ⊓ perp (hull b G) ≤ quiet b s ⊓ (evalColumn v).ker := by
    intro Y hy
    refine ⟨hy.1,show Y *ᵥ v = 0 from by_contra (fun hn => dy_ne hn hz ?_)⟩
    rw [← evaluate hp hv (h.cols hZ) (h.kills hy.1)]
    refine h.formula.cycle.product_disjoint (s := (sᶜ ∪ G)ᶜ) ?_ ?_
    · intro k hk hk'
      exact hk (hk'.elim (mem_perp_hull.mp hy.1 k) (mem_perp_hull.mp hy.2 k))
    rw [compl_compl];exact (seen_active _ hZ).trans (focus_scope _ _ _)
  have := finrank_mono he;have := read_sum b (quiet b s) G
  have := dim_map (evalColumn v) (quiet b s)
  unfold atValue;omega

theorem two (h : FyThin a b c s P p q t G v) :
    finrank F₃ (atValue b s v) ≤ 2 := by
  obtain ⟨m,hv,hp⟩ := h.axes.symm.dual_first
  by_cases hn : focus c s G ⊓ (High.rowEval m).ker ≤ perp (hull c s)
  · have hh := finrank_mono hn
    have := dim_perp_hull c s;have := h.port.eight
    have := dim_map (High.rowEval m) (focus c s G)
    rcases h.port.structure_dim with ⟨hg,hd,_⟩|⟨_,_,hb⟩
    · by_contra! hsmall
      have ht : atValue b s v = ⊤ :=
        eq_top_of_finrank_eq (by have := (atValue b s v).finrank_le;rw [dimV] at *;omega)
      have hr : byRows ((focus c s G).map (High.rowEval m)) ≤ hull a G := by
        refine rows_le_iff.mpr (fun y hy x => h.products hp hv ?_ hy)
        rw [ht];exact mem_top
      have he := finrank_mono hr
      rw [rows_dim] at he
      have := width_le a G;unfold width at *;omega
    have hh := finrank_mono (map_mono (f := words b G) (show quiet b s ≤ ⊤ from le_top))
    change readWidth b (quiet b s) G ≤ readWidth b ⊤ G at hh
    rw [read_top,hb] at hh
    exact h.limit.trans hh
  obtain ⟨Z,hz,hn⟩ := Set.not_subset.mp hn
  change Z ∉ perp (hull c s) at hn
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨i,hi,hi'⟩ := hn
  refine h.limit.trans (FyDyad.if_killed h.port hz.1 (show i ∈ s ∩ seen c Z from ⟨hi,hi'⟩) ?_)
  intro Y hy
  rw [evaluate hp hv (h.cols hz.1) (h.kills hy),show m ᵥ* Z = 0 from hz.2]
  simp [dy]

end FyThin

namespace FyDyad

theorem thin (h : FyDyad a b c s P p q t) (H : FyPort a b c s P G)
    (hf : finrank F₃ (leftDirs (focus c s G)) ≠ 3)
    (he : 2 ≤ finrank F₃ (leftDirs (focus c s G))) :
    ∃ v, FyThin a b c s P p q t G v := by
  let L : Lines F₃ := leftDirs (focus c s G)
  have hc : focus c s G ≤ byCols L := left_min.mp le_rfl
  have hp := (dy_cols_iff h.q0).mp (hc (h.in_focus G))
  have hl : finrank F₃ L = 2 := by
    have hh := L.finrank_le
    rw [dimV] at hh
    change 2 ≤ finrank F₃ L at he
    change finrank F₃ L ≠ 3 at hf
    omega
  obtain ⟨v,hv,hv'⟩ := pair_inside hl.ge hp h.p0
  exact ⟨v,h,H,hv',(hv'.basis hl hp hv).symm⟩

theorem narrow (h : FyDyad a b c s P p q t) (H : FyPort a b c s P G) (hg : G.ncard = 5)
    (hf : finrank F₃ (leftDirs (focus c s G)) ≠ 3) : ∃ v, FyThin a b c s P p q t G v := by
  refine h.thin H hf ?_
  let L : Lines F₃ := leftDirs (focus c s G)
  change 2 ≤ finrank F₃ L
  by_contra! hsmall
  have he : focus c s G ≤ byCols L := left_min.mp le_rfl
  have ht := H.structure_dim
  have hq := finrank_mono he
  rw [cols_dim] at hq
  have he' := Submodule.eq_of_le_of_finrank_le he (by rw [cols_dim];omega)
  have hs : active c (byCols L) ⊆ sᶜ ∪ G := by rw [← he'];exact focus_scope _ _ _
  have := h.caps.ruling h.formula.cycle.cycle h.length (show finrank F₃ L = 1 by omega) hs
  have := Set.ncard_union_le sᶜ G;have := h.seven;omega

end FyDyad

namespace FyThin

abbrev miss (b : I → M F₃) (s : Set I) (v : V F₃) : Family F₃ :=
  quiet b s ⊓ (evalColumn v).ker

theorem column_kernel (h : FyThin a b c s P p q t G v) (hy : Y ∈ miss b s v) :
    F₃ ∙ p ⊔ F₃ ∙ v ≤ Y.mulVecLin.ker :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr (show p ∈ Y.mulVecLin.ker from h.kills hy.1))
    ((span_singleton_le_iff_mem _ _).mpr (show v ∈ Y.mulVecLin.ker from hy.2))

theorem low_rank (h : FyThin a b c s P p q t G v) (hy : Y ∈ miss b s v) : Y.rank ≤ 1 := by
  have he := finrank_mono (h.column_kernel hy)
  rw [h.axes.dim] at he
  have ht : Y.rank + finrank F₃ (Y.mulVecLin.ker : Lines F₃) = 3 := by
    rw [← cPart_dim]; exact Y.mulVecLin.finrank_range_add_finrank_ker.trans dimV
  have hv : 2 ≤ finrank F₃ (Y.mulVecLin.ker : Lines F₃) := he;omega

theorem full_kernel (h : FyThin a b c s P p q t G v) (hy : Y ∈ miss b s v) (hy0 : Y ≠ 0) :
    F₃ ∙ p ⊔ F₃ ∙ v = Y.mulVecLin.ker := by
  refine Submodule.eq_of_le_of_finrank_le (h.column_kernel hy) ?_
  have ht : Y.rank + finrank F₃ (Y.mulVecLin.ker : Lines F₃) = 3 := by
    rw [← cPart_dim]; exact Y.mulVecLin.finrank_range_add_finrank_ker.trans dimV
  rw [h.axes.dim];have := rank_nonzero hy0;have ht' : finrank F₃ (Y.mulVecLin.ker : Lines F₃) ≤ 2 := by omega
  exact ht'

theorem combined (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (hd : Disjoint G F) (hg : G.ncard = 5)
    (hy : Y ∈ miss b s v) (hy' : Y ∈ miss b s v') : Y = 0 := by
  by_contra hn
  have hh : F₃ ∙ p ⊔ F₃ ∙ v = F₃ ∙ p ⊔ F₃ ∙ v' :=
    (h.full_kernel hy hn).trans (H.full_kernel hy' hn).symm
  exact h.port.join_broad H.port hd hg h.axes.dim h.cols (by rw [hh];exact H.cols)

theorem disjoint (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (hd : Disjoint G F) (hg : G.ncard = 5) :
    miss b s v ⊓ miss b s v' = ⊥ :=
  eq_bot_iff.mpr (fun _ hy => h.combined H hd hg hy.1 hy.2)

theorem total (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (hd : Disjoint G F) (hg : G.ncard = 5) :
    finrank F₃ (miss b s v ⊔ miss b s v' : Family F₃) +
      (finrank F₃ (atValue b s v) + finrank F₃ (atValue b s v')) =
      2 * finrank F₃ (quiet b s) := by
  have hh := finrank_sup_add_finrank_inf_eq (miss b s v) (miss b s v')
  rw [h.disjoint H hd hg,finrank_bot] at hh
  have := dim_map (evalColumn v) (quiet b s)
  have := dim_map (evalColumn v') (quiet b s)
  unfold miss atValue at *;omega

theorem pair_cost (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (hd : Disjoint G F) (hg : G.ncard = 5) :
    finrank F₃ (quiet b s) ≤ finrank F₃ (atValue b s v) + finrank F₃ (atValue b s v') := by
  have := h.total H hd hg
  have := finrank_mono (show miss b s v ⊔ miss b s v' ≤ quiet b s from sup_le inf_le_left inf_le_left)
  omega

theorem neighbor (h : FyThin a b c s P p q t G v) (H : FyPort a b c s P F)
    (hd : Disjoint G F) (hg : G.ncard = 5) (hf : F.ncard = 3) :
    ∃ v', FyThin a b c s P p q t F v' := by
  refine h.thin H ?_ ?_
  · intro hn
    have := width_union b sᶜ F
    rw [H.full_width hn] at this
    have := h.bounds;have := H.figures;omega
  by_contra! hsmall
  let L : Lines F₃ := leftDirs (focus c s F)
  have he : focus c s F ≤ byCols L := left_min.mp le_rfl
  have hp := (dy_cols_iff h.q0).mp (he (h.in_focus F))
  have hl := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hp)
    (by rw [finrank_span_singleton h.p0];exact Nat.le_of_lt_succ hsmall)
  exact h.port.join_broad H hd hg h.axes.dim h.cols
    (left_min.mp (le_trans hl.ge le_sup_left))

theorem shared (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (hd : Disjoint G F) (hg : G.ncard = 5) :
    miss b s v ≤ byCols (atValue b s v') := by
  intro Y hy
  by_cases hy0 : Y = 0
  · rw [hy0];exact zero_mem _
  have hn : Y *ᵥ v' ≠ 0 := fun hno => hy0 (h.combined H hd hg hy ⟨hy.1,hno⟩)
  have hu : F₃ ∙ (Y *ᵥ v') ≤ cPart Y := (span_singleton_le_iff_mem _ _).mpr ⟨v',rfl⟩
  have hh := Submodule.eq_of_le_of_finrank_le hu (by
    rw [cPart_dim,finrank_span_singleton hn];exact h.low_rank hy)
  exact cPart_le.mp (hh.ge.trans ((span_singleton_le_iff_mem _ _).mpr ⟨Y,hy.1,rfl⟩))

theorem thin_count (h : FyThin a b c s P p q t G v) (H : FyThin a b c s P p q t F v')
    (T : FyThin a b c s P p q t E z')
    (hg : G.ncard = 5) (hf : F.ncard = 5)
    (hgf : Disjoint G F) (hge : Disjoint G E) (hfe : Disjoint F E) :
    finrank F₃ (quiet b s) = 3 := by
  have hb := h.bounds
  by_contra hn
  have hcnt := h.total H hgf hg
  have hh := h.pair_cost T hge hg
  have := h.two;have := H.two;have := T.two
  have hu := Submodule.eq_of_le_of_finrank_le
    (show miss b s v ⊔ miss b s v' ≤ quiet b s from sup_le inf_le_left inf_le_left)
    (by omega)
  let A := atValue b s z'
  let B := normal (F₃ ∙ p)
  have ha : finrank F₃ A = 2 := by unfold A;omega
  have hb' : finrank F₃ B = 2 := plane_normal (finrank_span_singleton h.p0)
  have hx : quiet b s ≤ rectangle A B := by
    refine le_inf (hu.ge.trans (sup_le (h.shared T hge hg) (H.shared T hfe hf))) ?_
    exact perp_hull_le_rows (h.true_b.trans (hull_mono b h.confines))
  have hv := Submodule.eq_of_le_of_finrank_le hx (by rw [rect_dim ha,hb'];omega)
  have ht := h.caps.square16 h.min h.formula.cycle h.length ha hb' rfl
  rw [← hv] at ht
  have hy : active b (quiet b s) ⊆ s := by
    simpa only [compl_compl] using (perp_scope b sᶜ)
  have := Set.ncard_mono hy;have := h.fifteen;omega

end FyThin

theorem FyDyad.six (h : FyDyad a b c s P p q t) : width b sᶜ = 6 := by
  obtain ⟨w,d,i,j,k,hp⟩ := h.toFiveRay.pattern h.fifteen
  by_contra hn
  have hb : finrank F₃ (quiet b s) ≠ 3 := by
    have := dim_perp_hull b sᶜ;unfold quiet;omega
  have aux {G : Set I} (H : FyPort a b c s P G) (hg : G.ncard = 5) :
      ∃ v, FyThin a b c s P p q t G v := by
    refine h.narrow H hg (fun hf => ?_)
    have := width_union b sᶜ G
    rw [H.full_width hf] at this
    have := h.bounds;have := H.figures;omega
  obtain ⟨_,hG⟩ := aux (hp.port hp.left) hp.five_left
  obtain ⟨_,hF⟩ := aux (hp.port hp.right) hp.five_right
  obtain ⟨_,hT⟩ := hG.neighbor (hp.port hp.center) (distinct_cells hp.center_left)
    hp.five_left hp.triple
  exact hb (hG.thin_count hF hT hp.five_left hp.five_right (distinct_cells hp.right_left)
    (distinct_cells hp.center_left) (distinct_cells hp.center_right))

namespace FyDyad

theorem dimension (h : FyDyad a b c s P p q t) : finrank F₃ (quiet b s) = 3 := by
  have := dim_perp_hull b sᶜ;have := h.six;unfold quiet;omega

theorem five (h : FyDyad a b c s P p q t) : t.ncard = 5 := h.bounds.2.2 h.six

theorem edge (h : FyDyad a b c s P p q t) : FyEdge a b c s P p q t :=
  ⟨h.toFyAnchor,h.five⟩

theorem extra (h : FyDyad a b c s P p q t) : (sᶜ \ t).ncard = 2 := by
  rw [Set.ncard_sdiff h.confines,h.seven,h.five]

theorem fresh (h : FyDyad a b c s P p q t) (hi : i ∉ t) : a i ∉ hull a t := by
  intro hn
  have he : hull a (insert i t) ≤ hull a t := hull_le.mpr
    (fun j hj => hj.elim (fun h => h ▸ hn) (fun h => mem_hull _ h))
  have hh := h.caps.side h.formula h.length (finrank_span_singleton h.q0)
    (h.true_a.trans (hull_mono _ (Set.subset_insert i t)))
  have ht := hh.1 (by rw [Set.ncard_insert_of_notMem hi,h.five])
  have := ht.trans ((finrank_mono he).trans h.edge.widths.1.le);omega

omit [Fintype I] in
theorem split_reads (b : I → M F₃) (t u : Set I) (he : width b (t ∪ u) = width b t + width b u)
    (Y : M F₃) :
    ∃ Z ∈ perp (hull b u), ∀ i ∈ t, trace (b i * Z) = trace (b i * Y) := by
  have hh : (⊤ : Family F₃).map (words b t) ≤ (perp (hull b u)).map (words b t) := by
    refine (Submodule.eq_of_le_of_finrank_le (map_mono le_top) ?_).ge
    change readWidth b ⊤ t ≤ readWidth b (perp (hull b u)) t
    rw [read_top]
    have hv := read_width_union b u t
    rw [Set.union_comm,he] at hv;omega
  obtain ⟨Z,hz,he⟩ := hh (show words b t Y ∈ (⊤ : Family F₃).map (words b t) from ⟨Y,mem_top,rfl⟩)
  exact ⟨Z,hz,fun k hk => congrFun he ⟨k,hk⟩⟩

theorem extras (h : FyDyad a b c s P p q t) :
    width b (sᶜ \ t) = 2 ∧ width b (t ∪ (sᶜ \ t)) = width b t + width b (sᶜ \ t) := by
  have hh := width_union b t (sᶜ \ t)
  rw [Set.union_sdiff_cancel h.confines,h.six,h.edge.widths.2] at hh ⊢
  have := width_le b (sᶜ \ t);have := h.extra;omega

theorem extra_free (h : FyDyad a b c s P p q t) (hi : i ∈ sᶜ \ t) :
    ∃ Y : M F₃, i ∈ seen b Y ∧ sᶜ ∩ seen b Y ⊆ {i} := by
  have hh : b i ∉ hull b (sᶜ \ {i}) := by
    intro hn
    have hu : hull b sᶜ ≤ hull b (sᶜ \ {i}) := by
      refine hull_le.mpr fun k hk => ?_
      by_cases hki : k = i
      · rwa [hki]
      exact mem_hull _ ⟨hk,hki⟩
    have ht := width_drop b (show t ⊆ sᶜ \ {i} from fun k hk =>
      ⟨h.confines hk,fun he => hi.2 ((show k = i from he) ▸ hk)⟩)
    have hv : 6 ≤ width b (sᶜ \ {i}) := h.six.ge.trans (finrank_mono hu)
    rw [Set.ncard_sdiff_singleton_of_mem hi.1,h.seven,h.five,h.edge.widths.2] at ht
    omega
  obtain ⟨Y,hY,hy⟩ := separator hh
  exact ⟨Y,hy,fun _ hk => by_contra fun hn => hk.2 (mem_perp_hull.mp hY _ ⟨hk.1,hn⟩)⟩

end FyDyad

/-- Choose a second physical column and a generator of its values at the five. -/
structure FyOrient (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (r x z : V F₃) : Prop extends FyDyad a b c s P p q t where
  row_two : r ∈ normal P
  qx : q ⬝ᵥ x = 0
  rx : r ⬝ᵥ x = 1
  z0 : z ≠ 0
  line_z : (hull a t).map (evalColumn x) = F₃ ∙ z

namespace FyOrient

omit [Fintype I] in
theorem ray_kills (hy : Y ∈ byRows (F₃ ∙ q)) (hx : q ⬝ᵥ x = 0) : Y *ᵥ x = 0 := by
  have hh : byRows (F₃ ∙ q) ≤ (evalColumn x).ker := by
    refine rows_ray.mpr (fun p => ?_)
    change dy p q *ᵥ x = 0
    rw [dy_project,hx,zero_smul]
  exact hh hy

omit [Fintype I] in
theorem ray_shape (hd : finrank F₃ Q = 2) (hq : q ∈ Q) (hr : r ∈ Q)
    (hqr : Apart F₃ q r) (hq' : q ⬝ᵥ x = 0) (hr' : r ⬝ᵥ x = 1)
    (hy : Y ∈ byRows Q) (hx : Y *ᵥ x = 0) : Y ∈ byRows (F₃ ∙ q) := by
  refine mem_rows.mpr fun i => ?_
  obtain ⟨d,e,he⟩ := hqr.expand hd hq hr (mem_rows.mp hy i)
  have hh : Y i ⬝ᵥ x = 0 := congrFun hx i
  rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,hq',hr',smul_zero,
    smul_eq_mul,mul_one,zero_add] at hh
  rw [he,hh,zero_smul,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem axes (h : FyOrient a b c s P p q t r x z) : Apart F₃ q r := by
  refine ⟨h.q0,fun hr => ?_⟩
  obtain ⟨e,he⟩ := mem_span_singleton.mp hr
  have hx := h.rx
  rw [← he,smul_dotProduct,h.qx,smul_zero] at hx
  exact zero_ne_one hx

theorem on_ray (h : FyOrient a b c s P p q t r x z) (hy : Y ∈ byRows (normal P)) :
    Y *ᵥ x = 0 ↔ Y ∈ byRows (F₃ ∙ q) :=
  ⟨ray_shape (plane_normal h.line) h.row h.row_two h.axes h.qx h.rx hy,
   fun he => ray_kills he h.qx⟩

theorem extra_seen (h : FyOrient a b c s P p q t r x z) (hi : i ∈ sᶜ \ t) :
    a i *ᵥ x ≠ 0 :=
  fun hz => h.fresh hi.2 (h.true_a ((h.on_ray (h.physical (mem_hull _ hi.1))).mp hz))

theorem second (h : FyOrient a b c s P p q t r x z) (ha : Y ∈ hull a t) :
    Y *ᵥ x ∈ F₃ ∙ z := h.line_z.le ⟨Y,ha,rfl⟩

end FyOrient

theorem FyDyad.orient (h : FyDyad a b c s P p q t) :
    ∃ r x z, FyOrient a b c s P p q t r x z := by
  obtain ⟨r,hr,hqr⟩ := pair_inside (plane_normal h.line).ge h.row h.q0
  obtain ⟨x,hr',hq'⟩ := hqr.symm.dual_first
  have he : hull a t ⊓ (evalColumn x).ker = byRows (F₃ ∙ q) := by
    refine le_antisymm ?_ (le_inf h.true_a (fun _ hy => FyOrient.ray_kills hy hq'))
    intro Y hy
    exact FyOrient.ray_shape (plane_normal h.line) h.row hr hqr hq' hr'
      (h.physical (hull_mono _ h.confines hy.1)) hy.2
  have hh := dim_map (evalColumn x) (hull a t)
  rw [he,rows_dim,finrank_span_singleton h.q0] at hh
  have hl : finrank F₃ ((hull a t).map (evalColumn x)) = 1 := by
    have := h.edge.widths.1
    unfold width at this;omega
  obtain ⟨z,hz,hz'⟩ := line_shape hl
  exact ⟨_,_,_,h,hr,hq',hr',hz,hz'⟩

namespace FyOrient

theorem from_five (h : FyOrient a b c s P p q t r x z) (hz : Z ∈ focus c s G)
    (hy : Y ∈ perp (hull b ((sᶜ \ t) ∪ G))) : Y *ᵥ Z *ᵥ x ∈ F₃ ∙ z := by
  rw [mulVec_mulVec]
  refine h.second (h.formula.cycle.cycle.pair_image (fun k hk => ?_))
  by_contra hn
  have hh := focus_scope c s G (seen_active c hz hk.2)
  exact hk.1 (mem_perp_hull.mp hy _ (hh.elim (fun h => Or.inl ⟨h,hn⟩) Or.inr))

omit [Fintype I] in
theorem detect (hu : ∀ Y ∈ perp (hull b u), Y *ᵥ p ∈ F₃ ∙ z) :
    (normal (F₃ ∙ z)).map (fan p) ≤ hull b u := by
  rintro _ ⟨w,hw,rfl⟩
  by_contra hn
  obtain ⟨Y,hy,hy'⟩ := separator hn
  apply hy'
  change trace (dy p w * Y) = 0
  rw [trace_mul_comm,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact normal_mem.mp hw _ (hu _ hy)

omit [Fintype I] in
theorem fan_count (hp : p ≠ 0) (L : Lines F₃) :
    finrank F₃ (L.map (fan p)) = finrank F₃ L := by
  have he : L ⊓ (fan p).ker = ⊥ :=
    eq_bot_iff.mpr (fun x hx => by_contra fun hn => dy_ne hp hn hx.2)
  have := dim_map (fan p) L
  rwa [he,finrank_bot,add_zero] at this

theorem independent (h : FyOrient a b c s P p q t r x z) (hu : width b (t ∪ u) ≥ width b u + 3) :
    ∃ Y ∈ perp (hull b u), Y *ᵥ p ∉ F₃ ∙ z := by
  by_contra! hno
  have hl : (normal (F₃ ∙ z)).map (fan p) ≤ hull b t ⊓ hull b u := by
    refine le_inf ?_ (detect hno)
    rintro _ ⟨y,_,rfl⟩
    exact h.true_b (dy_cols (mem_span_singleton_self p) y)
  have he := finrank_mono hl
  rw [fan_count h.p0,plane_normal (finrank_span_singleton h.z0)] at he
  have hh := finrank_sup_add_finrank_inf_eq (hull b t) (hull b u)
  rw [← hull_union_eq] at hh
  have := h.edge.widths.2;unfold width at *;omega

theorem free (h : FyOrient a b c s P p q t r x z) (H : FyPort a b c s P G)
    (hk : 2 ≤ readWidth b (quiet b s) G) :
    ∃ Y ∈ perp (hull b ((sᶜ \ t) ∪ G)), Y *ᵥ p ∉ F₃ ∙ z := by
  refine h.independent ?_
  rw [← Set.union_assoc,Set.union_sdiff_cancel h.confines]
  have := h.reading (G := G)
  have := h.six;have := h.extras.1;have := H.figures
  have := width_union b (sᶜ \ t) G;omega

theorem no_second (h : FyOrient a b c s P p q t r x z) (H : FyPort a b c s P G)
    (hk : 2 ≤ readWidth b (quiet b s) G) (hz : Z ∈ focus c s G)
    (hx : Z *ᵥ x ∈ F₃ ∙ p) : Z *ᵥ x = 0 := by
  obtain ⟨Y,hY,hy⟩ := h.free H hk
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hx
  have hu := h.from_five hz hY
  rw [← hd,mulVec_smul] at hu
  by_cases hd' : d = 0
  · rw [← hd,hd',zero_smul]
  exact (hy (by simpa only [inv_smul_smul₀ hd'] using smul_mem _ d⁻¹ hu)).elim

omit [Fintype I] in
theorem write_row (hZ : Z ∈ byRows (F₃ ∙ q)) : ∃ v, dy v q = Z := by
  have he : byRows (F₃ ∙ q) ≤ (rowFan q).range := rows_ray.mpr fun x => ⟨x,rowFan_apply q x⟩
  obtain ⟨v,hv⟩ := he hZ
  exact ⟨v,(rowFan_apply _ _).symm.trans hv⟩

omit [Fintype I] in
theorem both_rays (hq : q ≠ 0) (hZ : Z ∈ byRows (F₃ ∙ q)) (hp : Z ∈ byCols (F₃ ∙ p)) :
    Z ∈ F₃ ∙ (dy p q) := by
  obtain ⟨v,rfl⟩ := write_row hZ
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp ((dy_cols_iff hq).mp hp)
  exact mem_span_singleton.mpr ⟨d,by rw [← rowFan_apply,← rowFan_apply,map_smul]⟩

theorem clean_first (h : FyOrient a b c s P p q t r x z) (H : FyPort a b c s P G)
    (hk : 2 ≤ readWidth b (quiet b s) G) (hz : Z ∈ focus c s G)
    (hc : Z ∈ byCols (F₃ ∙ p)) : Z ∈ F₃ ∙ (dy p q) := by
  have hh : Z *ᵥ x ∈ F₃ ∙ p := cPart_le.mpr hc ⟨x,rfl⟩
  exact both_rays h.q0 ((h.on_ray (H.right hz)).mp (h.no_second H hk hz hh)) hc

theorem second_form (h : FyOrient a b c s P p q t r x z)
    (H : FyThin a b c s P p q t G v)
    (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) (hk : 2 ≤ readWidth b (quiet b s) G)
    (hg : G.ncard = 5) : (focus c s G).map (High.rowEval m) = normal P := by
  have he : focus c s G ⊓ (High.rowEval m).ker ≤ F₃ ∙ dy p q := by
    intro W hw
    refine h.clean_first H.port hk hw.1 (cPart_le.mp fun y hy => ?_)
    obtain ⟨u,hu⟩ := hy
    obtain ⟨d,e,he⟩ := H.axes.expand H.axes.dim (Submodule.mem_sup_left (mem_span_singleton_self p))
      (Submodule.mem_sup_right (mem_span_singleton_self v)) (cPart_le.mpr (H.cols hw.1) ⟨u,hu⟩)
    have hm : m ⬝ᵥ y = 0 := by
      rw [← hu,mulVecLin_apply,dotProduct_mulVec,show m ᵥ* W = 0 from hw.2,zero_dotProduct]
    rw [he,dotProduct_comm,add_dotProduct,smul_dotProduct,smul_dotProduct,hp,hv,
      smul_zero,zero_add,smul_eq_mul,mul_one] at hm
    rw [he,hm,zero_smul,add_zero]
    exact smul_mem _ _ (mem_span_singleton_self _)
  have hh := finrank_mono he
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)] at hh
  have := dim_map (High.rowEval m) (focus c s G)
  have := H.port.structure_dim
  exact Submodule.eq_of_le_of_finrank_le (H.port.image_le m) (by rw [H.port.plane];omega)

end FyOrient

namespace FyThin

omit [Fintype I] in
theorem zero_part (ha : Apart F₃ p v) (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1)
    (hy : y ∈ F₃ ∙ p ⊔ F₃ ∙ v) (hm : m ⬝ᵥ y = 0) : y ∈ F₃ ∙ p := by
  obtain ⟨d,e,he⟩ := ha.expand ha.dim (Submodule.mem_sup_left (mem_span_singleton_self p))
    (Submodule.mem_sup_right (mem_span_singleton_self v)) hy
  rw [he,dotProduct_comm,add_dotProduct,smul_dotProduct,smul_dotProduct,hp,hv,
    smul_zero,zero_add,smul_eq_mul,mul_one] at hm
  rw [he,hm,zero_smul,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem shift (h : FyThin a b c s P p q t G v) (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1)
    (hw : v' ∈ F₃ ∙ p ⊔ F₃ ∙ v) (hm : m ⬝ᵥ v' = 1) :
    FyThin a b c s P p q t G v' ∧ atValue b s v' = atValue b s v := by
  have ha : Apart F₃ p v' := by
    refine ⟨h.p0,fun h => ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp h
    rw [dotProduct_comm,smul_dotProduct,hp,smul_zero] at hm;exact zero_ne_one hm
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (zero_part h.axes hp hv
    (sub_mem hw (Submodule.mem_sup_right (mem_span_singleton_self v)))
    (by rw [dotProduct_sub,hm,dotProduct_comm m v,hv,sub_self]))
  have he (Y) (hy : Y ∈ quiet b s) : Y *ᵥ v' = Y *ᵥ v := by
    rw [← sub_eq_zero,← mulVec_sub,← hd,mulVec_smul,h.kills hy,smul_zero]
  refine ⟨⟨h.toFyDyad,h.port,ha,h.plane.trans (ha.basis h.axes.dim
    (Submodule.mem_sup_left (mem_span_singleton_self p)) hw).symm⟩,le_antisymm ?_ ?_⟩
  · rintro _ ⟨Y,hy,rfl⟩
    exact ⟨Y,hy,(he Y hy).symm⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact ⟨Y,hy,he Y hy⟩

end FyThin

namespace FyOrient

theorem choose_vector (h : FyOrient a b c s P p q t r x z) (H : FyThin a b c s P p q t G v)
    (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) (hk : 2 ≤ readWidth b (quiet b s) G) :
    ∃ w ∈ F₃ ∙ p ⊔ F₃ ∙ v, m ⬝ᵥ w = 1 ∧
      ∀ Z ∈ focus c s G, Z *ᵥ x = ((m ᵥ* Z) ⬝ᵥ x) • w := by
  have hh (Z) (hZ : Z ∈ focus c s G) (hz : m ⬝ᵥ Z *ᵥ x = 0) : Z *ᵥ x = 0 :=
    h.no_second H.port hk hZ (FyThin.zero_part H.axes hp hv (cPart_le.mpr (H.cols hZ) ⟨x,rfl⟩) hz)
  by_cases hn : ∀ Z ∈ focus c s G, m ⬝ᵥ Z *ᵥ x = 0
  · refine ⟨v,Submodule.mem_sup_right (mem_span_singleton_self v),
      (dotProduct_comm _ _).trans hv,fun Z hZ => ?_⟩
    rw [← dotProduct_mulVec,hn _ hZ,zero_smul,hh _ hZ (hn _ hZ)]
  push Not at hn
  obtain ⟨A,hA,h0⟩ := hn
  let B := (m ⬝ᵥ A *ᵥ x)⁻¹ • A
  have hB : B ∈ focus c s G := smul_mem _ _ hA
  have he : m ⬝ᵥ B *ᵥ x = 1 := by
    rw [show B = _ from rfl,smul_mulVec,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ h0]
  refine ⟨B *ᵥ x,cPart_le.mpr (H.cols hB) ⟨x,rfl⟩,he,fun Z hZ => ?_⟩
  rw [← dotProduct_mulVec,← sub_eq_zero,← smul_mulVec,← sub_mulVec]
  apply hh _ (sub_mem hZ (smul_mem _ _ hB))
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,he,smul_eq_mul,mul_one,sub_self]

theorem lifted (h : FyOrient a b c s P p q t r x z) (H : FyThin a b c s P p q t G v)
    (hp : p ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 1) (hk : 2 ≤ readWidth b (quiet b s) G) :
    ∃ w : V F₃, FyThin a b c s P p q t G w ∧ atValue b s w = atValue b s v ∧
      ∀ y ∈ (focus c s G).map (High.rowEval m), dy w y ∈ focus c s G := by
  obtain ⟨w,hw,hm,hw'⟩ := h.choose_vector H hp hv hk
  obtain ⟨H',he⟩ := H.shift hp hv hw hm
  refine ⟨w,H',he,?_⟩
  rintro _ ⟨Z,hZ,rfl⟩
  change dy w (m ᵥ* Z) ∈ _
  have hx : Z - dy w (m ᵥ* Z) ∈ byRows (F₃ ∙ q) := by
    apply (h.on_ray (sub_mem (H.port.right hZ)
      (dy_rows (H.port.image_le m ⟨Z,hZ,rfl⟩) w))).mp
    rw [sub_mulVec,hw' _ hZ,dy_project,sub_eq_zero];rfl
  have hc : Z - dy w (m ᵥ* Z) ∈ byCols (F₃ ∙ p) := by
    have hu := sub_mem (H.cols hZ) (dy_cols hw (m ᵥ* Z))
    have hr : m ᵥ* (Z - dy w (m ᵥ* Z)) = 0 := by
      rw [vecMul_sub,dy,vecMul_vecMulVec,hm,one_smul,sub_self]
    refine cPart_le.mp fun y hy => FyThin.zero_part H.axes hp hv (cPart_le.mpr hu hy) ?_
    obtain ⟨u,hu⟩ := hy
    rw [← hu,mulVecLin_apply,dotProduct_mulVec,hr,zero_dotProduct]
  have hu := (span_singleton_le_iff_mem _ _).mpr (h.in_focus G) (both_rays h.q0 hx hc)
  simpa only [sub_sub_cancel] using sub_mem hZ hu

end FyOrient

namespace FyDyad

theorem single (_h : FyDyad a b c s P p q t)
    (hi : i ∈ t) (hn : i ∉ circuit b t)
    (hu : width b (t ∪ u) = width b t + width b u) :
    ∃ Y ∈ perp (hull b u), i ∈ seen b Y ∧ t ∩ seen b Y ⊆ {i} := by
  obtain ⟨A,hA,ha⟩ := separator (show b i ∉ hull b (t \ {i}) from fun hk => hn ⟨hi,hk⟩)
  obtain ⟨Y,hY,hy⟩ := split_reads b t u hu A
  refine ⟨Y,hY,fun hh => ha ((hy i hi).symm.trans hh),fun j hj => by_contra fun hh => ?_⟩
  exact hj.2 ((hy j hj.1).trans (mem_perp_hull.mp hA j ⟨hj.1,hh⟩))

theorem pair (h : FyDyad a b c s P p q t) (hi : i ∈ circuit b t)
    (hj : j ∈ circuit b t) (hij : i ≠ j)
    (hu : width b (t ∪ u) = width b t + width b u) :
    ∃ Y ∈ perp (hull b u), i ∈ seen b Y ∧ j ∈ seen b Y ∧ t ∩ seen b Y ⊆ {i,j} := by
  obtain ⟨A,ha,hA⟩ := one_circuit (by rw [h.five,h.edge.widths.2]) hj hi.1 hij
  obtain ⟨Y,hY,hy⟩ := split_reads b t u hu A
  have hv : i ∈ seen b Y := fun hh => ha ((hy i hi.1).symm.trans hh)
  have he : t ∩ seen b Y ⊆ {i,j} := by
    intro k hk
    by_contra hn
    obtain ⟨hki,hkj⟩ := not_or.mp hn
    exact hk.2 ((hy k hk.1).trans (not_not.mp (hA k hk.1 hki hkj)))
  refine ⟨Y,hY,hv,?_,he⟩
  intro hyj
  have hh : Y ∈ perp (hull b (t \ {i})) := mem_perp_hull.mpr (fun k hk =>
    by_contra fun hn => hn (by rw [show k = j from (he ⟨hk.1,hn⟩).resolve_left hk.2];exact hyj))
  exact hv ((trace_mul_comm _ _).trans (mem_perp.mp hh _ hi.2))

end FyDyad

theorem Formula.localize (h : Formula a b c) (hs : seen a X ∩ seen b Y ⊆ insert i t) :
    X * Y - (trace (a i * X) * trace (b i * Y)) • c i ∈ hull c t := by
  rw [h.output,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  refine sum_mem (fun j hj => ?_)
  by_cases hn : j ∈ seen a X ∩ seen b Y
  · exact smul_mem _ _ (mem_hull c ((hs hn).resolve_left (mem_erase.mp hj).1))
  have hz : trace (a j * X) * trace (b j * Y) = 0 := by
    by_contra he
    exact hn (not_or.mp (mt mul_eq_zero.mpr he))
  rw [hz,zero_smul];exact zero_mem _

namespace FyOrient

theorem restricted (_h : FyOrient a b c s P p q t r x z) (hz : Z ∈ focus c s G)
    (hy : Y ∈ perp (hull b ((sᶜ \ t) ∪ G))) : seen b Y ∩ seen c Z ⊆ t ∩ seen b Y := by
  intro i hi
  refine ⟨?_,hi.1⟩
  by_contra hn
  have hh := focus_scope c s G (seen_active c hz hi.2)
  exact hi.1 (mem_perp_hull.mp hy _ (hh.elim (fun h => Or.inl ⟨h,hn⟩) Or.inr))

theorem pins_down (h : FyOrient a b c s P p q t r x z) (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j)
    (hz : Z ∈ focus c s G)
    (hy : Y ∈ perp (hull b ((sᶜ \ t) ∪ G))) (hsi : i ∈ seen b Y) (hz' : i ∈ seen c Z)
    (hs : t ∩ seen b Y ⊆ {i,j}) : Y * Z ≠ 0 := by
  intro h0
  have hh := FyPivots.resolve h.formula.cycle (show i ∈ seen b Y ∩ seen c Z from ⟨hsi,hz'⟩)
    h0 (t := {j}) ((h.restricted hz hy).trans hs)
  exact (h.edge.distinct_a hj hi hij.symm).2
    (hull_le.mpr (fun k hk => by rw [show k = j from hk];exact mem_span_singleton_self _) hh)

theorem lock (h : FyOrient a b c s P p q t r x z)
    (hv : ∀ y ∈ normal P, dy v y ∈ focus c s G)
    (hu : width b (t ∪ ((sᶜ \ t) ∪ G)) = width b t + width b ((sᶜ \ t) ∪ G))
    (hi : i ∈ t) (hy : y ∈ normal P) (hi' : i ∈ seen c (dy v y)) :
    i ∈ circuit b t := by
  by_contra hn
  obtain ⟨Y,hY,hyi,hs⟩ := h.single hi hn hu
  have ha (u : V F₃) (hu : u ∈ normal P) : dy (Y *ᵥ v) u ∈ F₃ ∙ (a i) := by
    have hh := h.formula.cycle.single_test ((h.restricted (hv u hu) hY).trans hs)
    rw [dy,mul_vecMulVec] at hh
    exact mem_span_singleton.mpr ⟨_,hh.symm⟩
  have hh := h.formula.cycle.single_test ((h.restricted (hv _ hy) hY).trans hs)
  rw [dy,mul_vecMulVec] at hh
  have hn : Y *ᵥ v ≠ 0 := by
    intro he
    have hh' : trace (b i * Y) * trace (c i * dy v y) ≠ 0 := mul_ne_zero hyi hi'
    apply smul_ne_zero hh' (h.formula.live22 h.length i)
    rw [dy,← hh,he];simp
  have hb : (normal P).map (fan (Y *ᵥ v)) ≤ F₃ ∙ a i := by
    rintro _ ⟨u,hu,rfl⟩
    exact ha _ hu
  have hc := finrank_mono hb
  rw [fan_count hn,plane_normal h.line,finrank_span_singleton (h.formula.live22 h.length i)] at hc
  omega

theorem blank (h : FyOrient a b c s P p q t r x z) (hv0 : v ≠ 0)
    (hy : y ∈ normal P) (hi : i ∈ seen c (dy v y)) :
    ∃ g ∈ normal P, g ≠ 0 ∧ i ∉ seen c (dy v g) := by
  let S := (normal P).map (fan v)
  have he : i ∈ active c S := ⟨_,⟨y,hy,rfl⟩,hi⟩
  have ht := dim_cut c S he
  have hd : finrank F₃ S = 2 := (fan_count hv0 _).trans (plane_normal h.line)
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := cut c S i) (by unfold cut;omega)
  obtain ⟨g,hg,rfl⟩ := hZ.1
  refine ⟨g,hg,?_,fun hn => hn hZ.2⟩
  intro hh
  exact hz (by rw [hh,map_zero])

theorem withdraw (h : FyOrient a b c s P p q t r x z) (hv0 : v ≠ 0)
    (hv : ∀ y ∈ normal P, dy v y ∈ focus c s G)
    (hu : width b (t ∪ ((sᶜ \ t) ∪ G)) = width b t + width b ((sᶜ \ t) ∪ G))
    (hi : i ∈ t) (hy : y ∈ normal P) : i ∉ seen c (dy v y) := by
  intro hi'
  have hc := h.lock hv hu hi hy hi'
  obtain ⟨g,hg,hg0,hg'⟩ := h.blank hv0 hy hi'
  have hh (j : I) (hj : j ∈ circuit b t \ {i}) : dy z g ∈ F₃ ∙ (a j) := by
    obtain ⟨Y,hY,hyi,_,hs⟩ := h.pair hc hj.1 (Ne.symm (show j ≠ i from hj.2)) hu
    have hu := h.pins_down hi hj.1.1 (Ne.symm hj.2) (hv _ hy) hY hyi hi' hs
    have hn : Y *ᵥ v ≠ 0 := by
      intro hno
      apply hu
      rw [dy,mul_vecMulVec,hno];simp
    have hl := h.from_five (hv _ h.row_two) hY
    rw [dy_project,h.rx,one_smul] at hl
    have he := h.formula.cycle.single_test (i := j) (X := Y) (Y := dy v g)
      (fun k hk => (hs (h.restricted (hv _ hg) hY hk)).resolve_left
        (fun h => hg' ((show k = i from h) ▸ hk.2)))
    have hh : dy (Y *ᵥ v) g ∈ F₃ ∙ a j := by
      rw [dy,mul_vecMulVec] at he
      exact mem_span_singleton.mpr ⟨_,he.symm⟩
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hl
    have hd' : d ≠ 0 := fun h => hn (by rw [← hd,h,zero_smul])
    rw [← hd,← rowFan_apply,map_smul] at hh
    rw [← rowFan_apply]
    simpa only [inv_smul_smul₀ hd'] using smul_mem _ d⁻¹ hh
  obtain ⟨j,hj,k,hk,hjk⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (circuit b t \ {i}).ncard by
      rw [Set.ncard_sdiff_singleton_of_mem hc];have := h.edge.count_circuit;omega)
  have hs : dy z g = 0 := by
    by_contra hn
    have he := Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr (hh k hk))
      (by rw [finrank_span_singleton (h.formula.live22 h.length k),finrank_span_singleton hn])
    exact (h.edge.distinct_a hj.1.1 hk.1.1 hjk).2
      ((span_singleton_le_iff_mem _ _).mpr (hh _ hj) (he.ge (mem_span_singleton_self _)))
  exact dy_ne h.z0 hg0 hs

end FyOrient

structure FyFold (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (r x z : V F₃) (G : Set I) (v : V F₃) : Prop
    extends FyOrient a b c s P p q t r x z where
  thin : FyThin a b c s P p q t G v
  five_on : G.ncard = 5
  two : finrank F₃ (atValue b s v) = 2
  lifted_all : ∀ y ∈ normal P, dy v y ∈ focus c s G

namespace FyFold

theorem make (H : FyThin a b c s P p q t G v) (hg : G.ncard = 5)
    (hk : 2 ≤ finrank F₃ (atValue b s v)) :
    ∃ r x z v', FyFold a b c s P p q t r x z G v' := by
  obtain ⟨r,x,z,h⟩ := H.orient
  obtain ⟨m,hv,hp⟩ := H.axes.symm.dual_first
  obtain ⟨v',h',he,hh⟩ := h.lifted H hp hv (hk.trans H.limit)
  rw [h.second_form H hp hv (hk.trans H.limit) hg] at hh
  exact ⟨r,x,z,v',h,h',hg,by rw [he];exact Nat.le_antisymm H.two hk,hh⟩

theorem port (h : FyFold a b c s P p q t r x z G v) : FyPort a b c s P G := h.thin.port

theorem long (h : FyFold a b c s P p q t r x z G v) :
    8 ≤ width b (sᶜ ∪ G) := by
  have hh := h.thin.limit;have hr := h.reading (G := G)
  have := h.two;have := h.six;omega

theorem wide (h : FyFold a b c s P p q t r x z G v) :
    rectangle (atValue b s v) (normal P) ≤ hull a G := by
  refine rect_le h.two (fun u hu y hy => ?_)
  obtain ⟨Y,hY,rfl⟩ := hu
  have hh := h.port.product hY (h.lifted_all _ hy)
  rw [dy,mul_vecMulVec] at hh
  exact hh

theorem plane (h : FyFold a b c s P p q t r x z G v) :
    hull a G ⊓ byRows (normal P) ≤ byCols (atValue b s v) := by
  have he : rectangle (atValue b s v) (normal P) ≤ hull a G ⊓ byRows (normal P) :=
    le_inf h.wide inf_le_right
  have hh : hull a G ⊓ byRows (normal P) < hull a G := by
    refine lt_of_le_not_ge inf_le_left (fun hn => ?_)
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by rw [h.five_on];decide)
    exact h.beyond (h.port.part hi) (hn (mem_hull _ hi)).2
  have hr := finrank_lt_finrank_of_lt hh
  have hv := width_le a G
  rw [h.five_on] at hv
  have hd := Submodule.eq_of_le_of_finrank_le he (by
    rw [rect_dim h.two,h.port.plane];unfold width at *;omega)
  exact hd.ge.trans inf_le_left

theorem alone (h : FyFold a b c s P p q t r x z G v)
    (hn : n ∈ normal (atValue b s v)) (hi : i ∈ sᶜ) (hY : sᶜ ∩ seen b Y ⊆ {i}) :
    n ⬝ᵥ Y *ᵥ v = 0 := by
  by_contra hn'
  have he : normal P ≤ F₃ ∙ (n ᵥ* a i) := by
    intro g hg
    have hh := h.port.row_pull hn h.plane hi hY (h.lifted_all _ hg)
    rw [dy,vecMul_vecMulVec,← dotProduct_mulVec] at hh
    simpa only [inv_smul_smul₀ hn'] using smul_mem _ (n ⬝ᵥ Y *ᵥ v)⁻¹ hh
  have hh := finrank_mono he
  rw [h.port.plane] at hh
  by_cases hv : n ᵥ* a i = 0
  · rw [hv,span_singleton_eq_bot.mpr rfl,finrank_bot] at hh;omega
  rw [finrank_span_singleton hv] at hh;omega

theorem bad_extra (h : FyFold a b c s P p q t r x z G v)
    (hn : n ∈ normal (atValue b s v)) (hi : i ∈ sᶜ \ t)
    (hc : i ∈ seen c (dy v q)) : n ᵥ* a i = 0 := by
  obtain ⟨Y,hy,hY⟩ := h.extra_free hi
  have he := h.formula.cycle.localize (X := Y) (Y := dy v q) (i := i) (t := G) (by
    intro k hk
    by_cases hks : k ∈ s
    · exact Or.inr (h.port.limits (h.lifted_all _ h.row) ⟨hks,hk.2⟩)
    exact Or.inl (hY ⟨hks,hk.1⟩))
  have hh := h.alone hn hi.1 hY
  have hr : Y * dy v q ∈ byRows (normal P) := by
    rw [dy,mul_vecMulVec];exact dy_rows h.row _
  have hu := FyPort.zero_on hn (h.plane ⟨he,sub_mem hr (smul_mem _ _ (h.physical (mem_hull _ hi.1)))⟩)
  rw [vecMul_sub,vecMul_smul,← vecMul_vecMul,dy,vecMul_vecMulVec,← dotProduct_mulVec,hh,
    zero_smul,zero_sub,neg_eq_zero,smul_eq_zero] at hu
  exact hu.resolve_left (mul_ne_zero hy hc)

theorem survives (h : FyFold a b c s P p q t r x z G v)
    (hn : n ∈ normal (atValue b s v)) (hn0 : n ≠ 0) :
    ∃ Y ∈ perp (hull b (sᶜ \ t)), n ⬝ᵥ Y *ᵥ v ≠ 0 := by
  by_contra! hno
  obtain ⟨Y,hy⟩ := FyPort.some_test hn0 (dy_ne h.thin.axes.ne h.q0)
  have he : width b (sᶜ \ t) = (sᶜ \ t).ncard := h.extras.1.trans h.extra.symm
  obtain ⟨i,hi,U,hu,hU⟩ := FyPort.isolate_one he hy (.refl _) (by
    intro X hx
    rw [dy,vecMul_vecMulVec,← dotProduct_mulVec,hno _ hx,zero_smul])
  obtain ⟨B,hB,hb⟩ := FyDyad.split_reads b (sᶜ \ t) t
    (by rw [Set.union_comm,h.extras.2,add_comm]) U
  have hv : sᶜ ∩ seen b B ⊆ {i} := by
    intro k hk
    have hk' : k ∈ sᶜ \ t := ⟨hk.1,fun ht => hk.2 (mem_perp_hull.mp hB _ ht)⟩
    exact hU ⟨hk',fun hz => hk.2 ((hb _ hk').trans hz)⟩
  have hf := hno (U - B) (mem_perp_hull.mpr (fun k hk =>
    by rw [Matrix.mul_sub,trace_sub,hb _ hk,sub_self]))
  rw [sub_mulVec,dotProduct_sub,h.alone hn hi.1 hv,sub_zero] at hf
  exact hu (by rw [dy,vecMul_vecMulVec,← dotProduct_mulVec,hf,zero_smul])

theorem nonzero_at (h : FyFold a b c s P p q t r x z G v)
    (hn : n ∈ normal (atValue b s v)) (hn0 : n ≠ 0) : n ⬝ᵥ z ≠ 0 := by
  obtain ⟨Y,hY,hy⟩ := h.survives hn hn0
  have he : Y * dy v r ∈ hull a (t ∪ G) := by
    refine h.formula.cycle.cycle.pair_image (fun k hk => ?_)
    by_cases hks : k ∈ s
    · exact Or.inr (h.port.limits (h.lifted_all _ h.row_two) ⟨hks,hk.2⟩)
    exact Or.inl (by_contra fun ht => hk.1 (mem_perp_hull.mp hY k ⟨hks,ht⟩))
  rw [hull_union_eq,dy,mul_vecMulVec] at he
  obtain ⟨A,hA,B,hB,hAB⟩ := Submodule.mem_sup.mp he
  have ha := h.physical (hull_mono _ h.confines hA)
  have hb : B ∈ byRows (normal P) := by
    have hu : A + B ∈ byRows (normal P) := by rw [hAB];exact dy_rows h.row_two _
    simpa only [add_sub_cancel_left] using sub_mem hu ha
  have hv := FyPort.zero_on hn (h.plane ⟨hB,hb⟩)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (h.second hA)
  intro h0
  apply hy
  have ht := congrArg (fun M : M F₃ => n ⬝ᵥ M *ᵥ x) hAB
  change n ⬝ᵥ (A+B) *ᵥ x = n ⬝ᵥ dy (Y *ᵥ v) r *ᵥ x at ht
  rw [add_mulVec,dotProduct_add,← hd,dotProduct_smul,h0,smul_zero,dotProduct_mulVec,hv,
    zero_dotProduct,dy_project,h.rx,one_smul,add_zero] at ht
  exact ht.symm

theorem physical_width (h : FyFold a b c s P p q t r x z G v) :
    7 ≤ width a (t ∪ G) := by
  obtain ⟨n,hn,hn0⟩ := nonzero_of_dim (A := normal (atValue b s v)) (normal_line h.two).ge
  let L : Family F₃ := hull a (t ∪ G) ⊓ byRows (normal P)
  have ht : hull a t ≤ L := le_inf (hull_mono _ Set.subset_union_left)
    (h.physical.trans' (hull_mono _ h.confines))
  have hg : rectangle (atValue b s v) (normal P) ≤ L := le_inf
    (h.wide.trans (hull_mono _ Set.subset_union_right)) inf_le_right
  have hh : atValue b s v < L.map (evalColumn x) := by
    refine lt_of_le_not_ge (fun y hy => ?_) (fun he => ?_)
    · refine ⟨dy y r,hg ⟨dy_cols hy _,dy_rows h.row_two _⟩,?_⟩
      change dy y r *ᵥ x = y
      rw [dy_project,h.rx,one_smul]
    have hu := map_mono (f := evalColumn x) ht
    rw [h.line_z] at hu
    exact h.nonzero_at hn hn0 (normal_mem.mp hn _ (he (hu (mem_span_singleton_self _))))
  have hz : byRows (F₃ ∙ q) ≤ L ⊓ (evalColumn x).ker :=
    le_inf (h.true_a.trans ht) (fun _ hy => FyOrient.ray_kills hy h.qx)
  have he : L < hull a (t ∪ G) := by
    refine lt_of_le_not_ge inf_le_left (fun hn => ?_)
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by rw [h.five_on];decide)
    exact h.beyond (h.port.part hi) (hn (mem_hull _ (Or.inr hi))).2
  have hf := finrank_mono hz
  rw [rows_dim,finrank_span_singleton h.q0] at hf
  have hu := finrank_lt_finrank_of_lt hh
  rw [h.two] at hu
  have := finrank_lt_finrank_of_lt he
  have := dim_map (evalColumn x) L;unfold width;omega

theorem inseparable (h : FyFold a b c s P p q t r x z G v) :
    width b (t ∪ ((sᶜ \ t) ∪ G)) ≠ width b t + width b ((sᶜ \ t) ∪ G) := by
  intro he
  obtain ⟨n,hn,hn0⟩ := nonzero_of_dim (A := normal (atValue b s v)) (normal_line h.two).ge
  obtain ⟨Y,hY,hy⟩ := h.survives hn hn0
  obtain ⟨X,hX,hx⟩ := FyDyad.split_reads b _ _ he Y
  have ha : X * dy v q = 0 := by
    refine h.formula.cycle.product_disjoint (Set.Subset.refl _) ?_
    intro k hk hk'
    have ht := (h.restricted (h.lifted_all _ h.row) hX (show k ∈ seen b X ∩ seen c (dy v q)
      from ⟨hk',hk⟩)).1
    exact h.withdraw h.thin.axes.ne h.lifted_all he ht h.row hk
  have hb : X *ᵥ v = 0 := by
    by_contra hn
    rw [dy,mul_vecMulVec] at ha
    exact dy_ne hn h.q0 ha
  have hh : Y - X ∈ quiet b s := by
    refine mem_perp_hull.mpr (fun k hk => ?_)
    rw [Matrix.mul_sub,trace_sub]
    by_cases hkt : k ∈ t
    · rw [hx _ hkt,sub_self]
    rw [mem_perp_hull.mp hY _ ⟨hk,hkt⟩,mem_perp_hull.mp hX _ (Or.inl ⟨hk,hkt⟩),sub_self]
  have hu : (Y - X) *ᵥ v ∈ atValue b s v := ⟨_,hh,rfl⟩
  rw [sub_mulVec,hb,sub_zero] at hu
  exact hy (normal_mem.mp hn _ hu)

theorem split (h : FyFold a b c s P p q t r x z G v) :
    width b ((sᶜ \ t) ∪ G) = width b (sᶜ \ t) + width b G := by
  have hh := h.inseparable
  have ht := width_union b t ((sᶜ \ t) ∪ G)
  rw [← Set.union_assoc,Set.union_sdiff_cancel h.confines] at hh ht
  have := h.port.figures;have := h.five_on
  have := width_union b (sᶜ \ t) G
  have := h.edge.widths.2;have := h.long;have := h.extras.1;omega

theorem avoids (h : FyFold a b c s P p q t r x z G v) (hi : i ∈ sᶜ \ t) :
    i ∉ seen c (dy v q) := by
  intro hci
  obtain ⟨n,hn,hn0⟩ := nonzero_of_dim (A := normal (atValue b s v)) (normal_line h.two).ge
  obtain ⟨X,hxi,hX⟩ := h.extra_free hi
  obtain ⟨Y,hY,hy⟩ := FyDyad.split_reads b _ _ h.split X
  have hyi : i ∈ seen b Y := fun he => hxi ((hy _ hi).symm.trans he)
  have he : Y * dy v q - (trace (b i * Y) * trace (c i * dy v q)) • a i ∈ hull a t := by
    refine h.formula.cycle.localize (fun k hk => ?_)
    by_cases hks : k ∈ s
    · exact (hk.1 (mem_perp_hull.mp hY k (h.port.limits (h.lifted_all _ h.row) ⟨hks,hk.2⟩))).elim
    by_cases hkt : k ∈ t
    · exact Or.inr hkt
    exact Or.inl (hX ⟨hks,fun hh => hk.1 ((hy k ⟨hks,hkt⟩).trans hh)⟩)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (h.second he)
  rw [sub_mulVec,smul_mulVec,← mulVec_mulVec,dy_project,h.qx,zero_smul,mulVec_zero,zero_sub] at hd
  have hf := h.bad_extra hn hi hci
  have hg := congrArg (fun w : V F₃ => n ⬝ᵥ w) hd
  simp only [dotProduct_smul,dotProduct_neg,dotProduct_mulVec,hf,zero_dotProduct,mul_zero,
    neg_zero,smul_eq_mul] at hg
  rw [((mul_eq_zero.mp hg).resolve_right (h.nonzero_at hn hn0)),zero_smul,eq_comm,neg_eq_zero] at hd
  exact smul_ne_zero (mul_ne_zero hyi hci) (h.extra_seen hi) hd

end FyFold

theorem AtCaps.same_row (h : AtCaps I) (hf : Formula a b c)
    (hp : finrank F₃ Q = 1) (hx : X ∈ byRows Q) (hy : Y ∈ byRows Q)
    (hxy : Apart F₃ X Y) (hs : seen a X ∪ seen a Y ⊆ t) :
    10 ≤ t.ncard ∧ (t.ncard = 10 → width b t = 6) := by
  let L : Family F₃ := F₃ ∙ X ⊔ F₃ ∙ Y
  have hh : L ≤ byRows Q := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have he := h.pencil hf.flip hp (show turn L ≤ byCols Q by rw [← turn_rows];exact flip_subset hh)
    (by rw [turn_dim];exact hxy.dim.ge) (flip_active a L)
  have ht : active a L ⊆ t := (active_join _ _ _).trans (by rwa [active_ray,active_ray])
  have := Set.ncard_mono ht
  refine ⟨he.1.trans this,fun hm => ?_⟩
  have hw := (he.2.1 (by omega)).1
  rwa [flip_width,Set.eq_of_subset_of_ncard_le ht (hm.le.trans he.1)] at hw

omit [Fintype I] in
theorem FyDyad.aligned (hp : Apart F₃ p v) (hq : q ≠ 0) : Apart F₃ (dy p q) (dy v q) := by
  refine ⟨dy_ne hp.1 hq,fun hv => ?_⟩
  have hu : F₃ ∙ dy p q ≤ byCols (F₃ ∙ p) :=
    (span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self p) _)
  exact hp.2 ((dy_cols_iff hq).mp (hu hv))

theorem FyFold.impossible (h : FyFold a b c s P p q t r x z G v) : False := by
  have hh := h.caps.same_row h.formula.cycle.cycle (finrank_span_singleton h.q0)
    (dy_rows (mem_span_singleton_self q) _) (dy_rows (mem_span_singleton_self q) _)
    (FyDyad.aligned h.thin.axes h.q0) (t := t ∪ G) (by
      rw [h.word]
      refine Set.union_subset Set.subset_union_left (fun k hk => ?_)
      by_cases hkt : k ∈ t
      · exact Or.inl hkt
      have ht := focus_scope c s G (seen_active c (h.lifted_all _ h.row) hk)
      exact Or.inr (ht.resolve_left (fun he => h.avoids ⟨he,hkt⟩ hk)))
  have ht := Set.ncard_union_le t G
  have := h.five;have := h.five_on;have := h.physical_width;omega

theorem FyThin.one (h : FyThin a b c s P p q t G v) (hg : G.ncard = 5) :
    finrank F₃ (atValue b s v) ≤ 1 := by
  by_contra! hsmall
  obtain ⟨_,_,_,_,hh⟩ := FyFold.make h hg hsmall
  exact hh.impossible

theorem FyDyad.has_full (h : FyDyad a b c s P p q t)
    (H : FyPort a b c s P F) (H' : FyPort a b c s P G) (hd : Disjoint F G)
    (hf : F.ncard = 5) (hg : G.ncard = 5) :
    finrank F₃ (leftDirs (focus c s F)) = 3 ∨ finrank F₃ (leftDirs (focus c s G)) = 3 := by
  by_contra! hno
  obtain ⟨_,hF⟩ := h.narrow H hf hno.1
  obtain ⟨_,hG⟩ := h.narrow H' hg hno.2
  have := hF.pair_cost hG hd hf;have := hF.one hf;have := hG.one hg
  have := h.dimension;omega

/-- The product summands on D separately lie along the true right direction. -/
def FySight (a b c : I → M F₃) (D : Set I) (Z : M F₃) (y : V F₃) : Prop :=
  ∀ Y : M F₃,
    ∑ i ∈ D.toFinset, (trace (b i * Y) * trace (c i * Z)) • a i ∈ byRows (F₃ ∙ y)

namespace FySight

theorem summed (h : Formula a b c) (hs : seen b Y ∩ seen c Z ⊆ D) :
    Y * Z = ∑ i ∈ D.toFinset, (trace (b i * Y) * trace (c i * Z)) • a i := by
  rw [h.cycle.output]
  symm
  refine sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  have hz : trace (b i * Y) * trace (c i * Z) = 0 := by
    by_contra hn
    exact hi (Set.mem_toFinset.mpr (hs (not_or.mp (mt mul_eq_zero.mpr hn))))
  rw [hz,zero_smul]

theorem of_full (h : Formula a b c) (hz : Z ∈ byRows (F₃ ∙ y)) (hc : seen c Z ⊆ D ∪ G)
    (he : width b (D ∪ G) = width b D + width b G) : FySight a b c D Z y := by
  intro Y
  obtain ⟨X,hX,hx⟩ := FyDyad.split_reads b D G he Y
  have hh : seen b X ∩ seen c Z ⊆ D := fun _ hi =>
    (hc hi.2).resolve_right (fun hg => hi.1 (mem_perp_hull.mp hX _ hg))
  have hr : X * Z ∈ byRows (F₃ ∙ y) := by
    refine rPart_le.mp fun v hv => ?_
    obtain ⟨p,rfl⟩ := hv
    exact rPart_le.mpr hz ⟨p ᵥ* X,vecMul_vecMul p X Z⟩
  rw [summed h hh] at hr
  convert hr using 1
  exact sum_congr rfl fun i hi => by rw [hx i (Set.mem_toFinset.mp hi)]

theorem of_private (H : FyPort a b c s P G) (hz : Z ∈ focus c s G)
    (hy : Z ∈ byRows (F₃ ∙ y))
    (hk : hull a G ⊓ byRows (normal P) ≤ byRows (F₃ ∙ y)) : FySight a b c sᶜ Z y := by
  intro Y
  let f := fun i => (trace (b i * Y) * trace (c i * Z)) • a i
  have hh : Y * Z ∈ byRows (F₃ ∙ y) := by
    refine rPart_le.mp fun v hv => ?_
    obtain ⟨p,rfl⟩ := hv
    exact rPart_le.mpr hy ⟨p ᵥ* Y,vecMul_vecMul p Y Z⟩
  have hr : Y * Z ∈ byRows (normal P) := by
    refine rPart_le.mp fun v hv => ?_
    obtain ⟨p,rfl⟩ := hv
    exact rPart_le.mpr (H.right hz) ⟨p ᵥ* Y,vecMul_vecMul p Y Z⟩
  have he : Y * Z - ∑ i ∈ sᶜ.toFinset, f i ∈ byRows (F₃ ∙ y) := by
    refine hk ⟨?_,sub_mem hr (sum_mem fun i hi =>
      smul_mem _ _ (H.physical (mem_hull _ (Set.mem_toFinset.mp hi))))⟩
    rw [H.formula.cycle.output]
    change ∑ i, f i - ∑ i ∈ sᶜ.toFinset, f i ∈ _
    rw [← sum_sdiff (Finset.subset_univ sᶜ.toFinset),add_sub_cancel_right]
    refine sum_mem fun i hi => ?_
    by_cases hci : i ∈ seen c Z
    · have hsi : i ∈ s := by_contra (fun hn => (mem_sdiff.mp hi).2 (Set.mem_toFinset.mpr hn))
      exact smul_mem _ _ (mem_hull _ (H.limits hz ⟨hsi,hci⟩))
    unfold f
    rw [show trace (c i * Z) = 0 from not_not.mp hci,mul_zero,zero_smul]
    exact zero_mem _
  have ht := sub_mem hh he
  rw [sub_sub_cancel] at ht
  convert ht using 2
  congr 1; exact Subsingleton.elim _ _

theorem single (h : FySight a b c D Z y) (hi : i ∈ D)
    (hy : i ∈ seen b Y) (hz : i ∈ seen c Z) (hs : D ∩ seen b Y ⊆ {i}) :
    a i ∈ byRows (F₃ ∙ y) := by
  have hh := h Y
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)] at hh
  · exact (Submodule.smul_mem_iff _ (mul_ne_zero hy hz)).mp hh
  intro j hj hji
  have hb : trace (b j * Y) = 0 := by_contra (fun hn => hji (hs ⟨Set.mem_toFinset.mp hj,hn⟩))
  rw [hb,zero_mul,zero_smul]

theorem pair (h : FySight a b c D Z y) (hi : i ∈ D) (hj : j ∈ D)
    (hij : i ≠ j) (hs : D ∩ seen b Y ⊆ {i,j}) :
    (trace (b i * Y) * trace (c i * Z)) • a i +
      (trace (b j * Y) * trace (c j * Z)) • a j ∈ byRows (F₃ ∙ y) := by
  have hh := h Y
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr hi),sum_eq_single_of_mem j
    (mem_erase.mpr ⟨hij.symm,Set.mem_toFinset.mpr hj⟩)] at hh
  · exact hh
  intro k hk hkj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have hb : trace (b k * Y) = 0 := by_contra
    (fun hn => hkj ((hs ⟨Set.mem_toFinset.mp hk,hn⟩).resolve_left hki))
  rw [hb,zero_mul,zero_smul]

theorem isolated (h : Formula a b c) (hz : seen c Z ⊆ D) (hy : Z ∈ byRows (F₃ ∙ y)) :
    FySight a b c D Z y := by
  intro Y
  rw [← summed h (show seen b Y ∩ seen c Z ⊆ D from fun _ hi => hz hi.2)]
  refine rPart_le.mp fun v hv => ?_
  obtain ⟨p,rfl⟩ := hv
  exact rPart_le.mpr hy ⟨p ᵥ* Y,vecMul_vecMul p Y Z⟩

end FySight

namespace FyOrient

section

open FyDyad

theorem isolated (h : FyOrient a b c s P p q t r x z) :
    FySight a b c sᶜ (dy p q) q :=
  .isolated h.formula (h.word.le.trans h.confines) (dy_rows (mem_span_singleton_self _) _)

theorem projecting (h : FyOrient a b c s P p q t r x z) (hc : FySight a b c sᶜ Z y)
    (hi : i ∈ sᶜ) (hz : i ∈ seen c Z) (ha : a i ∉ byRows (F₃ ∙ y)) :
    i ∈ circuit b t ∧ circuit b t ⊆ seen c Z := by
  have ht : i ∈ t := by
    by_contra hn
    obtain ⟨Y,hy,hs⟩ := h.extra_free ⟨hi,hn⟩
    exact ha (hc.single hi hy hz hs)
  have he : i ∈ circuit b t := by
    by_contra hn
    obtain ⟨Y,hY,hy,hs⟩ := h.single ht hn h.extras.2
    exact ha (hc.single hi hy hz (fun _ hk => hs
      ⟨by_contra (fun he => hk.2 (mem_perp_hull.mp hY _ ⟨hk.1,he⟩)),hk.2⟩))
  refine ⟨he, fun j hj => ?_⟩
  by_cases hij : i = j
  · rwa [← hij]
  obtain ⟨Y,hY,hy,_,hs⟩ := h.pair he hj hij h.extras.2
  have hh := hc.pair hi (h.confines hj.1) hij (Y := Y) (fun _ hk => hs
    ⟨by_contra (fun he => hk.2 (mem_perp_hull.mp hY _ ⟨hk.1,he⟩)),hk.2⟩)
  intro hn
  rw [hn,mul_zero,zero_smul,add_zero] at hh
  exact ha ((Submodule.smul_mem_iff _ (mul_ne_zero hy hz)).mp hh)

omit [Fintype I] in
theorem duplicate (f : I → F₃) (hD : 3 ≤ D.ncard) (hn : ∀ i ∈ D, f i ≠ 0) :
    ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ f i = f j := by
  have ht : ∀ a b c : F₃, a ≠ 0 → b ≠ 0 → c ≠ 0 → a = b ∨ a = c ∨ b = c := by decide
  obtain ⟨U,hu,hN⟩ := Set.exists_subset_card_eq hD
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Set.ncard_eq_three.mp hN
  have hi : i ∈ D := hu (by simp)
  have hj : j ∈ D := hu (by simp)
  have hk : k ∈ D := hu (by simp)
  rcases ht _ _ _ (hn _ hi) (hn _ hj) (hn _ hk) with he|he|he
  · exact ⟨i,hi,j,hj,hij,he⟩
  · exact ⟨i,hi,k,hk,hik,he⟩
  · exact ⟨j,hj,k,hk,hjk,he⟩

omit [Fintype I] in
theorem ratio (f g : I → F₃) (hD : 3 ≤ D.ncard) (hf : ∀ i ∈ D, f i ≠ 0)
    (hg : ∀ i ∈ D, g i ≠ 0) :
    ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ ∃ e : F₃, e ≠ 0 ∧ e * f i = g i ∧ e * f j = g j := by
  obtain ⟨i,hi,j,hj,hij,he⟩ := duplicate (fun i => g i / f i) hD
    (fun i hi => div_ne_zero (hg i hi) (hf i hi))
  exact ⟨i,hi,j,hj,hij,_,div_ne_zero (hg i hi) (hf i hi),div_mul_cancel₀ _ (hf i hi),
    by rw [he,div_mul_cancel₀ _ (hf j hj)]⟩

theorem selected (h : FyOrient a b c s P p q t r x z) (hc : FySight a b c sᶜ Z y)
    (hy : Apart F₃ q y) (hi : i ∈ sᶜ ∩ seen c Z) :
    a i ∈ byRows (F₃ ∙ y) := by
  by_contra hn
  have he := (h.projecting hc hi.1 hi.2 hn).2
  obtain ⟨j,hj,k,hk,hjk,d,hd,hj',hk'⟩ :=
    ratio (fun l => trace (c l * dy p q)) (fun l => trace (c l * Z))
      h.edge.count_circuit (fun _ hl => h.word.ge hl.1) (fun _ hl => he hl)
  obtain ⟨Y,hY,hyj,_,hs⟩ := h.pair hj hk hjk h.extras.2
  have ht : sᶜ ∩ seen b Y ⊆ {j,k} := fun _ hl => hs
    ⟨by_contra (fun he => hl.2 (mem_perp_hull.mp hY _ ⟨hl.1,he⟩)),hl.2⟩
  have hv := h.isolated.pair (h.confines hj.1) (h.confines hk.1) hjk ht
  have hw := hc.pair (h.confines hj.1) (h.confines hk.1) hjk ht
  rw [← hj',← hk',mul_left_comm _ d,mul_left_comm (trace (b k * Y)) d,
    ← smul_smul d,← smul_smul d,← smul_add,Submodule.smul_mem_iff _ hd] at hw
  have hh : trace (b j * Y) * trace (c j * dy p q) = 0 := by
    refine ((h.edge.distinct_a hj.1 hk.1 hjk).cancel _ (trace (b k * Y) * trace (c k * dy p q)) ?_).1
    ext l m
    exact congrFun (hy.both (mem_rows.mp hv l) (mem_rows.mp hw l)) m
  exact mul_ne_zero hyj (h.word.ge hj.1) hh

theorem primary (h : FyOrient a b c s P p q t r x z) (hc : FySight a b c sᶜ Z q) :
    sᶜ ∩ seen c Z ⊆ t := by
  intro i hi
  by_contra hn
  exact hn (h.projecting hc hi.1 hi.2 (fun hh => h.extra_seen ⟨hi.1,hn⟩
    (ray_kills hh h.qx))).1.1

theorem few_along (h : FyOrient a b c s P p q t r x z) (hy : Apart F₃ q y)
    (hi : i ∈ t) (ha : a i ∈ byRows (F₃ ∙ y)) :
    a i ∈ F₃ ∙ dy z y := by
  have hx : y ⬝ᵥ x ≠ 0 := by
    intro hn
    obtain ⟨u,v,he⟩ := h.axes.expand (plane_normal h.line) h.row h.row_two
      (show y ∈ normal P from by
        by_contra hy
        have hh := h.physical (mem_hull _ (h.confines hi))
        obtain ⟨w,hw⟩ := write_row ha
        rw [← hw] at hh
        have h0 : w ≠ 0 := fun he => h.formula.live22 h.length i
          (by rw [← hw,he];simp [dy])
        exact hy ((dy_rows_iff h0).mp hh))
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,h.qx,h.rx,smul_zero,
      smul_eq_mul,mul_one,zero_add] at hn
    exact hy.2 (by rw [he,hn,zero_smul,add_zero];exact smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨w,hw⟩ := write_row ha
  have hu := h.second (mem_hull _ hi)
  rw [← hw,dy_project,Submodule.smul_mem_iff _ hx] at hu
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hu
  refine mem_span_singleton.mpr ⟨d,?_⟩
  rw [← hw]
  ext l m; simp [dy]

end

theorem sparse (h : FyOrient a b c s P p q t r x z) (hy : Apart F₃ q y)
    (ht : ∀ i ∈ t ∩ D, a i ∈ byRows (F₃ ∙ y)) : (t ∩ D).ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr fun i hi j hj => by_contra fun hn => ?_
  have he := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.few_along hy hi.1 (ht _ hi)))
    ((span_singleton_le_iff_mem _ _).mpr (h.few_along hy hj.1 (ht _ hj))))
  rw [(h.edge.distinct_a hi.1 hj.1 hn).dim] at he
  rw [finrank_span_singleton (dy_ne h.z0 hy.ne)] at he;omega

theorem few (h : FyOrient a b c s P p q t r x z) (hc : FySight a b c sᶜ Z y)
    (hy : Apart F₃ q y) : (t ∩ seen c Z).ncard ≤ 1 :=
  h.sparse hy (fun _ hi => h.selected hc hy ⟨h.confines hi.1,hi.2⟩)

end FyOrient

end

variable {v y' v' z' m n f g u' : V F₃} {W : M F₃}

structure FyMajor (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (r x z : V F₃) (G : Set I) : Prop
    extends FyOrient a b c s P p q t r x z where
  port : FyPort a b c s P G
  full : finrank F₃ (leftDirs (focus c s G)) = 3

structure FyPick (c : I → M F₃) (s G : Set I) (Z : M F₃) : Prop where
  inside : Z ∈ focus c s G
  hits : (s ∩ seen c Z).Nonempty
  rank : Z.rank = 1

namespace FyPick

omit [Fintype I] in
theorem ray (h : FyPick c s G Z) :
    ∃ y : V F₃, y ≠ 0 ∧ rPart Z = F₃ ∙ y :=
  line_shape ((rPart_dim Z).trans h.rank)

omit [Fintype I] in
theorem nz (h : FyPick c s G Z) : Z ≠ 0 := by
  intro hn
  have hh := h.rank
  rw [hn,rank_zero] at hh
  exact zero_ne_one hh

end FyPick

namespace FyMajor

theorem wide (h : FyMajor a b c s P p q t r x z G) : width b (sᶜ ∪ G) = 9 :=
  h.port.full_width h.full

theorem figures (h : FyMajor a b c s P p q t r x z G) :
    G.ncard = 5 ∧ finrank F₃ (focus c s G) = 3 ∧ width b G = 3 := by
  have := h.port.structure_dim
  have := width_union b sᶜ G;have := h.six;have := h.wide;omega

theorem readings (h : FyMajor a b c s P p q t r x z G) :
    2 ≤ readWidth b (quiet b s) G := by
  have := h.reading (G := G);have := h.six;have := h.wide;omega

theorem split (h : FyMajor a b c s P p q t r x z G) :
    width b (sᶜ ∪ G) = width b sᶜ + width b G := by
  rw [h.wide,h.six,h.figures.2.2]

theorem sight (h : FyMajor a b c s P p q t r x z G) (hz : Z ∈ focus c s G)
    (hy : Z ∈ byRows (F₃ ∙ y)) : FySight a b c sᶜ Z y :=
  .of_full h.formula hy ((seen_active c hz).trans (focus_scope _ _ _)) h.split

theorem primary_line (h : FyMajor a b c s P p q t r x z G) :
    perp (hull c s) = F₃ ∙ dy p q := by
  have hh : dy p q ∈ perp (hull c s) := mem_perp_hull.mpr
    (fun _ hi => by_contra (fun hn => h.confines (h.word.le hn) hi))
  refine (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hh) ?_).symm
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)]
  have := dim_perp_hull c s;have := h.port.eight;omega

theorem hits (h : FyMajor a b c s P p q t r x z G) (hz : Apart F₃ (dy p q) Z) :
    (s ∩ seen c Z).Nonempty := by
  by_contra hn
  refine hz.2 ?_
  rw [← h.primary_line]
  exact mem_perp_hull.mpr (fun k hk => by_contra fun hd => hn ⟨k,hk,hd⟩)

theorem cut (h : FyMajor a b c s P p q t r x z G) (hi : i ∉ t) :
    ∃ Z ∈ focus c s G, (s ∩ seen c Z).Nonempty ∧ i ∉ seen c Z := by
  let U := (s \ G) ∪ {i}
  have hh : dy p q ∈ perp (hull c U) := mem_perp_hull.mpr (fun j hj => hj.elim
    (fun hk => mem_perp_hull.mp (h.in_focus G) j hk)
    (fun hji => by_contra fun hn => hi ((show j = i from hji) ▸ h.word.le hn)))
  have he : 2 ≤ finrank F₃ (perp (hull c U)) := by
    have := width_union c (s \ G) {i}
    have := width_le c {i};have := Set.ncard_singleton i
    have := dim_perp_hull c ((s \ G) ∪ {i})
    have := h.figures;have := h.port.figures;unfold U;omega
  obtain ⟨Z,hZ,hz⟩ := pair_inside he hh (dy_ne h.p0 h.q0)
  exact ⟨Z,perp_anti (hull_mono c Set.subset_union_left) hZ,h.hits hz,
    fun hn => hn (mem_perp_hull.mp hZ _ (Or.inr rfl))⟩

section

open FyOrient

omit [Fintype I] in
theorem ker_two (hy : Y ≠ 0) : finrank F₃ (Y.mulVecLin.ker : Lines F₃) ≤ 2 := by
  have ht : Y.rank + finrank F₃ (Y.mulVecLin.ker : Lines F₃) = 3 := by
    rw [← cPart_dim]; exact Y.mulVecLin.finrank_range_add_finrank_ker.trans dimV
  have := rank_nonzero hy;omega

omit [Fintype I] in
theorem in_ker (hyz : Y * Z = 0) : Z ∈ byCols (Y.mulVecLin.ker : Lines F₃) := by
  refine cPart_le.mp fun _ hy => ?_
  obtain ⟨v,rfl⟩ := hy
  change Y *ᵥ Z *ᵥ v = 0
  rw [mulVec_mulVec,hyz,zero_mulVec]

theorem reduce (h : FyMajor a b c s P p q t r x z G)
    (hz : Z ∈ focus c s G) (hy : Y ≠ 0) (hyz : Y * Z = 0) (hyp : Y *ᵥ p = 0) :
    ∃ W ∈ focus c s G, Z - W ∈ F₃ ∙ dy p q ∧ W.rank ≤ 1 := by
  by_cases hx : Z *ᵥ x ∈ F₃ ∙ p
  · have hh := finrank_mono (rPart_le.mpr ((h.on_ray (h.port.right hz)).mp
      (h.no_second h.port h.readings hz hx)))
    rw [rPart_dim,finrank_span_singleton h.q0] at hh
    exact ⟨_,hz,by rw [sub_self];exact zero_mem _,hh⟩
  let v := Z *ᵥ x
  have hv : Apart F₃ p v := ⟨h.p0,hx⟩
  obtain ⟨m,hm,hp⟩ := hv.symm.dual_first
  have hh : F₃ ∙ p ⊔ F₃ ∙ v = Y.mulVecLin.ker := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le ((span_singleton_le_iff_mem _ _).mpr hyp)
        ((span_singleton_le_iff_mem _ _).mpr
          (cPart_le.mpr (in_ker hyz) ⟨x,rfl⟩))) (by rw [hv.dim];exact ker_two hy)
  have hc : Z ∈ byCols (F₃ ∙ p ⊔ F₃ ∙ v) := by rw [hh];exact in_ker hyz
  let W := dy v (m ᵥ* Z)
  have hr : Z - W ∈ byRows (F₃ ∙ q) := by
    refine (h.on_ray (sub_mem (h.port.right hz)
      (dy_rows (h.port.image_le m ⟨Z,hz,rfl⟩) v))).mp ?_
    change (Z - dy v (m ᵥ* Z)) *ᵥ x = 0
    rw [sub_mulVec,dy_project,← dotProduct_mulVec,dotProduct_comm,hm,one_smul,sub_self]
  have hl : Z - W ∈ byCols (F₃ ∙ p) := by
    have hu := sub_mem hc (dy_cols (Submodule.mem_sup_right (mem_span_singleton_self v)) (m ᵥ* Z))
    have ht : m ᵥ* (Z - W) = 0 := by
      unfold W
      rw [vecMul_sub,dy,vecMul_vecMulVec,dotProduct_comm m v,hm,one_smul,sub_self]
    refine cPart_le.mp fun u h => FyThin.zero_part hv hp hm (cPart_le.mpr hu h) ?_
    obtain ⟨w,rfl⟩ := h
    rw [mulVecLin_apply,dotProduct_mulVec,ht,zero_dotProduct]
  have he := both_rays h.q0 hr hl
  have hs := (span_singleton_le_iff_mem _ _).mpr (h.in_focus G) he
  refine ⟨W,by simpa only [sub_sub_cancel] using sub_mem hz hs,he,?_⟩
  have ht := finrank_mono (cPart_le.mpr (dy_cols (mem_span_singleton_self v) (m ᵥ* Z)))
  rw [cPart_dim,finrank_span_singleton hv.ne] at ht
  exact ht

theorem tune (h : FyMajor a b c s P p q t r x z G) (hz : Z ∈ focus c s G)
    (hi : (s ∩ seen c Z).Nonempty) (hy : Y ≠ 0) (hyz : Y * Z = 0) (hyp : Y *ᵥ p = 0) :
    ∃ W, FyPick c s G W ∧ ∀ i ∉ t, i ∈ seen c Z ↔ i ∈ seen c W := by
  obtain ⟨W,hw,he,hr⟩ := h.reduce hz hy hyz hyp
  have hh (i) (hi : i ∉ t) : i ∈ seen c Z ↔ i ∈ seen c W := by
    have hu : i ∉ seen c (Z - W) :=
      fun hn => hi (h.word.le ((active_ray c _).le (seen_active _ he hn)))
    have ht : trace (c i * (Z - W)) = 0 := not_not.mp hu
    rw [mul_sub,trace_sub,sub_eq_zero] at ht
    unfold seen;simp only [Set.mem_ofPred,ht]
  obtain ⟨i,hi,hi'⟩ := hi
  have hk := (hh i (fun hn => h.confines hn hi)).mp hi'
  have hw0 : W ≠ 0 := fun h => hk (by rw [h,mul_zero,trace_zero])
  exact ⟨W,⟨hw,⟨i,hi,hk⟩,le_antisymm hr (rank_nonzero hw0)⟩,hh⟩

end

theorem shorten (h : FyMajor a b c s P p q t r x z G) (hz : Z ∈ focus c s G)
    (hw : W ∈ focus c s G) (hi : i ∈ s ∩ seen c Z) (hi' : i ∉ seen c W)
    (hs : 3 ≤ (s ∩ seen c Z ∩ seen c W).ncard) :
    ∃ d : F₃, d ≠ 0 ∧ (s ∩ seen c (Z - d • W)).ncard = 3 := by
  obtain ⟨j,hj,k,hk,hjk,d,hd,hj',hk'⟩ :=
    FyOrient.ratio (fun l => trace (c l * W)) (fun l => trace (c l * Z))
      hs (fun _ hl => hl.2) (fun _ hl => hl.1.2)
  have hz' := sub_mem hz (smul_mem _ d hw)
  have hhi : i ∈ s ∩ seen c (Z - d • W) := by
    refine ⟨hi.1,fun hn => hi.2 ?_⟩
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
      show trace (c i * W) = 0 from not_not.mp hi',smul_zero,sub_zero] at hn
    exact hn
  have ht := (h.port.all_widths hz' hhi).1
  have he : s ∩ seen c (Z - d • W) ⊆ G \ {j,k} := by
    refine fun l hl => ⟨h.port.limits hz' hl,fun hn => hl.2 ?_⟩
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero]
    rcases (show l = j ∨ l = k from hn) with rfl|rfl
    · exact hj'.symm
    exact hk'.symm
  have hh : ({j,k} : Set I) ⊆ G := by
    rintro l (rfl|rfl)
    · exact h.port.limits hz hj.1
    exact h.port.limits hz hk.1
  have hu := Set.ncard_mono he
  rw [Set.ncard_sdiff hh,Set.ncard_pair hjk,h.figures.1] at hu
  exact ⟨d,hd,by omega⟩

theorem three (h : FyMajor a b c s P p q t r x z G) :
    ∃ Z ∈ focus c s G, (s ∩ seen c Z).ncard = 3 := by
  obtain ⟨Z,hz,ha⟩ := pair_inside (by rw [h.figures.2.1];decide) (h.in_focus G) (dy_ne h.p0 h.q0)
  obtain ⟨i,hi⟩ := h.hits ha
  obtain ⟨W,hw,⟨k,hk⟩,hi'⟩ := h.cut (show i ∉ t from fun hn => h.confines hn hi.1)
  have hv := (h.port.all_widths hz hi).1
  have hu := (h.port.all_widths hw hk).1
  by_cases hn : (s ∩ seen c Z).ncard = 3
  · exact ⟨_,hz,hn⟩
  by_cases hm : (s ∩ seen c W).ncard = 3
  · exact ⟨_,hw,hm⟩
  have he := Set.ncard_inter_add_ncard_union (s ∩ seen c Z) (s ∩ seen c W)
  rw [show (s ∩ seen c Z) ∩ (s ∩ seen c W) = s ∩ seen c Z ∩ seen c W by grind] at he
  have ht := Set.ncard_mono (Set.union_subset (h.port.limits hz) (h.port.limits hw))
  rw [h.figures.1] at ht
  obtain ⟨d,_,hd⟩ := h.shorten hz hw hi hi' (by omega)
  exact ⟨_,sub_mem hz (smul_mem _ d hw),hd⟩

theorem kills_three (h : FyMajor a b c s P p q t r x z G) (hz : Z ∈ focus c s G)
    (ht : (s ∩ seen c Z).ncard = 3) : ∃ Y ∈ quiet b s, Y ≠ 0 ∧ Y * Z = 0 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ seen c Z).ncard ≠ 0 by omega)
  have he := h.port.all_widths hz hi
  have hh := width_union b sᶜ (s ∩ seen c Z)
  rw [h.six] at hh
  obtain ⟨Y,hy,hy'⟩ := nonzero_of_dim (A := perp (hull b (sᶜ ∪ s ∩ seen c Z)))
    (by have := dim_perp_hull b (sᶜ ∪ s ∩ seen c Z);omega)
  refine ⟨Y,perp_anti (hull_mono b Set.subset_union_left) hy,hy',?_⟩
  refine h.formula.cycle.product_disjoint (s := (seen c Z)ᶜ) ?_ (by rw [compl_compl])
  intro k hk hk'
  exact hk (mem_perp_hull.mp hy _ (by by_cases ha : k ∈ s;exact Or.inr ⟨ha,hk'⟩;exact Or.inl ha))

theorem first (h : FyMajor a b c s P p q t r x z G) :
    ∃ Z, FyPick c s G Z ∧ (s ∩ seen c Z).ncard = 3 := by
  obtain ⟨Z,hz,ht⟩ := h.three
  obtain ⟨Y,hy,hy',he⟩ := h.kills_three hz ht
  obtain ⟨W,hw,hh⟩ := h.tune hz (Set.nonempty_of_ncard_ne_zero (by omega)) hy' he (h.kills hy)
  refine ⟨W,hw,?_⟩
  have hu : s ∩ seen c W = s ∩ seen c Z := by
    ext i
    by_cases hi : i ∈ s
    · exact and_congr_right (fun _ => (hh _ (fun hn => h.confines hn hi)).symm)
    simp [hi]
  rwa [hu]

theorem second_pick (h : FyMajor a b c s P p q t r x z G) (he : e ∈ sᶜ \ t) :
    ∃ Z, FyPick c s G Z ∧ e ∉ seen c Z := by
  obtain ⟨Z,hz,hi,he'⟩ := h.cut he.2
  obtain ⟨A,ha,hs⟩ := h.extra_free he
  obtain ⟨Y,hy,hv⟩ := FyDyad.split_reads b sᶜ G h.split A
  have hy0 : Y ≠ 0 := fun hh => ha (by rw [← hv e he.1,hh,mul_zero,trace_zero])
  have ht (i) (hi : i ∈ sᶜ) (hb : i ∈ seen b Y) : i = e :=
    hs ⟨hi,fun hn => hb ((hv i hi).trans hn)⟩
  have hk : Y *ᵥ p = 0 := by
    have hh := h.formula.cycle.product_disjoint (Y := dy p q) (X := Y) (s := tᶜ)
      (fun i hi hn => he.2 ((ht i (h.confines hn) hi) ▸ hn)) (by rw [h.word,compl_compl])
    rw [dy,mul_vecMulVec] at hh
    exact by_contra (fun hn => dy_ne hn h.q0 hh)
  have hez : Y * Z = 0 := by
    refine h.formula.cycle.product_disjoint (s := (seen c Z)ᶜ) ?_ (by rw [compl_compl])
    intro i hb hc
    by_cases hn : i ∈ s
    · exact hb (mem_perp_hull.mp hy _ (h.port.limits hz ⟨hn,hc⟩))
    exact he' ((ht i hn hb) ▸ hc)
  obtain ⟨W,hw,hh⟩ := h.tune hz hi hy0 hez hk
  exact ⟨W,hw,fun hn => he' ((hh _ he.2).mpr hn)⟩

end FyMajor

structure FyMark (a c : I → M F₃) (s t G : Set I) (Z : M F₃) : Prop
    extends FyPick c s G Z where
  off : ∀ i ∈ sᶜ ∩ seen c Z, a i ∈ byRows (rPart Z)
  few : (t ∩ seen c Z).ncard ≤ 1

namespace FyPick

omit [Fintype I] in
theorem apart (hx : X ≠ 0) (hy : i ∈ seen c Y) (hz : i ∉ seen c X) :
    Apart F₃ X Y :=
  ⟨hx,fun he => hz ((active_ray c _).le (seen_active _ he hy))⟩

omit [Fintype I] in
theorem spans (hz : FyPick c s G Z) (hi : seen c X ⊆ sᶜ) (hx : X ≠ 0) :
    Apart F₃ X Z := by
  obtain ⟨i,hi'⟩ := hz.hits
  exact apart hx hi'.2 (fun hn => hi hn hi'.1)

theorem weight (c : I → M F₃) (Z : M F₃) (s : Set I) :
    wt c Z = (s ∩ seen c Z).ncard + (sᶜ ∩ seen c Z).ncard := by
  have he := Set.ncard_union_eq (show Disjoint (s ∩ seen c Z) (sᶜ ∩ seen c Z) from
    Set.disjoint_left.mpr (fun _ hi hj => hj.1 hi.1))
  rwa [show s ∩ seen c Z ∪ sᶜ ∩ seen c Z = seen c Z by grind] at he

end FyPick

namespace FyOrient

theorem mark (h : FyOrient a b c s P p q t r x z) (hz : FyPick c s G Z)
    (ht : (s ∩ seen c Z).ncard ≤ 4)
    (hs : ∀ y, Z ∈ byRows (F₃ ∙ y) → FySight a b c sᶜ Z y) : FyMark a c s t G Z := by
  obtain ⟨y,hy,he⟩ := hz.ray
  have hv : Apart F₃ q y := by
    refine ⟨h.q0,fun hn => ?_⟩
    have hu := rPart_le.mp (he.le.trans ((span_singleton_le_iff_mem _ _).mpr hn))
    have hh := h.primary (hs _ hu)
    have ht' := hz.spans (h.word.le.trans h.confines) (dy_ne h.p0 h.q0)
    have hw := (h.caps.same_row h.formula.cycle.cycle (finrank_span_singleton h.q0)
      (dy_rows (mem_span_singleton_self _) _) hu ht' (t := t ∪ s ∩ seen c Z) (by
        rw [h.word];grind)).1
    have := Set.ncard_union_le t (s ∩ seen c Z);have := h.five;omega
  have hc := hs _ (rPart_le.mp he.le)
  exact ⟨hz,fun _ hi => by rw [he];exact h.selected hc hv hi,h.few hc hv⟩

theorem common_price (h : FyOrient a b c s P p q t r x z) (hz : FyMark a c s t G Z)
    (hw : FyMark a c s t F W) (ht : Apart F₃ Z W)
    (he : e ∈ sᶜ ∩ seen c Z) (he' : e ∈ seen c W) :
    10 ≤ (seen c Z ∪ seen c W).ncard := by
  have aux {W : M F₃} {F : Set I} (hh : FyMark a c s t F W) (hu : e ∈ seen c W) :
      rPart (a e) = rPart W := by
    refine Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (hh.off _ ⟨he.1,hu⟩)) ?_
    rw [rPart_dim,rPart_dim,hh.rank];exact rank_nonzero (h.formula.live22 h.length _)
  have heq : rPart W = rPart Z := (aux hw he').symm.trans (aux hz he.2)
  exact (h.caps.same_row h.formula.cycle.cycle ((rPart_dim _).trans hz.rank)
    (rPart_le.mp le_rfl) (rPart_le.mp heq.le) ht Set.Subset.rfl).1

theorem joined (h : FyOrient a b c s P p q t r x z)
    (ht : Apart F₃ Z W) :
    9 ≤ (seen c Z ∪ seen c W).ncard := by
  have hu := ht.seen_union ht.dim (Submodule.mem_sup_left (mem_span_singleton_self _))
    (Submodule.mem_sup_right (mem_span_singleton_self _)) c
  exact h.caps.heavy_nine h.formula.cycle.cycle h.length ht.dim hu.ge
    (fun Y _ hy => (h.min.any_five h.formula.cycle.cycle hy).1)

end FyOrient

namespace FyMark

theorem extra_bound (hz : FyMark a c s t G Z) :
    (sᶜ ∩ seen c Z).ncard ≤ 1 + ((sᶜ \ t) ∩ seen c Z).ncard := by
  have he : sᶜ ∩ seen c Z ⊆ t ∩ seen c Z ∪ ((sᶜ \ t) ∩ seen c Z) := by grind
  have := Set.ncard_mono he;have := Set.ncard_union_le (t ∩ seen c Z) ((sᶜ \ t) ∩ seen c Z)
  have := hz.few;omega

end FyMark

namespace FyOrient

theorem cost (h : FyOrient a b c s P p q t r x z) (hz : FyMark a c s t G Z)
    (ht : (s ∩ seen c Z).ncard = 3) : wt c Z = 5 ∧ (sᶜ ∩ seen c Z).ncard = 2 := by
  have := h.caps.dyad h.formula.cycle.cycle h.length hz.rank
  have := (h.min.any_five h.formula.cycle.cycle hz.nz).1
  have := FyPick.weight c Z s
  have := hz.extra_bound;have := Set.ncard_inter_le_ncard_left (sᶜ \ t) (seen c Z);have := h.extra
  omega

theorem uses (h : FyOrient a b c s P p q t r x z) (hz : FyMark a c s t G Z)
    (ht : (s ∩ seen c Z).ncard = 3) :
    ∃ e ∈ sᶜ \ t, e ∈ seen c Z := by
  have := (h.cost hz ht).2;have := hz.extra_bound
  obtain ⟨e,he⟩ := Set.nonempty_of_ncard_ne_zero
    (show ((sᶜ \ t) ∩ seen c Z).ncard ≠ 0 by omega)
  exact ⟨e,he.1,he.2⟩

end FyOrient

namespace FyMajor

theorem different (h : FyMajor a b c s P p q t r x z G) (hz : FyMark a c s t G Z)
    (hw : FyPick c s G W) (he : e ∈ sᶜ \ t) (hz' : e ∈ seen c Z) (hw' : e ∉ seen c W) :
    rPart W ≠ rPart Z := by
  intro hr
  obtain ⟨y,hy,hy'⟩ := hz.ray
  have ha : Apart F₃ q y := by
    refine ⟨h.q0,fun hn => h.extra_seen he (FyOrient.ray_kills (rPart_le.mp ?_) h.qx)⟩
    exact (rPart_le.mpr (hz.off _ ⟨he.1,hz'⟩)).trans
      (hy'.le.trans ((span_singleton_le_iff_mem _ _).mpr hn))
  have hs := h.sight hw.inside (rPart_le.mp (hr.trans hy').le)
  have hc : ∀ i ∈ t ∩ (seen c Z ∪ seen c W), a i ∈ byRows (F₃ ∙ y) := by
    intro i hi
    rcases hi.2 with hi'|hi'
    · rw [← hy'];exact hz.off _ ⟨h.confines hi.1,hi'⟩
    exact h.selected hs ha ⟨h.confines hi.1,hi'⟩
  have ht := h.sparse ha hc
  have hu : seen c Z ∪ seen c W ⊆ G ∪ (sᶜ \ t) ∪ t ∩ (seen c Z ∪ seen c W) := by
    have := h.port.limits hz.inside;have := h.port.limits hw.inside;grind
  have hh := h.joined (FyPick.apart hw.nz hz' hw').symm
  have := Set.ncard_mono hu;have := Set.ncard_union_le G (sᶜ \ t)
  have := Set.ncard_union_le (G ∪ (sᶜ \ t)) (t ∩ (seen c Z ∪ seen c W))
  have := h.extra;have := h.figures;omega

theorem basis (h : FyMajor a b c s P p q t r x z G) (hz : FyPick c s G Z)
    (hw : FyPick c s G W) (he : e ∈ sᶜ \ t) (hz' : e ∈ seen c Z) (hw' : e ∉ seen c W) :
    focus c s G ≤ (F₃ ∙ dy p q ⊔ F₃ ∙ W) ⊔ F₃ ∙ Z := by
  have hu : Z ∉ F₃ ∙ dy p q ⊔ F₃ ∙ W := by
    intro hn
    obtain ⟨U,hu,V,hv,hv'⟩ := Submodule.mem_sup.mp hn
    have he' : e ∉ seen c U :=
      fun hi => he.2 (h.word.le ((active_ray c _).le (seen_active _ hu hi)))
    have hh : e ∉ seen c V := fun hi => hw' ((active_ray c _).le (seen_active _ hv hi))
    exact hz' (by rw [← hv',mul_add,trace_add,show trace (c e * U) = 0 from not_not.mp he',
      show trace (c e * V) = 0 from not_not.mp hh,zero_add])
  have hh := finrank_lt_finrank_of_lt
    (show (F₃ ∙ dy p q ⊔ F₃ ∙ W : Family F₃) < _ ⊔ F₃ ∙ Z from
      lt_of_le_of_ne le_sup_left (fun hn => hu (hn.ge (Submodule.mem_sup_right
        (mem_span_singleton_self Z)))))
  rw [(hw.spans (h.word.le.trans h.confines) (dy_ne h.p0 h.q0)).dim] at hh
  refine (Submodule.eq_of_le_of_finrank_le
    (sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.in_focus G))
      ((span_singleton_le_iff_mem _ _).mpr hw.inside)) ((span_singleton_le_iff_mem _ _).mpr hz.inside))
    (by rw [h.figures.2.1];exact hh)).ge

theorem not_both (h : FyMajor a b c s P p q t r x z G) (hz : FyPick c s G Z)
    (hw : FyPick c s G W) (he : e ∈ sᶜ \ t) (hz' : e ∈ seen c Z) (hw' : e ∉ seen c W)
    (hy : Y ∈ quiet b s) (hy0 : Y ≠ 0) (hyz : Y * Z = 0) (hyw : Y * W = 0) : False := by
  have hp : Y * dy p q = 0 := by rw [dy,mul_vecMulVec,h.kills hy];simp
  have hh := (h.basis hz hw he hz' hw').trans (sup_le (sup_le
    ((span_singleton_le_iff_mem _ _).mpr (in_ker hp))
    ((span_singleton_le_iff_mem _ _).mpr (in_ker hyw)))
    ((span_singleton_le_iff_mem _ _).mpr (in_ker hyz)))
  have ht := (finrank_mono (left_min.mpr hh)).trans (ker_two hy0)
  rw [h.full] at ht;omega

omit [Fintype I] in
theorem part_product (Y Z : M F₃) : rPart (Y * Z) ≤ rPart Z := by
  rintro _ ⟨p,rfl⟩
  exact ⟨p ᵥ* Y,vecMul_vecMul p Y Z⟩

theorem short (h : FyMajor a b c s P p q t r x z G) (hz : FyMark a c s t G Z)
    (ht : (s ∩ seen c Z).ncard = 3) (hw : FyPick c s G W) (he : e ∈ sᶜ \ t)
    (hz' : e ∈ seen c Z) (hw' : e ∉ seen c W) : (s ∩ seen c W).ncard ≤ 4 := by
  by_contra! hn
  have hh : s ∩ seen c W = G := Set.eq_of_subset_of_ncard_le (h.port.limits hw.inside)
    (by rw [h.figures.1];exact hn)
  have hu : ∃ i ∈ s ∩ seen c W, i ∉ seen c Z := by
    by_contra! hno
    have := Set.ncard_mono (show s ∩ seen c W ⊆ s ∩ seen c Z from
      fun _ hi => ⟨hi.1,hno _ hi⟩);omega
  obtain ⟨i,hi,hi'⟩ := hu
  have hc : s ∩ seen c W ∩ seen c Z = s ∩ seen c Z := by
    have := h.port.limits hz.inside;grind
  obtain ⟨d,hd,hd'⟩ := h.shorten hw.inside hz.inside hi hi' (by rw [hc,ht])
  obtain ⟨Y,hy,hy',hk⟩ := h.kills_three (sub_mem hw.inside (smul_mem _ d hz.inside)) hd'
  rw [mul_sub,Matrix.mul_smul,sub_eq_zero] at hk
  have hv : Y * W = 0 := by
    by_contra hno
    have hs : rPart (Y * W) ≤ rPart Z := by
      rw [hk]
      refine rPart_le.mpr (smul_mem _ _ (rPart_le.mp (part_product _ _)))
    have hr : rPart (Y * W) = rPart Z := Submodule.eq_of_le_of_finrank_le hs
      (by rw [rPart_dim,rPart_dim,hz.rank];exact rank_nonzero hno)
    have hwz := Submodule.eq_of_le_of_finrank_le (part_product Y W)
      (by rw [rPart_dim,rPart_dim,hw.rank];exact rank_nonzero hno)
    exact h.different hz hw he hz' hw' (hwz.symm.trans hr)
  exact h.not_both hz.toFyPick hw he hz' hw' hy hy'
    ((smul_eq_zero.mp (hk.symm.trans hv)).resolve_left hd) hv

theorem twin (h : FyMajor a b c s P p q t r x z G) (hz : FyMark a c s t G Z)
    (ht : (s ∩ seen c Z).ncard = 3) (hw : FyPick c s G W) (he : e ∈ sᶜ \ t)
    (hz' : e ∈ seen c Z) (hw' : e ∉ seen c W) :
    FyMark a c s t G W ∧ (s ∩ seen c W).ncard = 3 := by
  have hh := h.short hz ht hw he hz' hw'
  have hu := h.mark hw hh (fun _ => h.sight hw.inside)
  refine ⟨hu,?_⟩
  have hb : ((sᶜ \ t) ∩ seen c W).ncard ≤ 1 := by
    have := Set.ncard_mono (show (sᶜ \ t) ∩ seen c W ⊆ (sᶜ \ t) \ {e} by grind)
    rwa [Set.ncard_sdiff_singleton_of_mem he,h.extra] at this
  have hv := h.joined (FyPick.apart hw.nz hz' hw').symm
  have hl : seen c Z ∪ seen c W ⊆ G ∪ sᶜ ∩ seen c Z ∪ sᶜ ∩ seen c W := by
    have := h.port.limits hz.inside;have := h.port.limits hw.inside;grind
  have hi := Set.ncard_mono hl
  have := Set.ncard_union_le G (sᶜ ∩ seen c Z)
  have := Set.ncard_union_le (G ∪ sᶜ ∩ seen c Z) (sᶜ ∩ seen c W)
  have := h.figures;have := (h.cost hz ht).2;have := hu.extra_bound
  have := h.caps.dyad h.formula.cycle.cycle h.length hw.rank
  have := (h.min.any_five h.formula.cycle.cycle hw.nz).1
  have := FyPick.weight c W s;omega

theorem covers (h : FyMajor a b c s P p q t r x z G) (he : e ∈ sᶜ \ t) :
    ∃ Z, FyMark a c s t G Z ∧ wt c Z = 5 ∧ e ∈ seen c Z := by
  obtain ⟨Z,hz,ht⟩ := h.first
  have hm := h.mark hz (by omega) (fun _ => h.sight hz.inside)
  by_cases hn : e ∈ seen c Z
  · exact ⟨Z,hm,(h.cost hm ht).1,hn⟩
  obtain ⟨i,hi,hi'⟩ := h.uses hm ht
  obtain ⟨W,hw,hiw⟩ := h.second_pick hi
  obtain ⟨hw',ht'⟩ := h.twin hm ht hw hi hi' hiw
  obtain ⟨j,hj,hj'⟩ := h.uses hw' ht'
  have hij : i ≠ j := fun hh => hiw (hh ▸ hj')
  have hu : ({i,j} : Set I) ⊆ sᶜ \ t := by grind
  have hh := Set.eq_of_subset_of_ncard_le hu (by rw [h.extra,Set.ncard_pair hij])
  rw [← hh] at he
  rcases he with hi|hj
  · exact (hn ((show e = i from hi) ▸ hi')).elim
  exact ⟨W,hw',(h.cost hw' ht').1,(show e = j from hj) ▸ hj'⟩

theorem alone (h : FyMajor a b c s P p q t r x z G) (H : FyPort a b c s P F)
    (hd : Disjoint G F) (hw : FyMark a c s t F W)
    (hw' : wt c W = 5) (he : e ∈ sᶜ \ t) (he' : e ∈ seen c W) : False := by
  obtain ⟨Z,hz,hz',hh⟩ := h.covers he
  obtain ⟨i,hi⟩ := hw.hits
  have hn : i ∉ seen c Z :=
    fun hu => Set.disjoint_left.mp hd (h.port.limits hz.inside ⟨hi.1,hu⟩) (H.limits hw.inside hi)
  have hc := h.common_price hz hw (FyPick.apart hz.nz hi.2 hn) ⟨he.1,hh⟩ he'
  have := Set.ncard_inter_add_ncard_union (seen c Z) (seen c W)
  have := (Set.ncard_pos (s := seen c Z ∩ seen c W)).mpr ⟨e,hh,he'⟩
  unfold wt at *;omega

theorem unique (h : FyMajor a b c s P p q t r x z G) (H : FyPort a b c s P F)
    (hd : Disjoint G F) : finrank F₃ (leftDirs (focus c s F)) ≠ 3 := by
  intro hn
  obtain ⟨e,he⟩ := Set.nonempty_of_ncard_ne_zero
    (show (sᶜ \ t).ncard ≠ 0 by rw [h.extra];decide)
  obtain ⟨_,hw,hw',he'⟩ := (show FyMajor a b c s P p q t r x z F from
    ⟨h.toFyOrient,H,hn⟩).covers he
  exact h.alone H hd hw hw' he he'

end FyMajor

namespace FyThin

theorem same_dir (h : FyThin a b c s P p q t G v) (hg : G.ncard = 3)
    (hk : finrank F₃ (atValue b s v) = 2) (hy : y ≠ 0) (hz : dy v y ∈ focus c s G) :
    hull a G ⊓ byRows (normal P) ≤ byRows (F₃ ∙ y) := by
  have he : rectangle (atValue b s v) (F₃ ∙ y) ≤ hull a G ⊓ byRows (normal P) := by
    refine le_inf (rect_le hk (fun u hu m hm => ?_)) (fun _ hw =>
      rPart_le.mp ((rPart_le.mpr hw.2).trans ((span_singleton_le_iff_mem _ _).mpr
        ((dy_rows_iff h.axes.ne).mp (h.port.right hz)))))
    obtain ⟨Y,hY,rfl⟩ := hu
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hm
    have hh := h.port.product hY hz
    rw [dy,mul_vecMulVec] at hh
    change dy (Y *ᵥ v) (d • y) ∈ _
    rw [dy,vecMulVec_smul];exact smul_mem _ d hh
  have hh : hull a G ⊓ byRows (normal P) < hull a G := by
    refine lt_of_le_not_ge inf_le_left (fun hn => ?_)
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by omega)
    exact h.beyond (h.port.part hi) (hn (mem_hull _ hi)).2
  have hr := finrank_lt_finrank_of_lt hh
  have hv := width_le a G
  have hd := Submodule.eq_of_le_of_finrank_le he (by
    rw [rect_dim hk,finrank_span_singleton hy];unfold width at *;omega)
  exact hd.ge.trans inf_le_right

end FyThin

namespace FyMajor

theorem triple (h : FyMajor a b c s P p q t r x z G) (H : FyThin a b c s P p q t E v)
    (he : E.ncard = 3) (hd : Disjoint G E) (hk : finrank F₃ (atValue b s v) = 2) :
    False := by
  obtain ⟨m,hv,hp⟩ := H.axes.symm.dual_first
  obtain ⟨Z,hz,hy⟩ := H.projects hp hv
  obtain ⟨w,H',hw,hw'⟩ := h.lifted H hp hv (hk.ge.trans H.limit)
  let y := m ᵥ* Z
  have hz' : dy w y ∈ focus c s E := hw' _ ⟨Z,hz,rfl⟩
  have ha : Apart F₃ (dy p q) (dy w y) := by
    refine ⟨dy_ne h.p0 h.q0,fun hn => H'.axes.2 ((dy_cols_iff hy).mp ?_)⟩
    exact (span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self _) q) hn
  have hi := h.hits ha
  have ht : (s ∩ seen c (dy w y)).ncard = 3 := by
    obtain ⟨i,hi⟩ := hi
    have := (H.port.all_widths hz' hi).1
    have := Set.ncard_mono (H.port.limits hz');omega
  have hc := H'.same_dir he (by rw [hw,hk]) hy hz'
  have hm := h.mark (show FyPick c s E (dy w y) from ⟨hz',hi,dy_rank H'.axes.ne hy⟩)
    (by omega) (fun u hu => FySight.of_private H.port hz' hu (fun _ hh => ?_))
  · obtain ⟨e,he,he'⟩ := h.uses hm ht
    exact h.alone H.port hd hm (h.cost hm ht).1 he he'
  have hr := rPart_le.mpr hu
  rw [rPart_dy H'.axes.ne] at hr
  exact rPart_le.mp ((rPart_le.mpr (hc hh)).trans hr)

theorem impossible (h : FyMajor a b c s P p q t r x z G)
    (H : FyPort a b c s P F) (T : FyPort a b c s P E)
    (hf : F.ncard = 5) (he : E.ncard = 3)
    (hgf : Disjoint G F) (hge : Disjoint G E) (hfe : Disjoint F E) : False := by
  obtain ⟨_,hF⟩ := h.narrow H hf (h.unique H hgf)
  obtain ⟨_,hT⟩ := hF.neighbor T hfe hf he
  refine h.triple hT he hge ?_
  have := hF.pair_cost hT hfe hf
  have := h.dimension;have := hF.one hf;have := hT.two;omega

end FyMajor

end

open TightRay

theorem FiveRay.sixteen (h : FiveRay a b c s P) : 16 ≤ s.ncard := by
  by_contra! hsmall
  have he := Nat.le_antisymm (Nat.le_of_lt_succ hsmall) h.size
  obtain ⟨p,q,t,hD⟩ := h.anchor he
  obtain ⟨r,x,z,hO⟩ := hD.orient
  obtain ⟨w,d,i,j,k,hP⟩ := h.pattern he
  have hF := hP.port hP.left
  have hG := hP.port hP.right
  have hT := hP.port hP.center
  have hfg := distinct_cells hP.right_left
  have hft := distinct_cells hP.center_left
  have hgt := distinct_cells hP.center_right
  rcases hD.has_full hF hG hfg hP.five_left hP.five_right with hh|hh
  · exact (show FyMajor a b c s P p q t r x z (group a P i) from ⟨hO,hF,hh⟩).impossible
      hG hT hP.five_right hP.triple hfg hft hgt
  exact (show FyMajor a b c s P p q t r x z (group a P j) from ⟨hO,hG,hh⟩).impossible
    hF hT hP.five_left hP.triple hfg.symm hgt hft

namespace AtCaps

theorem ruling16 (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) :
    16 ≤ s.ncard :=
  (show FiveRay a b c (active a (byCols P)) P from ⟨⟨hf,hp,rfl⟩,h,hu,hn⟩).sixteen.trans
    (Set.ncard_mono ha)

theorem ruling16' (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (ha : active a (byRows P) ⊆ s) :
    16 ≤ s.ncard :=
  h.ruling16 hu hf.flip hn hp (by rw [← turn_rows,flip_active];exact ha)

/-- Physical capacity six for the first list, row version. -/
theorem six_rows (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) :
    s.ncard ≤ 6 := by
  have hh : active a (byCols (normal P)) ⊆ sᶜ := by
    intro i hi hx
    refine inactive.mpr ?_ hi
    rw [perp_cols,normal_normal];exact ha (mem_hull _ hx)
  have := h.ruling16 hu hf hn (normal_line hp) hh
  have := ncard_parts s;omega

/-- Physical capacity six for the first list, column version. -/
theorem six_cols (h : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) :
    s.ncard ≤ 6 := by
  have hh : active a (byRows (normal P)) ⊆ sᶜ := by
    intro i hi hx
    refine inactive.mpr ?_ hi
    rw [perp_rows,normal_normal];exact ha (mem_hull _ hx)
  have := h.ruling16' hu hf hn (normal_line hp) hh
  have := ncard_parts s;omega

end AtCaps

end

end Lemmata.MatmulRank23.Ternary
