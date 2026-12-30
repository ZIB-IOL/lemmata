module

public import Lemmata.MatmulRank23.Ternary.ResidualAtoms

/-!
# The nineteen positions outside an atom
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

section

open Residual

/-- An orientation of an atom where every atom in b must read
the same position of the original three. -/
structure AtFrame (a b c : I → M F₃) (Z : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) : Prop where
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  rank : Z.rank = 1
  weight : wt c Z = 3
  seen_eq : seen c Z = sᶜ
  pin : i ∈ sᶜ
  normal_eq : normal P = rPart Z
  scope : u = s ∩ active c (byRows (normal P))
  outer : active a (byCols P) = s
  heavy : ∀ X ∈ byCols P, X ≠ 0 → 5 ≤ wt a X
  missed : ∀ Y : M F₃, Y ≠ 0 → i ∉ seen b Y → 5 ≤ wt b Y
  caps : AtCaps I

theorem AtFrame.of_meet {d e f : I → M F₃} {W : M F₃} {k : I}
    (hs : AtCaps I) (hn : Fintype.card I ≤ 22) (hh : Formula d e f) (hr : W.rank = 1)
    (ht : wt f W = 3) (hk : k ∈ seen f W)
    (hmeet : ∀ X : M F₃, X.rank = 1 → wt d X = 3 → ¬ Disjoint (seen d X) (seen f W))
    (hk' : ∀ Y : M F₃, Y.rank = 1 → wt e Y = 3 → k ∈ seen e Y) :
    ∃ P s u, AtFrame d e f W k P s u := by
  let L := normal (rPart W)
  let t := (seen f W)ᶜ
  have he : active d (byCols L) ⊆ t := by
    rw [active_confined,confined,show tᶜ = seen f W from compl_compl _,
      hh.cycle.cycle.right_at_min (by rw [hr,ht]),perp_rows]
  have heq : active d (byCols L) = t := by
    have hc : hull d (active d (byCols L))ᶜ ≤ byRows (normal L) := by
      rw [← perp_cols];exact hull_le.mpr fun _ hj => inactive.mp hj
    have hp := plane_normal ((rPart_dim W).trans hr)
    have := row_cap hh hn (normal_line hp) hc
    have := ncard_parts (active d (byCols L))
    have := ncard_parts (seen f W)
    change (seen f W).ncard = 3 at ht
    apply Set.eq_of_subset_of_ncard_le he
    unfold t L at *;omega
  refine ⟨L,t,_,hh,hn,hr,ht,(compl_compl _).symm,not_not.mpr hk,
    normal_normal _,rfl,heq,?_,?_,hs⟩
  · intro X hX hx
    refine any_weight hh hn hx ?_
    rintro ⟨h₁,h₂⟩
    exact hmeet _ h₁ h₂ (Set.disjoint_left.mpr fun _ hj hi => he (seen_active d hX hj) hi)
  intro Y hy hy'
  exact any_weight hh.cycle hn hy fun hh => hy' (hk' _ hh.1 hh.2)

theorem AtPin.frame (hs : AtCaps I) (hn : Fintype.card I ≤ 22) (hd : AtPin I) :
    ∃ (d e f : I → M F₃) (W : M F₃), ∃ i P s u, AtFrame d e f W i P s u := by
  obtain ⟨d,e,f,W,k,hh,hr,ht,hk,hmeet,hk'⟩ := hd
  exact ⟨d,e,f,W,k,AtFrame.of_meet hs hn hh hr ht hk hmeet hk'⟩

namespace AtFrame

theorem plane (h : AtFrame a b c Z i P s u) : finrank F₃ P = 2 := by
  have := normal_dim P
  rw [h.normal_eq,rPart_dim,h.rank] at this
  omega

theorem line (h : AtFrame a b c Z i P s u) : finrank F₃ (normal P) = 1 :=
  normal_line h.plane

theorem inside (h : AtFrame a b c Z i P s u) : sᶜ.ncard = 3 := by
  rw [← h.seen_eq]
  exact h.weight

theorem outside (h : AtFrame a b c Z i P s u) : s.ncard = 19 := by
  have := h.inside;have := h.length;have := Near.twenty_two h.formula
  have := ncard_parts s;omega

theorem sub (h : AtFrame a b c Z i P s u) : u ⊆ s := h.scope.le.trans Set.inter_subset_left

theorem total (h : AtFrame a b c Z i P s u) :
    active c (byRows (normal P)) = sᶜ ∪ u := by
  have he : sᶜ ⊆ active c (byRows (normal P)) := by
    rw [← h.seen_eq,h.normal_eq]
    exact seen_active c (row_space _)
  rw [h.scope]
  grind

theorem force (h : AtFrame a b c Z i P s u) (hy : Y ∈ perp (hull b u))
    (hz : Y * Z = 0) : Y = 0 := by
  have h₀ : seen b Y ⊆ s := by
    intro k hk
    by_contra ht
    have hh := h.formula.cycle.inter_relation (Set.inter_subset_right (s := seen b Y)
      (t := seen c Z)) ⟨hk,h.seen_eq.ge ht⟩ hz
    rw [width,h.formula.cycle.cycle.right_at_min (by rw [h.rank,h.weight]),rows_dim,
      rPart_dim,h.rank,h.seen_eq,h.inside] at hh
    omega
  have h₁ : seen b Y ⊆ (sᶜ ∪ u)ᶜ :=
    fun k hk he => he.elim (fun h => h (h₀ hk)) (fun h => hk (mem_perp_hull.mp hy _ h))
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim h.line.ge
  ext j k
  have he := h.formula.cycle.product_disjoint h₁ (X := Y)
    (Y := dy (Pi.single k 1) p) (by
      rw [compl_compl,← h.total];exact seen_active _ (dy_rows hp _))
  rw [dy,mul_vecMulVec] at he
  have hh : Y *ᵥ Pi.single k 1 = 0 := by_contra fun hn => dy_ne hn hp0 he
  simpa using congrFun hh j

theorem column_dim (h : AtFrame a b c Z i P s u) :
    finrank F₃ (perp (hull b u)) ≤ finrank F₃ (Near.dirs (perp (hull b u))) := by
  obtain ⟨p,q,hp,hq,hZ⟩ := as_dy h.rank
  let B := perp (hull b u)
  have he : B ⊓ (evalColumn p).ker = ⊥ := by
    refine eq_bot_iff.mpr fun Y hY => h.force hY.1 ?_
    rw [hZ,dy,mul_vecMulVec,show Y *ᵥ p = 0 from hY.2,zero_vecMulVec]
  have hh : B.map (evalColumn p) ≤ Near.dirs B := by
    rintro _ ⟨Y,hY,rfl⟩
    exact column_value ((left_min.mp le_rfl) hY) p
  have := dim_map (evalColumn p) B
  rw [he,finrank_bot] at this
  exact le_trans (by omega : finrank F₃ B ≤ finrank F₃ (B.map (evalColumn p))) (finrank_mono hh)

theorem twice (h : AtFrame a b c Z i P s u) :
    2 * finrank F₃ (perp (hull b u)) ≤ (s \ u).ncard :=
  (Nat.mul_le_mul_left 2 h.column_dim).trans
    ((Near.columns_bound h.formula h.plane h.outer.le).trans (read_le _ _ _))

end AtFrame

end

namespace AtCaps

theorem physical' (h : AtCaps I) (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a t ≤ byCols P) : t.ncard ≤ 7 := by
  apply h.physical hf.flip hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ht

theorem block' (h : AtCaps I) (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (hs : S ≤ byRows P) (ha : active a S ⊆ s) :
    (3 ≤ finrank F₃ S → 11 ≤ s.ncard) ∧ (4 ≤ finrank F₃ S → 15 ≤ s.ncard) ∧
    (5 ≤ finrank F₃ S → 17 ≤ s.ncard) := by
  have ht := h.block hf.flip hp (show turn S ≤ byCols P from flip_subset hs)
    (show active (flipList a) (turn S) ⊆ s by rwa [flip_active])
  rwa [turn_dim] at ht

theorem pencil' (h : AtCaps I) (hf : Formula a b c) (hp : finrank F₃ P = 1)
    (hs : S ≤ byRows P) (hd : 2 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  have ht := h.pencil hf.flip hp (show turn S ≤ byCols P from flip_subset hs)
    (by rwa [turn_dim]) rfl
  rw [flip_active] at ht
  exact ht.1.trans (Set.ncard_mono ha)

theorem side (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (ha : byRows P ≤ hull a s) :
    (6 ≤ s.ncard → 5 ≤ width a s) ∧ (8 ≤ s.ncard → 6 ≤ width a s) ∧
    (12 ≤ s.ncard → 7 ≤ width a s) := by
  have ht := h.block hf (plane_normal hp) (by rw [← perp_rows];exact perp_anti ha)
    (show active a (perp (hull a s)) ⊆ sᶜ by rw [active_confined,confined,compl_compl])
  have := ncard_parts s
  have := perp_dim (hull a s)
  unfold width
  omega

theorem third (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (ha : byCols P ≤ hull a s) :
    (6 ≤ s.ncard → 5 ≤ width a s) ∧ (8 ≤ s.ncard → 6 ≤ width a s) ∧
    (12 ≤ s.ncard → 7 ≤ width a s) := by
  have ht := h.side hf.flip hn hp (s := s) (by rw [turn_hull,← turn_cols];exact flip_subset ha)
  rwa [flip_width] at ht

end AtCaps

namespace Formula

theorem five_apart (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5)
    (hi : i ∈ seen a X) (hj : j ∈ seen a X) (hij : i ≠ j) :
    Apart F₃ (b j) (b i) := by
  refine ⟨hf.cycle.live22 hn j,?_⟩
  intro hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  let v := trace (a i * X) / trace (a j * X)
  let a' := fun k => if k = i then a i - v • a j else a k
  have he : seen a' X = seen a X \ {i} := by
    ext k
    by_cases hki : k = i
    · simp [seen,a',v,hki,Matrix.sub_mul,div_mul_cancel₀ _ (show trace (a j * X) ≠ 0 from hj)]
    simp [seen,a',hki]
  have hv := Residual.dyad (hf.pair_move hij hd.symm v) hn hx
  change wt a' X = 3 ∨ 5 ≤ wt a' X ∧ _ at hv
  have : wt a' X = 4 := by
    rw [wt, he,Set.ncard_sdiff_singleton_of_mem hi]
    unfold wt at hw
    omega
  omega

theorem five_width (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5) : width b (seen a X) = 4 ∧ width c (seen a X) = 4 := by
  obtain ⟨_,ha,hb⟩ := (Residual.dyad hf hn hx).resolve_left (by omega)
  have := hf.factor_rank X
  omega

theorem two_fives (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hw : wt a X = 5) (hv : wt a Y = 5)
    (ht : (seen a X ∪ seen a Y).ncard ≤ 8) :
    width b (seen a X ∪ seen a Y) ≤ 6 := by
  have hh := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  have hs : 2 ≤ (seen a X ∩ seen a Y).ncard := by unfold wt at *;omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X ∩ seen a Y).ncard ≠ 0 by omega)
  obtain ⟨j,hj,hij⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (seen a X ∩ seen a Y).ncard by omega) i
  have hd := (hf.five_apart hn hx hw hi.1 hj.1 hij.symm).dim
  have he : F₃ ∙ b j ⊔ F₃ ∙ b i ≤ hull b (seen a X) ⊓ hull b (seen a Y) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull _ hj.1,mem_hull _ hj.2⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull _ hi.1,mem_hull _ hi.2⟩)
  have hm := finrank_mono he
  rw [hd] at hm
  have hu := finrank_sup_add_finrank_inf_eq (hull b (seen a X)) (hull b (seen a Y))
  rw [← hull_union_eq] at hu
  have := (hf.five_width hn hx hw).1
  have := (hf.five_width hn hy hv).1
  unfold width at *;omega

theorem five_independence (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5)
    (ht : t ⊆ seen a X) (ht' : t.ncard ≤ 2) : t.ncard ≤ width b t := by
  by_cases hh : 1 < t.ncard
  · obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := t)).mp hh
    have := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)))
    rw [(hf.five_apart hn hx hw (ht hi) (ht hj) hij).dim] at this
    exact ht'.trans this
  by_cases h₀ : t.ncard = 0
  · omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero h₀
  have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (hf.cycle.live22 hn i)] at this
  exact (le_of_not_gt hh).trans this

theorem five_leak (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 5) (hl : X ∈ byCols P)
    (hc : hull c s ≤ byCols P) (hs : (seen a X \ s).ncard ≤ 2) :
    hull c (seen a X) ≤ byCols P := by
  rw [← perp_perp (byCols P)]
  refine hull_le.mpr fun i hi => inactive.mp ?_
  rintro ⟨Z,hz,hi'⟩
  have ht : seen c Z ∩ seen a X ⊆ seen a X \ s :=
    fun j hj => ⟨hj.2,fun hj' => hj.1 (mem_perp'.mp hz _ (hc (mem_hull _ hj')))⟩
  exact (hf.cycle.cycle.inter_relation ht ⟨hi',hi⟩ (perp_cols_mul hz hl)).not_ge
    (hf.five_independence hn hx hw Set.sdiff_subset hs)

end Formula

namespace AtCaps

theorem no_pure (h : AtCaps I) (hf : Formula a b c) (hd : finrank F₃ S = 2)
    (ht : (active a S).ncard ≤ 9) (ha : Apart F₃ X Y) (hx : X ∈ S) (hy : Y ∈ S) :
    ¬ Pure S := by
  intro hp
  rcases dyad_sum (hp _ hx ha.1) (hp _ hy ha.ne)
      (hp _ (add_mem hx hy) ha.add_nonzero) with ⟨P,hP,h₁,h₂⟩ | ⟨Q,hQ,h₁,h₂⟩
  · have hl : S ≤ byCols P := by
      rw [← ha.basis hd hx hy]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₁) ((span_singleton_le_iff_mem _ _).mpr h₂)
    have := (h.pencil hf hP hl hd.ge rfl).1
    omega
  have hl : S ≤ byRows Q := by
    rw [← ha.basis hd hx hy]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₁) ((span_singleton_le_iff_mem _ _).mpr h₂)
  have := h.pencil' hf hQ hl hd.ge (.refl _)
  omega

theorem union_five (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (ha : Apart F₃ X Y) (hx : X.rank = 1) (hy : Y.rank = 1) (hw : wt a X = 5)
    (hv : wt a Y = 5) : 9 ≤ (seen a X ∪ seen a Y).ncard := by
  by_contra! hsmall
  let B := F₃ ∙ X ⊔ F₃ ∙ Y
  have h₁ : X ∈ B := (le_sup_left : F₃ ∙ X ≤ B) (mem_span_singleton_self _)
  have h₂ : Y ∈ B := (le_sup_right : F₃ ∙ Y ≤ B) (mem_span_singleton_self _)
  have hs := ha.seen_union ha.dim h₁ h₂ (a := a)
  have ht := h.no_pure hf ha.dim (by rw [← hs];omega) ha h₁ h₂
  obtain ⟨hp,hm⟩ := High.split_ranks ht h₁ h₂ ha.dim ha hx hy
  have hq : finrank F₃ (rPart (X + Y)) = 2 := (rPart_dim _).trans hp
  have hb : seen a (X + Y) ⊆ seen a X ∪ seen a Y := hs.ge.trans' (seen_active a (add_mem h₁ h₂))
  have hl := (hf.gives hb).right_space
  have he := hf.two_fives hn hx hy hw hv (by omega)
  have heq := Submodule.eq_of_le_of_finrank_le hl (by rw [rows_dim,hq];exact he)
  have := h.physical hf.cycle hq heq.ge
  have := hf.weight (X + Y)
  have := hf.weight (X - Y)
  have := four_weights a X Y
  omega

end AtCaps

namespace AtFrame

/- The restriction estimate of NearRank uses only the ruling and its support. -/
theorem inside_rank (h : AtFrame a b c Z i P s u) (hy : Y ∈ perp (hull b u)) :
    Y.rank ≤ (seen b Y ∩ sᶜ).ncard := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := normal P) (by rw [normal_line h.plane];decide)
  have he : Function.Injective (rowFan q) := by
    intro x y he
    rw [rowFan_apply,rowFan_apply] at he
    apply dy_inj hq0
    simpa [dy] using congrArg (fun M => Mᵀ) he
  have hl : (cPart Y).map (rowFan q) ≤ hull a (seen b Y ∩ sᶜ) := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [rowFan_apply,mulVecLin_apply,dy,← mul_vecMulVec]
    have hz := (seen_active c (dy_rows hq p)).trans h.total.le
    exact hull_mono a (show seen b Y ∩ (sᶜ ∪ u) ⊆ seen b Y ∩ sᶜ from
      fun _ hi => ⟨hi.1,hi.2.resolve_right fun hj => hi.1 (mem_perp_hull.mp hy _ hj)⟩)
      (h.formula.cycle.inter_product (Set.Subset.refl (seen b Y)) hz)
  have hd := Submodule.finrank_mono hl
  rw [dim_inj _ _ he,cPart_dim] at hd
  exact hd.trans (width_le a _)

theorem one_dyad (h : AtFrame a b c Z i P s u) (hd : 3 ≤ finrank F₃ (perp (hull b u)))
    (hj : j ∈ sᶜ) : ∃ Y ∈ perp (hull b u), Y.rank = 1 ∧ seen b Y ∩ sᶜ ⊆ {j} := by
  let t := sᶜ \ {j}
  have ht : t.ncard = 2 := by rw [show t = sᶜ \ {j} from rfl,Set.ncard_sdiff_singleton_of_mem hj,h.inside]
  have := read_sum b (perp (hull b u)) t
  have := read_le b (perp (hull b u)) t
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b u) ⊓ perp (hull b t)) (by omega)
  have hsub : seen b Y ∩ sᶜ ⊆ {j} := by
    intro k hk
    by_contra hn
    exact hk.1 (mem_perp_hull.mp hy.2 _ ⟨hk.2,hn⟩)
  have := Set.ncard_mono hsub
  have := Set.ncard_singleton j
  have := h.inside_rank hy.1
  have := rank_nonzero hy0
  exact ⟨Y,hy.1,by omega,hsub⟩

end AtFrame

namespace AtCaps

omit [Fintype I] in
theorem in_plane (hp : finrank F₃ P ≤ 2) : ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ P ≤ Q := by
  obtain ⟨p,hp',hp0⟩ := nonzero_of_dim (A := normal P) (by have := normal_dim P;omega)
  exact ⟨_,plane_normal (finrank_span_singleton hp0),by
    intro q hq;apply normal_mem.mpr;intro z hz
    rw [dotProduct_comm];exact normal_mem.mp (((span_singleton_le_iff_mem _ _).mpr hp') hz) _ hq⟩

theorem full (h : AtCaps I) (hf : Formula a b c) (hd : 3 ≤ finrank F₃ S)
    (ht : active a S ⊆ t) (hn : t.ncard ≤ 10) :
    9 ≤ width b t ∧ 9 ≤ width c t := by
  constructor
  · have hh : 3 ≤ finrank F₃ (rightDirs S) := by
      by_contra! hsmall
      obtain ⟨Q,hq,hl⟩ := in_plane (show finrank F₃ (rightDirs S) ≤ 2 by omega)
      have := (h.block' hf hq (right_min.mp hl) ht).1 hd
      omega
    exact (by omega : 9 ≤ 3 * finrank F₃ (rightDirs S)).trans (hf.computes ht).right_dim
  have hh : 3 ≤ finrank F₃ (leftDirs S) := by
    by_contra! hsmall
    obtain ⟨Q,hq,hl⟩ := in_plane (show finrank F₃ (leftDirs S) ≤ 2 by omega)
    have := (h.block hf hq (left_min.mp hl) ht).1 hd
    omega
  exact (by omega : 9 ≤ 3 * finrank F₃ (leftDirs S)).trans (hf.computes ht).left_dim

end AtCaps

namespace AtFrame

theorem short (h : AtFrame a b c Z i P s u) : (s \ u).ncard ≤ 7 := by
  apply h.caps.physical' h.formula.cycle.cycle h.plane
  rw [← normal_normal P,← perp_rows]
  apply hull_le.mpr
  intro j hj
  apply inactive.mp
  intro he
  exact hj.2 (h.scope.ge ⟨hj.1,he⟩)

theorem ten (h : AtFrame a b c Z i P s u) : uᶜ.ncard ≤ 10 := by
  have := h.short
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.outside
  have := ncard_parts u
  have := h.length
  omega

theorem useful (h : AtFrame a b c Z i P s u) (ht : t ⊆ s \ u) :
    2 * finrank F₃ (perp (hull b u)) + t.ncard ≤
    readWidth a (byCols P) t + (s \ u).ncard := by
  have := h.column_dim
  have := Near.columns_bound (t := u) h.formula h.plane h.outer.le
  have hu := read_union a (byCols P) t ((s \ u) \ t)
  rw [Set.union_sdiff_cancel ht] at hu
  have := read_le a (byCols P) ((s \ u) \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

end AtFrame

namespace AtCaps

theorem dyad (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) : wt a X = 3 ∨ wt a X = 5 ∨ wt a X = 7 ∨ 9 ≤ wt a X := by
  have H := hf.gives (Set.Subset.refl (seen a X))
  have := h.side hf.cycle hn ((rPart_dim _).trans hx) H.right_space
  have := h.third hf.cycle.cycle hn ((cPart_dim _).trans hx) H.left_space
  have := hf.factor_rank X
  have := Residual.dyad hf hn hx
  unfold wt at *
  omega

theorem rank_two_sum (h : AtCaps I) (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (hq : finrank F₃ Q = 2) (hx : X ∈ rectangle P Q) (hy : Y ∈ rectangle P Q)
    (hrx : X.rank = 2) (hry : Y.rank = 2)
    (ht : 8 ≤ (seen a X ∪ seen a Y).ncard) : 14 ≤ wt a X + wt a Y := by
  have H {Z : M F₃} (hz : Z ∈ rectangle P Q) (hr : Z.rank = 2) :
      byRows Q ≤ hull b (seen a Z) ∧ byCols P ≤ hull c (seen a Z) := by
    have hh := hf.gives (Set.Subset.refl (seen a Z))
    have he := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hz.2)
      ((rPart_dim _).trans (hr.trans hq.symm))
    have he' := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hz.1)
      ((cPart_dim _).trans (hr.trans hp.symm))
    rw [← he,← he']
    exact ⟨hh.right_space,hh.left_space⟩
  have hs : 7 ≤ width b (seen a X ∪ seen a Y) := by
    by_contra! hsmall
    have hl := (H hx hrx).1.trans (hull_mono b (Set.subset_union_left (t := seen a Y)))
    have he := Submodule.eq_of_le_of_finrank_le hl (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)
    have := h.physical hf.cycle hq he.ge
    omega
  have hs' : 7 ≤ width c (seen a X ∪ seen a Y) := by
    by_contra! hsmall
    have hl := (H hx hrx).2.trans (hull_mono c (Set.subset_union_left (t := seen a Y)))
    have he := Submodule.eq_of_le_of_finrank_le hl (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)
    have := h.physical' hf.cycle.cycle hp he.ge
    omega
  have := High.width_join (by rw [rows_dim,hq]) (H hx hrx).1 (H hy hry).1
  have := High.width_join (by rw [cols_dim,hp]) (H hx hrx).2 (H hy hry).2
  have := hf.factor_rank X
  have := hf.factor_rank Y
  omega

theorem small_square (hf : Formula a b c)
    (hn : (active a S).ncard ≤ 8) :
    ∃ P Q : Lines F₃, finrank F₃ P = 2 ∧ finrank F₃ Q = 2 ∧ S ≤ rectangle P Q := by
  have H := hf.computes (Set.Subset.refl (active a S))
  have := H.left_dim
  have := H.right_dim
  have := width_le b (active a S)
  have := width_le c (active a S)
  obtain ⟨P,hp,hl⟩ := in_plane (show finrank F₃ (leftDirs S) ≤ 2 by omega)
  obtain ⟨Q,hq,hr⟩ := in_plane (show finrank F₃ (rightDirs S) ≤ 2 by omega)
  exact ⟨_,_,hp,hq,le_inf (left_min.mp hl) (right_min.mp hr)⟩

theorem heavy_nine (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X) : 9 ≤ s.ncard := by
  by_contra! hsmall
  have he := hf.local_eight hn hd (.refl _) hu
  have hm := Set.ncard_mono ha
  obtain ⟨P,Q,hp,hq,hl⟩ := small_square hf (show (active a S).ncard ≤ 8 by omega)
  have no {X Y : M F₃} (hx : X ∈ S) (hy : Y ∈ S) (hxy : Apart F₃ X Y)
      (hr : X.rank = 1) (ht : Y.rank = 1) : False := by
    obtain ⟨hrp,hrm⟩ := High.split_ranks (h.no_pure hf hd (by omega) hxy hx hy) hx hy hd hxy hr ht
    have hh := hxy.seen_union hd hx hy a
    have hw := h.rank_two_sum hf hp hq (hl (add_mem hx hy)) (hl (sub_mem hx hy))
      hrp hrm (by rw [High.pm_union,hh];exact he)
    have hw' := four_weights a X Y
    rw [hh] at hw'
    have := hu X hx hxy.1
    have := hu Y hy hxy.ne
    have := h.union_five hf hn hxy hr ht (by omega) (by omega)
    rw [hh] at this
    omega
  obtain ⟨X,hx,Y,hy,hxy,hy',hp',hm'⟩ :
      ∃ X ∈ S, ∃ Y ∈ S, Apart F₃ X Y ∧ Y.rank ≠ 1 ∧ (Y+X).rank ≠ 1 ∧ (Y-X).rank ≠ 1 := by
    by_cases hh : ∃ X ∈ S, X.rank = 1
    · obtain ⟨X,hx,hr⟩ := hh
      obtain ⟨Y,hy,hxy⟩ := pair_inside hd.ge hx (by intro h0;rw [h0,rank_zero] at hr;omega)
      refine ⟨X,hx,Y,hy,hxy,no hx hy hxy hr,?_,?_⟩
      · rw [add_comm];exact no hx (add_mem hx hy) hxy.plus hr
      have ha' : Apart F₃ X (Y-X) :=
        ⟨hxy.1,fun ht => hxy.2 (by simpa using add_mem ht (mem_span_singleton_self X))⟩
      exact no hx (sub_mem hy hx) ha' hr
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    push Not at hh
    exact ⟨X,hx,Y,hy,hxy,hh _ hy,hh _ (add_mem hy hx),hh _ (sub_mem hy hx)⟩
  have two {Z : M F₃} (hz : Z ∈ S) (hz0 : Z ≠ 0) (hr : Z.rank ≠ 1) : Z.rank = 2 := by
    have := rank_nonzero hz0
    have := rank_le_cols (hl hz).1
    omega
  have hY := two hy hxy.ne hy'
  have hP := two (add_mem hy hx) hxy.symm.add_nonzero hp'
  have hM := two (sub_mem hy hx) hxy.symm.sub_nonzero hm'
  have := h.rank_two_sum hf hp hq (hl hy) (hl (add_mem hy hx)) hY hP
    (by rw [hxy.symm.plus.seen_union hd hy (add_mem hy hx)];exact he)
  have := h.rank_two_sum hf hp hq (hl hy) (hl (sub_mem hy hx)) hY hM
    (by rw [hxy.symm.minus.seen_union hd hy (sub_mem hy hx)];exact he)
  have := h.rank_two_sum hf hp hq (hl (add_mem hy hx)) (hl (sub_mem hy hx)) hP hM
    (by rw [High.pm_union,hxy.symm.seen_union hd hy hx];exact he)
  have hw := four_weights a Y X
  rw [hxy.symm.seen_union hd hy hx] at hw
  have := hu X hx hxy.1
  omega

end AtCaps

/-- A block triple on at most eleven positions containing no atom. -/
structure AtTrip (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (S : Family F₃) : Prop where
  caps : AtCaps I
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  plane : finrank F₃ P = 2
  block : S ≤ byCols P
  dim : finrank F₃ S = 3
  scope : active a S = s
  size : s.ncard ≤ 11
  heavy : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X

namespace AtTrip

theorem eleven (h : AtTrip a b c P s S) : s.ncard = 11 :=
  h.size.antisymm ((h.caps.block h.formula h.plane h.block h.scope.le).1 h.dim.ge)

theorem sub (h : AtTrip a b c P s S) (hx : X ∈ S) : seen a X ⊆ s :=
  (seen_active a hx).trans h.scope.le

theorem lower (h : AtTrip a b c P s S) (hl : T ≤ S) (hd : finrank F₃ T = 2)
    (ht : active a T ⊆ t) : 9 ≤ t.ncard :=
  h.caps.heavy_nine h.formula h.length hd ht (fun X hX => h.heavy X (hl hX))

theorem reads (h : AtTrip a b c P s S) (ht : t ⊆ s) (hm : 3 ≤ t.ncard) :
    2 ≤ readWidth a S t := by
  by_contra! hsmall
  have he := read_sum a S t
  rw [h.dim] at he
  let L := S ⊓ perp (hull a t)
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := L) (by unfold L;omega)
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have hh : active a L ⊆ s \ t :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope _ _))
  have := h.lower (hl.trans inf_le_left) hxy.dim ((active_mono _ hl).trans hh)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  omega

theorem projection (h : AtTrip a b c P s S) :
    ∃ Z ∈ perp (byCols P), 3 ≤ (s ∩ seen c Z).ncard := by
  let A := perp (byCols P)
  obtain ⟨X,hx,hm⟩ := Set.exists_max_image (A : Set (M F₃)) (wt (maskList c s)) (Set.toFinite _)
    ⟨0,zero_mem _⟩
  have he : ∀ Y ∈ A, (s ∩ seen c Y).ncard ≤ (s ∩ seen c X).ncard := by
    intro Y hy
    simpa [wt,mask_seen] using hm Y hy
  refine ⟨X,hx,?_⟩
  by_contra! hsmall
  have hp : ∀ i ∈ s, i ∉ seen c X → c i ∈ byCols P := by
    intro i hi hx'
    rw [← perp_perp (byCols P)]
    apply inactive.mp
    rintro ⟨Y,hy,hiy⟩
    have hu := four_weights (maskList c s) X Y
    simp only [wt,mask_seen] at hu
    have hl := Set.ncard_lt_ncard
      (show s ∩ seen c X ⊂ (s ∩ seen c X) ∪ (s ∩ seen c Y) from
        ⟨Set.subset_union_left,fun hh => hx' (hh (.inr ⟨hi,hiy⟩)).2⟩)
    have := he _ hy
    have := he _ (add_mem hx hy)
    have := he _ (sub_mem hx hy)
    omega
  have hh := h.caps.physical' h.formula.cycle.cycle h.plane
    (show hull c (s \ (s ∩ seen c X)) ≤ byCols P from
      hull_le.mpr fun _ hi => hp _ hi.1 fun hh => hi.2 ⟨hi.1,hh⟩)
  have := Set.ncard_sdiff_add_ncard_of_subset (show s ∩ seen c X ⊆ s from Set.inter_subset_left)
  have := h.eleven
  omega

end AtTrip

/-- For full width an excess projection gives both relations on the long side. -/
structure AtWide (a b c : I → M F₃) (P : Lines F₃) (s t : Set I) (S : Family F₃) : Prop
    extends AtTrip a b c P s S where
  full : width b s = 9
  inside : t ⊆ s
  two : readWidth a S t = 2
  defect : width b t + 2 = t.ncard

theorem AtTrip.wide (h : AtTrip a b c P s S) (hw : width b s = 9) :
    ∃ t, AtWide a b c P s t S := by
  obtain ⟨Z,hz,hh⟩ := h.projection
  let t := s ∩ seen c Z
  have ht : t ⊆ s := Set.inter_subset_left
  have he := h.formula.projected_relations (cols_sends h.block) h.scope.le hz
    (show t ⊆ seen c Z from Set.inter_subset_right)
    (show s ∩ seen c Z ⊆ t ∪ ∅ from Set.subset_union_left) ht
  have hp : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [hp,read_top] at he
  have := h.reads ht hh
  have := h.size
  have := width_drop b ht
  exact ⟨t,h,hw,ht,by omega,by omega⟩

namespace AtWide

theorem isolate (h : AtWide a b c P s t S) (hi : i ∈ s \ t) :
    ∃ Y, i ∈ seen b Y ∧ ∀ X ∈ S, X * Y = (trace (a i * X) * trace (b i * Y)) • c i := by
  have ht : t ⊆ s \ {i} := fun j hj => ⟨h.inside hj,fun he =>
    hi.2 (by rw [← show j = i from he];exact hj)⟩
  have hh := width_drop b ht
  rw [Set.ncard_sdiff_singleton_of_mem hi.1] at hh
  have := h.defect
  have := h.size
  have := dim_perp_hull b (s \ {i})
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b (s \ {i}))) (by omega)
  have he : i ∈ seen b Y := by
    intro he
    have hu : Y ∈ perp (hull b s) := mem_perp_hull.mpr fun j hj => by
      by_cases hji : j = i
      · exact hji.symm ▸ he
      exact mem_perp_hull.mp hy j ⟨hj,hji⟩
    have hz := dim_perp_hull b s
    rw [h.full] at hz
    rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (perp (hull b s)) = 0 by omega)] at hu
    exact hy0 hu
  refine ⟨Y,he,fun X hx => ?_⟩
  rw [(h.formula.gives (h.sub hx)).out,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)]
  intro j hj hji
  rw [mem_perp_hull.mp hy j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

theorem short_label (h : AtWide a b c P s t S) (hi : i ∈ s \ t)
    (hx : X ∈ S) (hi' : i ∈ seen a X) : c i ∈ byCols (cPart X) := by
  obtain ⟨Y,hy,he⟩ := h.isolate hi
  have hu : X * Y ∈ byCols (cPart X) := by
    apply cPart_le.mp
    rintro _ ⟨v,rfl⟩
    exact ⟨Y *ᵥ v,by simp [mulVec_mulVec]⟩
  rw [he _ hx] at hu
  exact (smul_mem_iff _ (mul_ne_zero hi' hy)).mp hu

theorem kernel (h : AtWide a b c P s t S) :
    ∃ U ∈ S, U.rank = 2 ∧ seen a U ⊆ s \ t := by
  have hh := read_sum a S t
  rw [h.dim,h.two] at hh
  obtain ⟨U,hu,hu'⟩ := nonzero_of_dim (A := S ⊓ perp (hull a t)) (by omega)
  have he : seen a U ⊆ s \ t := fun k hk =>
    ⟨h.sub hu.1 hk,fun ht => hk (mem_perp_hull.mp hu.2 k ht)⟩
  refine ⟨U,hu.1,?_,he⟩
  have hp := rank_le_cols (h.block hu.1)
  rw [h.plane] at hp
  have := rank_nonzero hu'
  by_contra hn
  have hr : finrank F₃ (cPart U) = 1 := (cPart_dim _).trans (by omega)
  have hc := Residual.col_cap h.formula.cycle.cycle h.length hr
    (show hull c (seen a U) ≤ byCols (cPart U) from
      hull_le.mpr fun _ hj => h.short_label (he hj) hu.1 hj)
  have := h.heavy U hu.1 hu'
  unfold wt at *
  omega

theorem count (h : AtWide a b c P s t S) : 6 ≤ (s \ t).ncard ∧ width b t ≤ 3 := by
  obtain ⟨U,hU,hu,he⟩ := h.kernel
  have := h.formula.weight U
  have := Set.ncard_mono he
  have := Set.ncard_sdiff_add_ncard_of_subset h.inside
  have := h.defect
  have := h.size
  unfold wt at *
  omega

theorem detects (h : AtWide a b c P s t S) (hx : X ∈ S) (hx' : X ≠ 0) :
    ∃ i ∈ seen a X, ∃ Y : M F₃, Y * Xᵀ ≠ 0 ∧
      ∀ Z ∈ S, trace (a i * Z) = 0 → Y * Zᵀ = 0 := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ seen a X, i ∉ t := by
    by_contra! hsmall
    have := h.count.2
    have := (h.formula.gives hsmall).b_width
    have := rank_nonzero hx'
    have ht := Residual.dyad h.formula h.length (X := X) (by omega)
    have := h.heavy X hx hx'
    have := width_mono b (show seen a X ⊆ t from hsmall)
    omega
  obtain ⟨Y,hy,he⟩ := h.isolate ⟨h.sub hx hi,hi'⟩
  refine ⟨i,hi,Yᵀ,?_,?_⟩
  · rw [← transpose_mul,he X hx]
    simpa using smul_ne_zero (mul_ne_zero hi hy) (h.formula.cycle.cycle.live22 h.length i)
  intro Z hZ hz
  rw [← transpose_mul,he Z hZ,hz,zero_mul,zero_smul,transpose_zero]

theorem next_dyad (h : AtWide a b c P s t S) (ht : T ≤ S) (ht' : finrank F₃ T = 2) :
    ∃ Z ∈ S, Z ∉ T ∧ Z.rank = 1 := by
  obtain ⟨V,hV,hv⟩ := nonzero_of_dim (A := T) (by rw [ht'];decide)
  obtain ⟨i,hi,Y,hY,hy⟩ := h.detects (ht hV) hv
  let R := T ⊓ perp (hull a {i})
  have hR : R < T := lt_of_le_not_ge inf_le_left
    (fun he => hi (mem_perp_hull.mp (he hV).2 i rfl))
  have hd' : finrank F₃ R = 1 := by
    have := finrank_lt_finrank_of_lt hR
    have hd := dim_inter T (perp (hull a {i}))
    rw [dimM] at hd
    have := dim_perp_hull a {i}
    have hl := width_le a {i}
    rw [Set.ncard_singleton] at hl
    unfold R at *;omega
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := R) (by rw [hd'];decide)
  obtain ⟨j,hj,U,hU,hu⟩ := h.detects (ht hX.1) hx
  have hxi := mem_perp_hull.mp hX.2 i rfl
  have hne : i ≠ j := by rintro rfl;exact hj hxi
  obtain ⟨Z,hz,hz0,hzi,hzj⟩ := pair_hidden a S h.dim hne
  refine ⟨Z,hz,?_,(rank_transpose _).symm.trans (rank_of_two_annihilators (X := Xᵀ) (Y := Y)
    (fun he => hY (by rw [he,Matrix.zero_mul])) (by simpa using hz0 : Zᵀ ≠ 0) (hy _ (ht hX.1) hxi) hU
    (hy _ hz (not_not.mp hzi)) (hu _ hz (not_not.mp hzj)))⟩
  intro hzt
  have he : F₃ ∙ Z = R := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ⟨hzt,mem_perp_hull.mpr (by
      intro k hk;rw [show k = i from hk];exact not_not.mp hzi)⟩)
    ((finrank_span_singleton hz0).trans hd'.symm)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (he.ge hX)
  apply hj;rw [Matrix.mul_smul,trace_smul,not_not.mp hzj,smul_zero]

theorem basis (h : AtWide a b c P s t S) :
    ∃ X Y Z : M F₃, X.rank = 1 ∧ Y.rank = 1 ∧ Z.rank = 1 ∧
      S = F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z := by
  obtain ⟨W,hw,hw'⟩ := nonzero_of_dim (A := S) (by rw [h.dim];decide)
  obtain ⟨T,ht,ht',_⟩ := plane_through h.dim hw hw'
  obtain ⟨X,hx,hx',hr⟩ := h.next_dyad ht ht'
  have hn : X ≠ 0 := by rintro rfl;exact hx' (zero_mem _)
  obtain ⟨R,hR,hR',hR''⟩ := plane_through h.dim hx hn
  obtain ⟨Y,hy,hy',hr'⟩ := h.next_dyad hR hR'
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have he : finrank F₃ ↥(F₃ ∙ X ⊔ F₃ ∙ Y) = 2 := by
    have hu : Y ∉ F₃ ∙ X := fun he => hy' ((span_singleton_le_iff_mem _ _).mpr hR'' he)
    rw [finrank_sup_span_singleton hu,finrank_span_singleton hn]
  obtain ⟨Z,hz,hz',hr''⟩ := h.next_dyad hl he
  refine ⟨X,Y,Z,hr,hr',hr'',(Submodule.eq_of_le_of_finrank_eq
    (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hz)) ?_).symm⟩
  rw [finrank_sup_span_singleton hz',he,h.dim]

theorem separate (h : AtWide a b c P s t S) (hx : X ∈ S) (hy : Y ∈ S)
    (hr : X.rank = 1) (hr' : Y.rank = 1) (ha : Apart F₃ X Y) :
    cPart X ≠ cPart Y := by
  intro he
  let L := F₃ ∙ X ⊔ F₃ ∙ Y
  let Q := rPart X ⊔ rPart Y
  have hp := (cPart_dim _).trans hr
  have hl : L ≤ byCols (cPart X) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (columns _))
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp he.ge))
  have hq : L ≤ byRows Q := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_left))
    ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_right))
  have hd : finrank F₃ Q ≤ 2 := (dim_join _ _).trans (by rw [rPart_dim,rPart_dim,hr,hr'])
  have ht : active a L ⊆ s := (active_mono _ (sup_le
    ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy))).trans h.scope.le
  have hb := width_drop b ht
  rw [h.full,h.eleven] at hb
  have hc : Cost I L 6 := fun _ _ _ _ H =>
    (Nat.mul_le_mul_left 3 ha.dim.ge).trans (H.on_ruling hp hl)
  have hc' := hc.joint (h.formula.computes (.refl _)) (.refl _) hl hq
  have hw : 6 + width c (active a L) + width b (active a L) ≤ (active a L).ncard + 3 + 6 :=
    hc'.trans (Nat.add_le_add (by rw [hp]) (Nat.mul_le_mul_left 3 hd))
  have hu := (h.caps.pencil h.formula hp hl ha.dim.ge rfl).1
  have hh := (h.caps.third h.formula.cycle.cycle h.length hp
    (h.formula.gives (seen_active a (show X ∈ L from
      (show F₃ ∙ X ≤ L from le_sup_left) (mem_span_singleton_self _)))).left_space).2.1
  change 10 ≤ (active a L).ncard at hu
  omega

theorem alone (h : AtWide a b c P s t S) (hx : X ∈ S) (hy : Y ∈ S)
    (hr : X.rank = 1) (hr' : Y.rank = 1) (ha : Apart F₃ X Y) (hi : i ∈ s \ t)
    (hix : i ∈ seen a X) (hiy : i ∈ seen a Y) : False := by
  have hn := h.separate hx hy hr hr' ha
  have hv : rPart Xᵀ ≠ rPart Yᵀ := by simpa [rPart] using hn
  have hz := different_rulings ((rank_transpose _).trans hr) ((rank_transpose _).trans hr')
    hv (Z := (c i)ᵀ) (flip_rows.mpr (by simpa [rPart] using h.short_label hi hx hix))
      (flip_rows.mpr (by simpa [rPart] using h.short_label hi hy hiy))
  exact h.formula.cycle.cycle.live22 h.length i (by simpa using hz)

end AtWide

structure AtBThree (a b c : I → M F₃) (P : Lines F₃) (s t : Set I) (S : Family F₃)
    (X Y Z : M F₃) : Prop extends AtWide a b c P s t S where
  rx : X.rank = 1
  ry : Y.rank = 1
  rz : Z.rank = 1
  basis_eq : S = F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z

namespace AtBThree

theorem rot (h : AtBThree a b c P s t S X Y Z) : AtBThree a b c P s t S Y Z X :=
  ⟨h.toAtWide,h.ry,h.rz,h.rx,by rw [h.basis_eq];ac_rfl⟩

theorem mem (h : AtBThree a b c P s t S X Y Z) : X ∈ S := by
  apply (span_singleton_le_iff_mem _ _).mp
  rw [h.basis_eq];exact le_sup_left.trans le_sup_left

theorem apart (h : AtBThree a b c P s t S X Y Z) : Apart F₃ X Y := by
  have hx : X ≠ 0 := by intro he;have := h.rx;rw [he,rank_zero] at this;omega
  have hz : Z ≠ 0 := by intro he;have := h.rz;rw [he,rank_zero] at this;omega
  refine ⟨hx,fun he => ?_⟩
  have hd := h.dim
  rw [h.basis_eq,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr he)] at hd
  have he := dim_join (F₃ ∙ X) (F₃ ∙ Z)
  rw [finrank_span_singleton hx,finrank_span_singleton hz,hd] at he
  omega

theorem cover (h : AtBThree a b c P s t S X Y Z) :
    s ⊆ seen a X ∪ seen a Y ∪ seen a Z := by
  rw [← h.scope,h.basis_eq]
  refine (active_join _ _ _).trans (Set.union_subset_union ?_ (active_line _ _).le)
  exact (active_join _ _ _).trans (by rw [active_line,active_line])

theorem nine (h : AtBThree a b c P s t S X Y Z) : 9 ≤ (seen a X ∪ seen a Y).ncard := by
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr h.mem)
    ((span_singleton_le_iff_mem _ _).mpr h.rot.mem)
  apply h.lower hl h.apart.dim
  rw [← h.apart.seen_union h.apart.dim
    (show X ∈ F₃ ∙ X ⊔ F₃ ∙ Y from (show F₃ ∙ X ≤ _ from le_sup_left) (mem_span_singleton_self _))
    (show Y ∈ F₃ ∙ X ⊔ F₃ ∙ Y from (show F₃ ∙ Y ≤ _ from le_sup_right) (mem_span_singleton_self _))]

theorem upper (h : AtBThree a b c P s t S X Y Z) :
    ((s \ t) ∩ seen a X).ncard ≤ 2 := by
  have h₁ : (s \ t) ∩ seen a X ⊆ s \ (seen a Y ∪ seen a Z) := by
    rintro i ⟨hi,hx⟩
    exact ⟨hi.1,fun he => he.elim
      (h.alone h.mem h.rot.mem h.rx h.ry h.apart hi hx)
      (h.alone h.mem h.rot.rot.mem h.rx h.rz h.rot.rot.apart.symm hi hx)⟩
  have := Set.ncard_mono h₁
  have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset (h.sub h.rot.mem) (h.sub h.rot.rot.mem))
  have := h.rot.nine
  have := h.size
  omega

theorem six (h : AtBThree a b c P s t S X Y Z) :
    (s \ t).ncard = 6 ∧ ((s \ t) ∩ seen a X).ncard = 2 := by
  let A := s \ t
  have he : A ⊆ (A ∩ seen a X ∪ A ∩ seen a Y) ∪ A ∩ seen a Z := by
    intro i hi
    rcases h.cover hi.1 with (hi'|hi')|hi'
    · exact .inl (.inl ⟨hi,hi'⟩)
    · exact .inl (.inr ⟨hi,hi'⟩)
    exact .inr ⟨hi,hi'⟩
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (A ∩ seen a X) (A ∩ seen a Y)
  have := h.count.1
  have := h.upper
  have := h.rot.upper
  have := h.rot.rot.upper
  unfold A at *
  omega

theorem outer (h : AtBThree a b c P s t S X Y Z) :
    ∃ U ∈ S, U.rank = 2 ∧ seen a U = s \ t := by
  obtain ⟨U,hU,hr,he⟩ := h.kernel
  have := h.formula.weight U
  have := h.six.1
  refine ⟨U,hU,hr,Set.eq_of_subset_of_ncard_le he ?_⟩
  unfold wt at *
  omega

theorem pair_size (h : AtBThree a b c P s t S X Y Z) : (seen a X ∪ seen a Y).ncard = 9 := by
  have h₁ : (s \ t) ∩ seen a Z ⊆ s \ (seen a X ∪ seen a Y) := by
    rintro i ⟨hi,hz⟩
    exact ⟨hi.1,fun he => he.elim
      (h.alone h.rot.rot.mem h.mem h.rz h.rx h.rot.rot.apart hi hz)
      (h.alone h.rot.rot.mem h.rot.mem h.rz h.ry h.rot.apart.symm hi hz)⟩
  have := Set.ncard_mono h₁
  have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset (h.sub h.mem) (h.sub h.rot.mem))
  have := h.nine
  have := h.size
  have := h.rot.rot.six.2
  omega

theorem not_square (h : AtBThree a b c P s t S X Y Z)
    (hq : finrank F₃ Q = 2) (hl : S ≤ byRows Q) : False := by
  have hh := (square_hyperplane_lb I h.plane hq (le_inf h.block hl) h.dim).input
    (h.formula.computes h.scope.le) hl
  rw [h.full,hq,h.eleven] at hh
  omega

theorem on_plane (h : AtBThree a b c P s t S X Y Z)
    (hq : finrank F₃ Q = 2) (hx : X ∈ byRows Q) {U : M F₃}
    (hu : U ∈ S) (he : seen a U = s \ t) (hu' : U ∈ byRows Q) : False := by
  obtain ⟨i,hi,hix⟩ := Set.nonempty_of_ncard_ne_zero
    (show ((s \ t) ∩ seen a X).ncard ≠ 0 by rw [h.six.2];decide)
  let d := trace (a i * U) / trace (a i * X)
  let V := U - d • X
  have hv : V ∈ S := sub_mem hu (smul_mem _ _ h.mem)
  have hc : V ∈ cut a S i := by
    refine ⟨hv,?_⟩
    change trace (a i * V) = 0
    simp [V,d,Matrix.mul_sub,div_mul_cancel₀ _ (show trace (a i * X) ≠ 0 from hix)]
  have hd : finrank F₃ (cut a S i) = 2 := by
    have := dim_cut a S (h.scope.ge hi.1)
    rw [h.dim] at this
    unfold cut;omega
  have hY : Y ∈ cut a S i :=
    ⟨h.rot.mem,not_not.mp (h.alone h.mem h.rot.mem h.rx h.ry h.apart hi hix)⟩
  have hZ : Z ∈ cut a S i :=
    ⟨h.rot.rot.mem,not_not.mp (h.alone h.mem h.rot.rot.mem h.rx h.rz h.rot.rot.apart.symm hi hix)⟩
  let k := (s \ t) \ ((s \ t) ∩ seen a X)
  have hk : k.ncard = 4 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (show (s \ t) ∩ seen a X ⊆ s \ t from Set.inter_subset_left)
    rw [h.six.1,h.six.2] at this
    unfold k;omega
  have ht : k ⊆ seen a V := by
    intro j hj
    have hz : trace (a j * X) = 0 := by_contra fun hh => hj.2 ⟨hj.1,hh⟩
    have hh := he.ge hj.1
    simpa [seen,V,Matrix.mul_sub,hz] using hh
  have hr : V.rank = 2 := by
    have hp := rank_le_cols (h.block hv)
    rw [h.plane] at hp
    have h₀ : V ≠ 0 := by
      intro h₀
      have := Set.ncard_mono ht
      simp [hk,h₀,seen] at this
    have := rank_nonzero h₀
    by_contra hn
    have hr : finrank F₃ (cPart V) = 1 := (cPart_dim _).trans (by omega)
    have hh := Residual.col_cap h.formula.cycle.cycle h.length hr
      (show hull c k ≤ byCols (cPart V) from
        hull_le.mpr fun _ hj => h.short_label hj.1 hv (ht hj))
    omega
  have hl := High.pair_square hY hZ hd h.rot.apart h.ry h.rz hc hr
  have hV : V ∈ byRows Q := sub_mem hu' (smul_mem _ _ hx)
  apply h.not_square hq
  have hu : cut a S i ≤ byRows Q :=
    hl.trans (inf_le_right.trans (rows_sub (rPart_le.mpr hV)))
  rw [h.basis_eq]
  exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr (hu hY))) ((span_singleton_le_iff_mem _ _).mpr (hu hZ))

theorem seven (h : AtBThree a b c P s t S X Y Z) : 7 ≤ wt a X := by
  by_contra! hsmall
  have hw : wt a X = 5 := by
    have := h.heavy X h.mem h.apart.1
    have := h.caps.dyad h.formula h.length h.rx
    omega
  have hh := (h.formula.five_width h.length h.rx hw).1
  obtain ⟨U,hu,_,he⟩ := h.outer
  let R := F₃ ∙ X ⊔ F₃ ∙ U
  have hx : X ∈ R := (le_sup_left : F₃ ∙ X ≤ R) (mem_span_singleton_self _)
  have hU : U ∈ R := (le_sup_right : F₃ ∙ U ≤ R) (mem_span_singleton_self _)
  have ht : active a R ⊆ (s \ t) ∪ seen a X := by
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line,he,Set.union_comm]
  have hl := (h.formula.computes ht).right_dim
  have hd := width_drop b (show seen a X ⊆ (s \ t) ∪ seen a X from Set.subset_union_right)
  have hk := Set.ncard_union_add_ncard_inter (s \ t) (seen a X)
  rw [h.six.1,h.six.2] at hk
  unfold wt at hw
  obtain ⟨Q,hq,hR⟩ := AtCaps.in_plane (show finrank F₃ (rightDirs R) ≤ 2 by omega)
  exact h.on_plane hq (right_min.mp hR hx) hu he (right_min.mp hR hU)

theorem impossible (h : AtBThree a b c P s t S X Y Z) : False := by
  let R := F₃ ∙ X ⊔ F₃ ∙ Y
  have hx : X ∈ R := (le_sup_left : F₃ ∙ X ≤ R) (mem_span_singleton_self _)
  have hy : Y ∈ R := (le_sup_right : F₃ ∙ Y ≤ R) (mem_span_singleton_self _)
  have hh : (active a R).ncard = 9 := by rw [← h.apart.seen_union h.apart.dim hx hy,h.pair_size]
  have hp := h.caps.no_pure h.formula h.apart.dim hh.le h.apart hx hy
  obtain ⟨hr,hr'⟩ := High.split_ranks hp hx hy h.apart.dim h.apart h.rx h.ry
  have hl := High.pair_square hx hy h.apart.dim h.apart h.rx h.ry (add_mem hx hy) hr
  have := h.caps.rank_two_sum h.formula ((cPart_dim _).trans hr) ((rPart_dim _).trans hr)
    (hl (add_mem hx hy)) (hl (sub_mem hx hy)) hr hr' (by rw [High.pm_union,h.pair_size];decide)
  have := h.seven
  have := h.rot.seven
  have := four_weights a X Y
  have := h.pair_size
  omega

end AtBThree

theorem AtTrip.narrow (h : AtTrip a b c P s S) :
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ S ≤ rectangle P Q := by
  have hh : width b s ≠ 9 := by
    intro he
    obtain ⟨t,H⟩ := h.wide he
    obtain ⟨X,Y,Z,hx,hy,hz,hb⟩ := H.basis
    exact (show AtBThree a b c P s t S X Y Z from ⟨H,hx,hy,hz,hb⟩).impossible
  have := (h.formula.computes h.scope.le).right_dim
  have := width_le_dim b s
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (rightDirs S) ≤ 2 by omega)
  exact ⟨_,hq,le_inf h.block (right_min.mp hl)⟩

/-- The triangle argument uses only the physical bound eight and
the ten-position lower bound for pencils in a ruling. -/
structure TriangleBounds (I : Type) [Fintype I] : Prop where
  physical : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard ≤ 8
  pencil : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 1 → S ≤ byCols P → 2 ≤ finrank F₃ S →
    active a S = s → 10 ≤ s.ncard

namespace TriangleBounds

theorem physical_col (h : TriangleBounds I) (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a s ≤ byCols P) : s.ncard ≤ 8 := by
  apply h.physical hf.flip hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ht

theorem square_cost (h : TriangleBounds I) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hc : Cost I S 9) (hx : X ∈ S) (hr : X.rank = 2)
    (hs : active a S ⊆ s) : 11 ≤ s.ncard := by
  let t := active a S
  have H := hf.computes (Set.Subset.refl t)
  have he := hc.joint H (.refl _) (hl.trans inf_le_left) (hl.trans inf_le_right)
  have h₀ := hc H
  have hb : 7 ≤ width b t := by
    by_contra! hsmall
    have hu := (H hx).right_space
    have hq' := (rPart_dim _).trans hr
    have := h.physical hf.cycle hq' (Submodule.eq_of_le_of_finrank_le hu
      (by rw [rows_dim,hq'];exact Nat.le_of_lt_succ hsmall)).ge
    omega
  have hc' : 7 ≤ width c t := by
    by_contra! hsmall
    have hu := (H hx).left_space
    have hp' := (cPart_dim _).trans hr
    have := h.physical_col hf.cycle.cycle hp' (Submodule.eq_of_le_of_finrank_le hu
      (by rw [cols_dim,hp'];exact Nat.le_of_lt_succ hsmall)).ge
    omega
  rw [hp,hq] at he
  have : t.ncard ≤ s.ncard := Set.ncard_mono hs
  omega

theorem pure_triangle (h : TriangleBounds I) (H : TriangleData a b c X Y Z)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hx : X ∈ rectangle P Q) (hy : Y ∈ rectangle P Q) (hz : Z ∈ rectangle P Q)
    (hs : (triSupport a X Y Z).ncard ≤ 11) : triPure a X Y Z := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  let d := -(trace (a i * Y)) / trace (a i * Z)
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hi.1) hi'.1
  let U := Y + d • Z
  let T := F₃ ∙ X ⊔ F₃ ∙ U
  have hx' : X ∈ T := mem_sup_left (mem_span_singleton_self _)
  have hu : U ∈ T := mem_sup_right (mem_span_singleton_self _)
  have hl : T ≤ rectangle P Q := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr (add_mem hy (smul_mem _ _ hz)))
  have he : active a T ⊆ triSupport a X Y Z \ {i} := by
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line]
    refine Set.union_subset ?_ ?_
    · exact fun j hj => ⟨.inl (.inl hj),fun e => hi.2 ((show j = i from e) ▸ hj)⟩
    intro j hj
    have h₀ : j ∈ seen a Y ∨ j ∈ seen a Z := by
      by_contra hn
      obtain ⟨ha,hb⟩ := not_or.mp hn
      apply hj
      rw [show U = _ from rfl,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,
        not_not.mp ha,not_not.mp hb,smul_zero,add_zero]
    refine ⟨h₀.imp Or.inr Or.inr,fun h => hj ?_⟩
    rw [show j = i from h,show U = _ from rfl,Matrix.mul_add,trace_add,Matrix.mul_smul,
      trace_smul,smul_eq_mul,show d = _ from rfl,div_mul_cancel₀ _ hi'.1,add_neg_cancel]
  have hr : U.rank = 2 := by
    obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := H.frame
    have hh := pair_dyads_rank hp.symm (hq.rescale hd)
    rwa [show dy p (d • y) = d • dy p y from vecMulVec_smul _ _ _] at hh
  have hc : Cost I T 9 := by
    intro a' b' c' s' h'
    obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := H.frame
    obtain ⟨u,hyu,hqu⟩ := hq.symm.dual_first
    obtain ⟨v,hqv,_⟩ := hq.dual_first
    have hm : U *ᵥ u = d • p := by
      unfold U;rw [add_mulVec];simp [dy,vecMulVec_mulVec,hqu,hyu,smul_mulVec]
    have hw : dy p q *ᵥ u = 0 := by simp [dy,vecMulVec_mulVec,hqu]
    have hv : dy p q *ᵥ (d • v) = d • p := by simp [dy,vecMulVec_mulVec,hqv,mulVec_smul]
    have := corner_relations (h' hu) (h' hx') hm hw hv (smul_ne_zero hd hp.1)
    have := synth_dim c' s'
    have := (h' hu).c_width
    omega
  have := h.square_cost H.formula hp hq hl hc hu hr he
  have := delete_size (show i ∈ triSupport a X Y Z from .inl (.inr hi.1))
  omega

theorem tri_arm (h : TriangleBounds I) (H : TriangleData a b c X Y Z) :
    10 ≤ (triPair a X Z).ncard ∧ 7 ≤ width b (triPair a X Z) := by
  have hc := (h.pencil H.formula ((cPart_dim _).trans H.center)
    H.side.2 H.side.1.dim.ge H.pair_scope)
  refine ⟨hc,?_⟩
  have he := (H.formula.gives (show seen a X ⊆ triPair a X Z from Set.subset_union_left)).right_space
  have hh := (H.formula.gives (show seen a Z ⊆ triPair a X Z from Set.subset_union_right)).right_space
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := H.frame
  rw [rPart_dy hp.1] at he hh
  have hl := sup_le he hh
  rw [← rows_sup] at hl
  by_contra! hsmall
  have := h.physical H.formula.cycle hq.dim (Submodule.eq_of_le_of_finrank_le hl
    (by rw [rows_dim,hq.dim];exact Nat.le_of_lt_succ hsmall)).ge
  omega

theorem no_triangle (h : TriangleBounds I) (H : TriangleData a b c X Y Z)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hx : X ∈ rectangle P Q) (hy : Y ∈ rectangle P Q) (hz : Z ∈ rectangle P Q)
    (hs : (triSupport a X Y Z).ncard ≤ 11) : False := by
  obtain ⟨hl,hw⟩ := h.tri_arm H
  have hr := h.tri_arm H.flip
  rw [triPair_flip,flip_width] at hr
  have ho := h.pure_triangle H hp hq hx hy hz hs
  have he := H.exact_of_size ho (by omega)
  have := he.branches
  have := ho.card
  have := triPair_size a X Y
  have := triPair_size a X Z
  omega

end TriangleBounds

namespace AtCaps

theorem triangles (h : AtCaps I) : TriangleBounds I where
  physical := fun hf hp hh => (h.physical hf hp hh).trans (by decide)
  pencil := fun hf hp hl hd ha => (h.pencil hf hp hl hd ha).1

theorem split (h : AtCaps I) (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 2)
    (hs : active a S ⊆ s) (hm : s.ncard ≤ 10) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  by_contra! hn
  have hc := nonsecant_cost I hp hq hl hd (by
    intro X hx hr Y hy hr'
    by_contra hn'
    exact hn X hx Y hy hr hr' ⟨by rintro rfl;simp at hr,hn'⟩)
  obtain ⟨X,hx,hx'⟩ : ∃ X ∈ S, X.rank = 2 := by
    by_contra! h'
    have h₁ (X) (hx : X ∈ S) (hx' : X ≠ 0) : X.rank = 1 := by
      have := rank_nonzero hx'
      have := rank_le_cols (hl hx).1
      have := h' _ hx
      omega
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    exact hn X hx Y hy (h₁ _ hx hxy.1) (h₁ _ hy hxy.symm.1) hxy
  have := h.triangles.square_cost hf hp hq hl hc hx hx' hs
  omega

end AtCaps

theorem AtCaps.three_fives (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hz : Z.rank = 1)
    (hx5 : wt a X = 5) (hy5 : wt a Y = 5) (hz5 : wt a Z = 5)
    (hxy : Apart F₃ X Y) (hxz : Apart F₃ X Z) (hyz : Apart F₃ Y Z) :
    12 ≤ (seen a X ∪ seen a Y ∪ seen a Z).ncard := by
  have := h.union_five hf hn hxy hx hy hx5 hy5
  have := h.union_five hf hn hxz hx hz hx5 hz5
  have := h.union_five hf hn hyz hy hz hy5 hz5
  have := Set.ncard_union_add_ncard_inter (seen a X) (seen a Z)
  have := Set.ncard_union_add_ncard_inter (seen a Y) (seen a Z)
  have he := Set.ncard_union_add_ncard_inter (seen a X ∪ seen a Y) (seen a Z)
  rw [Set.union_inter_distrib_right] at he
  have := Set.ncard_union_le (seen a X ∩ seen a Z) (seen a Y ∩ seen a Z)
  unfold wt at *
  omega

namespace AtTrip

theorem cut_pair (h : AtTrip a b c P s S) (hi : i ∈ active a S) :
    ∃ X ∈ cut a S i, ∃ Y ∈ cut a S i, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  obtain ⟨Q,hq,hl⟩ := h.narrow
  have hd : finrank F₃ (cut a S i) = 2 := by
    have := dim_cut a S hi
    have := h.dim
    unfold cut;omega
  apply h.caps.split h.formula h.plane hq (cut_le.trans hl) hd (s := s \ {i})
  · rintro j ⟨X,hX,hx⟩
    refine ⟨h.scope.le ⟨_,hX.1,hx⟩,fun h => hx ?_⟩
    rw [show j = i from h];exact hX.2
  rw [Set.ncard_sdiff_singleton_of_mem (h.scope.le hi),h.eleven]

variable {W : M F₃}

theorem sum (h : AtTrip a b c P s S) (hv : FourVertices S X Y Z W) :
    wt a X + wt a Y + wt a Z + wt a W ≤ 22 := by
  have := hv.sum_le h.scope.le (hv.two_vanish (fun _ hi => h.cut_pair hi))
  rwa [h.eleven] at this

omit [Fintype I] in
theorem different (hx : X.rank = 1) (hr : (X + Y).rank = 2) : Apart F₃ X Y := by
  refine ⟨by rintro rfl;simp at hx,fun hy => ?_⟩
  have he : F₃ ∙ X ≤ byCols (cPart X) := (span_singleton_le_iff_mem _ _).mpr (columns _)
  have := rank_le_cols (add_mem (columns X) (he hy))
  rw [cPart_dim] at this
  omega

omit [Fintype I] in
theorem across (hh : X + Y + Z + W = 0) (hr : (X + Y).rank = 2) :
    (Z + W).rank = 2 := by
  have he : Z + W = -(X+Y) := by rw [← add_eq_zero_iff_eq_neg];rw [add_comm,← add_assoc,hh]
  have h₁ := rank_le_cols (neg_mem (columns (X + Y)))
  have h₂ := rank_le_cols (neg_mem (columns (Z + W)))
  rw [← he,cPart_dim] at h₁
  rw [cPart_dim,he,neg_neg] at h₂
  rw [he] at *
  omega

theorem large (h : AtTrip a b c P s S) (hx : X ∈ S) (hr : X.rank = 1) :
    wt a X = 5 ∨ 7 ≤ wt a X := by
  have := h.heavy X hx (by rintro rfl;simp at hr)
  have := h.caps.dyad h.formula h.length hr
  omega

theorem three (h : AtTrip a b c P s S) (hx : X ∈ S) (hy : Y ∈ S) (hz : Z ∈ S)
    (rx : X.rank = 1) (ry : Y.rank = 1) (rz : Z.rank = 1)
    (rxy : (X+Y).rank = 2) (rxz : (X+Z).rank = 2) (ryz : (Y+Z).rank = 2) :
    7 ≤ wt a X ∨ 7 ≤ wt a Y ∨ 7 ≤ wt a Z := by
  by_contra! hm
  have he := h.caps.three_fives h.formula h.length rx ry rz
    ((h.large hx rx).resolve_right (by omega)) ((h.large hy ry).resolve_right (by omega))
    ((h.large hz rz).resolve_right (by omega))
    (different rx rxy) (different rx rxz) (different ry ryz)
  have := he.trans (Set.ncard_mono (Set.union_subset
    (Set.union_subset (h.sub hx) (h.sub hy)) (h.sub hz)))
  have := h.size
  omega

end AtTrip

theorem AtTrip.impossible (h : AtTrip a b c P s S) : False := by
  obtain ⟨Q,hq,hl⟩ := h.narrow
  rcases rectangle_section h.plane hq hl h.dim with ⟨p,x,q,y,hf⟩|⟨X,Y,Z,W,hv⟩
  · have H : TriangleData a b c (dy p q) (dy x q) (dy p y) :=
      ⟨h.formula,h.length,p,x,q,y,hf.px,hf.qy,rfl,rfl,rfl⟩
    exact h.caps.triangles.no_triangle H h.plane hq (hl hf.center) (hl hf.hor) (hl hf.ver)
      ((Set.ncard_mono (Set.union_subset
        (Set.union_subset (h.sub hf.center) (h.sub hf.hor))
        (Set.union_subset (h.sub hf.center) (h.sub hf.ver)))).trans h.size)
  obtain ⟨hx,hy,hz,hw⟩ := hv.inside
  obtain ⟨rx,ry,rz,rw⟩ := hv.ranks
  obtain ⟨xy,xz,xw⟩ := hv.pairs
  have zw := AtTrip.across hv.total xy
  have yw := AtTrip.across (Z := Y) (W := W) (by rw [← hv.total];ac_rfl) xz
  have yz := AtTrip.across (Z := Y) (W := Z) (by rw [← hv.total];ac_rfl) xw
  have := h.three hx hy hz rx ry rz xy xz yz
  have := h.three hx hy hw rx ry rw xy xw yw
  have := h.three hx hz hw rx rz rw xz xw zw
  have := h.three hy hz hw ry rz rw yz yw zw
  have := h.large hx rx
  have := h.large hy ry
  have := h.large hz rz
  have := h.large hw rw
  have := h.sum hv
  omega

theorem AtCaps.heavy_twelve (h : AtCaps I) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : 3 ≤ finrank F₃ S) (hs : active a S ⊆ s)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X) : 12 ≤ s.ncard := by
  by_contra! hsmall
  have := (h.block hf hp hl hs).2.1
  exact (show AtTrip a b c P (active a S) S from
    ⟨h,hf,hn,hp,hl,by omega,rfl,(Set.ncard_mono hs).trans (by omega),hu⟩).impossible

namespace AtCaps

theorem spread_five (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hx : X.rank = 1) (hw : wt a X = 5) (hl : X ∈ byCols P)
    (hy : Y.rank = 2) (hy' : Y ∈ byCols P) (hv : 7 ≤ wt a Y)
    (hs : (seen a X ∪ seen a Y).ncard = 9) :
    7 ≤ width c (seen a Y) := by
  have ht := (hf.gives (Set.Subset.refl (seen a Y))).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy') ((cPart_dim _).trans (hy.trans hp.symm))] at ht
  by_contra! hsmall
  have hc := (Submodule.eq_of_le_of_finrank_le ht
    (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
  have he : (seen a X \ seen a Y).ncard ≤ 2 := by
    have := Set.ncard_sdiff_add_ncard (seen a X) (seen a Y)
    unfold wt at *
    omega
  have hh : hull c (seen a X ∪ seen a Y) ≤ byCols P := by
    rw [hull_union_eq];exact sup_le (hf.five_leak hn hx hw hl hc he) hc
  have := h.physical' hf.cycle.cycle hp hh
  omega

theorem no_seven (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hx : X.rank = 1) (hw : wt a X = 5) (hl : X ∈ rectangle P Q)
    (hy : Y.rank = 2) (hy' : Y ∈ rectangle P Q) (hv : 7 ≤ wt a Y)
    (hs : (seen a X ∪ seen a Y).ncard = 9) :
    8 ≤ wt a Y := by
  have := h.spread_five hf hn hp hx hw hl.1 hy hy'.1 hv hs
  have hh := h.spread_five hf.flip hn hq ((rank_transpose _).trans hx)
    ((wt_transpose _ _).trans hw) (flip_cols.mpr hl.2) ((rank_transpose _).trans hy)
    (flip_cols.mpr hy'.2) (by rwa [wt_transpose]) (by rwa [seen_transpose,seen_transpose])
  rw [seen_transpose,flip_width] at hh
  have := hf.factor_rank Y
  omega

theorem split_nine (h : AtCaps I) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (hs : active a S = s) (hm : s.ncard = 9) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  have hc := hf.computes hs.le
  have hr : finrank F₃ (rightDirs S) ≤ 2 := by
    by_contra! hlarge
    have := hc.right_dim
    have := width_le b s
    have ht : Cost I S 9 := fun _ b₀ _ t H =>
      (by have := H.right_dim;have := width_le b₀ t;omega)
    have hh := ht.output hc (cols_sends hl)
    rw [cols_dim,hp] at hh
    by_cases h₁ : ∃ X ∈ S, X.rank = 2
    · obtain ⟨X,hx,hx'⟩ := h₁
      have := h.physical' hf.cycle.cycle ((cPart_dim _).trans hx')
        (Submodule.eq_of_le_of_finrank_le (hc hx).left_space
          (by rw [cols_dim,cPart_dim,hx'];change width c s ≤ _;omega)).ge
      omega
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    have hno := h.no_pure hf hd (by rw [hs,hm]) hxy hx hy
    apply hno
    intro W hW hw
    have := rank_nonzero hw
    have := rank_le_cols (hl hW)
    have := show W.rank ≠ 2 from fun he => h₁ ⟨W,hW,he⟩
    omega
  obtain ⟨Q,hq,hR⟩ := in_plane hr
  exact h.split hf hp hq (le_inf hl (right_min.mp hR)) hd hs.le (by omega)

theorem pair_nine (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 9)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X)
    (h₆ : ∀ X ∈ S, X.rank = 2 → 7 ≤ wt a X)
    (hx : X ∈ S) (hy : Y ∈ S) (hr : X.rank = 1) (hr' : Y.rank = 1)
    (ha : Apart F₃ X Y) : wt a X = 5 ∧ wt a Y = 5 := by
  obtain ⟨hp,hm⟩ := High.split_ranks (h.no_pure hf hd hs.le ha hx hy) hx hy hd ha hr hr'
  have hn' := h₆ _ (add_mem hx hy) hp
  have hm' := h₆ _ (sub_mem hx hy) hm
  have he := four_weights a X Y
  rw [ha.seen_union hd hx hy,hs] at he
  have := hu X hx ha.1
  have := hu Y hy ha.ne
  have := h.dyad hf hn hr
  have := h.dyad hf hn hr'
  by_contra hsmall
  have hxy : wt a X = 5 ∨ wt a Y = 5 := by omega
  have hL := High.pair_square hx hy hd ha hr hr' (add_mem hx hy) hp
  have hc := (cPart_dim _).trans hp
  have hd' := (rPart_dim _).trans hp
  have hv : ∀ D ∈ S, D.rank = 1 → wt a D = 5 →
      Apart F₃ D (X+Y) → Apart F₃ D (X-Y) → False := by
    intro D hD hr hw hap ham
    have := h.no_seven hf hn hc hd' hr hw (hL hD) hp (hL (add_mem hx hy)) hn'
      (by rw [hap.seen_union hd hD (add_mem hx hy),hs])
    have := h.no_seven hf hn hc hd' hr hw (hL hD) hm (hL (sub_mem hx hy)) hm'
      (by rw [ham.seen_union hd hD (sub_mem hx hy),hs])
    omega
  rcases hxy with hh|hh
  · exact hv _ hx hr hh ha.plus ha.minus
  apply hv _ hy hr' hh
  · rw [add_comm];exact ha.symm.plus
  exact ⟨ha.ne,fun h => ha.symm.2 (by simpa using add_mem h (mem_span_singleton_self Y))⟩

theorem two_nine (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 9)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X)
    (h₆ : ∀ X ∈ S, X.rank = 2 → 7 ≤ wt a X) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y ∧
      wt a X = 5 ∧ wt a Y = 5 := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := h.split_nine hf hp hl hd rfl hs
  exact ⟨_,hx,_,hy,hr,hr',ha,h.pair_nine hf hn hd hs hu h₆ hx hy hr hr' ha⟩

end AtCaps

end

end Lemmata.MatmulRank23.Ternary
