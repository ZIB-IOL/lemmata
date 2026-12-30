module

public import Lemmata.MatmulRank23.Ternary.ConfinedTests1

/-!
# Constraints on tests supported on the groups (2 of 2)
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

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

/- Sg denotes the group together with the zero positions. -/
local notation "Sg" => s \ (u \ g)
/- Bg denotes the B tests supported there on the exterior. -/
local notation "Bg" => perp (hull b (u \ g))
/- Ag denotes the corresponding A tests in the block. -/
local notation "Ag" => omitOn a (byCols P) (u \ g)

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem nine_or_less : (Sg).ncard ≤ 9 := by
  have hh := h.estimate;dsimp only at hh
  have := h.at_most_three;have := h.zone;omega

theorem seven_or_more (hx : X ∈ (byCols P)) (hr : X.rank = 2) : 7 ≤ wt a X := by
  by_contra! hsmall
  have := h.formula.weight X
  have := (Set.ncard_mono (h.six_only hx hr (by omega))).trans h.at_most_four
  unfold wt at *;omega

end AtGroup

structure AtDouble (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  four_on_rest : readWidth a (byCols P) (u \ g) = 4

namespace AtDouble

variable (h : AtDouble a b c Z₀ i P s u T g)
include h

theorem two_tests : finrank F₃ Ag = 2 := by
  have := read_sum a (byCols P) (u \ g);have := h.six;have := h.four_on_rest
  unfold omitOn;omega

theorem at_least_nine : 9 ≤ (active a Ag).ncard :=
  h.caps.heavy_nine h.formula h.length h.two_tests (Set.Subset.refl _)
    (fun A hA => h.heavy A hA.1)

theorem used_double : active a Ag = Sg :=
  Set.eq_of_subset_of_ncard_le (h.shortened _) (h.nine_or_less.trans h.at_least_nine)

theorem nine : (Sg).ncard = 9 := h.nine_or_less.antisymm (h.used_double ▸ h.at_least_nine)

theorem three : finrank F₃ Bg = 3 := by
  have hh := h.estimate;dsimp only at hh
  have := h.zone;have := h.at_most_three;have := h.nine;omega

theorem rest : (u \ g).ncard = 10 := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show (u \ g) ⊆ s from Set.sdiff_subset.trans h.sub)
  have := h.nine;have := h.outside;omega

end AtDouble

structure AtSides (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (j : I) : Prop
    extends AtDouble a b c Z₀ i P s u T g where
  x_here : X ∈ (omitOn a (byCols P) (u \ g))
  y_here : Y ∈ (omitOn a (byCols P) (u \ g))
  x_dyad : X.rank = 1
  y_dyad : Y.rank = 1
  apart : Apart F₃ X Y
  x_five : wt a X = 5
  y_five : wt a Y = 5
  inter : (seen a X) ∩ (seen a Y) = {j}

theorem AtDouble.sides (h : AtDouble a b c Z₀ i P s u T g) :
    ∃ X Y j, AtSides a b c Z₀ i P s u T g X Y j := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha,hw,hw'⟩ :=
    h.caps.two_nine h.formula h.length h.plane inf_le_left h.two_tests
      (h.used_double ▸ h.nine) (fun _ ha => h.heavy _ ha.1) (fun _ ha => h.seven_or_more ha.1)
  have he := (ha.seen_union h.two_tests hx hy a).trans h.used_double
  have hh := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  rw [he,h.nine] at hh
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show ((seen a X) ∩ (seen a Y)).ncard = 1 by unfold wt at *;omega)
  exact ⟨_,_,_,h,hx,hy,hr,hr',ha,hw,hw',hj⟩

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem swap : AtSides a b c Z₀ i P s u T g Y X j :=
  ⟨h.toAtDouble,h.y_here,h.x_here,h.y_dyad,h.x_dyad,h.apart.symm,h.y_five,h.x_five,
    (Set.inter_comm _ _).trans h.inter⟩

theorem cover : (seen a X) ∪ (seen a Y) = Sg :=
  (h.apart.seen_union h.two_tests h.x_here h.y_here a).trans h.used_double

theorem in_x : j ∈ (seen a X) := (h.inter.ge (Set.mem_singleton j)).1

theorem x_inside : (seen a X) ⊆ Sg := Set.subset_union_left.trans h.cover.le

theorem col_ne : cPart X ≠ cPart Y :=
  h.caps.no_match h.formula h.length h.x_dyad h.y_dyad h.x_five h.y_five h.apart

theorem split_cols : (byCols (cPart X)) ⊔ (byCols (cPart Y)) = (byCols P) :=
  AtCaps.columns_join h.plane h.x_dyad h.y_dyad h.col_ne h.x_here.1 h.y_here.1

theorem x_four : ((seen a X) \ {j}).ncard = 4 := by
  rw [Set.ncard_sdiff_singleton_of_mem h.in_x,← wt,h.x_five]

theorem rows_ne : rPart X ≠ rPart Y := by
  intro he
  have hh : Ag ≤ (byRows (rPart X)) := by
    rw [← h.apart.basis h.two_tests h.x_here h.y_here]
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (row_space _)) ?_
    rw [he];exact (span_singleton_le_iff_mem _ _).mpr (row_space _)
  have := h.caps.pencil' h.formula ((rPart_dim _).trans h.x_dyad) hh h.two_tests.ge h.used_double.le
  have := h.nine;omega

theorem on_j (hk : k ∈ (seen a X)) (hk' : k ∈ (s \ u)) : c k ∈ (byCols (cPart X)) := by
  obtain ⟨l,hl,hg⟩ : ∃ l ∈ (seen a X), l ∈ u := by
    by_contra! hno
    have := (Set.ncard_mono (show (seen a X) ⊆ (s \ u) from fun l hl => ⟨(h.x_inside hl).1,hno l hl⟩)).trans
      h.at_most_four
    have := h.x_five;unfold wt at *;omega
  exact h.on_five h.x_here.1 h.x_dyad h.x_five hl hg hk hk'

theorem center : j ∈ g := by
  have hu : j ∈ u := by
    by_contra hj
    have hh : j ∈ (s \ u) := ⟨(h.x_inside h.in_x).1,hj⟩
    exact h.formula.cycle.cycle.live22 h.length _ (Submodule.disjoint_def.mp
      (AtCaps.columns_meet h.x_dyad h.y_dyad h.col_ne) _ (h.on_j h.in_x hh)
        (h.swap.on_j h.swap.in_x hh))
  exact by_contra fun hp => (h.x_inside h.in_x).2 ⟨hu,hp⟩

theorem outside : c j ∉ (byCols P) := fun ht =>
  (h.on_zero (h.out h.center)).mpr ht (h.small h.center)

theorem c_x : hull c (seen a X) = (byCols (cPart X)) ⊔ F₃ ∙ c j := by
  have hc : (byCols (cPart X)) ≤ (byCols P) := cols_sub (cPart_le.mpr h.x_here.1)
  apply Eq.symm
  refine eq_of_le_of_finrank_eq (sup_le (h.formula.gives (Set.Subset.refl _)).left_space
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c h.in_x))) ?_
  rw [dim_extend (fun ht => h.outside (hc ht)),cols_dim,cPart_dim,h.x_dyad,
    ← width,(h.formula.five_width h.length h.x_dyad h.x_five).2]

theorem x_inside_s : ((seen a X) \ {j}) ⊆ s := Set.sdiff_subset.trans (h.x_inside.trans Set.sdiff_subset)

theorem x_only : Disjoint ((seen a X) \ {j}) (seen a Y) :=
  Set.disjoint_left.mpr fun _ hl hh => hl.2 (h.inter.le ⟨hl.1,hh⟩)

theorem x_col : (byCols (cPart X)) ≤ (byCols P) := cols_sub (cPart_le.mpr h.x_here.1)

theorem short_set : s \ ((seen a X) ∪ (u \ g)) = ((seen a Y) \ {j}) := by
  ext l
  have hc := Set.ext_iff.mp h.cover l
  have hu := Set.ext_iff.mp h.inter l
  grind

theorem short_w (hz : Z ∈ (perp (hull c (seen a X))) ⊓ perp (hull c (u \ g))) : seen c Z ⊆ sᶜ ∪ ((seen a Y) \ {j}) := by
  rw [← h.short_set]
  refine fun l hl => or_iff_not_imp_left.mpr fun hs => ⟨not_not.mp hs,?_⟩
  exact fun hp => hp.elim (fun h => hl (mem_perp_hull.mp hz.1 _ h))
    (fun h => hl (mem_perp_hull.mp hz.2 _ h))

theorem short_v (hz : Z ∈ (perp (hull c (seen a X))) ⊓ perp (hull c (u \ g))) : Z ∈ perp (byCols P) := by
  by_contra hn
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ P, Z *ᵥ q ≠ 0 := by
    by_contra! hzero
    apply hn
    rw [perp_cols];exact mem_rows.mpr fun k p hp => congrFun (hzero p hp) k
  let L := F₃ ∙ (Z *ᵥ q)
  have he : byCols L ≤ hull b (seen a Y) := by
    refine cols_le_iff.mpr ?_
    intro r hr t
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hr
    rw [dy,smul_vecMulVec]
    apply smul_mem
    rw [← mul_vecMulVec]
    refine hull_mono _ ?_ (h.formula.cycle.cycle.inter_product (h.short_w hz)
      ((seen_active a (dy_cols hq t)).trans h.outer.le))
    exact fun _ hl => (hl.1.resolve_left (not_not.mpr hl.2)).1
  have ht := (h.formula.gives (Set.Subset.refl (seen a Y))).right_space
  have hd := finrank_sup_add_finrank_inf_eq (byCols L) (byRows (rPart Y))
  have hm := finrank_mono (sup_le he ht)
  have hh : finrank F₃ (byCols L ⊓ (byRows (rPart Y)) : Family F₃) = 1 := by
    change finrank F₃ (rectangle L (rPart Y)) = 1
    unfold L
    rw [line_rect (finrank_span_singleton hq'),rPart_dim,h.y_dyad]
  rw [hh,cols_dim,rows_dim,rPart_dim,h.y_dyad,show finrank F₃ L = 1 from finrank_span_singleton hq'] at hd
  rw [← width,(h.formula.five_width h.length h.y_dyad h.y_five).1] at hm
  omega

theorem four_w : 4 ≤ readWidth c (perp (hull c (seen a X))) (u \ g) := by
  let L := (perp (hull c (seen a X))) ⊓ perp (hull c (u \ g))
  have he : finrank F₃ L ≤ 1 := by
    by_contra! hlarge
    have hu := h.caps.pencil' h.formula.cycle.cycle h.line
      (show L ≤ byRows (normal P) by
        rw [← perp_cols];exact fun _ ht => h.short_v ht) hlarge
      (show active c L ⊆ sᶜ ∪ ((seen a Y) \ {j}) by rintro l ⟨Z,hZ,hl⟩;exact h.short_w hZ hl)
    have := Set.ncard_union_le sᶜ ((seen a Y) \ {j})
    have := h.inside;have := h.swap.x_four;omega
  have hh := read_sum c (perp (hull c (seen a X))) (u \ g)
  have := dim_perp_hull c (seen a X);have := (h.formula.five_width h.length h.x_dyad h.x_five).2
  unfold L at he;omega

theorem two_x : readWidth a (byCols (cPart X)) (u \ g) = 2 := by
  have hm : Ag ⊓ (byCols (cPart X)) ≤ F₃ ∙ X := by
    rintro A ⟨ha,hA⟩
    obtain ⟨x,y,rfl⟩ := h.apart.expand h.two_tests h.x_here h.y_here ha
    have hv : y • Y ∈ (byCols (cPart X)) := by simpa only [add_sub_cancel_left] using sub_mem hA (smul_mem (byCols (cPart X)) x (columns X))
    have hz := Submodule.disjoint_def.mp (AtCaps.columns_meet h.x_dyad h.y_dyad h.col_ne)
      _ hv (smul_mem _ _ (columns Y))
    rw [hz,add_zero]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  have he : (byCols (cPart X)) ⊓ perp (hull a (u \ g)) = F₃ ∙ X := by
    refine le_antisymm (fun _ ha => hm ⟨⟨h.x_col ha.1,ha.2⟩,ha.1⟩) ?_
    exact (span_singleton_le_iff_mem _ _).mpr ⟨columns X,h.x_here.2⟩
  have hh := read_sum a (byCols (cPart X)) (u \ g)
  rw [he,finrank_span_singleton h.apart.1,cols_dim,cPart_dim,h.x_dyad] at hh
  omega

theorem width_b_rest : width b (u \ g) = 6 := by
  have := dim_perp_hull b (u \ g);have := h.three;omega

end AtSides

abbrev AtRead.orth (b : I → M F₃) (t : Set I) := ann (words b t).range

theorem AtRead.orth_dim (b : I → M F₃) (t : Set I) : width b t + finrank F₃ (orth b t) = t.ncard := by
  have hh := ann_dim (words b t).range
  rwa [show finrank F₃ (words b t).range = width b t from read_rank _ _,Set.fintypeCard_eq_ncard] at hh

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem y_ann (hm : ((seen a Y) \ {j}) ⊆ (active a (byCols (cPart X)))ᶜ) : (relations c a (perp (hull c (seen a X))) (byCols (cPart X)) (u \ g)) ≤ (AtRead.orth b (u \ g)) := by
  rw [AtRead.swap]
  refine h.formula.inter_ann (u := (u \ g)) (P := cPart X) le_rfl (perp_anti (h.formula.gives (Set.Subset.refl (seen a X))).left_space) ?_
  rintro l ⟨hl,hl'⟩
  have hh := h.outer.le (active_mono a h.x_col hl)
  exact by_contra fun hp => hm (h.short_set.le ⟨hh,fun hu =>
    hu.elim (fun h => perp_scope _ _ hl' h) hp⟩) hl

theorem all_l (hm : ((seen a Y) \ {j}) ⊆ (active a (byCols (cPart X)))ᶜ) : (u \ g) ⊆ active a (byCols (cPart X)) := by
  intro l hl
  by_contra hn
  have hc : hull a (insert l (sᶜ ∪ ((seen a Y) \ {j}))) ≤ byRows (normal (cPart X)) := by
    rw [← perp_cols]
    refine hull_le.mpr fun k hk => inactive.mp ?_
    rcases hk with rfl | hi | hi
    · exact hn
    · exact fun hp => hi (h.outer.le (active_mono _ h.x_col hp))
    exact hm hi
  have hh := h.caps.physical h.formula (plane_normal ((cPart_dim _).trans h.x_dyad)) hc
  have hi : l ∉ sᶜ ∪ ((seen a Y) \ {j}) := fun he => he.elim (fun ht => ht (h.sub hl.1)) fun ht =>
    (h.swap.x_inside ht.1).2 hl
  have hd : Disjoint sᶜ ((seen a Y) \ {j}) := Set.disjoint_left.mpr fun _ hi hk => hi (h.swap.x_inside_s hk)
  rw [Set.ncard_insert_of_notMem hi,Set.ncard_union_eq hd,h.inside,h.swap.x_four] at hh
  omega

theorem four_ann : finrank F₃ (AtRead.orth b (u \ g)) = 4 := by
  have hh := AtRead.orth_dim b (u \ g)
  rw [h.width_b_rest,h.rest] at hh
  omega

theorem all_rel (hm : ((seen a Y) \ {j}) ⊆ (active a (byCols (cPart X)))ᶜ) : (relations c a (perp (hull c (seen a X))) (byCols (cPart X)) (u \ g)) = (AtRead.orth b (u \ g)) :=
  eq_of_le_of_finrank_le (h.y_ann hm)
    (h.four_ann.le.trans (h.four_w.trans (AtRead.rel_lower c a (perp (hull c (seen a X))) (byCols (cPart X)) (h.all_l hm))))

end AtSides

namespace AtRead

theorem tight_parts (hs : s ⊆ active b T)
    (hu : finrank F₃ (relations a b S T s) ≤ readWidth a S s)
    (hy : Y ∈ T) (ht : t = s \ seen b Y) :
    finrank F₃ (relations a b S T t) + finrank F₃ (relations a b S T (s \ t)) ≤
      finrank F₃ (relations a b S T s) := by
  have ht' : t ⊆ s := ht.le.trans Set.sdiff_subset
  have hw : readWidth a S t + readWidth a S (s \ t) ≤ readWidth a S s := by
    have hh := on_cut a b S T (F₃ ∙ Y) ht' ((span_singleton_le_iff_mem _ _).mpr hy)
      (by rw [active_line,ht];exact fun _ hl => hl.2)
    have he : s \ t ⊆ active b (F₃ ∙ Y) := by
      rw [active_line,ht];exact fun _ hl => by_contra fun hp => hl.2 ⟨hl.1,hp⟩
    exact (Nat.add_le_add (rel_lower a b S T (ht'.trans hs)) (rel_lower a b S _ he)).trans (hh.trans hu)
  let L := S ⊓ perp (hull a t)
  have he : L.map (words a (s \ t)) = S.map (words a (s \ t)) := by
    refine eq_of_le_of_finrank_le (Submodule.map_mono inf_le_left) ?_
    have hl := read_drop a S s t
    change readWidth a S (s \ t) ≤ readWidth a L (s \ t)
    unfold L;omega
  have hp : relations a b L T (s \ t) = relations a b S T (s \ t) := by simp only [relations,rawWord,he]
  have hk : t ⊆ (active a L)ᶜ := fun _ h' ha =>
    perp_scope a t ((active_mono a (show L ≤ perp (hull a t) from inf_le_right)) ha) h'
  have hv := on_cut b a T S L ht' inf_le_left hk
  rwa [swap,swap b a T L,swap b a T S s,hp] at hv

theorem some_split (h : 2 ≤ readWidth a S s) :
    ∃ Y ∈ S, (s \ seen a Y).Nonempty ∧ (s \ (s \ seen a Y)).Nonempty := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by have := read_le a S s;omega)
  have hh := read_drop a S s {j}
  have := (read_le a S {j}).trans (Set.ncard_singleton _).le
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ s \ {j}, k ∈ active a (S ⊓ perp (hull a {j})) := by
    by_contra! hno
    have := (read_zero _ _ _).mpr hno;omega
  obtain ⟨Y,hy,hY⟩ := hk'
  exact ⟨_,hy.1,⟨j,hj,fun hh => hh (mem_perp_hull.mp hy.2 _ rfl)⟩,k,hk.1,fun hl => hl.2 hY⟩

end AtRead

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem compare (hm : ((seen a Y) \ {j}) ⊆ (active a (byCols (cPart X)))ᶜ) (ht : t ⊆ (u \ g)) :
    readWidth a (byCols P) t ≤ finrank F₃ (relations c a (perp (hull c (seen a X))) (byCols (cPart X)) t) := by
  obtain ⟨Z,hZ,_,he,_⟩ := h.covered
  rw [mask_seen] at he
  have hh : rawWord a c (byCols P) (u \ g) Z ≤ (AtRead.orth b (u \ g)) := by
    refine le_trans (raw_sub _ _ _ _ (mem_span_singleton_self Z))
      (h.formula.inter_ann le_rfl ((span_singleton_le_iff_mem _ _).mpr (h.annihilator hZ)) ?_)
    rw [active_line,h.outer,he]
  rw [← h.all_rel hm] at hh
  have hv := Submodule.map_mono (f := pull ht) hh
  rw [pull_raw,pull_relations] at hv
  rw [← raw_size a (byCols P) (ht.trans (he.ge.trans Set.inter_subset_right))]
  exact finrank_mono hv

theorem cross : ∃ k ∈ ((seen a Y) \ {j}), k ∈ active a (byCols (cPart X)) := by
  by_contra! hno
  obtain ⟨A,hA,hp,hq⟩ := AtRead.some_split h.two_x.ge
  let d := (u \ g) \ seen a A
  have hd : d ⊆ (u \ g) := Set.sdiff_subset
  have hu := AtRead.tight_parts (h.all_l hno) (show finrank F₃ (relations c a (perp (hull c (seen a X))) (byCols (cPart X)) (u \ g)) ≤ readWidth c (perp (hull c (seen a X))) (u \ g) by
    rw [h.all_rel hno,h.four_ann];exact h.four_w) hA (rfl : d = _)
  rw [h.all_rel hno,h.four_ann] at hu
  have hm : (u \ g) ⊆ s := Set.sdiff_subset.trans h.sub
  have he : (u \ g) \ d ⊆ (u \ g) := Set.sdiff_subset
  have hh := (Nat.add_le_add (h.compare hno hd) (h.compare hno he)).trans hu
  have := h.reads (hd.trans hm);have := h.reads (he.trans hm)
  have := Set.ncard_sdiff_add_ncard_of_subset hd;have := h.rest
  have hd' : d.Nonempty := hp
  have he' : ((u \ g) \ d).Nonempty := hq
  have := hd'.ncard_pos;have := he'.ncard_pos;omega

theorem disjoint_y : Disjoint (byCols (cPart Y)) (hull c (seen a X)) := by
  apply Submodule.disjoint_def.mpr
  intro B hB hb
  have he : hull c (seen a X) ⊓ (byCols P) = (byCols (cPart X)) := by
    refine (eq_of_le_of_finrank_le
      (le_inf (h.formula.gives (Set.Subset.refl _)).left_space h.x_col) ?_).symm
    have hh : hull c (seen a X) ⊓ (byCols P) < hull c (seen a X) := lt_of_le_not_ge inf_le_left
      fun ht => h.outside (ht (mem_hull c h.in_x)).2
    have ht := finrank_lt_finrank_of_lt hh
    rw [← width,(h.formula.five_width h.length h.x_dyad h.x_five).2] at ht
    rw [cols_dim,cPart_dim,h.x_dyad];omega
  exact Submodule.disjoint_def.mp (AtCaps.columns_meet h.x_dyad h.y_dyad h.col_ne) _
    (he.le ⟨hb,h.swap.x_col hB⟩) hB

theorem on_z (hA : A ∈ (byCols P)) (hB : B ∈ Bg) :
    seen a A ∩ seen b B ⊆ Sg :=
  fun _ hl => ⟨h.outer.le (seen_active a hA hl.1),
    fun hh => hl.2 (mem_perp_hull.mp hB _ hh)⟩

theorem residual (hA : A ∈ (byCols P)) (hB : B ∈ Bg) :
    A * B ∈ hull c (seen a X) ⊔ hull c (((seen a Y) \ {j}) ∩ seen b B) := by
  rw [← hull_union_eq]
  refine hull_mono _ ?_ (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
  rintro l hl
  have ht := h.on_z hA hB hl
  exact or_iff_not_imp_left.mpr fun hn => ⟨h.short_set.le ⟨ht.1,fun hp => hp.elim hn ht.2⟩,hl.2⟩

theorem inject (hB : B ∈ Bg) (hm : B ∈ perp (hull b ((seen a Y) \ {j}))) : B = 0 := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := cPart Y) (by rw [cPart_dim,h.y_dyad];decide)
  have he : ((seen a Y) \ {j}) ∩ seen b B = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hl => hl.2 (mem_perp_hull.mp hm _ hl.1)
  ext k l
  have hh := h.residual (h.swap.x_col (dy_cols hp (Pi.single k 1))) hB
  rw [he,show hull c ∅ = ⊥ from eq_bot_iff.mpr (hull_le.mpr fun _ hl => hl.elim),sup_bot_eq] at hh
  have hv := Submodule.disjoint_def.mp h.disjoint_y _ (cols_sends le_rfl (dy_cols hp _) B) hh
  rw [dy,vecMulVec_mul] at hv
  have ht : Pi.single k 1 ᵥ* B = 0 := by_contra fun hn => dy_ne hp0 hn hv
  simpa using congrFun ht l

theorem b_rank : readWidth b Bg ((seen a Y) \ {j}) = 3 := by
  have hh := read_sum b Bg ((seen a Y) \ {j})
  rw [h.three,show Bg ⊓ perp (hull b ((seen a Y) \ {j})) = ⊥ from
    eq_bot_iff.mpr fun _ hl => h.inject hl.1 hl.2,finrank_bot] at hh
  omega

theorem c_large : 3 ≤ readWidth c (perp (hull c (seen a X))) ((seen a Y) \ {j}) := by
  have hh := read_drop c ⊤ Sg (seen a X)
  have he : Sg \ (seen a X) = ((seen a Y) \ {j}) := by rw [← h.short_set];grind
  rw [he,read_top,read_top,top_inf_eq,(h.formula.five_width h.length h.x_dyad h.x_five).2] at hh
  have hv : (byCols P) < hull c Sg := by
    refine lt_of_le_not_ge ?_ (fun he => h.outside (he (mem_hull c (h.x_inside h.in_x))))
    rw [← h.split_cols,← h.cover,hull_union_eq]
    exact sup_le_sup (h.formula.gives (Set.Subset.refl _)).left_space
      (h.formula.gives (Set.Subset.refl _)).left_space
  have ht := finrank_lt_finrank_of_lt hv
  rw [← width,h.six] at ht
  omega

theorem c_full (hk : k ∈ ((seen a Y) \ {j})) : k ∈ active c (perp (hull c (seen a X))) := by
  by_contra hn
  have hh := inactive.mp hn
  rw [perp_perp,h.c_x] at hh
  have hh' : c k ∈ (byCols (cPart Y)) ⊔ F₃ ∙ c j := h.swap.c_x.le (mem_hull c hk.1)
  obtain ⟨B,hB,D,hD,he⟩ := Submodule.mem_sup.mp hh'
  have hu : B ∈ hull c (seen a X) := by
    rw [eq_sub_of_add_eq he]
    exact sub_mem (h.c_x.ge hh)
      (((span_singleton_le_iff_mem _ _).mpr (mem_hull c h.in_x)) hD)
  have heq := Submodule.disjoint_def.mp h.disjoint_y _ hB hu
  rw [heq,zero_add] at he
  have hm := h.formula.flip.five_apart h.length ((rank_transpose _).trans h.y_dyad)
    (by rw [wt_transpose,h.y_five]) (by rw [seen_transpose];exact hk.1)
    (by rw [seen_transpose];exact h.swap.in_x) (show k ≠ j from hk.2)
  apply hm.2
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hD
  exact mem_span_singleton.mpr ⟨r,by
    change r • (c j)ᵀ = (c k)ᵀ
    rw [← transpose_smul,hr,he]⟩

theorem triple : active a (byCols (cPart X)) ∩ active b Bg ∩ active c (perp (hull c (seen a X))) ⊆ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) := by
  rintro l ⟨⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩⟩,hl⟩
  have hh := h.on_z (h.x_col hA) hB ⟨ha,hb⟩
  exact ⟨h.short_set.le ⟨hh.1,fun hp => hp.elim (perp_scope _ _ hl) hh.2⟩,_,hA,ha⟩

theorem mixed :
    readWidth c (perp (hull c (seen a X))) (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) = 1 ∧ readWidth b Bg (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) + 1 = (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard ∧
    1 ≤ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard ∧ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard ≤ 2 := by
  have hh := AtRead.triple h.formula h.triple Set.inter_subset_right
    (fun A hA B _ Z hZ => mem_perp'.mp
      (perp_anti (h.formula.gives (Set.Subset.refl (seen a X))).left_space hZ) _ (cols_sends le_rfl hA B))
  have hl : (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) ⊆ ((seen a Y) \ {j}) := Set.inter_subset_left
  have he := Set.ncard_sdiff_add_ncard_of_subset hl
  have hb := read_union b Bg (((seen a Y) \ {j}) \ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))) (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))
  rw [Set.sdiff_union_of_subset hl,h.b_rank] at hb
  have hc := read_union c (perp (hull c (seen a X))) (((seen a Y) \ {j}) \ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))) (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))
  rw [Set.sdiff_union_of_subset hl] at hc
  have := read_le b Bg (((seen a Y) \ {j}) \ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))))
  have := read_le c (perp (hull c (seen a X))) (((seen a Y) \ {j}) \ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))))
  have := h.c_large;have := h.swap.x_four
  obtain ⟨k,hk,hk'⟩ := h.cross
  have hn : readWidth c (perp (hull c (seen a X))) (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) ≠ 0 := fun hz =>
    (read_zero _ _ _).mp hz (show k ∈ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) from ⟨hk,hk'⟩) (h.c_full hk)
  omega

theorem pure_count : 2 ≤ (((seen a Y) \ {j}) \ active a (byCols (cPart X))).ncard := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) ⊆ ((seen a Y) \ {j}) from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm] at this
  have := h.mixed;have := h.swap.x_four;omega

end AtSides

namespace AtRead

omit [Fintype I] in
theorem adjoin (a : I → M F₃) (S : Family F₃) (s : Set I) :
    finrank F₃ (S ⊔ hull a s : Family F₃) = finrank F₃ S + readWidth a (perp S) s := by
  have hh := finrank_sup_add_finrank_inf_eq S (hull a s)
  have ht := Splice.read_defect a (perp S) s
  rw [perp_perp,inf_comm,width] at ht
  omega

omit [Fintype I] in
theorem proper (h : readWidth b S t < finrank F₃ S) :
    ∃ B ∈ S, B ≠ 0 ∧ B ∈ perp (hull b t) := by
  have hh := read_sum b S t
  obtain ⟨B,hB,hb⟩ := nonzero_of_dim (A := S ⊓ perp (hull b t)) (by omega)
  exact ⟨_,hB.1,hb,hB.2⟩

end AtRead

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem true_l (hB : B ∈ Bg) (ht : (((seen a Y) \ {j}) ∩ seen b B) ⊆ t) :
    rectangle (cPart Y) (rPart B) ≤ hull c (seen a X) ⊔ hull c t := by
  obtain ⟨p,hp,he⟩ := line_shape ((cPart_dim _).trans h.y_dyad)
  rw [he,ray_rectangle _ hp]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨r,rfl⟩ := hq
  change dy p (r ᵥ* B) ∈ _
  rw [dy,← vecMulVec_mul]
  exact (sup_le_sup_left (hull_mono c ht) _)
    (h.residual (h.swap.x_col (dy_cols (he.ge (mem_span_singleton_self _)) r)) hB)

theorem true_dim (B : M F₃) : finrank F₃ (rectangle (cPart Y) (rPart B)) = B.rank := by
  rw [line_rect ((cPart_dim _).trans h.y_dyad),rPart_dim]

theorem adjoin (hB : B ∈ Bg) (ht : (((seen a Y) \ {j}) ∩ seen b B) ⊆ t) :
    finrank F₃ (hull c (seen a X) ⊔ rectangle (cPart Y) (rPart B) : Family F₃) =
      width c (seen a X) + B.rank ∧ B.rank ≤ readWidth c (perp (hull c (seen a X))) t := by
  have hd := finrank_sup_add_finrank_inf_eq (hull c (seen a X)) (rectangle (cPart Y) (rPart B))
  have hi : Disjoint (hull c (seen a X)) (rectangle (cPart Y) (rPart B)) :=
    h.disjoint_y.symm.mono_right inf_le_left
  rw [hi.eq_bot,finrank_bot,add_zero,h.true_dim,← width] at hd
  refine ⟨hd,?_⟩
  have hh := finrank_mono (sup_le (show hull c (seen a X) ≤ hull c (seen a X) ⊔ hull c t from le_sup_left)
    (h.true_l hB ht))
  rw [hd,AtRead.adjoin,← width] at hh
  omega

theorem one_body (hB : B ∈ Bg) (hb : B ≠ 0) (ht : (((seen a Y) \ {j}) ∩ seen b B) ⊆ t) (hd : readWidth c (perp (hull c (seen a X))) t ≤ 1) :
    B.rank = 1 ∧ hull c t ≤ hull c (seen a X) ⊔ rectangle (cPart Y) (rPart B) := by
  obtain ⟨hl,hh⟩ := h.adjoin hB ht
  have := rank_nonzero hb
  refine ⟨by omega,?_⟩
  have he := eq_of_le_of_finrank_le (sup_le le_sup_left (h.true_l hB ht)) (by
    rw [hl,AtRead.adjoin,← width];omega)
  rw [he];exact le_sup_right

theorem hits (hB : B ∈ Bg) (hb : B ≠ 0) : (((seen a Y) \ {j}) ∩ seen b B).Nonempty := by
  by_contra hn
  exact hb (h.inject hB (mem_perp_hull.mpr fun k hk => by_contra fun hp => hn ⟨k,hk,hp⟩))

theorem choose_set (ht : readWidth b Bg (((seen a Y) \ {j}) \ t) < 3) :
    ∃ B ∈ Bg, B ≠ 0 ∧ (((seen a Y) \ {j}) ∩ seen b B) ⊆ t := by
  obtain ⟨B,hB,hb,hb'⟩ := AtRead.proper (ht.trans_eq h.three.symm : readWidth b Bg (((seen a Y) \ {j}) \ t) < finrank F₃ Bg)
  exact ⟨_,hB,hb,fun _ hl => by_contra fun hp => hl.2 (mem_perp_hull.mp hb' _ ⟨hl.1,hp⟩)⟩

omit [Fintype I] h in
theorem split_set : (((seen a Y) \ {j}) \ active a (byCols (cPart X))) ∪ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) = ((seen a Y) \ {j}) := by grind

theorem cards : (((seen a Y) \ {j}) \ active a (byCols (cPart X))).ncard + (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard = 4 := by
  have hh := Set.ncard_union_eq (show Disjoint (((seen a Y) \ {j}) \ active a (byCols (cPart X))) (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) from
    Set.disjoint_left.mpr fun _ hl hl' => hl.2 hl'.2)
  rw [split_set,h.swap.x_four] at hh
  exact hh.symm

theorem single (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X)))) :
    ∃ B ∈ Bg, B.rank = 1 ∧ (((seen a Y) \ {j}) ∩ seen b B) = {k} := by
  have he : ((seen a Y) \ {j}) \ {k} ⊆ ((((seen a Y) \ {j}) \ active a (byCols (cPart X))) \ {k}) ∪ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) := by
    rintro l ⟨hl,hl'⟩
    exact or_iff_not_imp_right.mpr fun hp => ⟨⟨hl,fun hm => hp ⟨hl,hm⟩⟩,hl'⟩
  have hh := (read_mono b Bg he).trans (read_union _ _ _ _)
  have ht := read_le b Bg ((((seen a Y) \ {j}) \ active a (byCols (cPart X))) \ {k})
  rw [Set.ncard_sdiff_singleton_of_mem hk] at ht
  have := h.mixed;have := h.cards;have := h.pure_count
  obtain ⟨B,hB,hb,hs⟩ := h.choose_set (t := {k}) (by omega)
  obtain ⟨l,hl⟩ := h.hits hB hb
  exact ⟨_,hB,(h.one_body hB hb hs ((read_le _ _ _).trans (Set.ncard_singleton _).le)).1,
    Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (by rwa [← (show l = k from hs hl)]))⟩

theorem mixed_choice (hp : 2 ≤ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard) : ∃ B ∈ Bg, B ≠ 0 ∧ (((seen a Y) \ {j}) ∩ seen b B) ⊆ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) := by
  refine h.choose_set ?_
  have hi := read_le b Bg (((seen a Y) \ {j}) \ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))))
  have := Set.ncard_sdiff_add_ncard_of_subset (show (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) ⊆ ((seen a Y) \ {j}) from Set.inter_subset_left)
  have := h.swap.x_four;omega

theorem unused (hm : (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard ≤ 1) : (((seen a Y) \ {j}) ∩ active b Bg).ncard ≤ 3 := by
  have hh : (((seen a Y) \ {j}) ∩ active b Bg) ⊆ (((seen a Y) \ {j}) \ active a (byCols (cPart X))) := fun _ hl => ⟨hl.1,fun hp => (read_zero b Bg (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))).mp
    (by have := h.mixed;omega) ⟨hl.1,hp⟩ hl.2⟩
  have := Set.ncard_mono hh;have := h.cards;have := h.mixed;omega

theorem full_side (hp : 2 ≤ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard) :
    hull c ((seen a Y) \ {j}) ≤ hull c (seen a X) ⊔ rectangle (cPart Y) (rightDirs Bg) := by
  have hh (t : Set I) (B : M F₃) (hB : B ∈ Bg) (hb : B ≠ 0)
      (ht : (((seen a Y) \ {j}) ∩ seen b B) ⊆ t) (hd : readWidth c (perp (hull c (seen a X))) t ≤ 1) :
      hull c t ≤ hull c (seen a X) ⊔ rectangle (cPart Y) (rightDirs Bg) :=
    (h.one_body hB hb ht hd).2.trans (sup_le_sup_left
      (inf_le_inf_left _ (rows_sub (rPart_le.mpr ((right_min.mp le_rfl) hB)))) _)
  refine hull_le.mpr fun k hk => ?_
  rcases split_set.ge hk with hk'|hk'
  · obtain ⟨B,hB,hb,he⟩ := h.single hk'
    have hn : B ≠ 0 := by intro hl;rw [hl,rank_zero] at hb;omega
    exact hh _ _ hB hn he.le ((read_le _ _ _).trans (Set.ncard_singleton _).le) (mem_hull c rfl)
  obtain ⟨B,hB,hb,he⟩ := h.mixed_choice hp
  exact hh _ _ hB hb he h.mixed.1.le (mem_hull c hk')

theorem narrow_side (hn : finrank F₃ (rightDirs Bg) ≤ 2) : (((seen a Y) \ {j}) ∩ active b Bg).ncard ≤ 3 := by
  refine h.unused (by_contra fun hp => ?_)
  have hu := finrank_mono (sup_le le_sup_left (h.full_side (by omega)))
  have ht := hu.trans (dim_join _ _)
  rw [AtRead.adjoin] at ht
  rw [line_rect ((cPart_dim _).trans h.y_dyad)] at ht
  have hv := (Nat.le_of_add_le_add_left ht).trans hn
  have := h.c_large;omega

theorem count (hs : S ≤ Bg) :
    (active b S).ncard ≤ (sᶜ ∩ active b S).ncard + (((seen a X) \ {j}) ∩ active b S).ncard +
      (((seen a Y) \ {j}) ∩ active b S).ncard + 1 := by
  let t := active b S
  have hh : t ⊆ insert j (((sᶜ ∩ t) ∪ (((seen a X) \ {j}) ∩ t)) ∪ (((seen a Y) \ {j}) ∩ t)) := by
    intro l hl
    refine or_iff_not_imp_left.mpr fun hj => ?_
    by_cases h' : l ∈ s
    · have he := h.cover.ge ⟨h',perp_scope _ _ (active_mono b hs hl)⟩
      exact he.elim (fun h => Or.inl (Or.inr ⟨⟨h,hj⟩,hl⟩))
        (fun h => Or.inr ⟨⟨h,hj⟩,hl⟩)
    exact Or.inl (Or.inl ⟨h',hl⟩)
  have := (Set.ncard_mono hh).trans (Set.ncard_insert_le _ _)
  have := Set.ncard_union_le ((sᶜ ∩ t) ∪ (((seen a X) \ {j}) ∩ t)) (((seen a Y) \ {j}) ∩ t)
  have := Set.ncard_union_le (sᶜ ∩ t) (((seen a X) \ {j}) ∩ t)
  unfold t at *;omega

theorem long : 3 ≤ finrank F₃ (rightDirs Bg) := by
  by_contra! hsmall
  have hn : finrank F₃ (rightDirs Bg) ≤ 2 := by omega
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane hn
  have := (h.caps.block' h.formula.cycle hq (right_min.mp hl)
    (Set.Subset.refl _)).1 h.three.ge
  have := h.count le_rfl;have := h.narrow_side hn;have := h.swap.narrow_side hn
  have := (Set.ncard_mono (Set.inter_subset_left (s := sᶜ) (t := active b Bg))).trans h.inside.le
  omega

theorem c_all : width c (u \ g)ᶜ = 9 := by
  refine (h.formula.cycle.computes (perp_scope b (u \ g))).right_full (le_antisymm ?_ h.long)
  exact (Submodule.finrank_le _).trans dimV.le

theorem no_all (hB : B ∈ Bg) (hb : B.rank = 1) (hs : sᶜ ⊆ seen b B) : False := by
  obtain ⟨Z,hZ,hz,he,_⟩ := h.covered
  rw [mask_seen] at he
  let W := F₃ ∙ Z ⊔ F₃ ∙ Z₀
  have hw : W ≤ byRows (normal P) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (h.pencil hZ))
      ((span_singleton_le_iff_mem _ _).mpr (by rw [h.normal_eq];exact row_space _))
  have ha : Apart F₃ Z Z₀ :=
    ⟨hz,fun ht => h.away (((span_singleton_le_iff_mem _ _).mpr hZ) ht)⟩
  let f := LinearMap.mulLeft F₃ B
  have hi : W.map f ≤ rectangle (cPart B) (normal P) := by
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨cols_sends le_rfl (columns B) A,flip_cols.mp ?_⟩
    change (B * A)ᵀ ∈ byCols (normal P)
    rw [transpose_mul];exact cols_sends le_rfl (flip_cols.mpr (hw hA)) _
  have ht := finrank_mono hi
  rw [line_rect ((cPart_dim _).trans hb),h.line] at ht
  have hu := dim_map f W
  have hv : finrank F₃ W = 2 := ha.dim
  obtain ⟨C,hC,hc⟩ := nonzero_of_dim (A := W ⊓ f.ker) (by omega)
  have hc' : seen c C ⊆ seen c Z ∪ seen c Z₀ := by
    have hh := active_join c (F₃ ∙ Z) (F₃ ∙ Z₀)
    rw [active_line,active_line] at hh
    exact (seen_active c hC.1).trans hh
  have hs' : seen c C ⊆ (u \ g) := by
    intro l hl
    have hm : seen b B ∩ seen c C ⊆ sᶜ := by
      rintro k ⟨hk,hk'⟩ ht
      have hh := (hc' hk').resolve_right (fun hs => h.seen_eq.le hs ht)
      exact hk (mem_perp_hull.mp hB _ (he.le ⟨ht,hh⟩))
    by_cases h' : l ∈ s
    · exact he.le ⟨h',(hc' hl).resolve_right (fun hh => h.seen_eq.le hh h')⟩
    exact ((h.formula.cycle.inter_relation hm ⟨hs h',hl⟩ hC.2).ne h.inner_free).elim
  have hc₀ : C ∈ perp (hull c (u \ g)ᶜ) := mem_perp_hull.mpr
    fun _ hl => by_contra fun hp => hl (hs' hp)
  have hz₀ : perp (hull c (u \ g)ᶜ) = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := dim_perp_hull c (u \ g)ᶜ;have := h.c_all;omega)
  exact hc (hz₀.le hc₀)

theorem c_used : 3 ≤ readWidth c (perp (hull c (seen a X))) (((seen a Y) \ {j}) ∩ active b Bg) := by
  have hc : rectangle (cPart Y) (rightDirs Bg) ≤ hull c (seen a X) ⊔ hull c (((seen a Y) \ {j}) ∩ active b Bg) := by
    obtain ⟨p,hp,he⟩ := line_shape ((cPart_dim _).trans h.y_dyad)
    rw [he,ray_rectangle _ hp,Submodule.map_le_iff_le_comap]
    refine iSup_le fun B => ?_
    have ht := h.true_l B.property (Set.inter_subset_inter_right ((seen a Y) \ {j}) (seen_active b B.property))
    rw [he,ray_rectangle _ hp,Submodule.map_le_iff_le_comap] at ht
    exact ht
  have hd := finrank_sup_add_finrank_inf_eq (hull c (seen a X)) (rectangle (cPart Y) (rightDirs Bg))
  have hi : Disjoint (hull c (seen a X)) (rectangle (cPart Y) (rightDirs Bg)) :=
    h.disjoint_y.symm.mono_right inf_le_left
  rw [hi.eq_bot,finrank_bot,add_zero] at hd
  have hh := finrank_mono (sup_le le_sup_left hc)
  rw [hd,AtRead.adjoin] at hh
  rw [line_rect ((cPart_dim _).trans h.y_dyad)] at hh
  exact h.long.trans (Nat.le_of_add_le_add_left hh)

theorem isolate (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X)))) :
    ∃ Z ∈ (perp (hull c (seen a X))), k ∈ seen c Z ∧ (((seen a Y) \ {j}) ∩ active b Bg) ∩ seen c Z ⊆ {k} := by
  let t := (((seen a Y) \ {j}) ∩ active b Bg) \ {k}
  have he : t ⊆ ((((seen a Y) \ {j}) \ active a (byCols (cPart X))) \ {k}) ∪ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) := by
    rintro l ⟨⟨hl,_⟩,hl'⟩
    exact or_iff_not_imp_right.mpr fun hp => ⟨⟨hl,fun hm => hp ⟨hl,hm⟩⟩,hl'⟩
  have hh := (read_mono c (perp (hull c (seen a X))) he).trans (read_union _ _ _ _)
  have ht := read_le c (perp (hull c (seen a X))) ((((seen a Y) \ {j}) \ active a (byCols (cPart X))) \ {k})
  rw [Set.ncard_sdiff_singleton_of_mem hk] at ht
  have := h.mixed;have := h.cards;have := h.pure_count
  have hi := read_drop c (perp (hull c (seen a X))) (((seen a Y) \ {j}) ∩ active b Bg) t
  have := h.c_used
  have hs : readWidth c (perp (hull c (seen a X))) t ≤ 2 := by
    by_cases hm : 2 ≤ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))).ncard
    · omega
    have hu : t ⊆ (((seen a Y) \ {j}) \ active a (byCols (cPart X))) \ {k} := fun l hl => ⟨⟨hl.1.1,fun hp => (read_zero b Bg (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))).mp
      (by omega) ⟨hl.1.1,hp⟩ hl.1.2⟩,hl.2⟩
    have := read_mono c (perp (hull c (seen a X))) hu;omega
  obtain ⟨l,hl,hl'⟩ : ∃ l ∈ (((seen a Y) \ {j}) ∩ active b Bg) \ t, l ∈ active c ((perp (hull c (seen a X))) ⊓ perp (hull c t)) := by
    by_contra! hno
    have := (read_zero _ _ _).mpr hno;omega
  have heq : l = k := by_contra fun hn => hl.2 ⟨hl.1,hn⟩
  subst l
  obtain ⟨Z,hZ,hz⟩ := hl'
  exact ⟨_,hZ.1,hz,fun _ hp => by_contra fun hn => hp.2 (mem_perp_hull.mp hZ.2 _ ⟨hp.1,hn⟩)⟩

theorem single_q (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X)))) (hB : B ∈ Bg) (hb : k ∈ seen b B)
    (hA : A ∈ (byCols P)) (he : A * B = 0) : k ∉ seen a A := by
  intro ha
  obtain ⟨Z,hZ,hz,hi⟩ := h.isolate hk
  have hh := h.formula A B Z
  rw [he,zero_mul,trace_zero,Finset.sum_eq_single k] at hh
  · exact mul_ne_zero (mul_ne_zero ha hb) hz hh.symm
  · intro l _ hl
    by_contra hn
    obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp hn
    have hu := h.on_z hA hB (mul_ne_zero_iff.mp hx)
    exact hl (hi ⟨⟨h.short_set.le ⟨hu.1,fun hp => hp.elim
      (fun hh => hz (mem_perp_hull.mp hZ _ hh)) hu.2⟩,seen_active b hB (mul_ne_zero_iff.mp hx).2⟩,hz⟩)
  simp

end AtSides

namespace AtFrame

theorem col_read (h : AtFrame a b c Z₀ i P s u) (hk : k ∈ s) :
    ∃ p ∈ P, a k *ᵥ p ≠ 0 := by
  by_contra! hno
  have hh : a k ∈ perp (byCols P) := by
    rw [perp_cols];exact mem_rows.mpr fun l q hq => congrFun (hno q hq) l
  exact inactive.mpr hh (h.outer.ge hk)

omit [Fintype I] in
theorem test_col (hp : p ∈ P) (hs : ∀ A ∈ (byCols P), A * B = 0 → k ∉ seen a A) :
    a k *ᵥ p ∈ cPart B := by
  rw [← normal_normal (cPart B)]
  refine normal_mem.mpr fun q hq => ?_
  have he := not_not.mp (hs (dy p q) (dy_cols hp _) (perp_cols_mul (P := cPart B)
    (by rw [perp_cols];exact dy_rows hq _) (columns B)))
  change trace (a k * dy p q) = 0 at he
  rwa [dy,mul_vecMulVec,trace_vecMulVec] at he

end AtFrame

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem common (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X)))) (hB : B ∈ Bg) (hb : k ∈ seen b B)
    (hr : B.rank = 1) (hC : C ∈ Bg) (hc : k ∈ seen b C) (hr' : C.rank = 1) :
    cPart B = cPart C := by
  obtain ⟨p,hp,hp'⟩ := h.col_read (h.swap.x_inside_s hk.1)
  have he (A : M F₃) (hA : A ∈ Bg) (ha : k ∈ seen b A) (hh : A.rank = 1) :
      F₃ ∙ (a k *ᵥ p) = cPart A :=
    eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
      (AtFrame.test_col hp (fun _ hz => h.single_q hk hA ha hz)))
      (by rw [finrank_span_singleton hp',cPart_dim,hh])
  exact (he _ hB hb hr).symm.trans (he _ hC hc hr')

theorem line_bound (hl : finrank F₃ L = 1) : finrank F₃ (Bg ⊓ byCols L : Family F₃) ≤ 2 := by
  by_contra! hlarge
  have he := eq_of_le_of_finrank_le (show Bg ⊓ byCols L ≤ byCols L from inf_le_right)
    (by rw [cols_dim,hl];omega)
  have hc : hull b (u \ g) ≤ byRows (normal L) := by
    rw [← perp_cols]
    have ht := perp_anti (show byCols L ≤ Bg from he.ge.trans inf_le_left)
    rwa [perp_perp] at ht
  have := h.caps.physical h.formula.cycle (plane_normal hl) hc
  have := h.rest;omega

theorem single_inside (hl : finrank F₃ L = 1) (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X))))
    (hk' : k ∈ active b (Bg ⊓ byCols L)) :
    ∃ B ∈ Bg ⊓ byCols L, k ∈ seen b B ∧ (((seen a Y) \ {j}) ∩ seen b B) = {k} := by
  obtain ⟨B,hB,hb,he⟩ := h.single hk
  have hm := (he.ge (Set.mem_singleton k)).2
  obtain ⟨C,hC,hc⟩ := hk'
  have hr := rank_nonzero (show C ≠ 0 from fun ht => hc (by rw [ht,mul_zero,trace_zero]))
  have hu := rank_le_cols hC.2
  exact ⟨B,⟨hB,cPart_le.mp ((h.common hk hB hm hb hC.1 hc (by omega)).le.trans
    (cPart_le.mpr hC.2))⟩,hm,he⟩

theorem line_side (hl : finrank F₃ L = 1) :
    (((seen a Y) \ {j}) ∩ active b (Bg ⊓ byCols L)).ncard ≤ 3 := by
  by_contra! hlarge
  let V := Bg ⊓ byCols L
  have he : ((seen a Y) \ {j}) ⊆ active b V := by
    have hh := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h.swap.x_four.le.trans hlarge)
    exact hh.ge.trans Set.inter_subset_right
  obtain ⟨l,hl',k,hk,hne⟩ := (Set.one_lt_ncard (hs := Set.toFinite _)).mp h.pure_count
  obtain ⟨B,hB,hb,hb'⟩ := h.single_inside hl hl' (he hl'.1)
  obtain ⟨C,hC,hc,hc'⟩ := h.single_inside hl hk (he hk.1)
  have ha := apart_by_index (X := B) (Y := C)
    (by intro ht;exact hc (by rw [ht,mul_zero,trace_zero])) hb
    (fun hp => hne (hc'.le ⟨hl'.1,hp⟩))
  have hd := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hC)
    ((span_singleton_le_iff_mem _ _).mpr hB))
  rw [ha.symm.dim] at hd
  have hu := ha.symm.seen_union (hd.antisymm' (h.line_bound hl)) hC hB b
  have hm : ((seen a Y) \ {j}) ⊆ {k,l} := by
    intro m hm
    exact (hu.ge (he hm)).elim (fun ht => Or.inl (hc'.le ⟨hm,ht⟩))
      fun ht => Or.inr (hb'.le ⟨hm,ht⟩)
  have := (Set.ncard_mono hm).trans (Set.ncard_insert_le k {l})
  rw [Set.ncard_singleton] at this
  have := h.swap.x_four;omega

theorem line_dim (hl : finrank F₃ L = 1) : finrank F₃ ((Bg ⊓ byCols L) : Family F₃) ≤ 1 := by
  by_contra! hlarge
  have hh := (h.caps.pencil h.formula.cycle hl (show (Bg ⊓ byCols L) ≤ byCols L from inf_le_right)
    hlarge rfl).1
  have := h.count (show (Bg ⊓ byCols L) ≤ Bg from inf_le_left)
  have := h.line_side hl;have := h.swap.line_side hl
  have hi : sᶜ ⊆ active b (Bg ⊓ byCols L) :=
    (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (show (sᶜ).ncard ≤ (sᶜ ∩ active b (Bg ⊓ byCols L)).ncard by
      have := h.inside;omega)).ge.trans Set.inter_subset_right
  obtain ⟨B,hB,hb⟩ := hi h.pin
  have hr : B.rank = 1 := by
    have := rank_le_cols hB.2
    have := rank_nonzero (show B ≠ 0 from fun ht => hb (by rw [ht,mul_zero,trace_zero]))
    omega
  apply h.no_all hB.1 hr
  have hm := finrank_sup_add_finrank_inf_eq (Bg ⊓ byCols L) (rectangle L (normal (cPart Z₀)))
  have hp := finrank_mono (show (Bg ⊓ byCols L) ⊔ rectangle L (normal (cPart Z₀)) ≤ byCols L from
    sup_le inf_le_right inf_le_left)
  rw [cols_dim,hl] at hp
  rw [pencil_dim_rows hl (plane_normal ((cPart_dim _).trans h.rank))] at hm
  obtain ⟨C,hC,hc⟩ := nonzero_of_dim (A := (Bg ⊓ byCols L) ⊓ rectangle L (normal (cPart Z₀))) (by omega)
  have he : C ∈ perp (hull b sᶜ) := by
    rw [← h.seen_eq,h.formula.cycle.cycle.left_at_min (by rw [h.weight,h.rank]),perp_cols]
    exact hC.2.2
  have ha := apart_by_index hc hb (fun hp => hp (mem_perp_hull.mp he _ h.pin))
  have hu := ha.seen_union ((h.line_bound hl).antisymm hlarge) hB hC.1 b
  intro l hl'
  exact (hu.ge (hi hl')).resolve_right (fun hs => hs (mem_perp_hull.mp he _ hl'))

end AtSides

structure AtSecond (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (j : I) (B : M F₃) : Prop
    extends AtSides a b c Z₀ i P s u T g X Y j where
  atom : AtStar a b c Z₀ i P s u B

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem reverse : AtSecond a b c Z₀ i P s u T g Y X j B := ⟨h.swap,h.atom⟩

theorem member : B ∈ Bg := perp_anti (hull_mono b Set.sdiff_subset) h.atom.confined

theorem nz : B ≠ 0 := by intro he;have := h.atom.rank_y;rw [he,rank_zero] at this;omega

theorem away_j : j ∉ seen b B := fun hj =>
  hj (mem_perp_hull.mp h.atom.confined _ (h.small h.center))

theorem seen_on_x : ((seen a X) ∩ seen b B).Nonempty := by
  obtain ⟨k,hk⟩ := h.swap.hits h.member h.nz
  exact ⟨_,hk.1.1,hk.2⟩

theorem seen_in : Sg ∩ seen b B = ((seen b B) ∩ (s \ u)) := by
  exact Set.Subset.antisymm (fun _ hl =>
    ⟨hl.2,hl.1.1,fun hp => hl.2 (mem_perp_hull.mp h.atom.confined _ hp)⟩)
    (fun _ hl => ⟨⟨hl.2.1,fun hp => hl.2.2 hp.1⟩,hl.1⟩)

theorem seven : (Sg \ seen b B).ncard = 7 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show Sg ∩ seen b B ⊆ Sg from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm,h.seen_in,h.atom.pair,h.nine] at hh
  omega

theorem x_only_one : ((seen a X) ∩ seen b B).ncard = 1 := by
  have hh := Set.ncard_union_eq (show Disjoint ((seen a X) ∩ seen b B) ((seen a Y) ∩ seen b B) from
    Set.disjoint_left.mpr fun _ hl hl' => h.away_j ((show _ = j from h.inter.le ⟨hl.1,hl'.1⟩) ▸ hl.2))
  rw [← Set.union_inter_distrib_right,h.cover,h.seen_in,h.atom.pair] at hh
  have := h.seen_on_x.ncard_pos;have := h.reverse.seen_on_x.ncard_pos;omega

end AtSecond

namespace AtRead

omit [Fintype I] in
theorem share (h : i ∈ s) (h' : i ∈ t) (ha : i ∈ active a S) :
    readWidth a S (s ∪ t) + 1 ≤ readWidth a S s + readWidth a S t := by
  have hh := finrank_sup_add_finrank_inf_eq (perp S ⊔ hull a s) (perp S ⊔ hull a t)
  have he : perp S ⊔ hull a s ⊔ (perp S ⊔ hull a t) = perp S ⊔ hull a (s ∪ t) := by
    rw [hull_union_eq,sup_sup_sup_comm,sup_idem]
  have hc : perp S ⊔ hull a {i} ≤ (perp S ⊔ hull a s) ⊓ (perp S ⊔ hull a t) :=
    le_inf (sup_le_sup (le_refl (perp S)) (hull_mono _ (Set.singleton_subset_iff.mpr h)))
      (sup_le_sup (le_refl (perp S)) (hull_mono _ (Set.singleton_subset_iff.mpr h')))
  have ht := finrank_mono hc
  rw [adjoin,perp_perp] at ht
  rw [he,adjoin,adjoin,adjoin,perp_perp] at hh
  have hz : readWidth a S {i} ≠ 0 := fun he => (read_zero _ _ _).mp he rfl ha
  omega

omit [Fintype I] in
theorem rise (hst : t ⊆ s) (hX : X ∈ S) (hx : X ∈ perp (hull a t))
    (hi : i ∈ s ∩ seen a X) :
    readWidth a S t + 1 ≤ readWidth a S s := by
  have hh : S ⊓ perp (hull a s) < S ⊓ perp (hull a t) :=
    lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ hst))) fun he =>
      hi.2 (mem_perp_hull.mp (he ⟨hX,hx⟩).2 _ hi.1)
  have := finrank_lt_finrank_of_lt hh
  have := read_sum a S t;have := read_sum a S s;omega

end AtRead

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem line_b : finrank F₃ (rPart B) = 1 := (rPart_dim _).trans h.atom.rank_y

theorem col_b : finrank F₃ (cPart B) = 1 := (cPart_dim _).trans h.atom.rank_y

theorem x_rise (hs : B ∈ S) : readWidth b S ((seen a X) \ seen b B) + 1 ≤ readWidth b S (seen a X) := by
  obtain ⟨l,hl⟩ := h.seen_on_x
  exact AtRead.rise Set.sdiff_subset hs
    (mem_perp_hull.mpr fun _ ht => by_contra ht.2) hl

theorem b_x : width b ((seen a X) \ seen b B) ≤ 3 := by
  have hh := h.x_rise (show B ∈ (⊤ : Family F₃) from trivial)
  rw [read_top,read_top,(h.formula.five_width h.length h.x_dyad h.x_five).1] at hh
  omega

theorem combined : ((seen a X) \ seen b B) ∪ ((seen a Y) \ seen b B) = (Sg \ seen b B) := by rw [← h.cover];grind

theorem center_x : j ∈ ((seen a X) \ seen b B) := ⟨h.in_x,h.away_j⟩

theorem four_west : 4 ≤ finrank F₃ (perp (hull b (Sg \ seen b B))) := by
  have hh := AtRead.share h.center_x h.reverse.center_x
    (show j ∈ active b (⊤ : Family F₃) by
      by_contra hp
      have hh := inactive.mp hp
      have he : perp (⊤ : Family F₃) = ⊥ := Submodule.finrank_eq_zero.mp (by have := perp_dim (⊤ : Family F₃);rw [finrank_top,dimM] at this;omega)
      rw [he] at hh
      exact h.formula.cycle.live22 h.length _ hh)
  rw [h.combined,read_top,read_top,read_top] at hh
  have := h.b_x;have := h.reverse.b_x;have := dim_perp_hull b (Sg \ seen b B);omega

theorem physical_x :
    2 ≤ finrank F₃ (hull b (seen a X) ⊓ perp (byRows (rPart B)) : Family F₃) ∧
    (b j ∉ (byRows (rPart X)) → j ∉ active b (byRows (rPart B)) → 3 ≤ finrank F₃ (hull b (seen a X) ⊓ perp (byRows (rPart B)) : Family F₃)) := by
  let L := rectangle (normal (rPart B)) (rPart X)
  have he : finrank F₃ L = 2 := by
    unfold L;rw [rect_dim (plane_normal h.line_b),rPart_dim,h.x_dyad]
  have hl : L ≤ hull b (seen a X) ⊓ perp (byRows (rPart B)) := by
    rw [perp_rows]; exact le_inf (inf_le_right.trans (h.formula.gives (Set.Subset.refl _)).right_space)
      inf_le_left
  refine ⟨he.ge.trans (finrank_mono hl),fun hj hj' => ?_⟩
  have hh := finrank_mono (sup_le hl ((span_singleton_le_iff_mem (b j) _).mpr
    ⟨mem_hull b h.in_x,inactive.mp hj'⟩))
  rw [dim_extend (show b j ∉ L from fun ht => hj ht.2),he] at hh;omega

theorem one_x : readWidth b (byRows (rPart B)) ((seen a X) \ seen b B) ≤ 1 ∧
    (b j ∉ (byRows (rPart X)) → j ∉ active b (byRows (rPart B)) → readWidth b (byRows (rPart B)) ((seen a X) \ seen b B) = 0) := by
  have hh := Splice.read_defect b (byRows (rPart B)) (seen a X)
  rw [(h.formula.five_width h.length h.x_dyad h.x_five).1] at hh
  have := h.x_rise (row_space _);have := h.physical_x
  exact ⟨by omega,fun hj hj' => by have := h.physical_x.2 hj hj';omega⟩

theorem one_m : readWidth b (byRows (rPart B)) (Sg \ seen b B) ≤ 1 := by
  have hx := h.one_x;have hy := h.reverse.one_x
  by_cases hj : j ∈ active b (byRows (rPart B))
  · have hh := AtRead.share h.center_x h.reverse.center_x hj
    rw [h.combined] at hh;omega
  have hh := read_union b (byRows (rPart B)) ((seen a X) \ seen b B) ((seen a Y) \ seen b B)
  rw [h.combined] at hh
  by_cases he : b j ∈ (byRows (rPart X))
  · have hu : b j ∉ (byRows (rPart Y)) := fun ht => h.formula.cycle.live22 h.length _
      (different_rulings h.x_dyad h.y_dyad h.rows_ne he ht)
    have := hy.2 hu hj;omega
  have := hx.2 he hj;omega

theorem low_dim : 2 ≤ finrank F₃ (((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) : Family F₃) := by
  have hh := read_sum b (byRows (rPart B)) (Sg \ seen b B)
  rw [rows_dim,h.line_b] at hh
  have := h.one_m;omega

omit [Fintype I] h in
theorem includes : B ∈ ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) :=
  ⟨row_space _,mem_perp_hull.mpr fun _ hl => by_contra hl.2⟩

theorem others : (Sg \ seen b B)ᶜ = ((u \ g) ∪ (sᶜ \ {i})) ∪ seen b B := by
  have hi := h.atom.single
  have := h.pin
  have := h.sub
  ext l;have := Set.ext_iff.mp hi l;grind

theorem sizes' : (sᶜ \ {i}).ncard = 2 ∧ ((u \ g) ∪ (sᶜ \ {i})).ncard = 12 := by
  have hd : (sᶜ \ {i}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside]
  have hu : Disjoint (u \ g) (sᶜ \ {i}) := Set.disjoint_left.mpr fun _ hl hk => hk.1 (h.sub hl.1)
  exact ⟨hd,by rw [Set.ncard_union_eq hu,hd,h.rest]⟩

theorem x_nonzero : X * B ≠ 0 := by
  obtain ⟨l,hl⟩ := h.seen_on_x
  intro he
  have hh := h.formula.inter_relation Set.inter_subset_right hl he
  rw [width,h.atom.c_rows,rows_dim,h.line_b] at hh
  have := h.atom.weight_y;unfold wt at *;omega

theorem transverse : Disjoint Ag (byRows (normal (cPart B))) := by
  refine Submodule.disjoint_def.mpr fun A hA ha => ?_
  have he := perp_cols_mul (show A ∈ perp (byCols (cPart B)) by rwa [perp_cols]) (columns B)
  obtain ⟨x,y,rfl⟩ := h.apart.expand h.two_tests h.x_here h.y_here hA
  rw [add_mul,Matrix.smul_mul,Matrix.smul_mul] at he
  have hu := eq_neg_of_add_eq_zero_left he
  have hz : x • (X * B) = 0 := Submodule.disjoint_def.mp
    (AtCaps.columns_meet h.x_dyad h.y_dyad h.col_ne) _
    (smul_mem _ x (cols_sends le_rfl (columns X) B))
    (by rw [hu];exact neg_mem (smul_mem _ y (cols_sends le_rfl (columns Y) B)))
  rw [hz,zero_add] at he
  rw [(smul_eq_zero.mp hz).resolve_right h.x_nonzero,
    (smul_eq_zero.mp he).resolve_right h.reverse.x_nonzero,zero_smul,zero_smul,add_zero]

theorem sum_tests : Ag ⊔ (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃) = (byCols P) := by
  refine eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_
  have hh := finrank_sup_add_finrank_inf_eq Ag (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃)
  have ht : Disjoint Ag (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃) := h.transverse.mono_right inf_le_right
  have he : finrank F₃ (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃) = 4 := by
    change finrank F₃ (rectangle P (normal (cPart B))) = _
    rw [rect_dim h.plane,plane_normal h.col_b]
  rw [ht.eq_bot,finrank_bot,h.two_tests,he] at hh
  rw [h.six];omega

theorem compare_a (ht : t ⊆ (u \ g)) : readWidth a (byCols P) t ≤ readWidth a (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃) t := by
  apply finrank_mono
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨U,hU,V,hV,rfl⟩ := Submodule.mem_sup.mp (h.sum_tests.ge hA)
  exact ⟨V,hV,by
    rw [map_add,show words a t U = 0 from funext fun l =>
      mem_perp_hull.mp hU.2 _ (ht l.property),zero_add]⟩

theorem misses_atom : seen b B ⊆ (active a (byRows (normal (cPart B))))ᶜ := by
  rw [← perp_cols,← h.atom.a_cols]
  exact fun _ hl hh => perp_scope _ _ hh hl

theorem on_d : 2 ≤ readWidth a (byRows (normal (cPart B))) (sᶜ \ {i}) := by
  have hh := Splice.read_defect a (byRows (normal (cPart B))) sᶜ
  rw [h.inner_free,h.inside,h.inner,perp_cols,perp_rows,normal_normal,inf_comm] at hh
  have ht : finrank F₃ (byCols (cPart B) ⊓ byRows (normal P) : Family F₃) = 1 := by
    change finrank F₃ (rectangle (cPart B) (normal P)) = 1
    rw [line_rect h.col_b,h.line]
  have hi := read_union a (byRows (normal (cPart B))) (sᶜ \ {i}) {i}
  rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr h.pin),
    (read_zero _ _ _).mpr (Set.singleton_subset_iff.mpr (h.misses_atom h.atom.hits))] at hi
  omega

theorem joint (ht : t ⊆ (u \ g)) (hd : d ⊆ (sᶜ \ {i})) :
    readWidth a (byCols P) t + d.ncard ≤ readWidth a (byRows (normal (cPart B))) (t ∪ d) := by
  have hh := read_union a (byRows (normal (cPart B))) ((sᶜ \ {i}) \ d) d
  rw [Set.sdiff_union_of_subset hd] at hh
  have hl : (((byCols P) ⊓ byRows (normal (cPart B))) : Family F₃) ≤ (byRows (normal (cPart B))) ⊓ perp (hull a d) := by
    refine le_inf inf_le_right (le_trans inf_le_left ?_)
    have hv := perp_anti (hull_mono a (hd.trans Set.sdiff_subset))
    rwa [h.inner,perp_perp] at hv
  have he : ((byRows (normal (cPart B))) ⊓ perp (hull a d)) ⊓ perp (hull a t) = (byRows (normal (cPart B))) ⊓ perp (hull a (t ∪ d)) := by
    refine le_antisymm ?_ ?_
    · rintro Z ⟨⟨hz,hd⟩,ht⟩
      exact ⟨hz,mem_perp_hull.mpr fun k hk => hk.elim (mem_perp_hull.mp ht k) (mem_perp_hull.mp hd k)⟩
    exact fun _ hz => ⟨⟨hz.1,perp_anti (hull_mono a Set.subset_union_right) hz.2⟩,
      perp_anti (hull_mono a Set.subset_union_left) hz.2⟩
  have hr := read_sum a ((byRows (normal (cPart B))) ⊓ perp (hull a d)) t
  rw [he] at hr
  have := (h.compare_a ht).trans (read_subspace a t hl)
  have := read_sum a (byRows (normal (cPart B))) (t ∪ d);have := read_sum a (byRows (normal (cPart B))) d
  have := read_le a (byRows (normal (cPart B))) ((sᶜ \ {i}) \ d);have := Set.ncard_sdiff_add_ncard_of_subset hd
  have := h.sizes'.1;have := h.on_d;omega

theorem size_m : 11 ≤ (active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard := by
  have hh := h.caps.pencil h.formula.cycle.flip h.line_b
    (show turn (((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) : Family F₃) ≤ byCols (rPart B) from flip_subset (show (((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) : Family F₃) ≤ (byRows (rPart B)) from inf_le_left))
    (by rw [turn_dim];exact h.low_dim) (flip_active b (((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) : Family F₃))
  exact (hh.2.2 _ (turn_mem.mpr (by rw [transpose_transpose];exact includes))
    ((wt_transpose _ _).trans h.atom.weight_y)).1

end AtSecond

theorem AtDouble.a_rest (h : AtDouble a b c Z₀ i P s u T g) : width a (u \ g) = 7 := by
  have he : omitOn a (byCols P) (u \ g) = perp (hull a (u \ g)) := inf_eq_right.mpr h.restrict
  have := h.two_tests
  rw [he] at this
  have := dim_perp_hull a (u \ g);omega

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem c_missed : seen b B ⊆ (active c (perp (byRows (rPart B))))ᶜ := by
  rw [← h.atom.c_rows]
  exact fun _ hl hh => perp_scope _ _ hh hl

theorem a_seven : 7 ≤ width a ((u \ g) ∪ (sᶜ \ {i})) :=
  h.a_rest.ge.trans (width_mono _ Set.subset_union_left)

theorem west_five : width b (Sg \ seen b B) ≤ 5 := by
  have := dim_perp_hull b (Sg \ seen b B);have := h.four_west;omega

theorem short : active c ((perp (byRows (rPart B)) ⊓ perp (hull c ((u \ g) ∪ (sᶜ \ {i})))) : Family F₃) ⊆ (Sg \ seen b B) := by
  intro l hl
  by_contra ht
  have hh := h.others.le ht
  exact hh.elim (perp_scope _ _ (active_mono _ inf_le_right hl))
    (fun hs => h.c_missed hs (active_mono _ inf_le_left hl))

theorem c_five : 5 ≤ readWidth c (perp (byRows (rPart B))) ((u \ g) ∪ (sᶜ \ {i})) := by
  have hh := read_sum c (perp (byRows (rPart B))) ((u \ g) ∪ (sᶜ \ {i}))
  have he : finrank F₃ (perp (byRows (rPart B))) = 6 := by
    have := perp_dim (byRows (rPart B));rw [rows_dim,h.line_b] at this;omega
  by_contra! hsmall
  obtain ⟨U,hu,V,hv,hUV⟩ := some_pair (A := ((perp (byRows (rPart B)) ⊓ perp (hull c ((u \ g) ∪ (sᶜ \ {i})))) : Family F₃)) (by omega)
  have hs := sup_le ((span_singleton_le_iff_mem _ _).mpr hu) ((span_singleton_le_iff_mem _ _).mpr hv)
  have hc := (active_mono c hs).trans h.short
  apply h.caps.no_pure h.formula.cycle.cycle hUV.dim ((Set.ncard_mono hc).trans (by rw [h.seven];decide))
    hUV (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _))
  intro Z hZ hz
  have := (h.formula.cycle.cycle.gives ((seen_active c hZ).trans hc)).c_width
  have := h.west_five;have := rank_nonzero hz;omega

theorem product (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0) : finrank F₃ (relations a b ⊤ (byRows (rPart B)) ((u \ g) ∪ (sᶜ \ {i}))) ≤ 7 := by
  have hh := AtRead.upper h.formula (S := ⊤) (W := (byRows (rPart B))) (T := (perp (byRows (rPart B)))) (t := ((u \ g) ∪ (sᶜ \ {i})))
    (fun l hl => (h.others.le (show l ∉ (Sg \ seen b B) from fun hp =>
      (read_zero _ _ _).mp hzero hp hl.1.2)).resolve_right (fun hs => h.c_missed hs hl.2)) (by
      intro A _ V hV Z hZ
      apply mem_perp'.mp hZ
      rw [← flip_cols,transpose_mul]
      exact cols_sends le_rfl (flip_cols.mpr hV) _)
  rw [AtRead.swap] at hh
  have := h.c_five;have := h.sizes';omega

theorem on_t (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0) : ((u \ g) ∪ (sᶜ \ {i})) ⊆ active b (byRows (rPart B)) := by
  have hc : hull b (active b (byRows (rPart B)))ᶜ ≤ byCols (normal (rPart B)) := by
    rw [← perp_rows];exact hull_le.mpr fun _ hl => inactive.mp hl
  have ht := h.caps.physical' h.formula.cycle (plane_normal h.line_b) hc
  have he := Set.eq_of_subset_of_ncard_le (show (Sg \ seen b B) ⊆ (active b (byRows (rPart B)))ᶜ from
    (read_zero _ _ _).mp hzero) (ht.trans h.seven.ge)
  intro k hk
  by_contra hn
  exact (h.others.ge (Or.inl hk)) (he.ge hn)

end AtSecond

namespace AtRead

theorem part_cut (hs : s ⊆ active b T)
    (hu : finrank F₃ (relations a b S T s) ≤ readWidth a S s)
    (hy : Y ∈ T) (ht : t = s \ seen b Y) :
    readWidth a S t + readWidth a S (s \ t) ≤ readWidth a S s ∧
    finrank F₃ (relations a b S T (s \ t)) ≤ readWidth a S (s \ t) := by
  have hh := (tight_parts hs hu hy ht).trans hu
  have he : t ⊆ s := ht.le.trans Set.sdiff_subset
  have hl := rel_lower a b S T (he.trans hs)
  have hr := rel_lower a b S T ((show s \ t ⊆ s from Set.sdiff_subset).trans hs)
  have := read_union a S (s \ t) t
  rw [Set.sdiff_union_of_subset he] at this
  omega

theorem four_parts (hs : s ⊆ active b T)
    (hu : finrank F₃ (relations a b S T s) ≤ readWidth a S s)
    (hq : Quads s d e f g)
    (hd : ∃ U ∈ T, d = s \ seen b U)
    (he : ∃ U ∈ T, e = s \ seen b U)
    (hf : ∃ U ∈ T, f = s \ seen b U) :
    readWidth a S d + readWidth a S e + readWidth a S f + readWidth a S g ≤ readWidth a S s := by
  obtain ⟨A,hA,hA'⟩ := hd
  obtain ⟨B,hB,hB'⟩ := he
  obtain ⟨C,hC,hC'⟩ := hf
  have hv := hq.cover
  have hh := part_cut hs hu hA hA'
  have ht := part_cut (Set.sdiff_subset.trans hs) hh.2 hB
    (show e = (s \ d) \ seen b B by have := Set.disjoint_left.mp hq.st;grind)
  have hl := part_cut (Set.sdiff_subset.trans (Set.sdiff_subset.trans hs)) ht.2 hC
    (show f = ((s \ d) \ e) \ seen b C by
      have := Set.disjoint_left.mp hq.sv;have := Set.disjoint_left.mp hq.tv;grind)
  have hge : (((s \ d) \ e) \ f) = g := by
    have := Set.disjoint_left.mp hq.sw;have := Set.disjoint_left.mp hq.tw;have := Set.disjoint_left.mp hq.vw;grind
  rw [hge] at hl
  omega

end AtRead

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

def cutAt (b : I → M F₃) (B : M F₃) (v t : Set I) :=
  ∃ A ∈ (byRows (rPart B)), A ∉ F₃ ∙ B ∧ t = v \ seen b A

theorem clear_set : Disjoint ((u \ g) ∪ (sᶜ \ {i})) (seen b B) := by
  apply Set.disjoint_left.mpr
  rintro k (hk|hk) hh
  · exact hh (mem_perp_hull.mp h.member _ hk)
  exact hk.2 (h.atom.single.le ⟨hh,hk.1⟩)

theorem cuts (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0) :
    ∃ d e f w, Quads ((u \ g) ∪ (sᶜ \ {i})) d e f w ∧ cutAt b B ((u \ g) ∪ (sᶜ \ {i})) d ∧ cutAt b B ((u \ g) ∪ (sᶜ \ {i})) e ∧
      cutAt b B ((u \ g) ∪ (sᶜ \ {i})) f ∧ cutAt b B ((u \ g) ∪ (sᶜ \ {i})) w := by
  exact quad_outside (by rw [rows_dim,h.line_b]) (row_space B) h.nz
    (h.on_t hzero) h.clear_set (cutAt b B ((u \ g) ∪ (sᶜ \ {i})))
    fun Y hy hn => ⟨Y,hy,hn,rfl⟩

theorem cut_size (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) : t.ncard ≤ 4 ∧ readWidth b (byRows (rPart B)) t ≤ 1 := by
  obtain ⟨A,hA,hAB,rfl⟩ := ht
  have ha : Apart F₃ B A := ⟨h.nz,hAB⟩
  let L := F₃ ∙ B ⊔ F₃ ∙ A
  have hl : L ≤ (byRows (rPart B)) := sup_le ((span_singleton_le_iff_mem _ _).mpr (row_space _))
    ((span_singleton_le_iff_mem _ _).mpr hA)
  have he : active b L = seen b B ∪ seen b A :=
    (ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) b).symm
  have hd : Disjoint (((u \ g) ∪ (sᶜ \ {i})) \ seen b A) (active b L) := by
    rw [he];exact Set.disjoint_left.mpr fun _ hl hh =>
      hl.2 (hh.resolve_left (Set.disjoint_left.mp h.clear_set hl.1))
  have hs : (((u \ g) ∪ (sᶜ \ {i})) \ seen b A) ∪ active b L ⊆ (Sg \ seen b B)ᶜ := by
    rw [h.others]
    exact Set.union_subset (Set.sdiff_subset.trans Set.subset_union_left) (h.others.le |>.trans' (fun k hk =>
      show k ∈ (Sg \ seen b B)ᶜ from fun h' => (read_zero _ _ _).mp hzero h' (active_mono _ hl hk)))
  have hh := Set.ncard_mono hs
  rw [Set.ncard_union_eq hd] at hh
  have hn := (h.caps.pencil h.formula.cycle.flip h.line_b
    (show turn L ≤ byCols (rPart B) from flip_subset hl)
    (by rw [turn_dim];exact ha.dim.ge) (flip_active b L)).2.2 _ (turn_mem.mpr
      (by rw [transpose_transpose];exact (mem_sup_left (mem_span_singleton_self B) : B ∈ L)))
    ((wt_transpose _ _).trans h.atom.weight_y)
  have := ncard_parts (Sg \ seen b B);have := h.seven;have := h.length
  have hb : L ≤ (byRows (rPart B)) ⊓ perp (hull b (((u \ g) ∪ (sᶜ \ {i})) \ seen b A)) := le_inf hl (fun _ ha =>
    mem_perp_hull.mpr fun _ hv => by_contra fun hp => Set.disjoint_left.mp hd hv (seen_active b ha hp))
  have hv := read_sum b (byRows (rPart B)) (((u \ g) ∪ (sᶜ \ {i})) \ seen b A)
  rw [rows_dim,h.line_b] at hv
  have := ha.dim.ge.trans (finrank_mono hb)
  exact ⟨by omega,by omega⟩

omit [Fintype I] h in
theorem cut_in (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) : t ⊆ ((u \ g) ∪ (sᶜ \ {i})) := by
  obtain ⟨_,_,_,he⟩ := ht;exact he.le.trans Set.sdiff_subset

theorem separate (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) (hl : l ∈ t) (hk : k ∈ t) (hlk : l ≠ k) : Apart F₃ (a k) (a l) := by
  refine ⟨h.formula.live22 h.length _,fun he => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he
  obtain ⟨U,hu,hu'⟩ := h.on_t hzero (cut_in ht hk)
  let d := trace (b l * U) / trace (b k * U)
  let b' := fun m => if m = l then (b l)ᵀ - d • (b k)ᵀ else (b m)ᵀ
  have hc : hull b' (insert l (Sg \ seen b B)) ≤ byRows (normal (rPart B)) := by
    refine hull_le.mpr ?_
    rintro m (h'|hi)
    · subst m
      have hn : b l - d • b k ∈ (perp (byRows (rPart B))) := by
        apply mem_perp.mpr
        intro Z hz
        have hh : words b t U ≠ 0 := fun he => hu' (congrFun he ⟨k,hk⟩)
        have hv : (byRows (rPart B)).map (words b t) ≤ F₃ ∙ words b t U :=
          (eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr
            (show words b t U ∈ (byRows (rPart B)).map (words b t) from ⟨_,hu,rfl⟩))
            (by rw [finrank_span_singleton hh];exact (h.cut_size hzero ht).2)).ge
        obtain ⟨m,hm⟩ := mem_span_singleton.mp (hv ⟨_,hz,rfl⟩)
        have h₀ : m * trace (b l * U) = trace (b l * Z) := congrFun hm ⟨l,hl⟩
        have h₁ : m * trace (b k * U) = trace (b k * Z) := congrFun hm ⟨k,hk⟩
        rw [sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,← h₀,← h₁,mul_left_comm d,
          show d = _ / _ from rfl,div_mul_cancel₀ _ hu',sub_self]
      rw [perp_rows] at hn
      rw [show b' l = _ from ite_eq_left rfl,← flip_cols,transpose_sub,transpose_smul,transpose_transpose,transpose_transpose]
      exact hn
    have hh : m ≠ l := by rintro rfl;exact h.others.ge (Or.inl (cut_in ht hl)) hi
    rw [show b' m = _ from ite_eq_right hh,← flip_cols,transpose_transpose,← perp_rows]
    exact inactive.mp ((read_zero _ _ _).mp hzero hi)
  have he : flipList a l = r • flipList a k := by simp [flipList,← hr]
  have := h.caps.physical (h.formula.cycle.flip.pair_move hlk he d) (plane_normal h.line_b) hc
  rw [Set.ncard_insert_of_notMem (h.others.ge (Or.inl (cut_in ht hl))),h.seven] at this
  omega

theorem all_d : readWidth b (byRows (rPart B)) sᶜ = 3 := by
  have he : (byRows (rPart B)) ⊓ perp (hull b sᶜ) = ⊥ := by
    refine eq_bot_iff.mpr fun A hA => ?_
    have ht := hA.2
    rw [← h.seen_eq,h.formula.cycle.cycle.left_at_min (by rw [h.weight,h.rank]),perp_cols] at ht
    by_contra hn
    have hu := rank_nonzero (X := A) hn
    have hl := rPart_le.mpr hA.1
    have hh := eq_of_le_of_finrank_le hl (by rw [h.line_b,rPart_dim];exact hu)
    have hv : B ∈ byRows (normal (cPart Z₀)) := by
      have hb := row_space B
      rw [← hh] at hb
      exact rows_sub (rPart_le.mpr ht) hb
    rw [← perp_cols,← h.formula.cycle.cycle.left_at_min (X := Z₀) (by rw [h.weight,h.rank]),h.seen_eq] at hv
    exact h.atom.hits (mem_perp_hull.mp hv i h.pin)
  have := read_sum b (byRows (rPart B)) sᶜ
  rw [he,finrank_bot,rows_dim,h.line_b] at this;omega

theorem cut_total (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) : width a t + width a (((u \ g) ∪ (sᶜ \ {i})) \ t) ≤ 7 := by
  obtain ⟨A,hA,_,he⟩ := ht
  have hh := AtRead.tight_parts (h.on_t hzero)
    (show finrank F₃ (relations a b ⊤ (byRows (rPart B)) ((u \ g) ∪ (sᶜ \ {i}))) ≤ readWidth a ⊤ ((u \ g) ∪ (sᶜ \ {i})) by rw [read_top];exact (h.product hzero).trans h.a_seven)
    hA he
  have hv := (Nat.add_le_add (AtRead.rel_lower a b ⊤ (byRows (rPart B)) ((cut_in ⟨_,hA,by assumption,he⟩).trans (h.on_t hzero)))
    (AtRead.rel_lower a b ⊤ (byRows (rPart B)) (Set.sdiff_subset.trans (h.on_t hzero)))).trans (hh.trans (h.product hzero))
  rwa [read_top,read_top] at hv

theorem cut_inner (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) : (t ∩ (sᶜ \ {i})).ncard ≤ 1 := by
  have hv : t ∩ (sᶜ \ {i}) ⊆ sᶜ := Set.inter_subset_right.trans Set.sdiff_subset
  have hh := read_union b (byRows (rPart B)) (sᶜ \ (t ∩ (sᶜ \ {i}))) (t ∩ (sᶜ \ {i}))
  rw [Set.sdiff_union_of_subset hv,h.all_d] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset hv
  have := read_le b (byRows (rPart B)) (sᶜ \ (t ∩ (sᶜ \ {i})))
  have := (read_mono b (byRows (rPart B)) (show t ∩ (sᶜ \ {i}) ⊆ t from Set.inter_subset_left)).trans (h.cut_size hzero ht).2
  have := h.inside;omega

theorem cut_min (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) (hn : 2 ≤ t.ncard) : 2 ≤ width a t := by
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  obtain ⟨k,hk,hkl⟩ := Set.exists_ne_of_one_lt_ncard hn l
  have hd := (h.separate hzero ht hk hl hkl).dim
  exact hd.ge.trans (finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull a hl))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull a hk))))

theorem cut_count (hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0)
    (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) :
    t.ncard + (t ∩ (sᶜ \ {i})).ncard ≤ 2 * width a t ∧
    (t.ncard + (t ∩ (sᶜ \ {i})).ncard = 2 * width a t →
      (t.ncard = 0 ∨ t.ncard = 4) ∧ (t ∩ (sᶜ \ {i})).ncard = 0 ∨
      t.ncard = 3 ∧ (t ∩ (sᶜ \ {i})).ncard = 1) := by
  have hh : t \ (sᶜ \ {i}) ⊆ (u \ g) := fun _ hl => (cut_in ht hl.1).resolve_right hl.2
  have hv := h.joint hh (show t ∩ (sᶜ \ {i}) ⊆ (sᶜ \ {i}) from Set.inter_subset_right)
  rw [show t \ (sᶜ \ {i}) ∪ t ∩ (sᶜ \ {i}) = t by grind] at hv
  have hm := read_subspace a t (show (byRows (normal (cPart B))) ≤ ⊤ from le_top)
  rw [read_top] at hm
  have hl := Set.ncard_sdiff_add_ncard_of_subset (show t ∩ (sᶜ \ {i}) ⊆ t from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm] at hl
  have hu : t \ (sᶜ \ {i}) = ∅ → t ∩ (sᶜ \ {i}) = ∅ := by
    intro he
    have hr : (u \ g) ⊆ ((u \ g) ∪ (sᶜ \ {i})) \ t := by
      intro k hk
      have hh : k ∉ (sᶜ \ {i}) := fun hd => hd.1 (h.sub hk.1)
      exact ⟨Or.inl hk,fun hp => (show k ∈ t \ (sᶜ \ {i}) from ⟨hp,hh⟩) |> he.le⟩
    have := h.a_rest.ge.trans (width_mono a hr)
    have := h.cut_total hzero ht
    exact (Set.ncard_eq_zero (by toFinite_tac)).mp (by omega)
  rw [← Set.ncard_eq_zero,← Set.ncard_eq_zero] at hu
  have := h.cut_inner hzero ht
  have := (h.cut_size hzero ht).1
  have := h.cut_min hzero ht
  have := h.reads (hh.trans (Set.sdiff_subset.trans h.sub));omega

theorem nonzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 1 := by
  by_contra hn
  have hzero : readWidth b (byRows (rPart B)) (Sg \ seen b B) = 0 := by have := h.one_m;omega
  obtain ⟨d,e,f,w,hq,hd,he,hf,hw⟩ := h.cuts hzero
  have hc : Quads (sᶜ \ {i}) (d ∩ (sᶜ \ {i})) (e ∩ (sᶜ \ {i})) (f ∩ (sᶜ \ {i})) (w ∩ (sᶜ \ {i})) :=
    ⟨by rw [← Set.union_inter_distrib_right,← Set.union_inter_distrib_right,← Set.union_inter_distrib_right,hq.cover,Set.inter_eq_self_of_subset_right Set.subset_union_right],
      hq.st.mono Set.inter_subset_left Set.inter_subset_left,
      hq.sv.mono Set.inter_subset_left Set.inter_subset_left,
      hq.sw.mono Set.inter_subset_left Set.inter_subset_left,
      hq.tv.mono Set.inter_subset_left Set.inter_subset_left,
      hq.tw.mono Set.inter_subset_left Set.inter_subset_left,
      hq.vw.mono Set.inter_subset_left Set.inter_subset_left⟩
  have HH {t : Set I} (ht : cutAt b B ((u \ g) ∪ (sᶜ \ {i})) t) : ∃ U ∈ (byRows (rPart B)), t = ((u \ g) ∪ (sᶜ \ {i})) \ seen b U := by
    obtain ⟨U,hU,_,hh⟩ := ht;exact ⟨_,hU,hh⟩
  have hl := AtRead.four_parts (h.on_t hzero)
    (show finrank F₃ (relations a b ⊤ (byRows (rPart B)) ((u \ g) ∪ (sᶜ \ {i}))) ≤ readWidth a ⊤ ((u \ g) ∪ (sᶜ \ {i})) by rw [read_top];exact (h.product hzero).trans h.a_seven)
    hq (HH hd) (HH he) (HH hf)
  have ht := (AtRead.rel_lower a b ⊤ (byRows (rPart B)) (h.on_t hzero)).trans (h.product hzero)
  rw [read_top,read_top,read_top,read_top,read_top] at hl
  rw [read_top] at ht
  have := h.cut_count hzero hd;have := h.cut_count hzero he
  have := h.cut_count hzero hf;have := h.cut_count hzero hw
  have := h.sizes';have := hq.total;have := hc.total
  omega

theorem x_plane : (rectangle (normal (rPart B)) (rPart X)) ≤ hull b ((seen a X) \ seen b B) := by
  let L := hull b (seen a X) ⊓ perp (F₃ ∙ B)
  have he : hull b ((seen a X) \ seen b B) ≤ L := le_inf (hull_mono _ Set.sdiff_subset)
    (hull_le.mpr fun _ hl => mem_perp.mpr fun C hC => by
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hC
      rw [Matrix.mul_smul,trace_smul,show trace (_ * B) = 0 from by_contra hl.2,smul_zero])
  have hd : L < hull b (seen a X) := by
    refine lt_of_le_not_ge inf_le_left fun hh => ?_
    obtain ⟨k,hk,hk'⟩ := h.seen_on_x
    exact hk' (mem_perp.mp (hh (mem_hull b hk)).2 _ (mem_span_singleton_self _))
  have hu := finrank_lt_finrank_of_lt hd
  rw [← width,(h.formula.five_width h.length h.x_dyad h.x_five).1] at hu
  have hh := width_drop b (show ((seen a X) \ seen b B) ⊆ (seen a X) from Set.sdiff_subset)
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show (seen a X) ∩ seen b B ⊆ (seen a X) from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm,h.x_only_one] at ht
  have hv := eq_of_le_of_finrank_le he (by
    rw [← width];have := (h.formula.five_width h.length h.x_dyad h.x_five).1;omega)
  rw [hv]
  refine le_inf (inf_le_right.trans (h.formula.gives (Set.Subset.refl _)).right_space) ?_
  exact le_trans (show (rectangle (normal (rPart B)) (rPart X)) ≤ perp (byRows (rPart B)) by rw [perp_rows];exact inf_le_left)
    (perp_anti ((span_singleton_le_iff_mem _ _).mpr (row_space _)))

theorem x_inside_h : (rectangle (normal (rPart B)) (rPart X)) ≤ (hull b (Sg \ seen b B) ⊓ perp (byRows (rPart B))) :=
  le_inf (h.x_plane.trans (hull_mono b (Set.subset_union_left.trans h.combined.le)))
    (by rw [perp_rows];exact inf_le_left)

theorem x_dim : finrank F₃ (rectangle (normal (rPart B)) (rPart X)) = 2 := by rw [rect_dim (plane_normal h.line_b),rPart_dim,h.x_dyad]

theorem sum_h : (rectangle (normal (rPart B)) (rPart X)) ⊔ (rectangle (normal (rPart B)) (rPart Y)) = (hull b (Sg \ seen b B) ⊓ perp (byRows (rPart B))) := by
  refine eq_of_le_of_finrank_le (sup_le h.x_inside_h h.reverse.x_inside_h) ?_
  have hd : (rectangle (normal (rPart B)) (rPart X)) ⊓ (rectangle (normal (rPart B)) (rPart Y)) = ⊥ :=
    eq_bot_iff.mpr fun _ hl => different_rulings h.x_dyad h.y_dyad h.rows_ne hl.1.2 hl.2.2
  have hh := finrank_sup_add_finrank_inf_eq (rectangle (normal (rPart B)) (rPart X)) (rectangle (normal (rPart B)) (rPart Y))
  rw [h.x_dim,h.reverse.x_dim,hd,finrank_bot] at hh
  have := Splice.read_defect b (byRows (rPart B)) (Sg \ seen b B);have := h.nonzero;have := h.west_five;omega

theorem reach : (byCols (normal (rPart X ⊔ rPart Y))) ≤ (perp (hull b (Sg \ seen b B))) ⊔ (byRows (rPart B)) := by
  have ht : (hull b (Sg \ seen b B) ⊓ perp (byRows (rPart B))) ≤ byRows (rPart X ⊔ rPart Y) := by
    rw [← h.sum_h]
    exact sup_le (inf_le_right.trans (rows_sub le_sup_left)) (inf_le_right.trans (rows_sub le_sup_right))
  have hs := perp_anti ht
  rw [perp_rows] at hs
  have hv : perp ((perp (hull b (Sg \ seen b B))) ⊔ (byRows (rPart B))) ≤ (hull b (Sg \ seen b B) ⊓ perp (byRows (rPart B))) :=
    le_inf ((perp_anti (show (perp (hull b (Sg \ seen b B))) ≤ (perp (hull b (Sg \ seen b B))) ⊔ (byRows (rPart B)) from le_sup_left)).trans (perp_perp _).le) (perp_anti le_sup_right)
  exact (hs.trans (perp_anti hv)).trans (perp_perp _).le

theorem z_dim : finrank F₃ (normal (rPart X ⊔ rPart Y)) = 1 := by
  have hd := AtPort.line_disjoint ((rPart_dim _).trans h.x_dyad) ((rPart_dim _).trans h.y_dyad) h.rows_ne
  have hv : rPart X ⊓ rPart Y = ⊥ := by
    refine eq_bot_iff.mpr fun p hp => ?_
    by_contra hn
    exact dy_ne hn hn (hd.eq_bot.le ⟨dy_cols hp.1 p,dy_cols hp.2 p⟩)
  have := finrank_sup_add_finrank_inf_eq (rPart X) (rPart Y)
  rw [rPart_dim,rPart_dim,h.x_dyad,h.y_dyad,hv,finrank_bot] at this
  exact normal_line (by simpa using this)

theorem misses (hZ : Z ∈ (perp (byRows (rPart B)))) (ht : seen c Z ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ t) (hV : A ∈ (byCols (normal (rPart X ⊔ rPart Y)))) :
    A * Z ∈ hull a t := by
  obtain ⟨U,hU,V,hV₁,rfl⟩ := Submodule.mem_sup.mp (h.reach hV)
  have he : V * Z = 0 := by
    have hh := hZ
    rw [perp_rows] at hh
    exact perp_cols_mul (by rw [perp_cols,normal_normal];exact hV₁) hh
  rw [add_mul,he,add_zero]
  refine hull_mono _ ?_ (h.formula.cycle.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
  rintro l ⟨hl,hl'⟩
  have hh : l ∈ (Sg \ seen b B)ᶜ := fun he => hl (mem_perp_hull.mp hU _ he)
  exact ht ⟨hl',(h.others.le hh).resolve_right (fun hs => h.c_missed hs (seen_active _ hZ hl'))⟩

theorem reach_full (hZ : Z ∈ (perp (byRows (rPart B)))) (ht : seen c Z ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ t) :
    rectangle (normal (rPart X ⊔ rPart Y)) (rPart Z) ≤ hull a t := by
  obtain ⟨p,hp,hp'⟩ := line_shape h.z_dim
  rw [hp',ray_rectangle _ hp]
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  have hu := h.misses hZ ht (dy_cols (show p ∈ (normal (rPart X ⊔ rPart Y)) by rw [hp'];exact mem_span_singleton_self _) q)
  rw [dy,vecMulVec_mul] at hu
  exact hu

theorem answer (hA : seen a A ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ t) (hV : C ∈ (byCols (normal (rPart X ⊔ rPart Y)))) :
    A * C ∈ (byRows (rPart B)) ⊔ hull c t := by
  obtain ⟨U,hU,V,hV',rfl⟩ := Submodule.mem_sup.mp (h.reach hV)
  rw [mul_add]
  refine add_mem ?_ (mem_sup_left ?_)
  · rw [← h.atom.c_rows,← hull_union_eq]
    refine hull_mono _ ?_ (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
    rintro l ⟨hl,hl'⟩
    have hh : l ∈ (Sg \ seen b B)ᶜ := fun he => hl' (mem_perp_hull.mp hU _ he)
    exact or_iff_not_imp_left.mpr fun hs => hA ⟨hl,(h.others.le hh).resolve_right hs⟩
  rw [← flip_cols,transpose_mul];exact cols_sends le_rfl (flip_cols.mpr hV') _

theorem scalar (hA : seen a A ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ t) (ht : t.ncard ≤ 1) :
    ∀ C ∈ (byCols (normal (rPart X ⊔ rPart Y))), A * C = 0 := by
  intro C hC
  refine mul_zero_columns.mpr ((cPart_le.mpr hC).trans ?_)
  intro p hp
  change A *ᵥ p = 0
  by_contra hn
  let L := F₃ ∙ (A *ᵥ p)
  have he : byCols L ≤ (byRows (rPart B)) ⊔ hull c t := by
    refine cols_le_iff.mpr fun q hq r => ?_
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hq
    have hh := h.answer hA (dy_cols hp r)
    rw [dy,mul_vecMulVec] at hh
    rw [dy,smul_vecMulVec];exact smul_mem _ _ hh
  have hh : finrank F₃ (byCols L ⊓ (byRows (rPart B)) : Family F₃) = 1 := by
    change finrank F₃ (rectangle L (rPart B)) = _
    unfold L;rw [line_rect (finrank_span_singleton hn),h.line_b]
  have hv := finrank_sup_add_finrank_inf_eq (byCols L) (byRows (rPart B))
  rw [hh,cols_dim,show finrank F₃ L = 1 from finrank_span_singleton hn,rows_dim,h.line_b] at hv
  have hu := finrank_sup_add_finrank_inf_eq (byRows (rPart B)) (hull c t)
  rw [rows_dim,h.line_b,← width] at hu
  have := finrank_mono (sup_le he (show (byRows (rPart B)) ≤ (byRows (rPart B)) ⊔ hull c t from le_sup_left))
  have := width_le c t;omega

theorem active_l : (active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) ⊆ ((u \ g) ∪ (sᶜ \ {i})) ∪ seen b B := by
  rw [← h.others]
  exact (active_mono _ inf_le_right).trans (perp_scope _ _)

theorem product_l : width a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) + readWidth c (perp (byRows (rPart B))) (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) ≤ (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard := by
  have hh := AtRead.triple h.formula.cycle (S := (((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))) : Family F₃)) (W := (perp (byRows (rPart B)))) (T := ⊤) (t := (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))
    (fun _ hl => ⟨(h.active_l hl.1.1).resolve_right (fun hs => h.c_missed hs hl.1.2),hl.1.1⟩)
    Set.inter_subset_right (fun V hV Z hZ A _ => by
      have hh := hZ
      rw [perp_rows] at hh
      rw [perp_cols_mul (show V ∈ perp (byCols (normal (rPart B))) by rw [perp_cols,normal_normal];exact hV.1) hh,
        zero_mul,trace_zero])
  rwa [read_top,add_comm] at hh

theorem unused_size : (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard + (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard = 12 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) ⊆ ((u \ g) ∪ (sᶜ \ {i})) from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm,h.sizes'.2] at hh
  exact hh

omit [Fintype I] h in
theorem diff : ((u \ g) ∪ (sᶜ \ {i})) \ (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) = (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) := by rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff]

theorem projected : readWidth c (perp (byRows (rPart B))) (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) + finrank F₃ ((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) : Family F₃) = 6 := by
  have := perp_dim (byRows (rPart B));rw [rows_dim,h.line_b] at this
  exact (read_sum _ _ _).trans (by omega)

theorem losses :
    (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard + 1 ≤ readWidth a (perp (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) + finrank F₃ ((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) : Family F₃) := by
  have hh := read_drop a ⊤ ((u \ g) ∪ (sᶜ \ {i})) (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))))
  rw [read_top,read_top,top_inf_eq,diff] at hh
  have := h.projected;have := h.product_l;have := h.a_seven;have := h.unused_size;omega

end AtSecond

namespace AtRead

theorem on_axes (h : readWidth a S t = t.ncard)
    (hu : ∀ A ∈ S, (seen a A ∩ t).ncard ≤ 1 → A ∈ T) :
    S ≤ T := by
  have ht : S.map (words a t) = ⊤ := eq_top_of_finrank_eq (by
    rw [finrank_pi,Set.fintypeCard_eq_ncard];exact h)
  have he' : (S ⊓ T).map (words a t) = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    rw [← Finset.univ_sum_single w]
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨A,hA,hA'⟩ := (show Pi.single l (w l) ∈ S.map (words a t) by rw [ht];trivial)
    refine ⟨A,⟨hA,hu _ hA ((Set.ncard_mono (show seen a A ∩ t ⊆ {l.val} from ?_)).trans (Set.ncard_singleton _).le)⟩,hA'⟩
    intro k hk
    by_contra hn
    have hh := congrFun hA' ⟨k,hk.2⟩
    rw [Pi.single_apply,ite_eq_right (fun (h : (⟨k,hk.2⟩ : t) = l) => hn (congrArg Subtype.val h))] at hh
    exact hk.1 hh
  intro X hx
  obtain ⟨Y,hy,hy'⟩ := (show words a t X ∈ (S ⊓ T).map (words a t) by rw [he'];trivial)
  have hz : X - Y ∈ T := by
    refine hu _ (sub_mem hx hy.1) ?_
    rw [show seen a (X-Y) ∩ t = ∅ from Set.eq_empty_of_forall_notMem fun k hk =>
      hk.1 (show words a t (X-Y) ⟨k,hk.2⟩ = 0 by rw [map_sub,hy',sub_self];rfl)]
    simp
  simpa using add_mem hz hy.2

end AtRead

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

omit [Fintype I] h in
theorem sparse_a (hA : A ∈ (perp (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))))))) : seen a A ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ seen a A ∩ (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) := by
  intro l hl
  exact ⟨hl.1,hl.2,fun hp => hl.1 (mem_perp_hull.mp hA _ ⟨hl.2,hp⟩)⟩

omit [Fintype I] h in
theorem sparse_c (hZ : Z ∈ ((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) : Family F₃)) : seen c Z ∩ ((u \ g) ∪ (sᶜ \ {i})) ⊆ (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) :=
  fun _ hl => ⟨hl.2,fun hp => hl.1 (mem_perp_hull.mp hZ.2 _ ⟨hl.2,hp⟩)⟩

theorem two_tests_c : 2 ≤ finrank F₃ ((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) : Family F₃) := by
  by_contra! hsmall
  have hw := read_le a (perp (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))))
  have := h.losses
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := ((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) : Family F₃)) (by omega)
  have he : rectangle (normal (rPart X ⊔ rPart Y)) (rPart Z) ≤ ⊥ := by
    have hh := h.reach_full hZ.1 (sparse_c hZ)
    have hv : hull a (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) ⊓ hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) = ⊥ := by
      have hh := finrank_sup_add_finrank_inf_eq (hull a (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))))) (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))
      rw [← hull_union_eq,show (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) ∪ (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) = ((u \ g) ∪ (sᶜ \ {i})) by grind,← width,← width,← width] at hh
      have := h.a_seven;have := h.product_l;have := h.projected
      have := h.unused_size;have := width_le a (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B))))
      exact Submodule.finrank_eq_zero.mp (by omega)
    rw [← hv]
    refine le_inf hh ?_
    have hf : ∀ C ∈ (byCols (normal (rPart X ⊔ rPart Y))), C * Z ∈ hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) := by
      intro C hC
      have hm : (perp (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) ≤ (LinearMap.mulRight F₃ C).ker := AtRead.on_axes
        (show readWidth a (perp (hull a (((u \ g) ∪ (sᶜ \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))))) (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))) = (((u \ g) ∪ (sᶜ \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b (Sg \ seen b B)))).ncard by omega)
        (fun A hA ht => h.scalar (sparse_a hA) ht _ hC)
      refine (perp_perp _).le (mem_perp'.mpr fun A hA => ?_)
      rw [← mul_assoc,show A * C = 0 from hm hA,zero_mul,trace_zero]
    obtain ⟨p,hp,hp'⟩ := line_shape h.z_dim
    rw [hp',ray_rectangle _ hp]
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    have hh := hf _ (dy_cols (show p ∈ (normal (rPart X ⊔ rPart Y)) by rw [hp'];exact mem_span_singleton_self _) q)
    rw [dy,vecMulVec_mul] at hh;exact hh
  obtain ⟨p,hp,hp'⟩ := line_shape h.z_dim
  have hh := finrank_mono he
  rw [hp',line_rect (finrank_span_singleton hp),rPart_dim,finrank_bot] at hh
  have := rank_nonzero hz;omega

end AtSecond

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem pure_single (hB : B ∈ Bg) (hr : B.rank = 1) (hk : k ∈ (((seen a Y) \ {j}) \ active a (byCols (cPart X)))) (hb : k ∈ seen b B) :
    (((seen a Y) \ {j}) ∩ seen b B) = {k} := by
  let L := cPart B
  have hl : finrank F₃ L = 1 := (cPart_dim _).trans hr
  obtain ⟨C,hC,hc,he⟩ := h.single_inside hl hk ⟨_,⟨hB,columns B⟩,hb⟩
  have ho : F₃ ∙ C = Bg ⊓ byCols L :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hC) (by
      rw [finrank_span_singleton (show C ≠ 0 from fun ht => hc (by rw [ht,mul_zero,trace_zero]))]
      exact h.line_dim hl)
  have he' : seen b B ⊆ seen b C := by
    have hh := seen_active b (show B ∈ F₃ ∙ C from ho.ge ⟨hB,columns _⟩)
    rwa [active_line] at hh
  exact Set.Subset.antisymm ((Set.inter_subset_inter_right _ he').trans he.le)
    (Set.singleton_subset_iff.mpr ⟨hk.1,hb⟩)

theorem side_count (hB : B ∈ Bg) (hr : B.rank = 1) :
    (((seen a Y) \ {j}) ∩ seen b B).ncard ≤ 2 ∧ (2 ≤ (((seen a Y) \ {j}) ∩ seen b B).ncard → (((seen a Y) \ {j}) ∩ seen b B) ⊆ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))) := by
  have hv : 2 ≤ (((seen a Y) \ {j}) ∩ seen b B).ncard → (((seen a Y) \ {j}) ∩ seen b B) ⊆ (((seen a Y) \ {j}) ∩ active a (byCols (cPart X))) := by
    intro ht l hl
    exact ⟨hl.1,by_contra fun hp => by
      rw [h.pure_single hB hr ⟨hl.1,hp⟩ hl.2,Set.ncard_singleton] at ht;omega⟩
  exact ⟨by by_contra! hlarge;have := (Set.ncard_mono (hv (by omega))).trans h.mixed.2.2.2;omega,hv⟩

theorem none_single (hA : A ∈ (byCols P)) (hB : B ∈ Bg)
    (hk : k ∈ seen a A ∩ (g ∩ seen b B)) (hs : seen a A ∩ (g ∩ seen b B) ⊆ {k}) : False := by
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := h.covered
  have hh := h.formula A B Z
  rw [mem_perp'.mp (h.annihilator hZ) _ (cols_sends le_rfl hA B),Finset.sum_eq_single k] at hh
  · exact mul_ne_zero (mul_ne_zero hk.1 hk.2.2) (hz hk.2.1) hh.symm
  · intro l _ hl
    by_contra hn
    obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp hn
    have hu := h.on_z hA hB (mul_ne_zero_iff.mp hx)
    have ht := h.scope.ge ⟨hu.1,_,h.pencil hZ,hz⟩
    exact hl (hs ⟨(mul_ne_zero_iff.mp hx).1,by_contra fun hp => hu.2 ⟨ht,hp⟩,(mul_ne_zero_iff.mp hx).2⟩)
  simp

theorem hits_center (hB : B ∈ Bg) (hk : k ∈ ((seen a Y) \ {j})) (he : (((seen a Y) \ {j}) ∩ seen b B) = {k}) :
    j ∈ seen b B ↔ k ∈ g := by
  constructor
  · intro hj
    by_contra hn
    refine h.none_single h.y_here.1 hB ⟨h.swap.in_x,h.center,hj⟩ fun l hl => ?_
    exact by_contra fun hp => hn ((show l = k from he.le ⟨⟨hl.1,hp⟩,hl.2.2⟩) ▸ hl.2.1)
  intro hg
  by_contra hn
  refine h.none_single h.y_here.1 hB ⟨hk.1,hg,(he.ge rfl).2⟩ fun l hl => ?_
  exact he.le ⟨⟨hl.1,fun hl' => hn ((show l = j from hl') ▸ hl.2.2)⟩,hl.2.2⟩

theorem misses_center (hB : B ∈ Bg) (hk : k ∈ (s \ u)) (he : (((seen a Y) \ {j}) ∩ seen b B) = {k}) :
    j ∉ seen b B ∧ (g ∩ seen b B) ⊆ (((seen a X) \ {j}) ∩ seen b B) := by
  have hn : j ∉ seen b B := fun hj => hk.2 (h.small ((h.hits_center hB (he.ge rfl).1 he).mp hj))
  refine ⟨hn,fun l hl => ?_⟩
  have hl' : l ∉ ({j} : Set I) := fun hp => hn ((show l = j from hp) ▸ hl.2)
  have ht := h.cover.ge (show l ∈ Sg from ⟨h.out hl.1,fun hv => hv.2 hl.1⟩)
  exact ⟨⟨ht.resolve_right (fun hs => hk.2 (h.small ((show l = k from he.le ⟨⟨hs,hl'⟩,hl.2⟩) ▸ hl.1))),hl'⟩,hl.2⟩

theorem pair_free (ht : t ⊆ (seen a X)) (ht' : t.ncard ≤ 2) : width c t = t.ncard := by
  by_cases hn : 2 ≤ t.ncard
  · obtain ⟨k,hk,l,hl,hkl⟩ := (Set.one_lt_ncard (hs := Set.toFinite _)).mp hn
    have hh := h.formula.flip.five_apart h.length ((rank_transpose _).trans h.x_dyad)
      (by rw [wt_transpose,h.x_five]) (by rw [seen_transpose];exact ht hk)
      (by rw [seen_transpose];exact ht hl) hkl
    refine (width_le _ _).antisymm ?_
    rw [← flip_width]
    exact (ht'.trans hh.dim.ge).trans (finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr
      (mem_hull _ hl)) ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hk))))
  by_contra ht''
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by have := width_le c t;omega)
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hl))
  rw [← width,finrank_span_singleton (h.formula.cycle.cycle.live22 h.length _)] at hh
  have := width_le c t;omega

theorem no_pair (hB : B ∈ Bg) (hr : B.rank = 1) (hk : k ∈ (s \ u)) (he : (((seen a Y) \ {j}) ∩ seen b B) = {k}) :
    (g ∩ seen b B) = ∅ := by
  obtain ⟨hj,hg⟩ := h.misses_center hB hk he
  have hh := h.swap.side_count hB hr
  by_contra hn
  obtain ⟨l,hl⟩ := Set.nonempty_iff_ne_empty.mpr hn
  have hu : 2 ≤ (g ∩ seen b B).ncard := by
    by_contra! hsmall
    have hs := Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hl)
      (by rw [Set.ncard_singleton];omega)
    exact h.none_single h.x_here.1 hB ⟨(hg hl).1.1,hl⟩ (Set.inter_subset_right.trans hs.ge)
  have he' := Set.eq_of_subset_of_ncard_le hg (hh.1.trans hu)
  obtain ⟨A,hA,hl'⟩ := (hh.2 (hu.trans (Set.ncard_mono hg)) (hg hl)).2
  let r := trace (a l * X) / trace (a l * A)
  let V := X - r • A
  have hV : V ∈ (byCols P) := sub_mem h.x_here.1 (smul_mem _ _ (h.swap.x_col hA))
  have hs : seen a V ∩ (g ∩ seen b B) ⊆ (g ∩ seen b B) \ {l} := by
    rintro m ⟨h₁,h₂⟩
    refine ⟨h₂,?_⟩
    rintro rfl
    exact h₁ (by rw [show V = _ - _ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
      show r = _ / _ from rfl,div_mul_cancel₀ _ hl',sub_self])
  have hd : seen a V ∩ (g ∩ seen b B) = ∅ := by
    by_contra hv
    have ht := (Set.ncard_mono hs).trans (Set.ncard_sdiff_singleton_of_mem hl).le
    have hu₁ := (Set.ncard_mono hg).trans hh.1
    obtain ⟨m,hm⟩ := Set.ncard_eq_one.mp (show (seen a V ∩ (g ∩ seen b B)).ncard = 1 by
      have := hh.1;have := (Set.nonempty_iff_ne_empty.mpr hv).ncard_pos;omega)
    exact h.none_single hV hB (hm.ge rfl) hm.le
  have hp : V * B ∈ (byCols (cPart Y)) := by
    refine (hull_le.mpr ?_) (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
    rintro m hm
    have hm' : m ∉ g := fun ht => hd.le ⟨hm.1,ht,hm.2⟩
    have hx : m ∉ (seen a X) := fun ht =>
      hm' (he'.ge ⟨⟨ht,fun h => hj ((show m = j from h) ▸ hm.2)⟩,hm.2⟩).1
    have h₀ := h.on_z hV hB hm
    exact h.swap.on_j ((h.cover.ge h₀).resolve_left hx) ⟨h₀.1,fun ht => h₀.2 ⟨ht,hm'⟩⟩
  have h₀ : X * B = 0 := by
    apply Submodule.disjoint_def.mp (AtCaps.columns_meet h.x_dyad h.y_dyad h.col_ne) _
      (cols_sends le_rfl (columns X) B)
    simpa [V,sub_mul,Matrix.smul_mul] using add_mem hp (smul_mem _ r (cols_sends le_rfl hA B))
  exact (h.formula.inter_relation (show (seen a X) ∩ seen b B ⊆ (((seen a X) \ {j}) ∩ seen b B) from fun m hm =>
    ⟨⟨hm.1,fun hv => hj ((show m = j from hv) ▸ hm.2)⟩,hm.2⟩)
    ⟨(hg hl).1.1,hl.2⟩ h₀).ne (h.pair_free (Set.inter_subset_left.trans Set.sdiff_subset) hh.1)

theorem confined_single (hB : B ∈ Bg) (hr : B.rank = 1) (hk : k ∈ (s \ u)) (he : (((seen a Y) \ {j}) ∩ seen b B) = {k}) :
    B ∈ (perp (hull b u)) := by
  refine mem_perp_hull.mpr fun l hl => by_contra fun hp => ?_
  have hu : l ∈ g := by_contra fun hn => hp (mem_perp_hull.mp hB _ ⟨hl,hn⟩)
  exact (h.no_pair hB hr hk he).le ⟨hu,hp⟩

theorem short_hit (hB : B ∈ (perp (hull b u))) (hr : B.rank = 1) :
    (((seen a Y) \ {j}) ∩ seen b B).ncard ≤ 1 := by
  have hB' : B ∈ Bg := perp_anti (hull_mono b Set.sdiff_subset) hB
  have hh := h.side_count hB' hr
  by_contra! hlarge
  have hv := (read_mono c (perp (hull c (seen a X))) (hh.2 hlarge)).trans h.mixed.1.le
  have ht : hull c (((seen a Y) \ {j}) ∩ seen b B) ≤ (byCols (cPart Y)) := hull_le.mpr fun _ hl =>
    h.swap.on_j hl.1.1 ⟨h.swap.x_inside_s hl.1,fun hp => hl.2 (mem_perp_hull.mp hB _ hp)⟩
  have he := Splice.read_defect c (perp (hull c (seen a X))) (((seen a Y) \ {j}) ∩ seen b B)
  rw [perp_perp,(h.disjoint_y.mono_left ht).eq_bot,finrank_bot,
    h.swap.pair_free (Set.inter_subset_left.trans Set.sdiff_subset) hh.1] at he
  omega

theorem three_only (hB : B ∈ (perp (hull b u))) (hr : B.rank = 1) : wt b B = 3 := by
  have hB' : B ∈ Bg := perp_anti (hull_mono b Set.sdiff_subset) hB
  have hg := Set.ncard_lt_ncard (show (sᶜ ∩ seen b B) ⊂ sᶜ from
    ⟨Set.inter_subset_left,fun hp => h.no_all hB' hr (hp.trans Set.inter_subset_right)⟩)
  have he : seen b B ⊆ (sᶜ ∩ seen b B) ∪ (((seen a Y) \ {j}) ∩ seen b B) ∪ (((seen a X) \ {j}) ∩ seen b B) := by
    intro l hl
    have hh : l ≠ j := by rintro rfl;exact hl (mem_perp_hull.mp hB _ (h.small h.center))
    by_cases hn : l ∈ s
    · have ht := h.cover.ge ⟨hn,fun hp => hl (mem_perp_hull.mp hB _ hp.1)⟩
      exact ht.elim (fun hs => Or.inr ⟨⟨hs,hh⟩,hl⟩) (fun hs => Or.inl (Or.inr ⟨⟨hs,hh⟩,hl⟩))
    exact Or.inl (Or.inl ⟨hn,hl⟩)
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (sᶜ ∩ seen b B) (((seen a Y) \ {j}) ∩ seen b B)
  have := h.short_hit hB hr;have := h.swap.short_hit hB hr
  have := h.inside;have := h.caps.dyad h.formula.cycle h.length hr
  unfold wt at *;omega

end AtSides

end

end Lemmata.MatmulRank23.Ternary
