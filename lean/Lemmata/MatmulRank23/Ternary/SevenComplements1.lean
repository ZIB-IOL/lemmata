module

public import Lemmata.MatmulRank23.Ternary.AtomFrame
public import Lemmata.MatmulRank23.Ternary.SevenExterior3

/-!
# Decomposing the support outside an atom (1 of 2)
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

namespace AtFrame

theorem private_width (h : AtFrame a b c Z i P s u)
    (hd : 3 ≤ finrank F₃ (perp (hull b u)))
    (hy : Y ∈ perp (hull b u)) (hj : j ∈ sᶜ) (hj' : j ∈ seen b Y)
    (hsub : seen b Y ∩ sᶜ ⊆ {j}) : wt b Y ≤ width a (seen b Y) + 1 := by
  let t := s ∩ seen b Y
  have ht : t ⊆ s \ u := fun _ hi => ⟨hi.1,fun hu => hi.2 (mem_perp_hull.mp hy _ hu)⟩
  have hf := h.useful ht
  have hr := read_mono a (byCols P) (show t ⊆ seen b Y from Set.inter_subset_right)
  have he : seen b Y ⊆ insert j t :=
    fun k hk => or_iff_not_imp_left.mpr fun hn => ⟨by_contra fun he => hn (hsub ⟨hk,he⟩),hk⟩
  have := (Set.ncard_mono he).trans (Set.ncard_insert_le _ _)
  have := h.short
  have hh : F₃ ∙ a j ≤ hull a (seen b Y) ⊓ perp (byCols P) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨mem_hull _ hj',inactive.mp (by rw [h.outer];exact hj)⟩
  have hl := finrank_mono hh
  rw [finrank_span_singleton (h.formula.live22 h.length _)] at hl
  have := Splice.read_defect a (byCols P) (seen b Y)
  unfold wt
  omega

theorem private_five (h : AtFrame a b c Z i P s u)
    (hd : 3 ≤ finrank F₃ (perp (hull b u))) (hj : j ∈ sᶜ) (hji : j ≠ i) :
    ∃ Y, Y.rank = 1 ∧ wt b Y = 5 ∧ j ∈ seen b Y ∧ seen b Y ⊆ uᶜ ∧ seen b Y ∩ sᶜ ⊆ {j} := by
  obtain ⟨Y,hy,hr,hsub⟩ := h.one_dyad hd hj
  have hh : 5 ≤ wt b Y := h.missed Y (by intro he;rw [he,rank_zero] at hr;omega)
    (fun hi => hji (hsub ⟨hi,h.pin⟩ : i = j).symm)
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero
    (show (seen b Y ∩ sᶜ).ncard ≠ 0 by have := h.inside_rank hy;omega)
  have he : k = j := hsub hk
  subst k
  have hu : seen b Y ⊆ uᶜ := fun k hk hu => hk (mem_perp_hull.mp hy k hu)
  refine ⟨Y,hr,?_,hk.1,hu,hsub⟩
  have ha := h.private_width hd hy hj hk.1 hsub
  have := h.formula.cycle.factor_rank Y
  have := (h.caps.side h.formula.cycle.cycle h.length ((rPart_dim _).trans hr)
    (h.formula.cycle.gives (Set.Subset.refl (seen b Y))).right_space).1
  unfold wt at *
  omega

theorem private_two (h : AtFrame a b c Z i P s u) :
    finrank F₃ (perp (hull b u)) ≤ 2 := by
  by_contra! hd
  have hn := h.ten
  have hw := (h.caps.full h.formula.cycle hd (t := uᶜ)
    (by rw [active_confined,confined,compl_compl]) hn).1
  obtain ⟨j,hj,hji⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < sᶜ.ncard by rw [h.inside];decide) i
  obtain ⟨k,hk,hkj⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (sᶜ \ {i}).ncard by rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside];decide) j
  obtain ⟨X,hx,hx5,hjx,hxu,hxs⟩ := h.private_five hd hj hji
  obtain ⟨Y,hy,hy5,hky,hyu,hys⟩ := h.private_five hd hk.1 hk.2
  have hxy : Apart F₃ Y X := apart_by_index
    (by intro he;rw [he,rank_zero] at hx;omega) hky (fun hh => hkj (hxs ⟨hh,hk.1⟩))
  have hl := h.caps.union_five h.formula.cycle h.length hxy hy hx hy5 hx5
  have hc := width_drop c (Set.union_subset hyu hxu)
  have he : seen b Y ∪ seen b X ⊆ uᶜ \ {i} := by
    refine Set.subset_sdiff_singleton (Set.union_subset hyu hxu) ?_
    intro hi
    have := h.pin
    exact hi.elim (fun hi => hk.2 (hys ⟨hi,h.pin⟩ : i = k).symm) (fun hi => hji (hxs ⟨hi,h.pin⟩ : i = j).symm)
  have hi : i ∈ uᶜ := fun hi => h.pin (h.sub hi)
  have ht := Set.ncard_mono he
  rw [Set.ncard_sdiff_singleton_of_mem hi] at ht
  have hh := Set.ncard_union_add_ncard_inter (seen b Y) (seen b X)
  obtain ⟨l,hl'⟩ := Set.nonempty_of_ncard_ne_zero
    (show (seen b Y ∩ seen b X).ncard ≠ 0 by unfold wt at *;omega)
  have hm := finrank_mono (show F₃ ∙ c l ≤ hull c (seen b Y) ⊓ hull c (seen b X) from
    (span_singleton_le_iff_mem _ _).mpr ⟨mem_hull _ hl'.1,mem_hull _ hl'.2⟩)
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length _)] at hm
  have hu := finrank_sup_add_finrank_inf_eq (hull c (seen b Y)) (hull c (seen b X))
  rw [← hull_union_eq] at hu
  have := (h.formula.cycle.five_width h.length hx hx5).1
  have := (h.formula.cycle.five_width h.length hy hy5).1
  unfold width at *;omega

end AtFrame

section

variable {Z₀ : M F₃}

structure AtAxis (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) : Prop extends AtFrame a b c Z₀ i P s u where
  pencil : T ≤ byRows (normal P)
  two : finrank F₃ T = 2
  away : Z₀ ∉ T
  union : active (maskList c s) T = u

theorem AtFrame.pencil (h : AtFrame a b c Z i P s u) :
    ∃ T, AtAxis a b c Z i P s u T := by
  let R := byRows (normal P)
  have hr : finrank F₃ R = 3 := by unfold R;rw [rows_dim,h.line]
  have hz' : Z ∈ R := by unfold R;rw [h.normal_eq];exact row_space _
  have hs := h.seen_eq.symm
  have hi := hs.le h.pin
  obtain ⟨T,hl,ht,hzt,hR⟩ := masked_pencil c hr hz' hi hs.ge
  refine ⟨T,h,hl,ht,hzt,?_⟩
  rw [h.scope]
  refine Set.Subset.antisymm (Set.subset_inter (mask_sub _ _ _) ?_)
    fun j hj => (hR hj.2).resolve_left (not_not.mpr hj.1)
  rintro j ⟨W,hW,hw⟩
  exact ⟨W,hl hW,((mask_seen _ _ _).le hw).2⟩

namespace AtAxis

theorem on_word (h : AtAxis a b c Z₀ i P s u T) (hz : Z ∈ T)
    (ht : seen (maskList c s) Z = t) :
    width b t + readWidth a (byCols P) t ≤ t.ncard := by
  rw [mask_seen] at ht
  exact h.formula.word_cost (cols_sends le_rfl) h.outer.le ((perp_cols P).ge (h.pencil hz)) ht

end AtAxis

end

namespace AtFrame

theorem spoke (h : AtFrame a b c Z i P s u)
    (ht : T ≤ byRows (normal P)) (hd : finrank F₃ T = 2)
    (hz : Z ∈ T) (hs : active c T ⊆ t) : 12 ≤ t.ncard := by
  let v := active c T
  have ha := h.caps.pencil h.formula.cycle.cycle.flip h.line
    (show turn T ≤ byCols (normal P) from flip_subset ht) (by rw [turn_dim,hd])
    (flip_active c T)
  have he := ha.2.2 Zᵀ (by rw [turn_mem,transpose_transpose];exact hz)
    ((wt_transpose c Z).trans h.weight)
  rw [flip_width] at he
  have hv : v.ncard ≤ t.ncard := Set.ncard_mono hs
  change 11 ≤ v.ncard ∧ (v.ncard = 11 → width a v = 6) at he
  by_contra! hsmall
  have hl := (h.formula.cycle.cycle.gives (seen_active c hz)).right_space
  rw [← h.normal_eq,← perp_cols] at hl
  have hg : perp (hull a v) ≤ byCols P := (perp_anti hl).trans (perp_perp _).le
  have := dim_perp_hull a v
  have := he.2 (by omega)
  have := h.caps.heavy_twelve h.formula h.length h.plane hg (by omega)
    (perp_scope _ _) (fun X hX => h.heavy X (hg hX))
  have := ncard_parts v
  have := h.length
  omega

end AtFrame

namespace AtAxis

variable {Z₀ : M F₃}

theorem long (h : AtAxis a b c Z₀ i P s u T) (hz : Z ∈ T) (hz0 : Z ≠ 0) :
    9 ≤ wt (maskList c s) Z := by
  have hno := h.away
  have ha : Apart F₃ Z Z₀ := ⟨hz0,fun h => hno ((span_singleton_le_iff_mem _ _).mpr hz h)⟩
  have hz' : Z₀ ∈ byRows (normal P) := by rw [h.normal_eq]; exact row_space _
  have hs : active c (F₃ ∙ Z ⊔ F₃ ∙ Z₀) ⊆ sᶜ ∪ seen (maskList c s) Z := by
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line,h.seen_eq,mask_seen]
    grind
  have := h.spoke (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.pencil hz))
    ((span_singleton_le_iff_mem _ _).mpr hz')) ha.dim in_triPencil' hs
  have := Set.ncard_union_le sᶜ (seen (maskList c s) Z)
  have := h.inside
  unfold wt
  omega

end AtAxis

section

open FiveOuter

namespace AtFrame

theorem computes (h : AtFrame a b c Z i P s u) : Computes a b c s (byCols P) :=
  h.formula.computes h.outer.le

theorem six (h : AtFrame a b c Z i P s u) : finrank F₃ (byCols P) = 6 := by
  rw [cols_dim,h.plane]

theorem wide (h : AtFrame a b c Z i P s u) : width b s = 9 :=
  h.computes.right_full (block_long h.plane le_rfl (by rw [h.six];decide))

theorem shortened (h : AtFrame a b c Z i P s u) (t : Set I) :
    active a (omitOn a (byCols P) t) ⊆ s \ t :=
  Set.subset_inter ((active_mono _ inf_le_left).trans h.outer.le)
    ((active_mono _ inf_le_right).trans (perp_scope a t))

theorem reads (h : AtFrame a b c Z i P s u) (ht : t ⊆ s) :
    (1 ≤ t.ncard → 1 ≤ readWidth a (byCols P) t) ∧
    (3 ≤ t.ncard → 2 ≤ readWidth a (byCols P) t) ∧
    (5 ≤ t.ncard → 3 ≤ readWidth a (byCols P) t) ∧
    (8 ≤ t.ncard → 4 ≤ readWidth a (byCols P) t) ∧
    (11 ≤ t.ncard → 5 ≤ readWidth a (byCols P) t) ∧
    (15 ≤ t.ncard → 6 ≤ readWidth a (byCols P) t) := by
  let L := omitOn a (byCols P) t
  have he : readWidth a (byCols P) t + finrank F₃ L = 6 := (read_sum _ _ _).trans h.six
  have hl : L ≤ byCols P := inf_le_left
  have hn := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [h.outside] at hn
  have hh := h.caps.block h.formula h.plane hl (h.shortened t)
  have := h.caps.heavy_twelve h.formula h.length h.plane hl (hs := h.shortened t)
    (hu := fun X hX => h.heavy X (hl hX))
  refine ⟨?_,by omega,by omega,by omega,?_,?_⟩
  · intro hm
    obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact Nat.pos_of_ne_zero fun hz => (read_zero _ _ _).mp hz hk (h.outer.ge (ht hk))
  · intro hm
    by_contra! hsmall
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := L) (by omega)
    have hv := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
    have := h.caps.heavy_nine h.formula h.length hxy.dim ((active_mono _ hv).trans (h.shortened t))
      (fun X hX => h.heavy X (hl (hv hX)))
    omega
  intro hm
  by_contra! hsmall
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := L) (by omega)
  have := (h.heavy X (hl hx) hx0).trans (Set.ncard_mono ((seen_active _ hx).trans (h.shortened t)))
  omega

end AtFrame

end

section

open Hyper High FiveOuter

namespace AtFrame

theorem kernel (H : AtFrame a b c Z i P s u) (hl : T ≤ perp (byCols P)) :
    relations a c (byCols P) T s ≤ ann (words b s).range :=
  H.formula.inter_ann le_rfl hl (Set.inter_subset_left.trans H.outer.le)

theorem order (H : AtFrame a b c Z i P s u) (hl : T ≤ perp (byCols P)) :
    finrank F₃ (relations a c (byCols P) T s) ≤ 10 := by
  have := AtRead.cost (H.kernel hl)
  have := H.wide; have := H.outside; omega

theorem lower (H : AtFrame a b c Z i P s u) (hl : T ≤ perp (byCols P)) (ht : t ⊆ s) :
    t.ncard + finrank F₃ (relations a c (byCols P) T s) ≤
      finrank F₃ (focus b s t) + finrank F₃ (relations a c (byCols P) T t) + 10 := by
  have hh := AtRead.lower (H.kernel hl) ht
  rw [H.outside] at hh
  omega

theorem upper (H : AtFrame a b c Z i P s u) (hl : T ≤ perp (byCols P)) (ht : t ⊆ s) :
    finrank F₃ (focus b s t) + finrank F₃ (relations a c (byCols P) T t) ≤ t.ncard :=
  AtRead.upper_focus (H.kernel hl) H.wide ht

end AtFrame

end

section

open FiveOuter

variable {d e f g : Set I} {Z₀ : M F₃}

structure AtGroup (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) : Prop extends AtAxis a b c Z₀ i P s u T where
  word : ∃ Z ∈ T, Z ≠ 0 ∧ g = u \ seen (maskList c s) Z

theorem AtAxis.four (H : AtAxis a b c Z₀ i P s u T) :
    ∃ d e f g, Quads u d e f g ∧ AtGroup a b c Z₀ i P s u T d ∧
      AtGroup a b c Z₀ i P s u T e ∧ AtGroup a b c Z₀ i P s u T f ∧
      AtGroup a b c Z₀ i P s u T g := by
  exact quad_groups H.two H.union (AtGroup a b c Z₀ i P s u T)
    fun Z hz hn => ⟨H,Z,hz,hn,rfl⟩

theorem AtAxis.best (h : AtAxis a b c Z₀ i P s u T) :
    ∃ Z ∈ T, Z ≠ 0 ∧ u.ncard ≤ 4 * (u \ seen (maskList c s) Z).ncard := by
  by_contra! hsmall
  obtain ⟨_,_,_,_,hq,hd,he,hf,hg⟩ := quad_groups h.two h.union
    (fun v => 4 * v.ncard < u.ncard) hsmall
  have := hq.size
  omega

theorem AtAxis.annihilator (H : AtAxis a b c Z₀ i P s u T) : T ≤ perp (byCols P) := by
  rw [perp_cols];exact H.pencil

namespace AtGroup

theorem small (H : AtGroup a b c Z₀ i P s u T g) : g ⊆ u := by
  obtain ⟨_,_,_,he⟩ := H.word
  exact he.le.trans Set.sdiff_subset

theorem out (H : AtGroup a b c Z₀ i P s u T g) : g ⊆ s := H.small.trans H.sub

theorem covered (H : AtGroup a b c Z₀ i P s u T g) :
    ∃ X ∈ T, X ≠ 0 ∧ seen (maskList c s) X = u \ g ∧ g ⊆ (seen c X)ᶜ ∧
      ∃ Y ∈ T, g ⊆ seen c Y := by
  obtain ⟨X,hx,hn,he⟩ := H.word
  obtain ⟨hg,Y,hy,_,hh⟩ := group_cover H.two H.union hx hn he.le
  exact ⟨X,hx,hn,by rw [he,Set.sdiff_sdiff_cancel_left ((seen_active _ hx).trans H.union.le)],
    hg,Y,hy,hh⟩

theorem sizes (H : AtGroup a b c Z₀ i P s u T g) :
    9 ≤ (u \ g).ncard ∧ (s \ u).ncard + g.ncard ≤ 10 ∧
    4 ≤ readWidth a (byCols P) (u \ g) := by
  obtain ⟨X,hx,hx0,he,_⟩ := H.covered
  have hh := H.long hx hx0
  rw [wt,he] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset H.small
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  exact ⟨hh,by omega,(H.reads (Set.sdiff_subset.trans H.sub)).2.2.2.1 (by omega)⟩

theorem bounds (H : AtGroup a b c Z₀ i P s u T g) :
    width b (u \ g) + readWidth a (byCols P) (u \ g) ≤ (u \ g).ncard ∧
    readWidth a (byCols P) g + readWidth a (byCols P) (u \ g) ≤
      finrank F₃ (relations a c (byCols P) T s) := by
  obtain ⟨X,hx,_,he,hg,Y,hy,hy'⟩ := H.covered
  rw [mask_seen] at he
  exact ⟨H.on_word hx ((mask_seen _ _ _).trans he),rank_pair _ _ _ H.out hy hy' hx
    (Set.sdiff_subset.trans H.sub) (he.ge.trans Set.inter_subset_right) hg⟩

end AtGroup

end

section

open Hyper High FiveOuter

variable {d e f g : Set I} {Z₀ : M F₃}

namespace AtAxis

theorem ignore (H : AtAxis a b c Z₀ i P s u T) (ht : t ⊆ s) :
    finrank F₃ (relations a c (byCols P) T t) =
      finrank F₃ (relations a c (byCols P) T (t ∩ u)) := by
  let R := relations a c (byCols P) T t
  let f := pull (show t ∩ u ⊆ t from Set.inter_subset_left)
  have he : ∀ j : t, j.val ∉ u → R ≤ (LinearMap.proj j).ker := by
    intro j hj
    refine iSup_le fun W => iSup_le fun hw => ?_
    rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    have hh : trace (c j.val * W) = 0 := by_contra fun hn =>
      hj (H.scope.ge ⟨ht j.property,W,H.pencil hw,hn⟩)
    exact mul_eq_zero_of_left hh _
  have hh : R ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    change w = 0
    funext j
    by_cases hj : j.val ∈ u
    · exact congrFun (show f w = 0 from hw.2) ⟨_,j.property,hj⟩
    exact he j hj hw.1
  have hd := dim_map f R
  rw [hh,finrank_bot,add_zero] at hd
  rw [← pull_relations (show t ∩ u ⊆ t from Set.inter_subset_left)]
  exact hd.symm

theorem zero_rank (H : AtAxis a b c Z₀ i P s u T) :
    finrank F₃ (relations a c (byCols P) T (s \ u)) = 0 := by
  rw [H.ignore Set.sdiff_subset,Set.sdiff_inter_self]
  have := (relations a c (byCols P) T (∅ : Set I)).finrank_le
  simpa using this

theorem ceiling (H : AtAxis a b c Z₀ i P s u T) :
    finrank F₃ (relations a c (byCols P) T s) ≤ 10 ∧
    finrank F₃ (relations a c (byCols P) T s) + (s \ u).ncard ≤
      finrank F₃ (perp (hull b u)) + 10 := by
  have hh := H.lower H.annihilator (show s \ u ⊆ s from Set.sdiff_subset)
  rw [H.zero_rank,focus,Set.sdiff_sdiff_cancel_left H.sub] at hh
  exact ⟨H.order H.annihilator,by omega⟩

end AtAxis

theorem AtGroup.project (H : AtGroup a b c Z₀ i P s u T g) (ht : t ⊆ g) :
    finrank F₃ (relations a c (byCols P) T t) = readWidth a (byCols P) t := by
  obtain ⟨Z,hz,hn,he⟩ := H.word
  exact (group_rank a (byCols P) H.two H.union hz hn (ht.trans he.le)).1

end

section

open FiveOuter

section

variable {g : Set I} {Z₀ : M F₃}

omit [Fintype I] in
theorem at_row_pencil (hp : finrank F₃ P = 1) (hl : S ≤ byRows P)
    (hd : finrank F₃ S = 2) : ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ S = rectangle Q P := by
  obtain ⟨p,hp0,rfl⟩ := line_shape hp
  have ht : turn S ≤ byCols (F₃ ∙ p) := flip_subset hl
  have hs : sectionAt (turn S) p = turn S := inf_eq_left.mpr ht
  have hP : finrank F₃ (fiber (turn S) p) = 2 := by rw [←fiber_dim _ hp0,hs,turn_dim,hd]
  have he : rectangle (F₃ ∙ p) (fiber (turn S) p) = turn S := by
    rw [ray_rectangle _ hp0,fiber_image,hs]
  refine ⟨_,hP,?_⟩
  apply Submodule.eq_of_le_of_finrank_eq (le_inf ?_ hl)
  · rw [rect_dim hP,hp,hd]
  intro X hx
  exact flip_rows.mp (show Xᵀ ∈ byRows (fiber (turn S) p) from
    (he.ge (turn_mem.mpr (by rw [transpose_transpose];exact hx))).2)

namespace AtGroup

theorem zone (H : AtGroup a b c Z₀ i P s u T g) :
    (s \ (u \ g)).ncard = (s \ u).ncard + g.ncard ∧ (s \ (u \ g)).ncard ≤ 10 := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show u \ g ⊆ s from Set.sdiff_subset.trans H.sub)
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := Set.ncard_sdiff_add_ncard_of_subset H.small
  have := H.sizes.2.1
  omega

theorem local_line (H : AtGroup a b c Z₀ i P s u T g) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ perp (hull b (s \ (u \ g))ᶜ) ≤ byRows Q := by
  obtain ⟨X,hx,hx0,he,_⟩ := H.covered
  have ha : Apart F₃ X Z₀ :=
    ⟨hx0,fun h => H.away ((span_singleton_le_iff_mem _ _).mpr hx h)⟩
  have hz : Z₀ ∈ byRows (normal P) := by rw [H.normal_eq];exact row_space _
  obtain ⟨Q,hq,hL⟩ := at_row_pencil H.line (sup_le ((span_singleton_le_iff_mem _ _).mpr
    (H.pencil hx)) ((span_singleton_le_iff_mem _ _).mpr hz)) ha.dim
  have hu : active c (rectangle Q (normal P)) ⊆ (s \ (u \ g))ᶜ := by
    rw [← hL]
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line,H.seen_eq]
    rw [mask_seen] at he
    grind
  refine ⟨_,normal_line hq,fun Y hy => ?_⟩
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim H.line.ge
  refine mem_rows.mpr fun k => normal_mem.mpr fun v hv => ?_
  have h₀ := H.formula.cycle.product_disjoint
    (show seen b Y ⊆ s \ (u \ g) from
      fun _ hh => by_contra fun hn => hh (mem_perp_hull.mp hy _ hn))
    ((seen_active c (dy_rect hv hp)).trans hu)
  rw [dy,mul_vecMulVec] at h₀
  have he : Y *ᵥ v = 0 := by_contra fun hn => dy_ne hn hp' h₀
  exact congrFun he k

end AtGroup

namespace AtFrame

theorem in_zone (h : AtFrame a b c Z i P s u)
    (ht : t ⊆ s) (hm : t.ncard ≤ 10)
    (hd : 4 ≤ finrank F₃ (focus b s t)) :
    6 ≤ readWidth a (byCols P) t := by
  have he : 3 ≤ finrank F₃ (leftDirs (focus b s t)) := by
    by_contra! hsmall
    obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (leftDirs (focus b s t)) ≤ 2 by omega)
    have := (h.caps.block h.formula.cycle hq (left_min.mp hl) (focus_scope _ _ _)).2.1 hd
    have := Set.ncard_union_le sᶜ t
    have := h.inside
    omega
  have hh := Near.columns_bound (t := s \ t) h.formula h.plane h.outer.le
  rw [Set.sdiff_sdiff_cancel_left ht] at hh
  exact (Nat.mul_le_mul_left 2 he).trans hh

theorem tight_pencil (h : AtFrame a b c Z i P s u)
    (hm : t.ncard ≤ 10) (hp : finrank F₃ Q = 1) (hl : S ≤ byRows Q)
    (hd : finrank F₃ S = 2) (hs : active b S ⊆ t) :
    t.ncard = 10 ∧ readWidth a (byCols P) t ≤ 5 := by
  have hc := h.caps.pencil h.formula.cycle.flip hp (show turn S ≤ byCols Q from flip_subset hl)
    (by rw [turn_dim,hd]) (flip_active b S)
  have := Set.ncard_mono hs
  have he := Set.eq_of_subset_of_ncard_le hs (hm.trans hc.1)
  have hh := hc.2.1 (hc.1.antisymm' (by omega))
  rw [he,flip_width,flip_width] at hh
  obtain ⟨R,hR,hr⟩ := at_row_pencil hp hl hd
  rw [hr] at hs
  have hl' := (h.formula.cycle.computes hs).rect_cols hp
  have hg : rectangle R (normal P) ≤ hull a t ⊓ perp (byCols P) := by
    rw [perp_cols];exact inf_le_inf_right _ hl'
  have := finrank_mono hg
  rw [rect_dim hR,h.line] at this
  have := Splice.read_defect a (byCols P) t
  omega

end AtFrame

namespace AtGroup

theorem middle (H : AtGroup a b c Z₀ i P s u T g) :
    4 ≤ finrank F₃ (perp (hull b (u \ g))) →
      6 ≤ readWidth a (byCols P) (s \ (u \ g)) := by
  have ht := H.in_zone (show s \ (u \ g) ⊆ s from Set.sdiff_subset) H.zone.2
  rwa [focus,Set.sdiff_sdiff_cancel_left (Set.sdiff_subset.trans H.sub)] at ht

theorem no_pair (H : AtGroup a b c Z₀ i P s u T g)
    (hd : 4 ≤ finrank F₃ (perp (hull b (u \ g)))) :
    finrank F₃ (perp (hull b (s \ (u \ g))ᶜ)) ≤ 1 := by
  by_contra! hlarge
  obtain ⟨Q,hq,hl⟩ := H.local_line
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hlarge
  have hv := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have hs := (active_mono b hv).trans (perp_scope _ _)
  rw [compl_compl] at hs
  have := H.tight_pencil H.zone.2 hq (hv.trans hl) hxy.dim hs
  have := H.middle hd
  omega

theorem limit (H : AtGroup a b c Z₀ i P s u T g) :
    finrank F₃ (perp (hull b (u \ g))) ≤ 4 := by
  by_contra! hlarge
  have hn := H.no_pair (by omega)
  have he : (s \ (u \ g))ᶜ = sᶜ ∪ (u \ g) := by grind
  rw [he] at hn
  have := dim_perp_hull b (sᶜ ∪ (u \ g))
  have := dim_perp_hull b (u \ g)
  have := width_union b sᶜ (u \ g)
  have := width_le b sᶜ
  have := H.inside
  omega

theorem estimate (H : AtGroup a b c Z₀ i P s u T g) :
    let m := (s \ u).ncard + g.ncard
    let r := readWidth a (byCols P) g
    let p := 6 - readWidth a (byCols P) (u \ g)
    let d := finrank F₃ (perp (hull b (u \ g)))
    m ≤ 10 ∧ p ≤ 2 ∧ m ≤ d + 4 + p ∧ d ≤ 4 ∧
      r + 6 ≤ finrank F₃ (relations a c (byCols P) T s) + p ∧
      (4 ≤ d → 6 ≤ r + (s \ u).ncard) := by
  have := H.sizes
  have := H.bounds
  have := H.limit
  have := dim_perp_hull b (u \ g)
  have := Set.ncard_sdiff_add_ncard_of_subset H.small
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  have hh := read_union a (byCols P) g (s \ u)
  rw [show g ∪ s \ u = s \ (u \ g) from by have := H.out;grind] at hh
  have := read_le a (byCols P) (s \ u)
  have := H.middle
  dsimp only
  omega

theorem reduced (H : AtGroup a b c Z₀ i P s u T g) (ht : t ⊆ s) (hg : t ∩ u ⊆ g) :
    t.ncard + finrank F₃ (relations a c (byCols P) T s) ≤
      finrank F₃ (focus b s t) + readWidth a (byCols P) (t ∩ u) + 10 ∧
    finrank F₃ (focus b s t) + readWidth a (byCols P) (t ∩ u) ≤ t.ncard := by
  rw [← H.project hg,← H.ignore ht]
  exact ⟨H.lower H.annihilator ht,H.upper H.annihilator ht⟩

end AtGroup

namespace AtAxis

theorem floor (H : AtAxis a b c Z₀ i P s u T) :
    let k := finrank F₃ (relations a c (byCols P) T s)
    let f := (s \ u).ncard
    let d := finrank F₃ (perp (hull b u))
    6 ≤ k ∧ k ≤ 10 ∧ f ≤ 6 ∧ k + f ≤ d + 10 ∧ d ≤ 2 ∧ 2*d ≤ f ∧
    (f ≤ 1 → 8 ≤ k) ∧ (f ≤ 4 → 7 ≤ k) := by
  obtain ⟨X,hx,hx0,hg⟩ := H.best
  let g := u \ seen (maskList c s) X
  have G : AtGroup a b c Z₀ i P s u T g := ⟨H,X,hx,hx0,rfl⟩
  have := G.bounds
  have := G.sizes
  have := H.reads G.out
  have := H.reads (show u \ g ⊆ s from Set.sdiff_subset.trans H.sub)
  have := Set.ncard_sdiff_add_ncard_of_subset G.small
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.private_two
  have := H.twice
  have := H.outside
  have := H.short
  have := H.ceiling
  change u.ncard ≤ 4 * g.ncard at hg
  dsimp only
  omega

end AtAxis

end

section

variable {d e f g : Set I} {Z₀ : M F₃}

theorem AtGroup.account (H : AtGroup a b c Z₀ i P s u T g) (ht : t ⊆ u)
    (hg : g ⊆ t) :
    readWidth a (byCols P) g + readWidth a (byCols P) (t \ g) +
      readWidth a (byCols P) u ≤
        finrank F₃ (relations a c (byCols P) T s) + readWidth a (byCols P) t := by
  have hh := read_submod a (byCols P) t (u \ g)
  rw [show t ∪ u \ g = u by grind, show t ∩ (u \ g) = t \ g by grind] at hh
  have := H.bounds.2
  omega

theorem AtGroup.density (H : AtGroup a b c Z₀ i P s u T g) (hh : g.ncard ≤ 6) :
    g.ncard ≤ 2 * readWidth a (byCols P) g := by
  have := H.reads H.out
  omega

theorem AtAxis.four_sum (_H : AtAxis a b c Z₀ i P s u T) (hq : Quads u d e f g)
    (hd : AtGroup a b c Z₀ i P s u T d) (he : AtGroup a b c Z₀ i P s u T e)
    (hf : AtGroup a b c Z₀ i P s u T f) :
    readWidth a (byCols P) d + readWidth a (byCols P) e + readWidth a (byCols P) f +
      readWidth a (byCols P) g + 2 * readWidth a (byCols P) u ≤
        3 * finrank F₃ (relations a c (byCols P) T s) := by
  have hv := hq.cover
  have heq : u \ d = e ∪ f ∪ g := by
    have := hq.st;have := hq.sv;have := hq.sw;grind
  have hh := hd.bounds.2
  rw [heq] at hh
  have hh' := he.account (heq.ge.trans Set.sdiff_subset)
    (Set.subset_union_left.trans Set.subset_union_left)
  rw [show (e ∪ f ∪ g) \ e = f ∪ g by have := hq.tv;have := hq.tw;grind] at hh'
  have hu : f ∪ g ⊆ u := by grind
  have hh'' := hf.account hu Set.subset_union_left
  rw [show (f ∪ g) \ f = g by have := hq.vw;grind] at hh''
  omega

theorem AtAxis.gap (H : AtAxis a b c Z₀ i P s u T) :
    readWidth a (byCols P) u + 1 ≤ finrank F₃ (relations a c (byCols P) T s) := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have hh := H.four_sum hq hd he hf
  have ht := H.floor
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  have hu := Set.ncard_union_le (d ∪ e ∪ f) g
  rw [hq.cover] at hu
  have := Set.ncard_union_le (d ∪ e) f
  have := Set.ncard_union_le d e
  have hv := read_sum a (byCols P) u
  rw [H.six] at hv
  by_cases hn : (s \ u).ncard ≤ 4
  · omega
  have aux {w} (hw : AtGroup a b c Z₀ i P s u T w) :=
    hw.density (by have := hw.zone;omega)
  have := aux hd
  have := aux he
  have := aux hf
  have := aux hg
  omega

end

variable {g : Set I} {Z₀ : M F₃}

namespace AtFrame

theorem on_flat (H : AtFrame a b c Z i P s u)
    (_ht : t ⊆ s) (hm : t.ncard ≤ 6)
    (hx : X.rank = 1) (hw : wt a X = 5) (he : seen a X = t) :
    finrank F₃ (focus b s t) ≤ 1 := by
  let R : Lines F₃ := rightDirs (focus b s t)
  have hc : rectangle P R ≤ hull c t := H.computes.supported_rect H.plane t
  have hh := (H.formula.five_width H.length hx hw).2
  rw [he] at hh
  have hv : finrank F₃ R ≤ 1 := by
    by_contra! hsmall
    have hu := Submodule.eq_of_le_of_finrank_le hc (by
      rw [rect_dim H.plane];change width c t ≤ _;omega)
    have h₀ : byCols (cPart X) ≤ byRows R :=
      ((H.formula.gives he.le).left_space.trans hu.ge).trans inf_le_right
    obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := cPart X) (by rw [cPart_dim,hx];decide)
    have hR : R = ⊤ := eq_top_iff.mpr fun q _ => (dy_rows_iff hp0).mp (h₀ (dy_cols hp q))
    rw [width,← hu,rect_dim H.plane,hR,finrank_top,dimV] at hh
    omega
  by_contra! hd
  have hf : focus b s t ≤ byRows R := right_min.mp le_rfl
  have hv' : finrank F₃ R = 1 := by
    have := finrank_mono hf
    rw [rows_dim] at this
    omega
  have := H.caps.pencil' H.formula.cycle hv' hf hd (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ t
  have := H.inside
  omega

theorem flat_five (H : AtFrame a b c Z i P s u)
    (hh : (s \ u).ncard = 5) (hr : readWidth a (byCols P) u ≤ 5) :
    finrank F₃ (perp (hull b u)) ≤ 1 := by
  have hu := read_sum a (byCols P) u
  rw [H.six] at hu
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := omitOn a (byCols P) u) (by unfold omitOn;omega)
  have ht := (seen_active a hx).trans (H.shortened u)
  have hw := H.heavy X hx.1 hx0
  have hn := Set.ncard_mono ht
  have := H.formula.weight X
  have := rank_nonzero hx0
  unfold wt at *
  have he := Set.eq_of_subset_of_ncard_le ht (by omega)
  have := H.on_flat Set.sdiff_subset (by omega) (by omega : X.rank = 1) (by unfold wt;omega) he
  rwa [focus,Set.sdiff_sdiff_cancel_left H.sub] at this

end AtFrame

namespace AtAxis

theorem possibilities (H : AtAxis a b c Z₀ i P s u T)
    (hh : 5 ≤ (s \ u).ncard) :
    let k := finrank F₃ (relations a c (byCols P) T s)
    let f := (s \ u).ncard
    let d := finrank F₃ (perp (hull b u))
    let q := readWidth a (byCols P) u
    (f = 5 ∧ q = 6 ∧ k = 7 ∧ d = 2) ∨ (f = 5 ∧ q = 5 ∧ k = 6 ∧ d = 1) ∨
    (f = 6 ∧ q = 5 ∧ k = 6 ∧ d = 2) := by
  have := H.flat_five
  have := H.gap
  have := H.floor
  have := H.outside
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := (H.reads H.sub).2.2.2.2.1
  dsimp only
  omega

theorem large_zeros (H : AtAxis a b c Z₀ i P s u T)
    (hh : 5 ≤ (s \ u).ncard) :
    finrank F₃ (relations a c (byCols P) T u) + width b u = u.ncard := by
  have hc := H.ignore (Set.Subset.refl s)
  rw [Set.inter_eq_self_of_subset_right H.sub] at hc
  have := H.possibilities hh
  have := dim_perp_hull b u
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  omega

end AtAxis

namespace AtGroup

theorem small_lift (H : AtGroup a b c Z₀ i P s u T g)
    (hc : 5 ≤ (s \ u).ncard) (ht : t ⊆ g) :
    finrank F₃ (perp (hull b (u \ t))) + readWidth a (byCols P) t =
      finrank F₃ (perp (hull b u)) + t.ncard := by
  have hs : s \ (u \ t) ⊆ s := Set.sdiff_subset
  have he : (s \ (u \ t)) ∩ u = t := by have := ht.trans H.out;have := H.small;grind
  have hu : u \ t ⊆ s := Set.sdiff_subset.trans H.sub
  have hh := H.reduced hs (he.le.trans ht)
  rw [he,focus,Set.sdiff_sdiff_cancel_left hu] at hh
  obtain ⟨_,_,_,_,_,Y,hy,hy'⟩ := H.covered
  have he' : s ∩ seen c Y ⊆ u := fun _ h => H.scope.ge ⟨h.1,Y,H.pencil hy,h.2⟩
  have := H.formula.projected_relations (cols_sends le_rfl) H.outer.le (H.annihilator hy)
    (ht.trans hy') (he'.trans (by rw [Set.union_sdiff_cancel (ht.trans H.small)])) (ht.trans H.out)
  have hd := read_drop b ⊤ u (u \ t)
  rw [Set.sdiff_sdiff_cancel_left (ht.trans H.small),read_top,read_top,top_inf_eq] at hd
  have := dim_perp_hull b (u \ t)
  have := dim_perp_hull b u
  have := H.possibilities hc
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := Set.ncard_sdiff_add_ncard_of_subset (ht.trans H.small)
  omega

theorem few (H : AtGroup a b c Z₀ i P s u T g)
    (hc : 5 ≤ (s \ u).ncard) (hu : readWidth a (byCols P) u = 5) :
    g.ncard ≤ 4 ∧ readWidth a (byCols P) g ≤ 2 ∧
    (3 ≤ g.ncard → readWidth a (byCols P) (u \ g) = 4) ∧
    (3 ≤ g.ncard → (s \ u).ncard + g.ncard ≥ 9) := by
  have := H.possibilities hc
  have := H.sizes
  have := H.bounds
  have := H.reads H.out
  have h₀ := H.reads (show u \ g ⊆ s from Set.sdiff_subset.trans H.sub)
  have := Set.ncard_sdiff_add_ncard_of_subset H.small
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  omega

end AtGroup

end

theorem AtCaps.no_match (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hw : wt a X = 5) (hv : wt a Y = 5)
    (ha : Apart F₃ X Y) : cPart X ≠ cPart Y := by
  intro he
  let L := F₃ ∙ X ⊔ F₃ ∙ Y
  have hp := (cPart_dim _).trans hx
  have hl : L ≤ byCols (cPart X) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (columns _))
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp he.ge))
  have h₁ : X ∈ L := (le_sup_left : F₃ ∙ X ≤ L) (mem_span_singleton_self _)
  have h₂ : Y ∈ L := (le_sup_right : F₃ ∙ Y ≤ L) (mem_span_singleton_self _)
  obtain ⟨hlow,hfull,_⟩ := h.pencil hf hp hl ha.dim.ge (ha.seen_union ha.dim h₁ h₂ (a := a)).symm
  have := Set.ncard_union_le (seen a X) (seen a Y)
  have := (hfull (by unfold wt at *;omega)).1
  have hh := (hf.gives (Set.Subset.refl (seen a Y))).left_space
  rw [← he] at hh
  have hd := finrank_mono (le_inf (hf.gives (Set.Subset.refl (seen a X))).left_space hh)
  rw [cols_dim,hp] at hd
  have hu := finrank_sup_add_finrank_inf_eq (hull c (seen a X)) (hull c (seen a Y))
  rw [← hull_union_eq] at hu
  have := (hf.five_width hn hx hw).2
  have := (hf.five_width hn hy hv).2
  unfold width at *;omega

namespace AtFrame

theorem on_zero (h : AtFrame a b c Z i P s u) (hj : j ∈ s) :
    j ∉ u ↔ c j ∈ byCols P := by
  rw [h.scope,Set.mem_inter_iff,and_iff_right hj,inactive,perp_rows,normal_normal]

theorem six_only (h : AtFrame a b c Z i P s u) (hx : X ∈ byCols P) (hr : X.rank = 2)
    (hw : wt a X = 6) : seen a X ⊆ s \ u := by
  have hh := h.formula.left_at_min (X := X) (by rw [hr,hw])
  intro j hj
  have hs := h.outer.le (seen_active a hx hj)
  refine ⟨hs,(h.on_zero hs).mpr (cPart_le.mp ?_)⟩
  exact (cPart_le.mpr (hh.le (mem_hull c hj))).trans (cPart_le.mpr hx)

theorem base_word (h : AtFrame a b c Z i P s u) (hn : readWidth a (byCols P) u = 5)
    (hf : (s \ u).ncard = 5) :
    ∃ X ∈ byCols P, X.rank = 1 ∧ seen a X = s \ u := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := byCols P ⊓ perp (hull a u)) (by
    have := read_sum a (byCols P) u;have := h.six;omega)
  have hs := (seen_active _ hx).trans (h.shortened u)
  have := Set.ncard_mono hs
  have hw := h.heavy _ hx.1 hx0
  have := h.formula.weight X
  have := rank_nonzero hx0
  unfold wt at *
  exact ⟨_,hx.1,by omega,Set.eq_of_subset_of_ncard_le hs (by omega)⟩

end AtFrame

section

open FiveOuter

variable {Z₀ : M F₃} {g : Set I}

structure AtWing (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (Y : M F₃) (j : I) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  few_zero : (s \ u).ncard = 5
  five : readWidth a (byCols P) u = 5
  four_group : g.ncard = 4
  y_col : Y ∈ byCols P
  y_rank : Y.rank = 1
  y_seen : seen a Y = g ∪ {j}
  j_zero : j ∈ s \ u

theorem AtGroup.wing (h : AtGroup a b c Z₀ i P s u T g) (hf : (s \ u).ncard = 5)
    (hq : readWidth a (byCols P) u = 5) (hg : g.ncard = 4) :
    ∃ Y j, AtWing a b c Z₀ i P s u T g Y j := by
  let L := omitOn a (byCols P) (u \ g)
  have he : finrank F₃ L = 2 := by
    have := (h.few hf.ge hq).2.2.1 (by omega)
    have := read_sum a (byCols P) (u \ g)
    have := h.six
    unfold L omitOn;omega
  have hl : L ≤ byCols P := inf_le_left
  have hu : ∀ X ∈ L, X ≠ 0 → 5 ≤ wt a X := fun X hX => h.heavy X (hl hX)
  have hs : active a L = s \ (u \ g) := by
    refine Set.eq_of_subset_of_ncard_le (h.shortened _) ?_
    have := h.caps.heavy_nine h.formula h.length he (Set.Subset.refl _) hu
    have := Set.ncard_sdiff_add_ncard_of_subset (show u \ g ⊆ s from Set.sdiff_subset.trans h.sub)
    have := Set.ncard_sdiff_add_ncard_of_subset h.small
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    omega
  have hn : (active a L).ncard = 9 := by
    rw [hs]
    have := Set.ncard_sdiff_add_ncard_of_subset (show u \ g ⊆ s from Set.sdiff_subset.trans h.sub)
    have := Set.ncard_sdiff_add_ncard_of_subset h.small
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    omega
  have h₆ : ∀ X ∈ L, X.rank = 2 → 7 ≤ wt a X := by
    intro X hx hr
    by_contra! hsmall
    have := h.formula.weight X
    have := Set.ncard_mono (h.six_only (hl hx) hr (by omega))
    unfold wt at *;omega
  obtain ⟨X,hx,Y,hy,hr,hr',ha,hw,hw'⟩ :=
    h.caps.two_nine h.formula h.length h.plane hl he hn hu h₆
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
  have hex : ∃ W ∈ L, W.rank = 1 ∧ wt a W = 5 ∧ k ∈ seen a W := by
    have hh := (ha.seen_union he hx hy a).trans hs
    exact (hh.ge ⟨h.out hk,fun ht => ht.2 hk⟩).elim (fun h => ⟨_,hx,hr,hw,h⟩)
      fun h => ⟨_,hy,hr',hw',h⟩
  obtain ⟨W,hW,hR,hW',hk'⟩ := hex
  obtain ⟨D,hD,hrD,hD'⟩ := h.base_word hq hf
  have hD₁ : D ∈ L := ⟨hD,mem_perp_hull.mpr fun j hj => by_contra fun hh =>
    (hD'.le (show j ∈ seen a D from hh)).2 hj.1⟩
  have ha' := apart_by_index (X := W) (Y := D)
    (by intro h;rw [h,rank_zero] at hrD;omega) hk'
    (fun hh => (hD'.le hh).2 (h.small hk))
  have he' := (ha'.seen_union he hW hD₁ a).trans hs
  rw [hD'] at he'
  have hg' : g ⊆ seen a W := fun j hj => (he'.ge ⟨h.out hj,fun h => h.2 hj⟩).resolve_right
    fun h₀ => h₀.2 (h.small hj)
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show (seen a W \ g).ncard = 1 by
    have := Set.ncard_sdiff_add_ncard_of_subset hg';unfold wt at *;omega)
  have hj' := hj.ge (Set.mem_singleton j)
  have hj'' := he'.le (Or.inl hj'.1)
  exact ⟨W,j,h,hf,hq,hg,hl hW,hR,by rw [← hj,Set.union_sdiff_cancel hg'],
    hj''.1,fun h => hj''.2 ⟨h,hj'.2⟩⟩

end

theorem AtCaps.columns_meet (hx : X.rank = 1) (hy : Y.rank = 1)
    (hne : cPart X ≠ cPart Y) :
    Disjoint (byCols (cPart X)) (byCols (cPart Y)) := by
  refine Submodule.disjoint_def.mpr fun Z hx' hy' => transpose_eq_zero.mp ?_
  have hv : rPart Xᵀ ≠ rPart Yᵀ := by simpa [rPart] using hne
  exact different_rulings ((rank_transpose _).trans hx) ((rank_transpose _).trans hy)
    hv (flip_rows.mpr (by simpa [rPart] using hx')) (flip_rows.mpr (by simpa [rPart] using hy'))

theorem AtCaps.columns_join (hp : finrank F₃ P = 2) (hx : X.rank = 1) (hy : Y.rank = 1)
    (hne : cPart X ≠ cPart Y) (hx' : X ∈ byCols P) (hy' : Y ∈ byCols P) :
    byCols (cPart X) ⊔ byCols (cPart Y) = byCols P := by
  refine Submodule.eq_of_le_of_finrank_eq (sup_le (fun _ h => cPart_le.mp
    ((cPart_le.mpr h).trans (cPart_le.mpr hx'))) fun _ h => cPart_le.mp
    ((cPart_le.mpr h).trans (cPart_le.mpr hy'))) ?_
  have hd := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) (byCols (cPart Y))
  rw [(AtCaps.columns_meet hx hy hne).eq_bot,finrank_bot,
    cols_dim,cols_dim,cPart_dim,cPart_dim,hx,hy] at hd
  rw [cols_dim,hp];omega

section

variable {Z₀ : M F₃} {g : Set I}

namespace AtWing

theorem has (h : AtWing a b c Z₀ i P s u T g Y j) : g.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [h.four_group];decide)

theorem weight_y (h : AtWing a b c Z₀ i P s u T g Y j) : wt a Y = 5 := by
  rw [wt,h.y_seen,Set.ncard_union_eq (Set.disjoint_singleton_right.mpr
    (fun hj => h.j_zero.2 (h.small hj))),h.four_group,Set.ncard_singleton]

theorem width_y (h : AtWing a b c Z₀ i P s u T g Y j) : width c (seen a Y) = 4 :=
  (h.formula.five_width h.length h.y_rank h.weight_y).2

theorem ruling (h : AtWing a b c Z₀ i P s u T g Y j) :
    hull c (seen a Y) ⊓ byCols P = byCols (cPart Y) := by
  have hl := (h.formula.gives (Set.Subset.refl (seen a Y))).left_space
  have hh : ¬ hull c (seen a Y) ≤ byCols P := by
    obtain ⟨k,hk⟩ := h.has
    exact fun he => (h.on_zero (h.out hk)).mpr
      (he (mem_hull c (h.y_seen.ge (Or.inl hk)))) (h.small hk)
  refine (Submodule.eq_of_le_of_finrank_le (le_inf hl (fun _ hj =>
    cPart_le.mp ((cPart_le.mpr hj).trans (cPart_le.mpr h.y_col)))) ?_).symm
  have := finrank_lt_finrank_of_lt (show hull c (seen a Y) ⊓ byCols P < hull c (seen a Y) from
    lt_of_le_not_ge inf_le_left (fun hs => hh (hs.trans inf_le_right)))
  have : finrank F₃ (hull c (seen a Y)) = 4 := h.width_y
  rw [cols_dim,cPart_dim,h.y_rank]
  omega

theorem hit (h : AtWing a b c Z₀ i P s u T g Y j) : c j ∈ byCols (cPart Y) := by
  rw [← h.ruling]
  exact ⟨mem_hull _ (h.y_seen.ge (Or.inr rfl)),(h.on_zero h.j_zero.1).mp h.j_zero.2⟩

theorem away_base (h : AtWing a b c Z₀ i P s u T g Y j) (hx : X.rank = 1)
    (hs : seen a X = s \ u) : cPart Y ≠ cPart X := by
  obtain ⟨k,hk⟩ := h.has
  exact h.caps.no_match h.formula h.length h.y_rank hx h.weight_y
    (by rw [wt,hs,h.few_zero]) (apart_by_index (by intro h;rw [h,rank_zero] at hx;omega)
    (h.y_seen.ge (Or.inl hk)) (fun ht => (hs.le ht).2 (h.small hk)))

theorem other (h : AtWing a b c Z₀ i P s u T g Y j)
    (h' : AtWing a b c Z₀ i P s u T t X k) (hd : Disjoint g t) :
    cPart Y ≠ cPart X ∧ j ≠ k := by
  obtain ⟨l,hl⟩ := h.has
  have hn := h'.y_rank
  have hh := h.caps.no_match h.formula h.length h.y_rank hn h.weight_y h'.weight_y
    (apart_by_index (by intro h;rw [h,rank_zero] at hn;omega) (h.y_seen.ge (Or.inl hl))
    (fun ht => (h'.y_seen.le ht).elim (Set.disjoint_left.mp hd hl)
      fun he => h'.j_zero.2 (he ▸ h.small hl)))
  refine ⟨hh,fun he => h.formula.cycle.cycle.live22 h.length j ?_⟩
  exact Submodule.disjoint_def.mp (AtCaps.columns_meet h.y_rank hn hh) _ h.hit (he.symm ▸ h'.hit)

theorem zero_width (h : AtWing a b c Z₀ i P s u T g Y j) : width c (s \ u) = 4 := by
  obtain ⟨X,hx,hr,he⟩ := h.base_word h.five h.few_zero
  have hh := (h.formula.five_width h.length hr (by rw [wt,he,h.few_zero])).2
  rwa [he] at hh

theorem zero_span (h : AtWing a b c Z₀ i P s u T g Y j)
    (hx : X.rank = 1) (hs : seen a X = s \ u) :
    hull c (s \ u) = byCols (cPart X) ⊔ F₃ ∙ c j := by
  have hn : c j ∉ byCols (cPart X) := fun hj =>
    h.formula.cycle.cycle.live22 h.length j (Submodule.disjoint_def.mp
      (AtCaps.columns_meet h.y_rank hx (h.away_base hx hs)) _ h.hit hj)
  refine (Submodule.eq_of_le_of_finrank_eq (sup_le (h.formula.gives hs.le).left_space
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c h.j_zero))) ?_).symm
  rw [dim_extend hn,cols_dim,cPart_dim,hx]
  exact h.zero_width.symm

theorem hit_row (h : AtWing a b c Z₀ i P s u T g Y j)
    (h' : AtWing a b c Z₀ i P s u T t X k) :
    c k ∈ byRows (rPart (c j)) := by
  obtain ⟨W,hw,hr,he⟩ := h.base_word h.five h.few_zero
  obtain ⟨U,hu,V,hv,hv'⟩ := Submodule.mem_sup.mp ((h.zero_span hr he).le (mem_hull c h'.j_zero))
  have hl : V ∈ byRows (rPart (c j)) :=
    ((span_singleton_le_iff_mem _ _).mpr (row_space _)) hv
  rw [← perp_perp (byRows _)]
  refine mem_perp.mpr fun A hA => ?_
  have h₀ : V * A = 0 := by
    rw [perp_rows] at hA
    exact perp_cols_mul (by rw [perp_cols,normal_normal];exact hl) hA
  have h₁ : c k * A ∈ byCols (cPart W) := by
    rw [← hv',Matrix.add_mul,h₀,add_zero]
    exact cols_sends le_rfl hu _
  have h₂ := cols_sends le_rfl h'.hit A
  rw [Submodule.disjoint_def.mp (AtCaps.columns_meet h'.y_rank hr (h'.away_base hr he)) _ h₂ h₁,
    trace_zero]

theorem hit_width (h : AtWing a b c Z₀ i P s u T g Y j)
    (h' : AtWing a b c Z₀ i P s u T t X k)
    (h'' : AtWing a b c Z₀ i P s u T v Z l) :
    width c {j,k,l} ≤ 2 := by
  have hl : hull c {j,k,l} ≤ rectangle P (rPart (c j)) := by
    apply hull_le.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro o (rfl | rfl | rfl)
    · exact ⟨(h.on_zero h.j_zero.1).mp h.j_zero.2,row_space _⟩
    · exact ⟨(h.on_zero h'.j_zero.1).mp h'.j_zero.2,h.hit_row h'⟩
    exact ⟨(h.on_zero h''.j_zero.1).mp h''.j_zero.2,h.hit_row h''⟩
  have hd := finrank_mono hl
  have hr := finrank_mono (cPart_le.mpr h.hit)
  rw [rect_dim h.plane,rPart_dim] at hd
  rw [cPart_dim,cPart_dim,h.y_rank] at hr
  unfold width;omega

end AtWing

end

theorem Formula.force_term (h : Formula a b c) (hi : i ∈ seen a X)
    (hj : i ∈ seen b Y) (hp : X * Y ∈ S)
    (hw : ∀ j ∈ seen a X ∩ seen b Y, j ≠ i → c j ∈ S) :
    c i ∈ S := by
  apply (smul_mem_iff _ (mul_ne_zero hi hj)).mp
  rw [h.output,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hp
  refine (show ∀ {x y : M F₃}, x + y ∈ S → y ∈ S → x ∈ S from fun {x y} h₁ h₂ => by simpa using sub_mem h₁ h₂) hp ?_
  refine sum_mem fun j hj' => ?_
  by_cases hx : trace (a j * X) = 0
  · rw [hx,zero_mul,zero_smul];exact zero_mem _
  by_cases hy : trace (b j * Y) = 0
  · rw [hy,mul_zero,zero_smul];exact zero_mem _
  exact S.smul_mem _ (hw _ ⟨hx,hy⟩ (Finset.mem_erase.mp hj').1)

section

variable {Z₀ : M F₃} {g : Set I}

namespace AtWing

theorem meet (h : AtWing a b c Z₀ i P s u T g Y j) :
    hull c (seen a Y) ⊓ hull c (s \ u) = F₃ ∙ c j := by
  obtain ⟨X,hx,hr,he⟩ := h.base_word h.five h.few_zero
  have hh := AtCaps.columns_join h.plane h.y_rank hr (h.away_base hr he) h.y_col hx
  have hl : byCols P ≤ byCols (cPart Y) ⊔ hull c (s \ u) := by
    conv => lhs;rw [← hh]
    exact sup_le_sup_left (h.formula.gives he.le).left_space _
  have hn := finrank_mono hl
  have hu := finrank_sup_add_finrank_inf_eq (byCols (cPart Y)) (hull c (s \ u))
  rw [cols_dim,cPart_dim,h.y_rank] at hu
  rw [h.six] at hn
  have hv : hull c (seen a Y) ⊓ hull c (s \ u) ≤ byCols (cPart Y) ⊓ hull c (s \ u) := by
    intro W hw
    refine ⟨h.ruling.le ⟨hw.1,?_⟩,hw.2⟩
    exact (hull_le.mpr (fun k (hk : k ∈ s \ u) => (h.on_zero hk.1).mp hk.2)) hw.2
  refine (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem (c j) (hull c (seen a Y) ⊓ hull c (s \ u))).mpr
    ⟨mem_hull c (h.y_seen.ge (Or.inr rfl)),mem_hull c h.j_zero⟩) ?_).symm
  have := finrank_mono hv
  have : finrank F₃ (hull c (s \ u)) = 4 := h.zero_width
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length j)]
  omega

theorem miss (h : AtWing a b c Z₀ i P s u T g Y j)
    (hJ : j ∈ t) (ht : t ⊆ s \ u) (ht' : t.ncard = 3) (hw : width c t ≤ 2)
    (hk : k ∈ (s \ u) \ t) (ha : k ∈ active a (byCols (cPart Y))) :
    k ∉ active b (perp (hull b (u \ g))) := by
  rintro ⟨V,hv,hkV⟩
  obtain ⟨U,hu,hkU⟩ := ha
  have hsub : t ⊆ (s \ u) \ {k} := by grind
  have hs : seen a U ⊆ s := (seen_active a (cPart_le.mp
    ((cPart_le.mpr hu).trans (cPart_le.mpr h.y_col)))).trans h.outer.le
  have hp := (h.formula.gives (Set.Subset.refl (seen a Y))).left_space (cols_sends le_rfl hu V)
  have he : c k ∈ hull c (seen a Y) ⊔ hull c ((s \ u) \ {k}) := by
    apply h.formula.force_term hkU hkV (Submodule.mem_sup_left hp)
    intro l hl hlk
    by_cases hh : l ∈ u
    · have hlg : l ∈ g := by_contra fun hn => hl.2 (mem_perp_hull.mp hv _ ⟨hh,hn⟩)
      exact Submodule.mem_sup_left (mem_hull c (h.y_seen.ge (Or.inl hlg)))
    exact Submodule.mem_sup_right (mem_hull c ⟨⟨hs hl.1,hh⟩,hlk⟩)
  obtain ⟨W,hW,R,hR,he'⟩ := Submodule.mem_sup.mp he
  have hh : W ∈ hull c (s \ u) := by
    have := sub_mem (mem_hull c hk.1) (hull_mono c Set.sdiff_subset hR)
    rwa [← he',add_sub_cancel_right] at this
  have hh' : W ∈ hull c ((s \ u) \ {k}) :=
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (hsub hJ))) (h.meet.le ⟨hW,hh⟩)
  have hz : hull c (s \ u) ≤ hull c ((s \ u) \ {k}) := by
    apply hull_le.mpr
    intro l hl
    by_cases hlk : l = k
    · rw [hlk,← he'];exact add_mem hh' hR
    exact mem_hull _ ⟨hl,hlk⟩
  have hd := width_drop c hsub
  rw [Set.ncard_sdiff_singleton_of_mem hk.1,h.few_zero] at hd
  have := le_trans h.zero_width.ge (finrank_mono hz)
  unfold width at *;omega

theorem spare (h : AtWing a b c Z₀ i P s u T g Y j)
    (hJ : j ∈ t) (ht : t ⊆ s \ u) (ht' : t.ncard = 3) (hw : width c t ≤ 2) :
    ∃ k ∈ (s \ u) \ t, k ∉ active a (byCols (cPart Y)) := by
  by_contra! hactive
  have hs : active b (perp (hull b (u \ g))) ⊆ sᶜ ∪ (t ∪ g) := by
    intro k hk
    by_cases hks : k ∈ s
    · refine Or.inr ?_
      by_cases hku : k ∈ u
      · exact Or.inr (by_contra fun hkg => perp_scope _ _ hk ⟨hku,hkg⟩)
      exact Or.inl (by_contra fun hkt => h.miss hJ ht ht' hw ⟨⟨hks,hku⟩,hkt⟩
        (hactive k ⟨⟨hks,hku⟩,hkt⟩) hk)
    exact Or.inl hks
  have hd : 3 ≤ finrank F₃ (perp (hull b (u \ g))) := by
    have := h.estimate
    have := h.four_group;have := h.few_zero
    omega
  have hn : (sᶜ ∪ (t ∪ g)).ncard ≤ 10 := by
    have := h.four_group;have := h.inside
    have := Set.ncard_union_le sᶜ (t ∪ g);have := Set.ncard_union_le t g
    omega
  have hv := (h.caps.full h.formula.cycle hd hs hn).1
  have hl := width_drop c (show t ∪ g ⊆ sᶜ ∪ (t ∪ g) from Set.subset_union_right)
  have he : t ∪ g = t ∪ seen a Y := by rw [h.y_seen];grind
  have hh : 1 ≤ finrank F₃ ↥(hull c t ⊓ hull c (seen a Y)) := by
    have he := finrank_mono ((span_singleton_le_iff_mem (c j)
      (hull c t ⊓ hull c (seen a Y))).mpr ⟨mem_hull _ hJ,mem_hull _ (h.y_seen.ge (Or.inr rfl))⟩)
    rwa [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length j)] at he
  have hu := finrank_sup_add_finrank_inf_eq (hull c t) (hull c (seen a Y))
  rw [← hull_union_eq,← he] at hu
  have := Set.ncard_union_le sᶜ (t ∪ g)
  have := h.inside
  have := h.width_y
  unfold width at *;omega

theorem spares_differ (h : AtWing a b c Z₀ i P s u T g Y j)
    (h' : AtWing a b c Z₀ i P s u T t X k) (hd : Disjoint g t)
    {o p : I} (ho : o ∈ s) (ha : o ∉ active a (byCols (cPart Y)))
    (ha' : p ∉ active a (byCols (cPart X))) : o ≠ p := by
  rintro rfl
  have hh := AtCaps.columns_join h.plane h.y_rank h'.y_rank (h.other h' hd).1 h.y_col h'.y_col
  have hv := h.outer.ge ho
  rw [← hh] at hv
  exact (active_join _ _ _ hv).elim ha ha'

end AtWing

end

section

variable {d e f g : Set I} {Z₀ : M F₃}

theorem three_at {m : Set I} (hi : i ∈ m) (hj : j ∈ m) (hk : k ∈ m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 3 ≤ m.ncard := by
  have hh := Set.ncard_mono (show ({i,j,k} : Set I) ⊆ m by grind)
  rwa [Set.ncard_insert_of_notMem (by simp [hij,hik]),Set.ncard_pair hjk] at hh

theorem AtWing.no_three (h : AtWing a b c Z₀ i P s u T d X j)
    (h' : AtWing a b c Z₀ i P s u T e Y k)
    (h'' : AtWing a b c Z₀ i P s u T f Z l)
    (hde : Disjoint d e) (hdf : Disjoint d f) (hef : Disjoint e f) : False := by
  have hw := h.hit_width h' h''
  have hs : ({j,k,l} : Set I) ⊆ s \ u := by have := h.j_zero;have := h'.j_zero;have := h''.j_zero;grind
  have hn : ({j,k,l} : Set I).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [(h.other h' hde).2,(h.other h'' hdf).2]),
      Set.ncard_pair (h'.other h'' hef).2]
  obtain ⟨o,ho,ho'⟩ := h.spare (by simp) hs hn hw
  obtain ⟨p,hp,hp'⟩ := h'.spare (by simp) hs hn hw
  obtain ⟨q,hq,hq'⟩ := h''.spare (by simp) hs hn hw
  have := three_at ho hp hq (h.spares_differ h' hde ho.1.1 ho' hp')
    (h.spares_differ h'' hdf ho.1.1 ho' hq') (h'.spares_differ h'' hef hp.1.1 hp' hq')
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  have := h.few_zero
  omega

theorem AtGroup.no_three_full (h : AtGroup a b c Z₀ i P s u T d)
    (h' : AtGroup a b c Z₀ i P s u T e)
    (h'' : AtGroup a b c Z₀ i P s u T f)
    (hde : Disjoint d e) (hdf : Disjoint d f) (hef : Disjoint e f)
    (hf : (s \ u).ncard = 5) (hq : readWidth a (byCols P) u = 5) :
    ¬ (d.ncard = 4 ∧ e.ncard = 4 ∧ f.ncard = 4) := by
  rintro ⟨hd,he,hf'⟩
  obtain ⟨_,_,hd⟩ := h.wing hf hq hd
  obtain ⟨_,_,he⟩ := h'.wing hf hq he
  obtain ⟨_,_,hf⟩ := h''.wing hf hq hf'
  exact hd.no_three he hf hde hdf hef

theorem AtAxis.five_zeros (H : AtAxis a b c Z₀ i P s u T)
    (hz : (s \ u).ncard = 5) (hr : readWidth a (byCols P) u = 5) : False := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have := hd.no_three_full he hf hq.st hq.sv hq.tv hz hr
  have := hd.no_three_full he hg hq.st hq.sw hq.tw hz hr
  have := hd.no_three_full hf hg hq.sv hq.sw hq.vw hz hr
  have := he.no_three_full hf hg hq.tv hq.tw hq.vw hz hr
  have := hd.few hz.ge hr
  have := he.few hz.ge hr
  have := hf.few hz.ge hr
  have := hg.few hz.ge hr
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  have hu := Set.ncard_union_le (d ∪ e ∪ f) g
  rw [hq.cover] at hu
  have := Set.ncard_union_le (d ∪ e) f
  have := Set.ncard_union_le d e
  omega

end

section

open FiveOuter

variable {d e f g : Set I} {Z₀ : M F₃}

namespace AtFrame

theorem on_five (h : AtFrame a b c Z₀ i P s u)
    (hy : Y ∈ byCols P) (hr : Y.rank = 1) (hw : wt a Y = 5)
    (hk : k ∈ seen a Y) (hk' : k ∈ u) (hj : j ∈ seen a Y) (hj' : j ∈ s \ u) :
    c j ∈ byCols (cPart Y) := by
  let L := hull c (seen a Y)
  have hl := (h.formula.gives (Set.Subset.refl (seen a Y))).left_space
  have hh : ¬ L ≤ byCols P :=
    fun he => (h.on_zero (h.sub hk')).mpr (he (mem_hull c hk)) hk'
  have hu : byCols (cPart Y) = L ⊓ byCols P := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf hl (fun _ hj =>
      cPart_le.mp ((cPart_le.mpr hj).trans (cPart_le.mpr hy)))) ?_
    have := finrank_lt_finrank_of_lt (show L ⊓ byCols P < L from
      lt_of_le_not_ge inf_le_left (fun hs => hh (hs.trans inf_le_right)))
    have : finrank F₃ L = 4 := (h.formula.five_width h.length hr hw).2
    rw [cols_dim,cPart_dim,hr]
    omega
  rw [hu]
  exact ⟨mem_hull _ hj,(h.on_zero hj'.1).mp hj'.2⟩

theorem supported_zero (h : AtFrame a b c Z₀ i P s u)
    (h₁ : readWidth a (byCols P) u = 6) (hx : X ∈ byCols P) (hs : seen a X ⊆ s \ u) :
    X = 0 := by
  have hx' : X ∈ byCols P ⊓ perp (hull a u) := ⟨hx,
    mem_perp_hull.mpr fun j hj => by_contra fun hh => (hs hh).2 hj⟩
  have hh := read_sum a (byCols P) u
  rw [h.six,h₁] at hh
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ ↥(byCols P ⊓ perp (hull a u)) = 0 by omega)] at hx'
  exact hx'

theorem supported_line (h : AtFrame a b c Z₀ i P s u)
    (h₁ : readWidth a (byCols P) u = 5) (hx : X ∈ byCols P) (hs : seen a X ⊆ s \ u) (h₀ : X ≠ 0)
    (hy : Y ∈ byCols P) (ht : seen a Y ⊆ s \ u) :
    seen a Y ⊆ seen a X := by
  let L := byCols P ⊓ perp (hull a u)
  have hx' : X ∈ L := ⟨hx,
    mem_perp_hull.mpr fun j hj => by_contra fun hh => (hs hh).2 hj⟩
  have hy' : Y ∈ L := ⟨hy,
    mem_perp_hull.mpr fun j hj => by_contra fun hh => (ht hh).2 hj⟩
  have he : F₃ ∙ X = L := by
    refine Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx') ?_
    have hh := read_sum a (byCols P) u
    rw [h.six,h₁] at hh
    rw [finrank_span_singleton h₀]
    unfold L;omega
  rw [← active_line a X,he]
  exact seen_active _ hy'

end AtFrame

namespace AtGroup

theorem point_hit (h : AtGroup a b c Z₀ i P s u T g)
    (hj : j ∈ s \ u)
    (hmiss : ∀ X ∈ byCols P, seen a X ⊆ s \ u → j ∉ seen a X)
    (h₆ : ∀ X ∈ byCols P, X.rank = 2 → seen a X ⊆ s \ u → False)
    (hn : (s \ u).ncard + g.ncard = 9)
    (hp : readWidth a (byCols P) (u \ g) = 4) :
    ∃ Y, Y.rank = 1 ∧ wt a Y = 5 ∧ c j ∈ byCols (cPart Y) ∧
      seen a Y ⊆ s \ (u \ g) ∧ ∃ k ∈ g, k ∈ seen a Y := by
  let L := omitOn a (byCols P) (u \ g)
  have he : finrank F₃ L = 2 := by
    have := read_sum a (byCols P) (u \ g)
    have := h.six
    unfold L omitOn;omega
  have hl : L ≤ byCols P := inf_le_left
  have hu : ∀ X ∈ L, X ≠ 0 → 5 ≤ wt a X := fun X hX => h.heavy X (hl hX)
  have hs : active a L = s \ (u \ g) := Set.eq_of_subset_of_ncard_le (h.shortened _)
    ((h.zone.1.trans hn).le.trans (h.caps.heavy_nine h.formula h.length he (Set.Subset.refl _) hu))
  have hs' : ∀ X ∈ L, X.rank = 2 → 7 ≤ wt a X := by
    intro X hx hr
    by_contra! hsmall
    have := h.formula.weight X
    exact h₆ _ (hl hx) hr (h.six_only (hl hx) hr (by omega))
  obtain ⟨X,hx,Y,hy,hr,hr',ha,hw,hw'⟩ :=
    h.caps.two_nine h.formula h.length h.plane hl he (by rw [hs,h.zone.1,hn]) hu hs'
  have hex : ∃ W ∈ L, W.rank = 1 ∧ wt a W = 5 ∧ j ∈ seen a W := by
    have hh := (ha.seen_union he hx hy a).trans hs
    exact (hh.ge ⟨hj.1,fun ht => hj.2 ht.1⟩).elim (fun h => ⟨_,hx,hr,hw,h⟩)
      fun h => ⟨_,hy,hr',hw',h⟩
  obtain ⟨W,hW,hR,hW',hj'⟩ := hex
  have hv := (seen_active a hW).trans hs.le
  have hhit : ∃ k ∈ g, k ∈ seen a W := by
    by_contra! hsmall
    exact hmiss _ (hl hW) (fun k hk =>
      ⟨(hv hk).1,fun hu => (hv hk).2 ⟨hu,fun hg => hsmall k hg hk⟩⟩) hj'
  obtain ⟨k,hk,hk'⟩ := hhit
  exact ⟨_,hR,hW',h.on_five (hl hW) hR hW' hk' (h.small hk) hj' hj,hv,k,hk,hk'⟩

theorem point_unique (h : AtGroup a b c Z₀ i P s u T g) (h' : AtGroup a b c Z₀ i P s u T t)
    (hd : Disjoint g t) (hj : j ∈ s \ u)
    (hmiss : ∀ X ∈ byCols P, seen a X ⊆ s \ u → j ∉ seen a X)
    (h₆ : ∀ X ∈ byCols P, X.rank = 2 → seen a X ⊆ s \ u → False)
    (hn : (s \ u).ncard + g.ncard = 9) (hp : readWidth a (byCols P) (u \ g) = 4)
    (hn' : (s \ u).ncard + t.ncard = 9) (hp' : readWidth a (byCols P) (u \ t) = 4) :
    False := by
  obtain ⟨X,hx,hw,hx',_,k,hk,hk'⟩ := h.point_hit hj hmiss h₆ hn hp
  obtain ⟨Y,hy,hv,hy',hs,_⟩ := h'.point_hit hj hmiss h₆ hn' hp'
  have ha := apart_by_index (Y := Y) (by intro h;rw [h,rank_zero] at hy;omega)
    hk' (fun hh => (hs hh).2 ⟨h.small hk,Set.disjoint_left.mp hd hk⟩)
  have he := h.caps.no_match h.formula h.length hx hy hw hv ha
  exact h.formula.cycle.cycle.live22 h.length j
    (Submodule.disjoint_def.mp (AtCaps.columns_meet hx hy he) _ hx' hy')

end AtGroup

theorem AtAxis.five_first (H : AtAxis a b c Z₀ i P s u T)
    (hz : (s \ u).ncard = 5) :
    ∃ g, AtGroup a b c Z₀ i P s u T g ∧
      finrank F₃ (perp (hull b (u \ g))) = 4 ∧
      (g.ncard = 5 ∨ (g.ncard = 4 ∧ readWidth a (byCols P) (u \ g) = 5)) := by
  have hr : readWidth a (byCols P) u = 6 := by
    have hh := H.possibilities hz.ge;by_contra hn;exact H.five_zeros hz (by omega)
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ u).ncard ≠ 0 by omega)
  have hh : ∀ X ∈ byCols P, seen a X ⊆ s \ u → X ≠ 0 → False :=
    fun _ hx hs hn => hn (H.supported_zero hr hx hs)
  have h₆ : ∀ X ∈ byCols P, X.rank = 2 → seen a X ⊆ s \ u → False :=
    fun _ hx hr hs => hh _ hx hs (by intro h;rw [h,rank_zero] at hr;omega)
  have hmiss : ∀ X ∈ byCols P, seen a X ⊆ s \ u → j ∉ seen a X :=
    fun _ hx hs hj => hh _ hx hs (by intro h;simp [h,seen] at hj)
  by_contra! hsmall
  have hlarge {g : Set I} (h : AtGroup a b c Z₀ i P s u T g) :
      g.ncard ≤ 4 ∧ (4 ≤ g.ncard → readWidth a (byCols P) (u \ g) = 4) := by
    have := h.estimate;have := h.sizes
    have := hsmall g h
    omega
  have hpair {g t : Set I} (h : AtGroup a b c Z₀ i P s u T g)
      (h' : AtGroup a b c Z₀ i P s u T t) (hd : Disjoint g t) :
      g.ncard + t.ncard ≤ 7 := by
    have := hlarge h;have := hlarge h'
    by_contra! hbig
    exact h.point_unique h' hd hj hmiss h₆ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have := hpair hd he hq.st;have := hpair hd hf hq.sv;have := hpair hd hg hq.sw
  have := hpair he hf hq.tv;have := hpair he hg hq.tw;have := hpair hf hg hq.vw
  have := Set.ncard_sdiff_add_ncard_of_subset H.sub
  have := H.outside
  have hu := Set.ncard_union_le (d ∪ e ∪ f) g
  rw [hq.cover] at hu
  have := Set.ncard_union_le (d ∪ e) f
  have := Set.ncard_union_le d e
  omega

theorem AtGroup.six_unique (h : AtGroup a b c Z₀ i P s u T g)
    (h' : AtGroup a b c Z₀ i P s u T t)
    (hd : Disjoint g t) (hz : (s \ u).ncard = 6)
    (hx : X ∈ byCols P) (hw : wt a X = 5) (hs : seen a X ⊆ s \ u)
    (hn : g.ncard = 3) (hn' : t.ncard = 3) :
    False := by
  have hh := h.possibilities (by omega)
  have hr : readWidth a (byCols P) u = 5 := by omega
  obtain ⟨j,hj,hj'⟩ := Set.exists_of_ssubset (show seen a X ⊂ s \ u from
    ⟨hs,fun ht => by have := Set.ncard_mono ht;unfold wt at *;omega⟩)
  have h₀ : X ≠ 0 := by intro he;simp [he,wt,seen] at hw
  have hmiss : ∀ Y ∈ byCols P, seen a Y ⊆ s \ u → j ∉ seen a Y :=
    fun _ hy hu hk => hj' (h.supported_line hr hx hs h₀ hy hu hk)
  have h₆ : ∀ Y ∈ byCols P, Y.rank = 2 → seen a Y ⊆ s \ u → False := by
    intro Y hy hr' ht
    have := Set.ncard_mono (h.supported_line hr hx hs h₀ hy ht)
    have := h.formula.weight Y
    unfold wt at *;omega
  have := h.few (by omega) hr;have := h'.few (by omega) hr
  exact h.point_unique h' hd hj hmiss h₆ (by omega) (by omega) (by omega) (by omega)

end

section

open Hyper High FiveOuter

section

variable {Z₀ : M F₃} {o : I}

structure AtProbe (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (o : I) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  zeros : (s \ u).ncard = 6
  mem : X ∈ byCols P
  dyad : X.rank = 1
  five : wt a X = 5
  subset : seen a X ⊆ s \ u
  single : o ∈ (s \ u) \ seen a X

namespace AtProbe

variable (h : AtProbe a b c Z₀ i P s u T X o)
include h

theorem thirteen : u.ncard = 13 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.outside;have := h.zeros
  omega

theorem counts : readWidth a (byCols P) u = 5 ∧
    finrank F₃ (relations a c (byCols P) T s) = 6 ∧
    finrank F₃ (perp (hull b u)) = 2 := by
  have := h.zeros;have := h.possibilities (by omega);omega

theorem one : (s \ u) \ seen a X = {o} := by
  refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr h.single) ?_).symm
  have := Set.ncard_sdiff_add_ncard_of_subset h.subset
  have := h.zeros;have := h.five
  unfold wt at *
  rw [Set.ncard_singleton];omega

theorem rest : s \ seen a X = insert o u := by ext k;have := Set.ext_iff.mp h.one k;have := h.sub;have := h.subset;grind

theorem physical : hull c (seen a X) ≤ byCols P :=
  hull_le.mpr fun _ hj => (h.on_zero (h.subset hj).1).mp (h.subset hj).2

theorem four_width : width c (seen a X) = 4 :=
  (h.formula.five_width h.length h.dyad h.five).2

theorem contains : byCols (cPart X) ≤ hull c (seen a X) :=
  (h.formula.gives (Set.Subset.refl _)).left_space

theorem kernel_in : perp (byCols P) ≤ perp (hull c (seen a X)) :=
  fun _ hz => mem_perp.mpr fun _ hw => mem_perp.mp hz _ (h.physical hw)

theorem low_dim (hs : ∀ A ∈ byCols P, ∀ Y ∈ S, A * Y ∈ hull c (seen a X)) :
    finrank F₃ S ≤ 3 := by
  let R : Lines F₃ := rightDirs S
  have hc : rectangle P R ≤ hull c (seen a X) := by
    refine rect_le h.plane fun p hp q hq => ?_
    have he : R ≤ (hull c (seen a X)).comap (fan p) := by
      refine iSup_le fun Y => ?_
      rintro _ ⟨r,rfl⟩
      change dy p (r ᵥ* Y.val) ∈ hull c (seen a X)
      rw [dy,← vecMulVec_mul]
      exact hs _ (dy_cols hp r) _ Y.property
    exact he hq
  have hv : finrank F₃ R ≤ 1 := by
    by_contra! hsmall
    have hu := Submodule.eq_of_le_of_finrank_le hc (by
      rw [rect_dim h.plane];exact h.four_width.le.trans (by omega))
    have h₀ : byCols (cPart X) ≤ byRows R := (h.contains.trans hu.ge).trans inf_le_right
    obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := cPart X) (by rw [cPart_dim,h.dyad];decide)
    have hR : R = ⊤ := eq_top_iff.mpr fun q _ => (dy_rows_iff hp0).mp (h₀ (dy_cols hp q))
    have hh := h.four_width
    rw [width,← hu,rect_dim h.plane,hR,finrank_top,dimV] at hh
    omega
  have hl : S ≤ byRows R := right_min.mp le_rfl
  exact (finrank_mono hl).trans (by rw [rows_dim];omega)

theorem twelve :
    12 ≤ finrank F₃ (relations a c (byCols P) (perp (hull c (seen a X))) s) := by
  let W := perp (hull c (seen a X))
  let N := relations a c (byCols P) W s
  let B := relations a c (byCols P) T s
  let L := (ann N).comap (words b s)
  have hl : finrank F₃ L ≤ 3 := by
    refine h.low_dim fun A hA Y hY => ?_
    rw [← perp_perp (hull c _)]
    refine mem_perp.mpr fun Z hZ => ?_
    rw [← (h.computes hA).words_dot,mul_comm (words a s A)]
    exact mem_ann.mp (show words b s Y ∈ ann N from hY) _
      (raw_sub a c _ s hZ ⟨_,⟨_,hA,rfl⟩,rfl⟩)
  have h₁ := (finrank_map_le (words b s) L).trans hl
  unfold L at h₁
  rw [Submodule.map_comap_eq] at h₁
  have hsup : (words b s).range ⊔ ann N ≤ ann B := by
    refine sup_le ?_ ?_
    · intro w hw
      exact mem_ann.mpr fun z hz => by
        rw [dotProduct_comm]
        exact mem_ann.mp (h.kernel h.annihilator hz) _ hw
    intro w hw
    have hg : B ≤ N := iSup_le fun Z => iSup_le fun hz =>
      raw_sub _ _ _ _ (h.kernel_in (h.annihilator hz))
    exact mem_ann.mpr fun z hz => mem_ann.mp hw _ (hg hz)
  have h₂ := finrank_mono hsup
  have h₃ := finrank_sup_add_finrank_inf_eq (words b s).range (ann N)
  have h₄ := ann_dim B;have h₅ := ann_dim N
  rw [Set.fintypeCard_eq_ncard,h.outside] at h₄ h₅
  have h₆ : finrank F₃ B = 6 := h.counts.2.1
  have h₇ : finrank F₃ (words b s).range = 9 := (read_rank _ _).trans h.wide
  change 12 ≤ finrank F₃ N
  omega

theorem eleven :
    11 ≤ finrank F₃ (relations a c (byCols P) (perp (hull c (seen a X))) u) := by
  let W := perp (hull c (seen a X))
  let N := relations a c (byCols P) W s
  let f := pull h.sub
  let j : s := ⟨o,h.single.1.1⟩
  let e : (s → F₃) →ₗ[F₃] F₃ := LinearMap.proj j
  have he : N ⊓ f.ker ⊓ e.ker = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    change w = 0
    funext k
    by_cases hk : k.val ∈ seen a X
    · have hl : N ≤ (LinearMap.proj k).ker := by
        refine iSup_le fun Z => iSup_le fun hz => ?_
        rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
        exact mul_eq_zero_of_left (mem_perp_hull.mp hz _ hk) _
      exact hl hw.1.1
    rcases h.rest.le (show k.val ∈ s \ seen a X from ⟨k.property,hk⟩) with hk'|hk'
    · rw [show k = j from Subtype.ext hk'];exact hw.2
    exact congrFun (show f w = 0 from hw.1.2) ⟨_,hk'⟩
  have hd := dim_map e (N ⊓ f.ker)
  rw [he,finrank_bot] at hd
  have hh := Submodule.finrank_le ((N ⊓ f.ker).map e)
  rw [finrank_self] at hh
  have ht := dim_map f N
  rw [show N.map f = relations a c (byCols P) W u from pull_relations h.sub _ _ _ _] at ht
  have hu : 12 ≤ finrank F₃ N := h.twelve
  change 11 ≤ finrank F₃ (relations a c (byCols P) W u)
  omega

theorem witness :
    ∃ Y ∈ perp (hull b u), o ∈ seen b Y := by
  by_contra! hsmall
  have hf := h.on_flat (h.subset.trans Set.sdiff_subset)
    (by have := h.five;unfold wt at *;omega)
    h.dyad h.five rfl
  have hs : perp (hull b u) ≤ focus b s (seen a X) := by
    intro Y hy
    refine mem_perp_hull.mpr fun k hk => ?_
    rcases h.rest.le hk with rfl|hu
    · exact not_not.mp (hsmall Y hy)
    exact mem_perp_hull.mp hy _ hu
  have := (finrank_mono hs).trans hf
  have := h.counts
  omega

theorem col : byCols (cPart X) ≤ byCols P := h.contains.trans h.physical

theorem free : c o ∉ hull c (seen a X) := by
  intro hh
  have he : hull c (s \ u) ≤ hull c (seen a X) := by
    refine hull_le.mpr fun k hk => ?_
    by_cases h₁ : k ∈ seen a X
    · exact mem_hull _ h₁
    rw [show k = o from h.one.le ⟨hk,h₁⟩];exact hh
  have hv := (h.caps.third h.formula.cycle.cycle h.length ((cPart_dim _).trans h.dyad)
    (h.contains.trans (hull_mono c h.subset))).1 h.zeros.ge
  have := hv.trans ((finrank_mono he).trans h.four_width.le)
  omega

theorem miss : o ∉ active a (byCols (cPart X)) := by
  rintro ⟨A,hA,hA'⟩
  obtain ⟨Y,hy,hy'⟩ := h.witness
  refine h.free (h.formula.force_term hA' hy'
    (h.contains (cols_sends le_rfl hA Y)) ?_)
  intro k hk hk'
  have hs := h.outer.le (seen_active a (h.col hA) hk.1)
  have hu : k ∉ u := fun h => hk.2 (mem_perp_hull.mp hy _ h)
  exact mem_hull _ (by_contra fun hn => hk' (h.one.le ⟨⟨hs,hu⟩,hn⟩))

theorem few : (u \ active a (byCols (cPart X))).ncard ≤ 3 := by
  let R := byCols (cPart X)
  have hc : hull a (active a R)ᶜ ≤ byRows (normal (cPart X)) := by
    rw [← perp_cols]
    exact hull_le.mpr fun _ hj => inactive.mp hj
  have := h.caps.physical h.formula (plane_normal ((cPart_dim _).trans h.dyad)) hc
  have hs : insert o (sᶜ ∪ u \ active a R) ⊆ (active a R)ᶜ := by
    rintro k (rfl|hs|hu)
    · exact h.miss
    · exact fun hk => hs (h.outer.le (active_mono _ h.col hk))
    exact hu.2
  have hh := Set.ncard_mono hs
  have hn : o ∉ sᶜ ∪ u \ active a R :=
    fun ht => ht.elim (fun h₀ => h₀ h.single.1.1) fun h₀ => h.single.1.2 h₀.1
  have hd : Disjoint sᶜ (u \ active a R) :=
    Set.disjoint_left.mpr fun _ hj hk => hj (h.sub hk.1)
  rw [Set.ncard_insert_of_notMem hn,Set.ncard_union_eq hd,h.inside] at hh
  change (u \ active a R).ncard ≤ _
  omega

theorem dispersed (hy : Y ∈ byCols (cPart X)) (hj : j ∈ u) (hj' : j ∈ seen a Y) :
    5 ≤ (u ∩ seen a Y).ncard := by
  have ha := apart_by_index (Y := X)
    (by intro he;have := h.dyad;rw [he,rank_zero] at this;omega)
    hj' (fun he => (h.subset he).2 hj)
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
    ((span_singleton_le_iff_mem _ _).mpr (columns _))
  have hs : active a (F₃ ∙ Y ⊔ F₃ ∙ X) ⊆ (u ∩ seen a Y) ∪ seen a X := by
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line]
    refine Set.union_subset (fun k hk => ?_) Set.subset_union_right
    by_cases hx : k ∈ seen a X
    · exact Or.inr hx
    have hu := h.rest.le ⟨h.outer.le (seen_active a (h.col hy) hk),hx⟩
    exact Or.inl ⟨hu.resolve_left (by rintro rfl;exact h.miss (seen_active a hy hk)),hk⟩
  have := (h.caps.pencil h.formula ((cPart_dim _).trans h.dyad) hl ha.dim.ge rfl).1.trans
    ((Set.ncard_mono hs).trans (Set.ncard_union_le _ _))
  have := h.five;unfold wt at *
  omega

end AtProbe

theorem AtAxis.lift (h : AtAxis a b c Z₀ i P s u T)
    (hh : 5 ≤ (s \ u).ncard) :
    relations a c (byCols P) T u = ann (words b u).range := by
  refine Submodule.eq_of_le_of_finrank_eq (h.formula.inter_ann le_rfl h.annihilator ?_) ?_
  · rw [h.outer]
    exact (Set.inter_subset_inter_right _ (active_mono _ h.pencil)).trans h.scope.ge
  have hd := ann_dim (words b u).range
  rw [show finrank F₃ (words b u).range = width b u from read_rank _ _,Set.fintypeCard_eq_ncard] at hd
  have := h.large_zeros hh
  omega

theorem AtProbe.restricted (h : AtProbe a b c Z₀ i P s u T X o) :
    relations a c (byCols (cPart X)) (perp (hull c (seen a X))) u ≤
      relations a c (byCols P) T u := by
  rw [h.lift (by rw [h.zeros];decide)]
  refine h.formula.inter_ann le_rfl (fun _ hz => mem_perp.mpr fun _ hw =>
    mem_perp.mp hz _ (h.contains hw)) ?_
  intro k hk
  have hs := h.outer.le (active_mono _ h.col hk.1)
  have he := h.rest.le ⟨hs,perp_scope _ _ hk.2⟩
  exact he.resolve_left (by rintro rfl;exact h.miss hk.1)

end

variable {Z₀ : M F₃} {o : I} {W : Family F₃}

structure AtTest (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (o : I) (W : Family F₃) : Prop
    extends AtProbe a b c Z₀ i P s u T X o where
  dim : finrank F₃ W = 2
  whole : perp (hull c (seen a X)) = perp (byCols P) ⊔ W

theorem AtProbe.test (h : AtProbe a b c Z₀ i P s u T X o) :
    ∃ W, AtTest a b c Z₀ i P s u T X o W := by
  obtain ⟨L,hL⟩ := (perp (byCols P)).exists_isCompl
  let W := L ⊓ perp (hull c (seen a X))
  have he : perp (byCols P) ⊔ W = perp (hull c (seen a X)) := by
    unfold W;rw [← sup_inf_assoc_of_le _ h.kernel_in,hL.sup_eq_top,top_inf_eq]
  have hd : Disjoint (perp (byCols P)) W := hL.disjoint.mono_right inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (perp (byCols P)) W
  rw [he,hd.eq_bot,finrank_bot] at hh
  have := dim_perp_hull c (seen a X)
  have := h.four_width
  have := perp_dim (byCols P)
  have := h.six
  exact ⟨_,h,by omega,he.symm⟩

namespace AtTest

variable (h : AtTest a b c Z₀ i P s u T X o W)
include h

theorem vanish : W ≤ perp (hull c (seen a X)) := by rw [h.whole];exact le_sup_right

theorem expand :
    relations a c (byCols P) (perp (hull c (seen a X))) u ≤
      relations a c (byCols P) T u ⊔ relations a c (byCols P) W u := by
  have ht : relations a c (byCols P) (perp (byCols P)) u ≤ relations a c (byCols P) T u := by
    rw [h.lift (by rw [h.zeros];decide)]
    exact h.formula.inter_ann le_rfl le_rfl (by rw [h.outer,perp_cols];exact h.scope.ge)
  rw [h.whole]
  refine iSup_le fun Z => iSup_le fun hz => ?_
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  obtain ⟨U,hu,V,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,scale,LinearMap.mulLeft_apply,add_mul]
  exact Submodule.mem_sup.mpr ⟨_,ht (raw_sub _ _ _ _ hu ⟨_,⟨_,hA,rfl⟩,rfl⟩),_,
    raw_sub _ _ _ _ hv ⟨_,⟨_,hA,rfl⟩,rfl⟩,rfl⟩

theorem base : finrank F₃ (relations a c (byCols P) T u) = 6 := by
  have he := h.ignore (Set.Subset.refl s)
  rw [Set.inter_eq_self_of_subset_right h.sub] at he
  exact he.symm.trans h.counts.2.1

theorem lower :
    11 ≤ finrank F₃ ↥(relations a c (byCols P) T u ⊔ relations a c (byCols P) W u) :=
  h.eleven.trans (finrank_mono h.expand)

theorem zero : relations a c (byCols (cPart X)) W u ≤ relations a c (byCols P) T u :=
  le_trans (iSup_le fun _Z => iSup_le fun hz => raw_sub _ _ _ _ (h.vanish hz)) h.restricted

end AtTest

end

namespace AtScale

variable {M E : Space F₃ I} {x r t y : I → F₃}

theorem expand (hM : finrank F₃ M = 2) (hr : r ∈ M) (ht : t ∈ M)
    (ha : Apart F₃ r t) (he : y * r ∈ M.map (scale x)) :
    ∃ a b : F₃, y * r = a • (x * r) + b • (x * t) := by
  obtain ⟨v,hv,he'⟩ := he
  obtain ⟨a,b,rfl⟩ := ha.expand hM hr ht hv
  exact ⟨_,_,he'.symm.trans (by rw [map_add,map_smul,map_smul];rfl)⟩

theorem on_zero (hM : finrank F₃ M = 2) (hr : r ∈ M) (hr' : r ≠ 0)
    (hfull : ∀ i, ∃ t ∈ M, t i ≠ 0)
    (hx : ∀ i, x i ≠ 0) (he : y * r ∈ M.map (scale x))
    (hi : r i = 0) : ∃ a : F₃, y * r = a • (x * r) := by
  obtain ⟨t,ht,ht'⟩ := hfull i
  have ha : Apart F₃ r t := by
    refine ⟨hr',fun h => ht' ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp h
    simp [hi]
  obtain ⟨a,b,h⟩ := expand hM hr ht ha he
  have hb : b = 0 := by
    have := congrFun h i
    simp [hi,hx i,ht'] at this
    exact this
  exact ⟨a,by rw [h,hb,zero_smul,add_zero]⟩

theorem thin (hM : finrank F₃ M = 2) (hr : r ∈ M) (ht : t ∈ M)
    (ha : Apart F₃ r t) (hfull : ∀ i, ∃ t ∈ M, t i ≠ 0)
    (hx : ∀ i, x i ≠ 0)
    (hthin : ∀ i j, r i = 0 → r j = 0 → i = j) :
    ∃ v : I → F₃, ∀ y : I → F₃, y * r ∈ M.map (scale x) →
      y * t ∈ F₃ ∙ (x * t) ⊔ F₃ ∙ v := by
  by_cases hh : ∃ i, r i = 0
  · obtain ⟨i,hi⟩ := hh
    refine ⟨Pi.single i 1,fun y he => ?_⟩
    obtain ⟨a,h⟩ := on_zero hM hr ha.1 hfull hx he hi
    refine Submodule.mem_sup.mpr ⟨_,smul_mem _ a (mem_span_singleton_self _),_,
      smul_mem _ (y i * t i - a * (x i * t i)) (mem_span_singleton_self _),?_⟩
    funext j
    by_cases hj : j = i
    · simp [hj]
    have hrj : r j ≠ 0 := fun h' => hj (hthin _ _ h' hi)
    have hy : y j = a * x j := (mul_right_cancel₀ hrj) (by
      simpa [mul_assoc] using congrFun h j)
    simp [hj,hy,mul_assoc]
  push Not at hh
  refine ⟨fun i => x i * t i * t i / r i,fun y he => ?_⟩
  obtain ⟨a,b,h⟩ := expand hM hr ht ha he
  refine Submodule.mem_sup.mpr ⟨_,smul_mem _ a (mem_span_singleton_self _),_,
    smul_mem _ b (mem_span_singleton_self _),?_⟩
  funext j
  have hj : y j * r j = a * (x j * r j) + b * (x j * t j) := congrFun h j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  apply mul_right_cancel₀ (hh j)
  rw [add_mul,mul_assoc b,div_mul_cancel₀ _ (hh j),mul_right_comm (y j),hj]
  ring

end AtScale

open Hyper High FiveOuter

variable {Z₀ : M F₃} {o : I} {W : Family F₃} {d e f g : Set I}

structure AtSlice (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (o : I) (W : Family F₃) (g : Set I) : Prop
    extends AtTest a b c Z₀ i P s u T X o W, AtGroup a b c Z₀ i P s u T g

def atJoin (a c : I → M F₃) (P : Lines F₃) (T W : Family F₃) (g : Set I) : Space F₃ g :=
  relations a c (byCols P) T g ⊔ relations a c (byCols P) W g

def atGain (a c : I → M F₃) (P : Lines F₃) (T W : Family F₃) (g : Set I) : ℕ :=
  finrank F₃ (atJoin a c P T W g) - readWidth a (byCols P) g

namespace AtSlice

variable (h : AtSlice a b c Z₀ i P s u T X o W g)
include h

theorem sizes' :
    g.ncard ≤ 4 ∧ readWidth a (byCols P) g ≤ 2 ∧
    (3 ≤ g.ncard → readWidth a (byCols P) g = 2 ∧ readWidth a (byCols P) (u \ g) = 4) ∧
    (1 ≤ g.ncard → g.ncard ≤ 2 → readWidth a (byCols P) g = 1 ∧
      readWidth a (byCols P) (u \ g) = 5) := by
  have := h.zeros
  have := h.counts
  have := h.few (by omega) h.counts.1
  have := h.reads h.out
  have := h.reads (show u \ g ⊆ s from Set.sdiff_subset.trans h.sub)
  have := h.bounds
  have := Set.ncard_sdiff_add_ncard_of_subset h.small
  have := h.thirteen
  omega

theorem projected : finrank F₃ (relations a c (byCols P) T g) = readWidth a (byCols P) g :=
  h.project (Set.Subset.refl _)

theorem gain :
    atGain a c P T W g + readWidth a (byCols P) g = finrank F₃ (atJoin a c P T W g) :=
  Nat.sub_add_cancel (h.projected.ge.trans (finrank_mono (show
    relations a c (byCols P) T g ≤ atJoin a c P T W g from le_sup_left)))

theorem limit_gain : atGain a c P T W g + readWidth a (byCols P) g ≤ g.ncard := by
  rw [h.gain]
  exact (Submodule.finrank_le _).trans (by rw [finrank_pi,Set.fintypeCard_eq_ncard])

theorem choose : ∃ Z ∈ T, g ⊆ seen c Z := by
  obtain ⟨_,_,_,_,_,hh⟩ := h.covered
  exact hh

theorem layer (hz : Z ∈ T) (hg : g ⊆ seen c Z) :
    relations a c (byCols P) T g = rawWord a c (byCols P) g Z :=
  (Submodule.eq_of_le_of_finrank_eq (raw_sub _ _ _ _ hz)
    ((raw_size _ _ hg).trans h.projected.symm)).symm

theorem row_mul (hz : Z ∈ T) (hg : g ⊆ seen c Z) (hy : Y ∈ W)
    {r : g → F₃} (hr : r ∈ (byCols (cPart X)).map (words a g)) :
    words c g Y * r ∈ rawWord a c (byCols P) g Z := by
  have hl := Submodule.map_mono (f := pull h.small) h.zero
  rw [pull_relations,pull_relations,h.layer hz hg] at hl
  exact hl (raw_sub _ _ _ _ hy ⟨_,hr,rfl⟩)

theorem cover : ∀ i : g, ∃ t ∈ (byCols P).map (words a g), t i ≠ 0 := by
  intro i
  obtain ⟨A,hA,hA'⟩ := h.outer.ge (h.out i.property)
  exact ⟨_,⟨A,hA,rfl⟩,hA'⟩

theorem no_gain (hr : readWidth a (byCols P) g ≤ readWidth a (byCols (cPart X)) g) :
    atGain a c P T W g = 0 := by
  have he := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (f := words a g) h.col) hr
  have hl := Submodule.map_mono (f := pull h.small) h.zero
  rw [pull_relations,pull_relations] at hl
  have hh : relations a c (byCols P) W g ≤ relations a c (byCols P) T g := by
    refine le_trans (iSup_le fun Y => iSup_le fun hy => ?_) hl
    unfold rawWord;rw [← he];exact raw_sub _ _ _ _ hy
  rw [atGain,atJoin,sup_eq_left.mpr hh,h.projected,Nat.sub_self]

omit h in
theorem thin_word (hr : readWidth a (byCols (cPart X)) g = 1)
    (ht : (g \ active a (byCols (cPart X))).ncard ≤ 1) {r : g → F₃}
    (hr' : r ∈ (byCols (cPart X)).map (words a g)) (hn : r ≠ 0) :
    ∀ i j, r i = 0 → r j = 0 → i = j := by
  have he : F₃ ∙ r = (byCols (cPart X)).map (words a g) :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hr')
      ((finrank_span_singleton hn).trans hr.symm)
  have hh (i : g) (hi : r i = 0) : i.val ∈ g \ active a (byCols (cPart X)) := by
    refine ⟨i.property,?_⟩
    rintro ⟨A,hA,hA'⟩
    obtain ⟨z,hz⟩ := mem_span_singleton.mp (he.ge (show words a g A ∈
      (byCols (cPart X)).map (words a g) from ⟨A,hA,rfl⟩))
    apply hA'
    change words a g A i = 0;rw [← hz];simp [hi]
  intro i j hi hj
  by_contra hn
  have := (Set.one_lt_ncard (s := g \ active a (byCols (cPart X)))).mpr ⟨_,hh i hi,_,hh j hj,fun he => hn (Subtype.ext he)⟩
  omega

theorem thin_gain (hq : readWidth a (byCols P) g = 2)
    (hr : readWidth a (byCols (cPart X)) g = 1)
    (ht : (g \ active a (byCols (cPart X))).ncard ≤ 1) :
    atGain a c P T W g ≤ 1 := by
  obtain ⟨Z,hz,hg⟩ := h.choose
  let Q := (byCols P).map (words a g)
  obtain ⟨r,hr',hn⟩ := nonzero_of_dim hr.ge
  have hrQ : r ∈ Q := Submodule.map_mono h.col hr'
  obtain ⟨t,htQ,ha⟩ := pair_inside hq.ge hrQ hn
  obtain ⟨v,hv⟩ := AtScale.thin hq hrQ htQ ha h.cover
    (x := words c g Z) (fun i => hg i.property) (thin_word hr ht hr' hn)
  let L := relations a c (byCols P) T g
  have hl : atJoin a c P T W g ≤ L ⊔ F₃ ∙ v := by
    refine sup_le le_sup_left (iSup_le fun Y => iSup_le fun hy => ?_)
    rintro _ ⟨_,hA,rfl⟩
    obtain ⟨d,e,he⟩ := ha.expand hq hrQ htQ hA
    rw [he,map_add,map_smul,map_smul]
    refine add_mem (smul_mem _ _ (Submodule.mem_sup_left ?_)) (smul_mem _ _ ?_)
    · exact (h.layer hz hg).ge (h.row_mul hz hg hy hr')
    exact (sup_le_sup_right ((span_singleton_le_iff_mem _ _).mpr
      (show words c g Z * t ∈ L from (h.layer hz hg).ge ⟨_,htQ,rfl⟩)) _) (hv _ (h.row_mul hz hg hy hr'))
  have hh := (finrank_mono hl).trans (dim_join _ _)
  have hv : finrank F₃ (F₃ ∙ v) ≤ 1 := by
    by_cases h₀ : v = 0
    · rw [Submodule.span_singleton_eq_bot.mpr h₀,finrank_bot];omega
    exact (finrank_span_singleton h₀).le
  have : finrank F₃ L = 2 := h.projected.trans hq
  have := h.gain;omega

theorem limit_add (hh : 3 ≤ g.ncard) :
    let n := atGain a c P T W g
    let r := readWidth a (byCols (cPart X)) g
    let z := (g \ active a (byCols (cPart X))).ncard
    n ≤ 2 ∧ (r = 0 → z ≥ 3) ∧ (r ≥ 2 → n = 0) ∧ (n ≥ 2 → 2 ≤ z) := by
  obtain ⟨hl,_,h₂,_⟩ := h.sizes'
  have hq := (h₂ hh).1
  have hh' := h.limit_gain
  have hz : readWidth a (byCols (cPart X)) g = 0 →
      3 ≤ (g \ active a (byCols (cPart X))).ncard := by
    intro he
    rw [Set.Subset.antisymm (show g \ active a (byCols (cPart X)) ⊆ g from Set.sdiff_subset) (
      fun _ hi => ⟨hi,(read_zero _ _ _).mp he hi⟩)]
    exact hh
  have hv := h.no_gain
  have ht := h.thin_gain hq
  dsimp only
  refine ⟨by omega,hz,fun h' => hv (by omega),fun h' => ?_⟩
  by_contra! hsmall
  have hh : readWidth a (byCols (cPart X)) g < 2 := by
    by_contra! hlarge;have := hv (by omega);omega
  have := ht (by omega) (by omega)
  omega

theorem limit_last (hh : 1 ≤ g.ncard) (hl : g.ncard ≤ 2) :
    let n := atGain a c P T W g
    let r := readWidth a (byCols (cPart X)) g
    let z := (g \ active a (byCols (cPart X))).ncard
    n ≤ 1 ∧ (1 ≤ n → r = 0 ∧ 2 ≤ z) ∧ r ≤ 1 := by
  have hq := (h.sizes'.2.2.2 hh hl).1
  have := h.limit_gain
  have h₁ : readWidth a (byCols (cPart X)) g ≤ readWidth a (byCols P) g :=
    finrank_mono (Submodule.map_mono h.col)
  dsimp only
  refine ⟨by omega,fun h' => ?_,by omega⟩
  have hr : readWidth a (byCols (cPart X)) g = 0 := by
    by_contra! hlarge
    have := h.no_gain (by omega);omega
  rw [Set.Subset.antisymm (show g \ active a (byCols (cPart X)) ⊆ g from Set.sdiff_subset) (
    fun _ hi => ⟨hi,(read_zero _ _ _).mp hr hi⟩)]
  omega

end AtSlice

namespace Quads

theorem total (h : Quads u d e f g) :
    d.ncard + e.ncard + f.ncard + g.ncard = u.ncard := by
  rw [← h.cover,Set.ncard_union_eq (Disjoint.union_left (Disjoint.union_left h.sw h.tw) h.vw),
    Set.ncard_union_eq (Disjoint.union_left h.sv h.tv),Set.ncard_union_eq h.st]

theorem minus (h : Quads u d e f g) (v : Set I) :
    (d \ v).ncard + (e \ v).ncard + (f \ v).ncard + (g \ v).ncard = (u \ v).ncard := by
  have hh {s t : Set I} (hd : Disjoint s t) : Disjoint (s \ v) (t \ v) :=
    hd.mono Set.sdiff_subset Set.sdiff_subset
  exact total ⟨by have := h.cover;grind,hh h.st,hh h.sv,hh h.sw,hh h.tv,hh h.tw,hh h.vw⟩

omit [Fintype I] in
theorem perm (h : Quads u d e f g) :
    Quads u e f g d ∧ Quads u d f g e ∧ Quads u d e g f :=
  ⟨⟨by have := h.cover;grind,h.tv,h.tw,h.st.symm,h.vw,h.sv.symm,h.sw.symm⟩,
   ⟨by have := h.cover;grind,h.sv,h.sw,h.st,h.vw,h.tv.symm,h.tw.symm⟩,
   ⟨by have := h.cover;grind,h.st,h.sw,h.sv,h.tw,h.tv,h.vw.symm⟩⟩

end Quads

structure AtParts (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (o : I) (W : Family F₃) (d e f g : Set I) : Prop
    extends AtTest a b c Z₀ i P s u T X o W where
  cover : Quads u d e f g
  first : AtSlice a b c Z₀ i P s u T X o W d
  second : AtSlice a b c Z₀ i P s u T X o W e
  third : AtSlice a b c Z₀ i P s u T X o W f
  last : AtSlice a b c Z₀ i P s u T X o W g
  sizes : 3 ≤ d.ncard ∧ 3 ≤ e.ncard ∧ 3 ≤ f.ncard ∧ 1 ≤ g.ncard ∧ g.ncard ≤ 2

theorem AtTest.parts (h : AtTest a b c Z₀ i P s u T X o W) :
    ∃ d e f g, AtParts a b c Z₀ i P s u T X o W d e f g := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have hh {v w : Set I} (hv : AtGroup a b c Z₀ i P s u T v)
      (hw : AtGroup a b c Z₀ i P s u T w) (hd : Disjoint v w) : ¬ (v.ncard = 3 ∧ w.ncard = 3) :=
    fun ht => hv.six_unique hw hd h.zeros h.mem h.five h.subset ht.1 ht.2
  have hd' : AtSlice a b c Z₀ i P s u T X o W d := { h, hd with }
  have he' : AtSlice a b c Z₀ i P s u T X o W e := { h, he with }
  have hf' : AtSlice a b c Z₀ i P s u T X o W f := { h, hf with }
  have hg' : AtSlice a b c Z₀ i P s u T X o W g := { h, hg with }
  have := hh hd he hq.st;have := hh hd hf hq.sv;have := hh hd hg hq.sw
  have := hh he hf hq.tv;have := hh he hg hq.tw;have := hh hf hg hq.vw
  have := hd'.sizes'.1;have := he'.sizes'.1;have := hf'.sizes'.1;have := hg'.sizes'.1
  have := hq.total;have := h.thirteen
  by_cases H : d.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.1,he',hf',hg',hd',by omega⟩
  by_cases H' : e.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.2.1,hd',hf',hg',he',by omega⟩
  by_cases H'' : f.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.2.2,hd',he',hg',hf',by omega⟩
  exact ⟨_,_,_,_,h,hq,hd',he',hf',hg',by omega⟩

end

end Lemmata.MatmulRank23.Ternary
