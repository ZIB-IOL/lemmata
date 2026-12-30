module

public import Lemmata.MatmulRank23.Ternary.RankTwoDirection2
public import Lemmata.MatmulRank23.Ternary.SevenComplements1

/-!
# The quotient by a direction of rank two (1 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

theorem Uniform.shaped_five (hu : Uniform I 5) (H : AtCaps I) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hz : Z.rank = 1) (hw : wt c Z = 5) :
    ∃ X : M F₃, X.rank = 1 ∧ wt c X = 5 ∧
      Hyper.Shape (normal (rPart X)) (perp (hull a (seen c X))) := by
  by_contra! hsmall
  let h : FyPool a b c := ⟨H,hu,hf,hn,hsmall⟩
  exact h.impossible (show seen c Z ∈ h.vertices from ⟨hw,Z,hz,rfl⟩)

theorem Uniform.shaped_frame (hu : Uniform I 5) (H : AtCaps I) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hz : Z.rank = 1) (hw : wt c Z = 5) :
    ∃ s P S T u, FiveFrame a b c s P S T u ∧ Hyper.Shape P S := by
  obtain ⟨X,hx,h5,hshape⟩ := hu.shaped_five H hf hn hz hw
  obtain ⟨T,u,h⟩ := (hu.five_outer H hf hn hx h5).frame
  exact ⟨_,_,_,T,u,h,hshape⟩

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

structure FyZone (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) : Prop extends FiveFrame a b c s P S T u where
  shape : Shape P S

theorem FiveSlice.zone (h : FiveSlice a b c s P S T u g w) : FyZone a b c s P S T u :=
  ⟨h.toFiveFrame,h.shape⟩

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem slice (Z) (hz : Z ∈ T) (hz' : Z ≠ 0) :
    FiveSlice a b c s P S T u (u \ seen (maskList c s) Z)
      ((u \ seen (maskList c s) Z) ∪ (s \ u)) := by
  refine ⟨h.toFiveFrame,h.shape,Z,hz,hz',rfl,?_⟩
  have := h.sub
  have := (seen_active _ hz).trans h.total.le
  grind

theorem four :
    ∃ d e f g : Set I, Quads u d e f g ∧
      FiveSlice a b c s P S T u d (d ∪ (s \ u)) ∧ FiveSlice a b c s P S T u e (e ∪ (s \ u)) ∧
      FiveSlice a b c s P S T u f (f ∪ (s \ u)) ∧ FiveSlice a b c s P S T u g (g ∪ (s \ u)) :=
  quad_groups h.two h.total (fun d => FiveSlice a b c s P S T u d (d ∪ (s \ u))) h.slice

theorem support (hw : active a J ⊆ t) (hl : J ≤ S) :
    (1 ≤ finrank F₃ J → 5 ≤ t.ncard) ∧ (2 ≤ finrank F₃ J → 9 ≤ t.ncard) ∧
    (3 ≤ finrank F₃ J → 12 ≤ t.ncard) ∧ (4 ≤ finrank F₃ J → 15 ≤ t.ncard) ∧
    (5 ≤ finrank F₃ J → 17 ≤ t.ncard) := by
  refine ⟨fun hd => ?_,fun hd => ?_,fun hd => h.caps.any_twelve h.formula h.min h.count hd hw,
    (h.caps.block h.formula h.plane (hl.trans h.block) hw).2⟩
  · obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hd
    exact (h.min.any_five h.formula hx0).1.trans (Set.ncard_mono ((seen_active _ hx).trans hw))
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd
  exact h.caps.heavy_nine h.formula h.count hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans hw)
    (fun _ _ h0 => (h.min.any_five h.formula h0).1)

theorem limits (ht : t ⊆ s) :
    (1 ≤ t.ncard → 1 ≤ readWidth a S t) ∧
    (3 ≤ t.ncard → 2 ≤ readWidth a S t) ∧
    (6 ≤ t.ncard → 3 ≤ readWidth a S t) ∧
    (9 ≤ t.ncard → 4 ≤ readWidth a S t) ∧
    (13 ≤ t.ncard → 5 ≤ readWidth a S t) := by
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans h.dim
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.support (h.on_subset t) inf_le_left
  have := h.size;omega

theorem silent : hull c (s \ u) ≤ byCols P := by
    obtain ⟨Z,hz,hz',he⟩ := h.point
    have hh : T ⊔ F₃ ∙ Z = perp (byCols P) := by
      refine Submodule.eq_of_le_of_finrank_le
        (sup_le h.pencil ((span_singleton_le_iff_mem _ _).mpr hz)) ?_
      have hn : Z ∉ T := by
        intro hn
        have := h.lower Z hn hz'
        rw [wt,mask_seen,he,Set.inter_compl_self,Set.ncard_empty] at this
        omega
      rw [dim_extend hn,h.two,perp_cols,rows_dim,normal_line h.plane]
    rw [← perp_perp (byCols P),← hh]
    refine hull_le.mpr fun i hi => inactive.mp ?_
    intro h'
    have h₀ := active_join c T (F₃ ∙ Z) h'
    rw [active_line,he] at h₀
    obtain ⟨X,hx,hX⟩ := h₀.resolve_right (fun hs => hs hi.1)
    exact hi.2 (h.total.le (seen_active _ hx (by rw [mask_seen];exact ⟨hi.1,hX⟩)))

theorem six : (s \ u).ncard ≤ 6 :=
  by have := Set.ncard_sdiff_add_ncard_of_subset h.sub;have := h.many;have := h.size;omega

theorem g_rank : 4 ≤ readWidth a S u := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub;have := h.size
  exact (h.limits h.sub).2.2.2.1 (by have := h.six;omega)

end FyZone

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem private_support : active a (omitOn a S (s \ w)) ⊆ w := by
  have := h.on_subset (s \ w)
  rwa [Set.sdiff_sdiff_cancel_left h.sub_w] at this

theorem private_sum : readWidth a S (s \ w) + finrank F₃ (omitOn a S (s \ w)) = 5 :=
  (read_sum _ _ _).trans h.dim

theorem length : w.ncard = g.ncard + (s \ u).ncard := by
  rw [h.decompose, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h' h'' => h''.2 (h.sub_g h'))]

theorem outer_pencil :
    ∃ U : Family F₃, U ≤ byRows (normal P) ∧ finrank F₃ U = 2 ∧
      active c U = sᶜ ∪ (s \ w) ∧ ∃ X ∈ U, X ≠ 0 ∧ seen c X = sᶜ := by
  obtain ⟨Z,hz,hz',he,_⟩ := h.outer
  obtain ⟨X,hx,hx',hi⟩ := h.point
  have ha : Apart F₃ X Z := by
    refine ⟨hx',fun h' => ?_⟩
    have hs : seen c Z ⊆ sᶜ := (seen_active c h').trans ((active_line c X).trans hi).le
    have := h.lower Z hz hz'
    rw [wt,mask_seen,show s ∩ seen c Z = ∅ by grind,Set.ncard_empty] at this
    omega
  rw [← perp_cols]
  refine ⟨_,sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr (h.pencil hz)),ha.dim,?_,
    X,mem_sup_left (mem_span_singleton_self X),hx',hi⟩
  rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self X))
    (mem_sup_right (mem_span_singleton_self Z)),hi,← he,mask_seen]
  grind

theorem outside : 5 ≤ (s \ w).ncard ∧ 2 ≤ readWidth a S (s \ w) ∧
    width b (s \ w) + readWidth a S (s \ w) ≤ (s \ w).ncard ∧
    3 ≤ width b (s \ w) := by
  obtain ⟨U,hu,hd,h₀,_⟩ := h.outer_pencil
  have hh := h.caps.pencil' h.formula.cycle.cycle (normal_line h.plane) hu hd.ge h₀.le
  have := Set.ncard_union_le sᶜ (s \ w)
  have := h.inside
  obtain ⟨Z,hz,_,he,_⟩ := h.outer
  rw [mask_seen] at he
  exact ⟨by omega,(h.zone.limits (show s \ w ⊆ s from Set.sdiff_subset)).2.1 (by omega),
    h.on_word (h.pencil hz) he,h.row_dimensions.2 (by omega)⟩

theorem sizes :
    let p := finrank F₃ (omitOn a S (s \ w))
    p ≤ 3 ∧ w.ncard ≤ 12 ∧ w.ncard ≤ 9 + p ∧ (2 ≤ p → 9 ≤ w.ncard) ∧
      (p = 3 → w.ncard = 12) := by
  have := h.private_sum;have := h.outside
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub_w;have := h.size
  have := h.zone.support h.private_support inf_le_left
  dsimp;omega

theorem others :
    ∃ d e f, Quads u g d e f ∧ FiveSlice a b c s P S T u d (d ∪ (s \ u)) ∧
      FiveSlice a b c s P S T u e (e ∪ (s \ u)) ∧ FiveSlice a b c s P S T u f (f ∪ (s \ u)) := by
  obtain ⟨Z,hz,hn,hg,_⟩ := h.witness
  exact quad_from h.two h.total hz hn hg
    (fun d => FiveSlice a b c s P S T u d (d ∪ (s \ u))) h.zone.slice

theorem d_bound :
    readWidth a S g + 5 ≤ finrank F₃ (relations a c S T s) + finrank F₃ (omitOn a S (s \ w)) := by
  have := h.private_sum;have := h.margin;omega

theorem lift (ht : t ⊆ g) :
    t.ncard + finrank F₃ (relations a c S T s) ≤ finrank F₃ (focus b s t) +
      readWidth a S t + 8 := by
  obtain ⟨Z,hz,hz0,he,_⟩ := h.witness
  have := h.toFiveOuter.lower h.pencil (ht.trans (h.sub_g.trans h.sub))
  rwa [(h.word_rank hz hz0 (ht.trans he.le)).1] at this

theorem rank_low :
    readWidth a S u ≤ readWidth a S g + readWidth a S (s \ w) := by
  obtain ⟨_,_,_,_,he⟩ := h.outer
  have hh := read_union a S (u \ g) g
  rw [Set.sdiff_union_of_subset h.sub_g,add_comm,← he] at hh
  exact hh

theorem at_four (hk : finrank F₃ (relations a c S T s) ≤ 4) :
    g.ncard = 0 ∨ g.ncard + (s \ u).ncard = 12 := by
  have := h.d_bound;have := h.sizes;have := h.length;have := h.zone.six
  have := h.zone.limits (h.sub_g.trans h.sub)
  omega

end FiveSlice

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem product :
    5 ≤ finrank F₃ (relations a c S T s) ∧ finrank F₃ (relations a c S T s) ≤ 8 := by
  refine ⟨?_,h.order h.pencil⟩
  by_contra! hsmall
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have := hd.at_four (by omega);have := he.at_four (by omega)
  have := hf.at_four (by omega);have := hg.at_four (by omega)
  have := hq.size;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.size;have := h.six;omega

theorem silent_focus : finrank F₃ (focus b s (s \ u)) ≤ 2 := by
  by_contra! hsmall
  have := h.caps.any_twelve h.formula.cycle h.min h.count hsmall
    (focus_scope b s (s \ u))
  have := Set.ncard_union_le sᶜ (s \ u);have := h.inside;have := h.six;omega

theorem silent_cost :
    (s \ u).ncard + finrank F₃ (relations a c S T s) ≤ finrank F₃ (focus b s (s \ u)) + 8 ∧
    (s \ u).ncard + finrank F₃ (relations a c S T s) ≤ 10 := by
  obtain ⟨d,_,_,_,_,hd,_⟩ := h.four
  have he := hd.silent_bound (.refl _)
  exact ⟨he,by have := h.silent_focus;omega⟩

theorem r_four (hr : readWidth a S u ≤ 4) :
    readWidth a S u = 4 ∧ finrank F₃ (relations a c S T s) = 5 ∧
    (s \ u).ncard = 5 ∧ u.ncard = 12 ∧ finrank F₃ (focus b s (s \ u)) = 2 := by
  have := h.g_rank;have := h.product;have := h.silent_cost
  have := h.limits h.sub;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.size;have := h.silent_focus;omega

end FyZone

end

theorem fy_row_dim (hp : finrank F₃ L = 1) (hs : S ≤ byRows L) :
    finrank F₃ S ≤ finrank F₃ (leftDirs S) := by
  have hh := column_ruling_dim hp
    (show turn S ≤ byCols L by rw [← turn_rows];exact flip_subset hs)
  rw [turn_dim] at hh
  exact hh.trans (finrank_mono (right_min.mpr (by rw [← turn_cols];exact flip_subset (left_min.mp le_rfl))))

structure FyLowRank (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) : Prop extends FyZone a b c s P S T u where
  low : readWidth a S u ≤ 4

namespace FyLowRank

variable (h : FyLowRank a b c s P S T u)
include h

theorem numbers :
    readWidth a S u = 4 ∧ finrank F₃ (relations a c S T s) = 5 ∧
    (s \ u).ncard = 5 ∧ u.ncard = 12 ∧ finrank F₃ (focus b s (s \ u)) = 2 := h.r_four h.low

theorem private_one :
    ∃ X ∈ S, X.rank = 1 ∧ seen a X = s \ u ∧ width c (s \ u) = 4 := by
  have := read_sum a S u;have := h.dim;have := h.low
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := omitOn a S u) (by unfold omitOn;omega)
  have ht := (seen_active a hx).trans (h.on_subset u)
  have hs : seen a X = s \ u := Set.eq_of_subset_of_ncard_le ht
    (h.numbers.2.2.1.le.trans (h.min.any_five h.formula hx0).1)
  have hw : wt a X = 5 := by rw [wt,hs,h.numbers.2.2.1]
  have hr := (h.min.any_five h.formula hx0).2 hw.le
  exact ⟨X,hx.1,hr,hs,hs ▸ (h.formula.five_width h.count hr hw).2⟩

theorem right :
    finrank F₃ (rightDirs (focus b s (s \ u))) = 1 := by
  obtain ⟨X,hx,hr,hs,hw⟩ := h.private_one
  have hh := h.dyad_rows h.shape hx hr hs.le
  have hh' : finrank F₃ (hull c (s \ u) ⊓ byCols P : Family F₃) ≤ 4 :=
    (finrank_mono inf_le_left).trans hw.le
  have hu := finrank_mono (right_min.mp (le_refl (rightDirs (focus b s (s \ u)))))
  rw [rows_dim] at hu
  have hh'' := hh.trans hh'
  change 3 + finrank F₃ (rightDirs (focus b s (s \ u)) : Lines F₃) ≤ 4 at hh''
  change finrank F₃ (focus b s (s \ u)) ≤ 3 * finrank F₃ (rightDirs (focus b s (s \ u)) : Lines F₃) at hu
  have := h.numbers.2.2.2.2;omega

theorem bottom :
    let J := omitOn a S (s \ u)
    finrank F₃ J = 2 ∧ finrank F₃ (rightDirs J) = 1 ∧ active a J ⊆ u := by
  let J := omitOn a S (s \ u)
  let F := s \ u
  let U := focus b s F
  have hu : finrank F₃ U = 2 := h.numbers.2.2.2.2
  have hh : turn U ≤ byCols (rightDirs U) := by
    rw [← turn_rows];exact flip_subset (right_min.mp le_rfl)
  have he := h.caps.pencil h.formula.cycle.flip h.right hh (by rw [turn_dim];exact hu.ge) rfl
  rw [flip_active,flip_width,flip_width] at he
  have hd : (sᶜ ∪ F).ncard = 10 := by
    rw [Set.ncard_union_eq (show Disjoint sᶜ F from Set.disjoint_left.mpr fun _ h h' => h h'.1),h.inside]
    have := h.numbers.2.2.1;unfold F;omega
  have hv : active b U = sᶜ ∪ F := Set.eq_of_subset_of_ncard_le
    (focus_scope _ _ _) (hd.le.trans he.1)
  have ha := (he.2.1 (hv ▸ hd : (active b U).ncard = 10)).2
  rw [hv,← read_width_union,← h.first.2.1,h.first.1] at ha
  have h₂ : finrank F₃ J = 2 := by
    have := read_sum a S F;have := h.dim
    change finrank F₃ (S ⊓ perp (hull a F) : Family F₃) = 2;omega
  refine ⟨h₂,?_,by
    have := h.on_subset (s \ u)
    rwa [Set.sdiff_sdiff_cancel_left h.sub] at this⟩
  have hh : leftDirs U ≤ normal (rightDirs J) := left_min.mpr (h.focus_cols _)
  have hl := fy_row_dim h.right (right_min.mp (le_refl (rightDirs U)))
  have h₃ := hl.trans (finrank_mono hh)
  change finrank F₃ U ≤ finrank F₃ (normal (rightDirs J) : Lines F₃) at h₃
  have h₄ := normal_dim (rightDirs J)
  change finrank F₃ (rightDirs J : Lines F₃) + finrank F₃ (normal (rightDirs J) : Lines F₃) = 3 at h₄
  have hz := finrank_mono (right_min.mp (le_refl (rightDirs J)))
  rw [rows_dim] at hz
  change finrank F₃ J ≤ 3 * finrank F₃ (rightDirs J : Lines F₃) at hz
  change finrank F₃ (rightDirs J : Lines F₃) = 1;omega

end FyLowRank

structure FyView (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) (L : Lines F₃) (J : Family F₃) : Prop
    extends FyZone a b c s P S T u where
  line : finrank F₃ L = 1
  ruling : J ≤ byRows L
  small : J ≤ S
  planeJ : finrank F₃ J = 2
  visible : active a J ⊆ u
  charge : (s \ u).ncard + finrank F₃ (relations a c S T s) = finrank F₃ (focus b s (s \ u)) + 8

theorem FyLowRank.view (h : FyLowRank a b c s P S T u) :
    ∃ L J, FyView a b c s P S T u L J := by
  obtain ⟨hd,hl,hv⟩ := h.bottom
  refine ⟨_,_,h.toFyZone,hl,right_min.mp le_rfl,inf_le_left,hd,hv,?_⟩
  have := h.numbers;omega

namespace FyView

variable (h : FyView a b c s P S T u L J)
include h

theorem left : leftDirs J = P :=
  Submodule.eq_of_le_of_finrank_le (left_min.mpr (h.small.trans h.block))
    (h.plane.le.trans (h.planeJ.ge.trans (fy_row_dim h.line h.ruling)))

theorem true_part : byCols P ≤ hull c (active a J) := by
  rw [← h.left];exact (h.formula.computes (.refl _)).left_dirs

theorem long : 10 ≤ (active a J).ncard ∧
    ((active a J).ncard = 10 → width c (active a J) = 7) := by
  have he := h.caps.pencil h.formula.flip h.line (flip_subset h.ruling)
    (by rw [turn_dim,h.planeJ]) rfl
  rw [flip_active,flip_width,flip_width] at he
  exact ⟨he.1,fun hn => (he.2.1 hn).2⟩

theorem eleven (hz : 3 ≤ (s \ u).ncard) : 11 ≤ (active a J).ncard := by
  by_contra! hsmall
  have hp := h.long.1
  have hc := h.long.2 (by omega)
  have he : readWidth c (perp (byCols P)) (active a J) + 3 * finrank F₃ P =
      width c (active a J) := exteriorTests_dim h.true_part
  have := read_subspace c (active a J) h.pencil
  have := read_sum c T (active a J)
  rw [h.plane,hc] at he
  obtain ⟨Z,hz,hz'⟩ := nonzero_of_dim (A := T ⊓ perp (hull c (active a J))) (by have := h.two;omega)
  let g := u \ seen (maskList c s) Z
  let w := s \ seen (maskList c s) Z
  have hl : FiveSlice a b c s P S T u g w := ⟨h.toFiveFrame,h.shape,Z,hz.1,hz',rfl,rfl⟩
  have hh : active a J ⊆ g := fun i hi => ⟨h.visible hi,fun hn => by
    rw [mask_seen] at hn;exact hn.2 (mem_perp_hull.mp hz.2 i hi)⟩
  have := Set.ncard_mono hh;have := hl.length;have := hl.sizes;omega

end FyView

theorem fy_zero_cols (he : X * Y = 0) : Y ∈ byCols (normal (rPart X)) := by
  refine mem_cols.mpr fun j => normal_mem.mpr fun p hp => ?_
  have h₀ : X *ᵥ (Yᵀ j) = 0 := funext fun k => congrArg (fun M => M k j) he
  rw [dotProduct_comm]
  exact normal_mem.mp (rPart_le.mpr (rows_of_kill h₀) hp) _ (mem_span_singleton_self _)

omit [Fintype I] in
theorem fy_sufficient (hj : J ≤ S) (hr : readWidth a S t ≤ readWidth a J t) :
    S ≤ J ⊔ omitOn a S t := by
  intro X hx
  have he := Submodule.eq_of_le_of_finrank_le
    (map_mono hj : J.map (words a t) ≤ S.map (words a t)) hr
  obtain ⟨U,hu,hU⟩ := he.ge (show words a t X ∈ S.map (words a t) from ⟨_,hx,rfl⟩)
  refine mem_sup.mpr ⟨U,hu,X-U,⟨sub_mem hx (hj hu),mem_perp_hull.mpr ?_⟩,by abel⟩
  intro i hi
  rw [Matrix.mul_sub,trace_sub,sub_eq_zero];exact (congrFun hU ⟨i,hi⟩).symm

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem shrink (hj : J ≤ S) (hr : readWidth a S t ≤ readWidth a J t)
    (hu : active a J ⊆ u) (hy : Y ∈ focus b s (t ∪ (s \ u)))
    (hz : ∀ X ∈ J, X * Y = 0) : Y ∈ focus b s (s \ u) := by
  let f i := if i ∈ t then trace (b i * Y) else 0
  have hh : Panel.Rel a c s S f := by
    intro X hx D
    obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp (fy_sufficient hj hr hx)
    have he := h.computes (hj hU) Y D
    rw [hz U hU,zero_mul,trace_zero] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hit : i ∈ t
    · simp only [f,ite_eq_left hit,Matrix.mul_add,trace_add,mem_perp_hull.mp hV.2 _ hit,add_zero]
      ring
    simp only [f,ite_eq_right hit,mul_zero]
    by_cases hn : i ∈ u
    · rw [mem_perp_hull.mp hy _ ⟨Set.mem_toFinset.mp hi,fun h => h.elim hit (fun hu => hu.2 hn)⟩,
        mul_zero,zero_mul]
    rw [show trace (a i * U) = 0 from by_contra fun he => hn (hu ⟨_,hU,he⟩),zero_mul,zero_mul]
  apply mem_perp_hull.mpr
  intro i hi
  by_cases hit : i ∈ t
  · simpa only [f,ite_eq_left hit] using h.shape_injective h.shape hh hi.1
  exact mem_perp_hull.mp hy _ ⟨hi.1,fun h => h.elim hit hi.2⟩

end FyZone

namespace FyView

variable (h : FyView a b c s P S T u L J)
include h

theorem rank (hx : X ∈ J) (hx0 : X ≠ 0) : X.rank = 1 :=
  pure_rows h.line h.ruling X hx hx0

theorem price (ht : t ⊆ u) (hr : readWidth a S t ≤ readWidth a J t)
    (hx : X ∈ J) (hx0 : X ≠ 0) :
    t.ncard ≤ finrank F₃ (relations a c S T t) +
      finrank F₃ (hull c (t ∩ seen a X) ⊓ byCols (cPart X) : Family F₃) := by
  let V := focus b s (t ∪ (s \ u))
  let p := LinearMap.mulLeft F₃ X
  have hh : V.map p ≤ hull c (t ∩ seen a X) ⊓ byCols (cPart X) := by
    rintro _ ⟨Y,hy,rfl⟩
    refine ⟨Panel.supported_output h.formula ?_,cols_sends (show F₃ ∙ X ≤ byCols (cPart X) from
      (span_singleton_le_iff_mem _ _).mpr (columns _)) (mem_span_singleton_self _) Y⟩
    intro i hi
    have hu := h.visible (seen_active a hx hi.1)
    exact ⟨by_contra (fun hn => hi.2 (mem_perp_hull.mp hy _
      ⟨h.sub hu,fun ht => ht.elim hn (fun h => h.2 hu)⟩)),hi.1⟩
  have hk : V ⊓ p.ker ≤ focus b s (s \ u) := by
    rintro Y ⟨hy,hy'⟩
    refine h.shrink h.small hr h.visible hy (fun W hw => ?_)
    have hl := fy_zero_cols (X := X) (Y := Y) hy'
    rw [Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (h.ruling hx))
      ((rPart_dim _).trans ((h.rank hx hx0).trans h.line.symm))] at hl
    have hw' : W ∈ byRows (normal (normal L)) := by rw [normal_normal];exact h.ruling hw
    exact normal_product hl hw'
  have hu := h.toFiveOuter.lower h.pencil (Set.union_subset (ht.trans h.sub)
    (show s \ u ⊆ s from Set.sdiff_subset))
  rw [h.product_drop t,Set.ncard_union_eq (show Disjoint t (s \ u) from
    Set.disjoint_left.mpr fun _ hi hj => hj.2 (ht hi))] at hu
  have := h.charge
  have hd := (Nat.add_le_add (finrank_mono hh) (finrank_mono hk))
  rw [dim_map] at hd
  unfold V at hd;omega

theorem price_on (hl : FiveSlice a b c s P S T u g w) (ht : t ⊆ g)
    (hr : readWidth a S t ≤ readWidth a J t) (hx : X ∈ J) (hx0 : X ≠ 0) :
    t.ncard ≤ readWidth a S t +
      finrank F₃ (hull c (t ∩ seen a X) ⊓ byCols (cPart X) : Family F₃) := by
  obtain ⟨Z,hz,hz',hg,_⟩ := hl.witness
  rw [← (h.word_rank hz hz' (ht.trans hg.le)).1]
  exact h.price (ht.trans hl.sub_g) hr hx hx0

end FyView

omit [Fintype I] in
theorem fy_read_restrict (hj : J ≤ S) (hr : readWidth a S t ≤ readWidth a J t)
    (hd : d ⊆ t) : readWidth a S d = readWidth a J d := by
  refine le_antisymm (finrank_mono ?_) (read_subspace _ _ hj)
  rintro _ ⟨X,hx,rfl⟩
  obtain ⟨U,hu,V,hv,rfl⟩ := mem_sup.mp (fy_sufficient hj hr hx)
  refine ⟨U,hu,funext fun i => ?_⟩
  change trace (a i.val * U) = trace (a i.val * (U+V))
  rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hv.2 _ (hd i.property),add_zero]

omit [Fintype I] in
theorem fy_read_lost (hx : X ∈ S) (hd : d ⊆ t \ seen a X)
    (hi : (t ∩ seen a X).Nonempty) : readWidth a S d < readWidth a S t := by
  obtain ⟨i,hi,hx'⟩ := hi
  have hh : omitOn a S t < omitOn a S d := by
    refine lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ (hd.trans Set.sdiff_subset))))
      (fun h => ?_)
    have hv : X ∈ omitOn a S d :=
      ⟨hx,mem_perp_hull.mpr fun _ hj => not_not.mp (hd hj).2⟩
    exact hx' (mem_perp_hull.mp (h hv).2 _ hi)
  have := finrank_lt_finrank_of_lt hh;have := read_sum a S t;have := read_sum a S d
  unfold omitOn at *;omega

omit [Fintype I] in
theorem fy_read_pair (ht : t ⊆ active a S) (hr : readWidth a S t = 2) :
    ∃ J : Family F₃, J ≤ S ∧ finrank F₃ J = 2 ∧ t ⊆ active a J ∧ readWidth a J t = 2 := by
  let U := omitOn a S t
  obtain ⟨W,hw⟩ := Submodule.exists_isCompl U
  let J := S ⊓ W
  have hh : S ≤ U ⊔ J := by
    intro X hx
    obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp (show X ∈ U ⊔ W by rw [hw.sup_eq_top];trivial)
    exact add_mem_sup hy ⟨by simpa using sub_mem hx hy.1,hz⟩
  have hj : J ≤ S := inf_le_left
  have hz : U ⊓ J = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left _ inf_le_right).trans hw.inf_eq_bot.le)
  have hd := finrank_mono hh
  have h₀ := finrank_sup_add_finrank_inf_eq U J
  rw [hz,finrank_bot] at h₀
  have hv := finrank_mono (sup_le (show U ≤ S from inf_le_left) hj)
  have he : 2 + finrank F₃ U = finrank F₃ S := hr ▸ read_sum a S t
  have hm : finrank F₃ J = 2 := by omega
  refine ⟨J,hj,hm,fun i hi => ?_,?_⟩
  · obtain ⟨X,hx,hx'⟩ := ht hi
    obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp (hh hx)
    refine ⟨Z,hz,fun hn => hx' ?_⟩
    rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hy.2 _ hi,zero_add];exact hn
  have hk : J ⊓ perp (hull a t) = ⊥ := eq_bot_iff.mpr
    ((le_inf (le_inf (inf_le_left.trans hj) inf_le_right) inf_le_left).trans hz.le)
  have := read_sum a J t
  rwa [hk,finrank_bot,add_zero,hm] at this

theorem fy_ternary (ht : t ⊆ active a S) (hr : readWidth a S t ≤ 2)
    (hsmall : ∀ d ⊆ t, readWidth a S d ≤ 1 → d.ncard ≤ 1) : t.ncard ≤ 4 := by
  by_cases hn : readWidth a S t ≤ 1
  · exact (hsmall _ (.refl _) hn).trans (by decide)
  obtain ⟨J,hj,hd,hu,he⟩ := fy_read_pair ht (show readWidth a S t = 2 by omega)
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  have hq := (quad a X Y (hxy.seen_union hd hx hy a)).restrict t
  have hv (Z) (hz : Z ∈ J) (hz0 : Z ≠ 0) : ((active a J \ seen a Z) ∩ t).ncard ≤ 1 := by
    have hh := read_sum a J t
    rw [he,hd] at hh
    have hm : (t ∩ seen a Z).Nonempty := by
      by_contra hn
      have h₀ : Z ∈ omitOn a J t := ⟨hz,mem_perp_hull.mpr fun _ hi => by_contra
        fun hx' => hn ⟨_,hi,hx'⟩⟩
      have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr h₀)
      rw [finrank_span_singleton hz0] at this
      unfold omitOn at *;omega
    exact hsmall _ Set.inter_subset_right (Nat.le_of_lt_succ ((fy_read_lost (d := (active a J \ seen a Z) ∩ t) (hj hz)
      (fun _ hi => ⟨hi.2,hi.1.2⟩) hm).trans_le hr))
  have := hv X hx hxy.1;have := hv Y hy hxy.ne
  have := hv _ (add_mem hx hy) hxy.add_nonzero
  have := hv _ (sub_mem hx hy) hxy.sub_nonzero
  have := hq.size;rw [Set.inter_eq_self_of_subset_right hu] at this;omega

namespace FyView

variable (h : FyView a b c s P S T u L J)
include h

theorem one (hl : FiveSlice a b c s P S T u g w) (ht : t ⊆ g)
    (hi : (t ∩ active a J).Nonempty) (hr : readWidth a S t ≤ 1) : t.ncard ≤ 1 := by
  obtain ⟨i,hi,hi'⟩ := hi
  have hh : readWidth a J t ≠ 0 := fun hh => (read_zero _ _ _).mp hh hi hi'
  have := read_subspace a t h.small
  have := read_sum a J t;have := h.planeJ
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := omitOn a J t) (by unfold omitOn;omega)
  have he := h.price_on hl ht (by omega) hx.1 hx0
  have hz : t ∩ seen a X = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun j hj => ?_
    exact hj.2 (mem_perp_hull.mp hx.2 _ hj.1)
  have := finrank_mono (show hull c (t ∩ seen a X) ⊓ byCols (cPart X) ≤ hull c (t ∩ seen a X)
    from inf_le_left)
  rw [← width] at this
  have hw := width_le c (t ∩ seen a X);rw [hz,Set.ncard_empty] at hw;rw [hz] at this he;omega

theorem affine (hl : FiveSlice a b c s P S T u g w) (ht : t ⊆ g)
    (ha : t ⊆ active a J) (hr : readWidth a S t ≤ 2) (hv : readWidth a J t ≤ 1) :
    t.ncard ≤ 3 := by
  by_contra! hsmall
  have he : readWidth a S t = 2 := by
    have := h.limits (ht.trans (hl.sub_g.trans h.sub));omega
  obtain ⟨U,hu,h₂,hu',hv'⟩ := fy_read_pair (ha.trans (active_mono _ h.small)) he
  have h₀ : readWidth a J t = 1 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact (read_zero _ _ _).mp (by omega : readWidth a J t = 0) hi (ha hi)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  obtain ⟨Z,hz,hi'⟩ := ha hi
  have hh : t ⊆ seen a Z := by
    have h₁ := fy_read_lost hz (show t \ seen a Z ⊆ t \ seen a Z from .refl _) ⟨_,hi,hi'⟩
    exact fun j hj => by_contra (fun hn =>
      (read_zero _ _ _).mp (by omega : readWidth a J (t \ seen a Z) = 0) ⟨hj,hn⟩ (ha hj))
  obtain ⟨X,hx,Y,hY,rfl⟩ := mem_sup.mp (fy_sufficient hu (he.le.trans hv'.ge) (h.small hz))
  have hs : t ⊆ seen a X := by
    intro j hj hn;apply hh hj
    rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hY.2 _ hj,add_zero];exact hn
  have hx0 : X ≠ 0 := fun hn => hs hi (by rw [hn,mul_zero,trace_zero])
  obtain ⟨Y,hy,hxy⟩ := pair_inside h₂.ge hx hx0
  have hq := (quad a X Y (hxy.seen_union h₂ hx hy a)).restrict t
  have hempty : ((active a U \ seen a X) ∩ t) = ∅ := by grind
  have hv (Z) (hz : Z ∈ U) (hz0 : Z ≠ 0) : ((active a U \ seen a Z) ∩ t).ncard ≤ 1 := by
    let d := ((active a U \ seen a Z) ∩ t)
    by_contra! hlarge
    have hd : d.Nonempty := Set.nonempty_of_ncard_ne_zero (by unfold d;omega)
    obtain ⟨j,hj⟩ := hd
    refine (Nat.not_le_of_lt hlarge) (h.one hl (Set.inter_subset_right.trans ht)
      ⟨j,hj,ha hj.2⟩ ?_)
    rw [fy_read_restrict hu (he.le.trans hv'.ge) Set.inter_subset_right]
    have := read_sum a U d
    have hU : Z ∈ omitOn a U d := ⟨hz,mem_perp_hull.mpr fun _ hj => not_not.mp hj.1.2⟩
    have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hU)
    rw [finrank_span_singleton hz0] at this
    unfold omitOn d at *;omega
  have := hv Y hy hxy.ne;have := hv _ (add_mem hx hy) hxy.add_nonzero
  have := hv _ (sub_mem hx hy) hxy.sub_nonzero
  have := hq.size;rw [hempty,Set.ncard_empty,Set.inter_eq_self_of_subset_right hu'] at this;omega

theorem shadow (hl : FiveSlice a b c s P S T u g w) (ht : t ⊆ g)
    (hr : readWidth a S t ≤ 2) (ha : readWidth a S t ≤ readWidth a J t)
    (hn : t.ncard = 4) (hx : X ∈ J) (hx0 : X ≠ 0) (hi : i ∈ t) (hxi : i ∉ seen a X) :
    (t ∩ seen a X).ncard = 3 ∧ width c (t ∩ seen a X) = 3 ∧
    hull c (t ∩ seen a X) ⊓ byCols P ≤ byCols (cPart X) := by
  let d := t ∩ seen a X
  have h₃ : d.ncard ≤ 3 := by
    have := Set.ncard_mono (show d ⊆ t \ {i} from fun _ hj => ⟨hj.1,fun he =>
      hxi (he ▸ hj.2)⟩)
    rw [Set.ncard_sdiff_singleton_of_mem hi,hn] at this;exact this
  have he : 2 ≤ finrank F₃ (hull c d ⊓ byCols (cPart X) : Family F₃) := by
    have := h.price_on hl ht ha hx hx0;unfold d;omega
  have hh : hull c d ⊓ byCols (cPart X) ≤ hull c d ⊓ byCols P :=
    inf_le_inf_left _ (cols_sub (cPart_le.mpr (h.block (h.small hx))))
  have hw : width c d ≤ d.ncard := width_le _ _
  have hv := he.trans (finrank_mono hh)
  have hl' : finrank F₃ (hull c d ⊓ byCols P : Family F₃) ≤ width c d := finrank_mono inf_le_left
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  obtain ⟨Z,hz,hg⟩ := hl.covers
  have hu : hull c d ⊓ byCols P < hull c d := lt_of_le_not_ge inf_le_left
    (fun h => hg (ht hj.1) (mem_perp'.mp hz _ (h (mem_hull c hj)).2))
  have hi' := finrank_lt_finrank_of_lt hu
  rw [← width] at hi'
  exact ⟨show d.ncard = 3 by omega,show width c d = 3 by omega,
    (Submodule.eq_of_le_of_finrank_le hh (by omega)).ge.trans inf_le_right⟩

theorem three (hl : FiveSlice a b c s P S T u g w) (ht : t ⊆ g)
    (hr : readWidth a S t ≤ 2) (ha : t ⊆ active a J) : t.ncard ≤ 3 := by
  by_contra! hlarge
  obtain ⟨d,hd,h₄⟩ := Set.exists_subset_card_eq hlarge
  have hp := (read_mono a S hd).trans hr
  have hv : readWidth a S d ≤ readWidth a J d := by
    by_contra! hn
    have := h.affine hl (hd.trans ht) (hd.trans ha) hp (by omega);omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  have hcut (i) (hi : i ∈ d) : ∃ X ∈ J, X ≠ 0 ∧ i ∉ seen a X := by
    have := dim_cut a J (ha (hd hi));have := h.planeJ
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := cut a J i) (by unfold cut;omega)
    exact ⟨X,hx.1,hx0,not_not.mpr hx.2⟩
  obtain ⟨X,hx,hx0,hxi⟩ := hcut i hi
  obtain ⟨hx₃,hxw,hx'⟩ := h.shadow hl (hd.trans ht) hp hv h₄ hx hx0 hi hxi
  obtain ⟨j,hj,hxj⟩ := Set.nonempty_of_ncard_ne_zero (show (d ∩ seen a X).ncard ≠ 0 by omega)
  obtain ⟨Y,hy,hy0,hyj⟩ := hcut j hj
  obtain ⟨hy₃,hyw,hy'⟩ := h.shadow hl (hd.trans ht) hp hv h₄ hy hy0 hj hyj
  have hxy : Apart F₃ Y X :=
    ⟨hy0,fun h => hyj (active_line a Y ▸ seen_active a h hxj)⟩
  have h₀ : cPart X ⊔ cPart Y = P := by
    refine le_antisymm (sup_le (cPart_le.mpr (h.block (h.small hx)))
      (cPart_le.mpr (h.block (h.small hy)))) ?_
    rw [← h.left,left_min,← hxy.basis h.planeJ hy hx,cols_sup]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right (columns Y)))
      ((span_singleton_le_iff_mem _ _).mpr (mem_sup_left (columns X)))
  let v := (d ∩ seen a X) ∩ (d ∩ seen a Y)
  have h₂ : 2 ≤ v.ncard := by
    have := Set.ncard_union_add_ncard_inter (d ∩ seen a X) (d ∩ seen a Y)
    have := Set.ncard_mono (show (d ∩ seen a X) ∪ (d ∩ seen a Y) ⊆ d from
      Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    unfold v;omega
  have hg : hull c v ⊓ byCols P ≤ byCols (cPart X) ⊓ byCols (cPart Y) :=
    le_inf ((inf_le_inf_right _ (hull_mono c Set.inter_subset_left)).trans hx')
      ((inf_le_inf_right _ (hull_mono c Set.inter_subset_right)).trans hy')
  have := finrank_mono hg
  have he := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) (byCols (cPart Y))
  rw [← cols_sup,h₀,cols_dim,cols_dim,cols_dim,h.plane,cPart_dim,cPart_dim,
    h.rank hx hx0,h.rank hy hy0] at he
  have hi' : 2 ≤ width c v := by
    have := width_drop c (show v ⊆ d ∩ seen a X from Set.inter_subset_left);omega
  have hh := finrank_sup_add_finrank_inf_eq (hull c v) (byCols P)
  rw [← width,cols_dim,h.plane] at hh
  have hle : hull c v ⊔ byCols P ≤ hull c g ⊔ byCols P :=
    sup_le_sup_right (hull_mono _ (fun _ hv => ht (hd hv.1.1))) _
  have hp' : finrank F₃ (hull c g ⊔ byCols P : Family F₃) ≤ 7 := by
    obtain ⟨Z,hz,hz',hg,_⟩ := hl.witness
    have hh : hull c g ⊔ byCols P ≤ perp (F₃ ∙ Z) := by
      rw [← perp_perp (hull c g ⊔ byCols P)]
      refine perp_anti ((span_singleton_le_iff_mem _ _).mpr ?_)
      exact mem_perp'.mpr fun W hw => by
        obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hw
        have h₀ : Z ∈ perp (hull c g) :=
          mem_perp_hull.mpr fun i hi => by_contra fun hn =>
            (hg.le hi).2 (by rw [mask_seen];exact ⟨h.sub (hl.sub_g hi),hn⟩)
        rw [Matrix.add_mul,trace_add,mem_perp'.mp h₀ _ hA,mem_perp'.mp (h.pencil hz) _ hB,zero_add]
    have hw : hull c g ⊔ byCols P < hull c s := by
      refine lt_of_le_not_ge (sup_le (hull_mono c (hl.sub_g.trans h.sub)) h.physical)
        (fun h₀ => ?_)
      have ht := h.lower Z hz hz'
      have hs : seen (maskList c s) Z = ∅ := by
        rw [mask_seen]
        refine Set.eq_empty_of_forall_notMem fun i hi => ?_
        exact hi.2 (mem_perp.mp (hh (h₀ (mem_hull c hi.1))) _
          (mem_span_singleton_self _))
      rw [wt,hs,Set.ncard_empty] at ht;omega
    have := finrank_lt_finrank_of_lt hw;rw [← width,h.eight] at this;omega
  have := finrank_mono hle
  omega

end FyView

namespace FyLowRank

variable (h : FyLowRank a b c s P S T u)
include h

theorem observed (hv : FyView a b c s P S T u L J)
    (hl : FiveSlice a b c s P S T u g w) (hg : readWidth a S g ≤ 2) :
    (active a J ∩ g).ncard ≤ 3 ∧ (g.ncard ≤ 3 → (active a J ∩ g).ncard ≤ 1) := by
  refine ⟨hv.three hl Set.inter_subset_right ((read_mono _ _ Set.inter_subset_right).trans hg)
    Set.inter_subset_left,fun hn => ?_⟩
  have := hl.sizes;have := hl.d_bound;have := hl.length;have := h.numbers
  by_cases he : (active a J ∩ g).Nonempty
  · obtain ⟨i,hi⟩ := he
    exact hv.one hl Set.inter_subset_right ⟨_,hi,hi.1⟩
      ((read_mono _ _ Set.inter_subset_right).trans (by omega))
  rw [Set.not_nonempty_iff_eq_empty.mp he,Set.ncard_empty];decide

theorem large :
    ∃ g w, FiveSlice a b c s P S T u g w ∧ 3 ≤ readWidth a S g := by
  by_contra! hsmall
  obtain ⟨L,J,hv⟩ := h.view
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have := h.observed hv hd (Nat.le_of_lt_succ (hsmall _ _ hd))
  have := h.observed hv he (Nat.le_of_lt_succ (hsmall _ _ he))
  have := h.observed hv hf (Nat.le_of_lt_succ (hsmall _ _ hf))
  have := h.observed hv hg (Nat.le_of_lt_succ (hsmall _ _ hg))
  have := hv.eleven (by have := h.numbers;omega)
  have := h.numbers;have := hq.size
  have hh := (hq.restrict (active a J)).size
  rw [Set.inter_eq_self_of_subset_right hv.visible,Set.inter_comm d,Set.inter_comm e,
    Set.inter_comm f,Set.inter_comm g] at hh
  omega

theorem tall (hl : FiveSlice a b c s P S T u g w) (hg : 3 ≤ readWidth a S g) :
    readWidth a S g = 3 ∧ readWidth a S (s \ w) = 2 ∧
    finrank F₃ (omitOn a S (s \ w)) = 3 ∧ g.ncard = 7 ∧
    w.ncard = 12 ∧ (s \ w).ncard = 5 := by
  have := hl.sizes;have := hl.d_bound;have := hl.length;have := h.numbers
  have := hl.private_sum;have := Set.ncard_sdiff_add_ncard_of_subset hl.sub_w;have := h.size
  omega

end FyLowRank

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem capture
    (hk : finrank F₃ (relations a c S T s) ≤ readWidth a S g + readWidth a S (s \ w))
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (he : seen (maskList c s) Z = s \ w) :
    relations a c S T s ⊓ (pull (h.sub_g.trans h.sub)).ker = rawWord a c S s Z := by
  let U := relations a c S T s
  let f := pull (h.sub_g.trans h.sub)
  have he' : s \ w ⊆ seen c Z := by rw [←he,mask_seen];exact Set.inter_subset_right
  have hh : rawWord a c S s Z ≤ U ⊓ f.ker := by
    refine le_inf (raw_sub _ _ _ _ hz) ?_
    rintro _ ⟨_,_,rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun i => ?_)
    have hx : trace (c i.val * Z) = 0 := by
      by_contra hn
      have hv : i.val ∈ seen (maskList c s) Z := by
        rw [mask_seen];exact ⟨h.sub (h.sub_g i.property),hn⟩
      exact (he.le hv).2 (h.decompose.ge (Or.inl i.property))
    exact mul_eq_zero_of_left hx _
  refine (Submodule.eq_of_le_of_finrank_le hh ?_).symm
  have hg : g ⊆ u \ seen (maskList c s) Z :=
    fun _ hi => ⟨h.sub_g hi,fun hn => (he.le hn).2 (h.decompose.ge (Or.inl hi))⟩
  have hd := dim_map f U
  rw [show U.map f = relations a c S T g from pull_relations _ _ _ _ _,
    (h.word_rank hz hz0 hg).1] at hd
  have hm := finrank_map_le (pull (show s \ w ⊆ s from Set.sdiff_subset)) (rawWord a c S s Z)
  rw [pull_raw,raw_size a S he'] at hm
  change finrank F₃ (U ⊓ f.ker : Space F₃ s) ≤ _
  change finrank F₃ U ≤ _ at hk;omega

theorem single_q (ht : t ⊆ s \ w)
    (hk : finrank F₃ (relations a c S T s) ≤ readWidth a S g + readWidth a S (s \ w))
    (hx : X ∈ omitOn a S g) (htx : t ⊆ seen a X) :
    readWidth c T t ≤ readWidth a S t := by
  obtain ⟨Z,hz,hz0,he,_⟩ := h.outer
  have hh : rawWord c a T s X ≤ rawWord a c S s Z := by
    rw [← h.capture hk hz hz0 he]
    rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
    refine ⟨raw_sub a c S s hy ⟨_,⟨X,hx.1,rfl⟩,?_⟩,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
    · simp [scale,mul_comm]
    exact mul_eq_zero_of_left (mem_perp_hull.mp hx.2 _ i.property) _
  have ht' : t ⊆ seen c Z := ht.trans (by rw [←he,mask_seen];exact Set.inter_subset_right)
  have := finrank_mono (map_mono (f := pull (ht.trans Set.sdiff_subset)) hh)
  rwa [pull_raw,pull_raw,raw_size c T htx,raw_size a S ht'] at this

end FiveSlice

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem same_q (ht : t ⊆ u) (hr : readWidth c T t ≤ 1) :
    ∃ g w, FiveSlice a b c s P S T u g w ∧ t ⊆ g := by
  have := read_sum c T t;have := h.two
  obtain ⟨Z,hz,hz'⟩ := nonzero_of_dim (A := omitOn c T t) (by unfold omitOn;omega)
  refine ⟨_,_,⟨h.toFiveFrame,h.shape,Z,hz.1,hz',rfl,rfl⟩,fun i hi => ⟨ht hi,?_⟩⟩
  rw [mask_seen]
  exact fun hn => hn.2 (mem_perp_hull.mp hz.2 i hi)

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyLowRank

variable (h : FyLowRank a b c s P S T u)
include h

theorem repeat_q (hl : FiveSlice a b c s P S T u g w) (hg : 3 ≤ readWidth a S g)
    (ht : t ⊆ s \ w) (hr : readWidth a S t ≤ 1) (hn : 2 ≤ t.ncard) :
    readWidth c T t ≤ 1 := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := h.tall hl hg
  have hs : g ∪ t ⊆ s := Set.union_subset (hl.sub_g.trans h.sub) (ht.trans Set.sdiff_subset)
  have hc : 9 ≤ (g ∪ t).ncard := by
    have hu : Disjoint g t := Set.disjoint_left.mpr fun _ hi hj =>
      (ht hj).2 (hl.decompose.ge (Or.inl hi))
    rw [Set.ncard_union_eq hu];omega
  have h₄ := (h.limits hs).2.2.2.1 hc
  have he := read_drop a S (g ∪ t) g
  have h₅ := read_mono a (omitOn a S g)
    (show (g ∪ t) \ g ⊆ t from fun _ hi => hi.1.resolve_left hi.2)
  have hv : ¬ t ⊆ (active a (omitOn a S g))ᶜ := fun hh => by
    have := (read_zero _ _ _).mpr hh
    unfold omitOn at *;omega
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hv
  obtain ⟨X,hx,hX⟩ := not_not.mp hi'
  have hh : t ⊆ seen a X := by
    have hr' := fy_read_lost hx.1 (show t \ seen a X ⊆ t \ seen a X from .refl _) ⟨_,hi,hX⟩
    exact fun j hj => by_contra (fun hn =>
      (read_zero _ _ _).mp (by omega : readWidth a S (t \ seen a X) = 0)
        ⟨hj,hn⟩ ((h.shape_full h.shape).ge (ht hj).1))
  exact (hl.single_q ht (by have := h.numbers;omega) hx hh).trans hr

theorem impossible : False := by
  obtain ⟨g,w,hl,hg⟩ := h.large
  obtain ⟨_,hr,_,_,_,hn⟩ := h.tall hl hg
  obtain ⟨L,J,hv⟩ := h.view
  have hh := hv.eleven (by have := h.numbers;omega)
  refine (by omega : ¬ (s \ w).ncard ≤ 4) (fy_ternary (fun _ hi =>
    (h.shape_full h.shape).ge hi.1) hr.le ?_)
  intro d hd hr
  by_contra! hlarge
  obtain ⟨_,_,_,_,he⟩ := hl.outer
  have hu : d ⊆ u := hd.trans (he.le.trans Set.sdiff_subset)
  obtain ⟨d',v,hd',hsub⟩ := h.same_q hu (h.repeat_q hl hg hd hr hlarge)
  have h₀ : (d ∩ active a J).Nonempty := by
    by_contra hn
    have he := Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hn))
    have := Set.ncard_mono (Set.union_subset hu hv.visible);have := h.numbers;omega
  exact (Nat.not_le_of_lt hlarge) (hv.one hd' hsub h₀ hr)

end FyLowRank

theorem FyZone.high (h : FyZone a b c s P S T u) : readWidth a S u = 5 := by
  have := read_sum a S u;have := h.dim
  by_contra hn
  exact FyLowRank.impossible ⟨h,by omega⟩

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem minimal : LeastSupport a S := by
  intro a' b' c' h'
  rw [h.shape_full h.shape,h.size]
  exact (h.caps.block h' h.plane h.block (.refl _)).2.2 h.dim.ge

theorem hits_u (hx : X ∈ S) (hx0 : X ≠ 0) : (seen a X ∩ u).Nonempty := by
  by_contra hn
  have hh : X ∈ omitOn a S u :=
    ⟨hx,mem_perp_hull.mpr fun _ hi => by_contra fun hx' => hn ⟨_,hx',hi⟩⟩
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh)
  rw [finrank_span_singleton hx0] at he
  have := read_sum a S u;have := h.high;have := h.dim
  unfold omitOn at *;omega

theorem distinct (ht : t ⊆ s) (hi : i ∈ t) (hr : readWidth a S t ≤ 1) :
    FiveSwap.Distinct b t := by
  refine FiveSwap.second h.minimal h.formula (l := i) fun j hj => ?_
  refine ⟨(h.shape_full h.shape).ge (ht hj),?_⟩
  rintro ⟨X,hx,hX⟩
  have hu := fy_read_lost hx.1 (show t \ seen a X ⊆ t \ seen a X from .refl _) ⟨_,hj,hX⟩
  exact (read_zero _ _ _).mp (by omega : readWidth a S (t \ seen a X) = 0)
    ⟨hi,not_not.mpr hx.2⟩ ((h.shape_full h.shape).ge (ht hi))

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem hits (hx : X ∈ omitOn a S (s \ w)) (hx0 : X ≠ 0) :
    (seen a X ∩ g).Nonempty := by
  obtain ⟨i,hi,hu⟩ := h.zone.hits_u hx.1 hx0
  have hw := h.private_support (seen_active a hx hi)
  rw [h.decompose] at hw
  exact ⟨i,hi,hw.resolve_right fun he => he.2 hu⟩

theorem intersection (hx : X ∈ omitOn a S (s \ w)) (hz : Z ∈ perp (byCols P))
    (hg : g ⊆ seen c Z) :
    seen c Z ∩ seen a X = seen a X ∩ g := by
  refine Set.Subset.antisymm (fun i hi => ⟨hi.2,?_⟩) (fun _ hi => ⟨hg hi.2,hi.1⟩)
  have hw := h.private_support (seen_active a hx hi.2)
  rw [h.decompose] at hw
  exact hw.resolve_right (fun hs => hi.1 (mem_perp'.mp hz _ (h.zone.silent (mem_hull c hs))))

theorem private_cost (hx : X ∈ omitOn a S (s \ w)) (hx0 : X ≠ 0) :
    width b (seen a X ∩ g) < (seen a X ∩ g).ncard ∧ 2 ≤ readWidth a S (seen a X ∩ g) := by
  obtain ⟨i,hi⟩ := h.hits hx hx0
  obtain ⟨Z,hz,he⟩ := h.covers
  have hh := h.intersection hx hz he
  have ht := perp_cols_mul hz (h.block hx.1)
  refine ⟨h.formula.cycle.cycle.inter_relation hh.le (hh.ge hi) ht,?_⟩
  by_contra! hsmall
  have hd : seen a X ∩ g ⊆ s := Set.inter_subset_right.trans (h.sub_g.trans h.sub)
  have hn := (FyTen.several h.formula.cycle.cycle ht hh
    (h.zone.distinct hd hi (by omega)) hi h.count).1
  have := (h.zone.limits hd).2.1 hn;omega

theorem private_spread (hp : 1 ≤ finrank F₃ (omitOn a S (s \ w))) :
    2 ≤ readWidth a S g := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hp
  exact (h.private_cost hx hx0).2.trans (read_mono _ _ Set.inter_subset_right)

end FiveSlice

end

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem rank_high : finrank F₃ (omitOn a S (s \ w)) ≤ readWidth a S g := by
  have := h.private_sum;have := h.rank_low;have := h.zone.high;omega

theorem private_high (hk : finrank F₃ (relations a c S T s) ≤ 5) :
    readWidth a S g = finrank F₃ (omitOn a S (s \ w)) ∧
    (readWidth a S g = 0 ∨ readWidth a S g = 2 ∨ readWidth a S g = 3) := by
  have := h.d_bound;have := h.rank_high;have := h.sizes;have := h.private_spread;omega

theorem joins (hk : finrank F₃ (relations a c S T s) ≤ 5)
    (ht : t ⊆ u) (hd : Disjoint t g) :
    readWidth a S (t ∪ g) = readWidth a S t + readWidth a S g := by
  have he := read_submod a S (t ∪ g) (u \ g)
  rw [show t ∪ g ∪ u \ g = u by have := h.sub_g;grind,
    show (t ∪ g) ∩ (u \ g) = t by have := Set.disjoint_left.mp hd;grind] at he
  obtain ⟨_,_,_,_,he'⟩ := h.outer
  have hh := h.margin;rw [he'] at hh
  have := h.zone.high;have := read_union a S t g;omega

end FiveSlice

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem at_five (hk : finrank F₃ (relations a c S T s) ≤ 5) :
    ∃ g w, FiveSlice a b c s P S T u g w ∧ finrank F₃ (omitOn a S (s \ w)) = 3 := by
  by_contra! hsmall
  have hh {g w} (hl : FiveSlice a b c s P S T u g w) :
      readWidth a S g = 0 ∨ readWidth a S g = 2 := by
    have := hsmall _ _ hl;have := hl.private_high hk;omega
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have ht := h.high
  rw [← hq.cover,hg.joins hk (Set.union_subset
    (Set.union_subset hd.sub_g he.sub_g) hf.sub_g) ((hq.sw.union_left hq.tw).union_left hq.vw),
    hf.joins hk (Set.union_subset hd.sub_g he.sub_g) (hq.sv.union_left hq.tv),
    he.joins hk hd.sub_g hq.st] at ht
  have := hh hd;have := hh he;have := hh hf;have := hh hg;omega

end FyZone

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem confined (ht : t.ncard ≤ 11) (hr : readWidth a S t ≤ 4) :
    (t.ncard ≤ 9 → finrank F₃ (focus b s t) ≤ 3) ∧ finrank F₃ (focus b s t) ≤ 4 := by
  obtain ⟨Q,hq,hc⟩ := h.short_plane hr
  have hh := h.caps.block h.formula.cycle hq hc (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ t;have := h.inside;omega

theorem full_projection (hh : t.ncard ≤ 11)
    (hd : t.ncard ≤ finrank F₃ (focus b s t) + 5) (h₄ : 4 ≤ finrank F₃ (focus b s t)) :
    readWidth a S t = 5 := by
  have := read_sum a S t;have := h.dim
  by_contra hn
  have := h.confined hh (by omega);omega

theorem exterior (hi : i ∈ u) : c i ∉ byCols P := by
  obtain ⟨Z,hz,hi'⟩ := h.total.ge hi
  rw [mask_seen] at hi'
  exact fun hc => hi'.2 (mem_perp'.mp (h.pencil hz) _ hc)

theorem rank_two (hx : X ∈ S) (hr : X.rank = 2) :
    byCols P ≤ hull c (seen a X) ∧ 7 ≤ width c (seen a X) ∧ 8 ≤ wt a X := by
  have hh := (h.formula.gives (Set.Subset.refl (seen a X))).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.block hx))
    ((cPart_dim _).trans (hr.trans h.plane.symm))] at hh
  have hx0 : X ≠ 0 := fun h => by rw [h,rank_zero] at hr;omega
  obtain ⟨i,hi,hu⟩ := h.hits_u hx hx0
  have he := finrank_lt_finrank_of_lt (lt_of_le_not_ge hh
    (fun h' => h.exterior hu (h' (mem_hull c hi))))
  rw [cols_dim,h.plane,← width] at he
  have hw : wt a X ≠ 7 := h.caps.no_rank_two_seven h.min h.formula h.count hr
  have := width_le c (seen a X)
  unfold wt at *;exact ⟨hh,by omega,by omega⟩

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem full_charge :
    w.ncard + finrank F₃ (relations a c S T s) ≤ finrank F₃ (focus b s w) +
      readWidth a S g + 8 := by
  obtain ⟨Z,hz,hz',hg,_⟩ := h.witness
  have he := h.toFiveOuter.lower h.pencil h.sub_w
  have hu : finrank F₃ (relations a c S T w) = readWidth a S g := by
    rw [h.decompose,h.zone.product_drop g,(h.word_rank hz hz' hg.le).1]
  rwa [hu] at he

theorem private_long (hp : finrank F₃ (omitOn a S (s \ w)) = 1) :
    8 ≤ w.ncard ∧ readWidth a S w = 5 := by
  have hw : 8 ≤ w.ncard := by
    by_contra! hsmall
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hp.ge
    have ht := (seen_active a hx).trans h.private_support
    have hm : wt a X ≤ 7 := (Set.ncard_mono ht).trans (by omega)
    have hr : X.rank = 1 := by
      have := rank_nonzero hx0
      have := rank_le_cols (h.block hx.1)
      have := h.plane;have := h.zone.rank_two hx.1;omega
    have hd := h.focus_bound ht
    have hh := h.private_sum
    have hb := (h.caps.exterior_side h.min h.formula h.count hr)
    have ha := h.formula.factor_rank X
    obtain ⟨i,hi,hg⟩ := h.hits hx hx0
    have hu := h.dyad_bound hx.1 hr (Set.Subset.refl (seen a X)) ⟨_,hg,hi⟩
    have := (h.min.any_five h.formula hx0).1
    have := h.caps.dyad h.formula h.count hr
    let V := focus b s (seen a X)
    let L := rightDirs V
    have hv : V ≤ byRows L := right_min.mp le_rfl
    have hl := finrank_mono hv;rw [rows_dim] at hl
    have hmany : 1 ≤ finrank F₃ (L : Lines F₃) := by
      change finrank F₃ V ≤ 3 * finrank F₃ (L : Lines F₃) at hl
      unfold V at *;unfold wt at *;omega
    change 4 + finrank F₃ (L : Lines F₃) ≤ _ at hu
    have h₁ : finrank F₃ L = 1 := by unfold wt at *;omega
    have he : V = byRows L :=
      Submodule.eq_of_le_of_finrank_le hv (by rw [rows_dim,h₁];unfold V;unfold wt at *;omega)
    have hv' := h.caps.ruling16' h.min h.formula.cycle h.count h₁
      (s := sᶜ ∪ seen a X) (by rw [← he];exact focus_scope _ _ _)
    have := Set.ncard_union_le sᶜ (seen a X);have := h.inside;unfold wt at *;omega
  have := h.focus_bound (.refl _);have := h.sizes;have := h.private_sum
  exact ⟨hw,h.zone.full_projection (by omega) (by omega) (by omega)⟩

end FiveSlice

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem axis_five (hx : X ∈ S) (hr : X.rank = 1) (hw : wt a X = 5) :
    hull c (seen a X) ⊓ byCols P = byCols (cPart X) := by
  have hx0 : X ≠ 0 := fun h => by rw [h,rank_zero] at hr;omega
  obtain ⟨i,hi,hu⟩ := h.hits_u hx hx0
  have hh : hull c (seen a X) ⊓ byCols P < hull c (seen a X) :=
    lt_of_le_not_ge inf_le_left (fun hn => h.exterior hu (hn (mem_hull c hi)).2)
  have he := finrank_lt_finrank_of_lt hh
  rw [← width,(h.formula.five_width h.count hr hw).2] at he
  exact (Submodule.eq_of_le_of_finrank_le
    (le_inf (h.formula.gives (Set.Subset.refl _)).left_space
      (cols_sub (cPart_le.mpr (h.block hx)))) (by rw [cols_dim,cPart_dim,hr];omega)).symm

theorem frozen (hx : X ∈ S) (hr : X.rank = 1) (hw : wt a X = 5) :
    focus b s (seen a X) = ⊥ := by
  refine eq_bot_iff.mpr fun Y hy => ?_
  change Y = 0
  by_contra hn
  have hh := output_span h.shape hn (L := cPart X) (fun U hu =>
    (h.axis_five hx hr hw).le ⟨h.toFiveOuter.product hu hy,cols_sends h.block hu Y⟩)
  have := finrank_mono hh;rw [cPart_dim,hr,h.plane] at this;omega

theorem five_separates (hr : X.rank = 1) (hw : wt a X = 5)
    (hi : i ∈ seen a X) (hj : j ∈ seen a X) (hne : i ≠ j) : Apart F₃ (c i) (c j) := by
  have hl : LeastSupport a (F₃ ∙ X) := by
    intro a' b' c' h'
    rw [active_ray,active_ray,← wt,hw]
    exact (h.min h').fst _ hr
  exact FiveSwap.third hl h.formula (fun _ hj => cell_ray hi hj) hi hj hne

theorem line_of_label (hx : X ∈ S) (hr : X.rank = 1) (hw : wt a X = 5)
    (hi : i ∈ seen a X) (hf : i ∈ s \ u) : cPart (c i) = cPart X := by
  have hu := (h.axis_five hx hr hw).le ⟨mem_hull c hi,h.silent (mem_hull c hf)⟩
  exact Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hu)
    (by rw [cPart_dim,cPart_dim,hr];exact rank_nonzero (h.formula.cycle.cycle.live22 h.count _))

end FyZone

structure FyNine (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (X Y : M F₃) : Prop
    extends FiveSlice a b c s P S T u g w where
  private_dim : finrank F₃ (omitOn a S (s \ w)) = 2
  nine : w.ncard = 9
  mem_x : X ∈ omitOn a S (s \ w)
  mem_y : Y ∈ omitOn a S (s \ w)
  rank_x : X.rank = 1
  rank_y : Y.rank = 1
  separate : Apart F₃ X Y
  five_x : wt a X = 5
  five_y : wt a Y = 5

theorem FiveSlice.pair (h : FiveSlice a b c s P S T u g w)
    (hp : finrank F₃ (omitOn a S (s \ w)) = 2) (hn : w.ncard = 9) :
    ∃ X Y, FyNine a b c s P S T u g w X Y := by
  have ht := h.zone.support (Set.Subset.refl (active a (omitOn a S (s \ w)))) inf_le_left
  have he : active a (omitOn a S (s \ w)) = w :=
    Set.eq_of_subset_of_ncard_le h.private_support (hn.le.trans (ht.2.1 hp.ge))
  obtain ⟨X,hx,Y,hy,hr,hr',ha,hw,hw'⟩ := h.caps.two_nine h.formula h.count h.plane
    (inf_le_left.trans h.block) hp (by rw [he,hn]) (fun _ _ h0 => (h.min.any_five h.formula h0).1)
    (fun _ hX hr => (by decide : 7 ≤ 8).trans (h.zone.rank_two hX.1 hr).2.2)
  exact ⟨X,Y,h,hp,hn,hx,hy,hr,hr',ha,hw,hw'⟩

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem swap : FyNine a b c s P S T u g w Y X :=
  ⟨h.toFiveSlice,h.private_dim,h.nine,h.mem_y,h.mem_x,h.rank_y,h.rank_x,h.separate.symm,h.five_y,h.five_x⟩

theorem in_x : seen a X ⊆ w := (seen_active a h.mem_x).trans h.private_support

theorem union : seen a X ∪ seen a Y = w := by
  rw [h.separate.seen_union h.private_dim h.mem_x h.mem_y]
  have ht := h.zone.support (Set.Subset.refl (active a (omitOn a S (s \ w)))) inf_le_left
  exact Set.eq_of_subset_of_ncard_le h.private_support (h.nine.le.trans (ht.2.1 h.private_dim.ge))

theorem shared : (seen a X ∩ seen a Y).ncard = 1 := by
  have := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  rw [h.union,h.nine,← wt,← wt,h.five_x,h.five_y] at this;omega

theorem exclusive : (w \ seen a Y).ncard = 4 := by
  rw [Set.ncard_sdiff h.swap.in_x,h.nine,← wt,h.five_y]

theorem apart : cPart X ≠ cPart Y :=
  h.caps.no_match h.formula h.count h.rank_x h.rank_y h.five_x h.five_y h.separate

theorem center (hi : i ∈ seen a X ∩ seen a Y) : i ∈ g := by
  have hs := h.in_x hi.1;rw [h.decompose] at hs
  refine hs.resolve_right fun hf => h.apart ?_
  exact (h.zone.line_of_label h.mem_x.1 h.rank_x h.five_x hi.1 hf).symm.trans
    (h.zone.line_of_label h.mem_y.1 h.rank_y h.five_y hi.2 hf)

theorem width_w : width c w = 7 := by
  have h₀ : byCols P ≤ hull c w := by
    have hh := Submodule.eq_of_le_of_finrank_eq
      (sup_le (cPart_le.mpr (h.block h.mem_x.1)) (cPart_le.mpr (h.block h.mem_y.1)))
      ((FyArray.join_dim ((cPart_dim _).trans h.rank_x) ((cPart_dim _).trans h.rank_y)
        h.apart).trans h.plane.symm)
    rw [← hh,cols_sup]
    exact sup_le (h.formula.gives h.in_x).left_space (h.formula.gives h.swap.in_x).left_space
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X ∩ seen a Y).ncard ≠ 0 by
    rw [h.shared];decide)
  have he := finrank_lt_finrank_of_lt (lt_of_le_not_ge h₀ (fun hn =>
    h.zone.exterior (h.sub_g (h.center hi)) (hn (mem_hull c (h.in_x hi.1)))))
  rw [cols_dim,h.plane,← width] at he
  have hv := finrank_sup_add_finrank_inf_eq (hull c (seen a X)) (hull c (seen a Y))
  rw [← hull_union_eq,h.union,← width,← width,← width,
    (h.formula.five_width h.count h.rank_x h.five_x).2,
    (h.formula.five_width h.count h.rank_y h.five_y).2] at hv
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show c i ∈ (hull c (seen a X) ⊓ hull c (seen a Y) : Family F₃) from
      ⟨mem_hull c hi.1,mem_hull c hi.2⟩))
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.count _)] at hh
  omega

theorem outside (hi : i ∈ w \ seen a Y) : c i ∉ hull c (seen a Y) := by
  intro hn
  have hx : i ∈ seen a X := (h.union.ge hi.1).resolve_right hi.2
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X ∩ seen a Y).ncard ≠ 0 by
    rw [h.shared];decide)
  have hh := h.zone.five_separates h.rank_x h.five_x hx hj.1 (fun he => hi.2 (he ▸ hj.2))
  have hv := finrank_mono (show F₃ ∙ (c i) ⊔ F₃ ∙ (c j) ≤ hull c (seen a X) ⊓ hull c (seen a Y)
    from sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull c hx,hn⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull c hj.1,mem_hull c hj.2⟩))
  rw [hh.dim] at hv
  have he := finrank_sup_add_finrank_inf_eq (hull c (seen a X)) (hull c (seen a Y))
  rw [← hull_union_eq,h.union,← width,← width,← width,h.width_w,
    (h.formula.five_width h.count h.rank_x h.five_x).2,
    (h.formula.five_width h.count h.rank_y h.five_y).2] at he
  omega

end FyNine

theorem fy_last (hf : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y)
    (ht : seen a X ∩ seen b Y ⊆ insert i t) (hz : X * Y ∈ hull c t) : c i ∈ hull c t := by
  by_contra hn
  obtain ⟨Z,hZ,hz'⟩ := separator hn
  have he := hf X Y Z
  rw [mem_perp'.mp hZ _ hz,Finset.sum_eq_single_of_mem i (mem_univ i)] at he
  · exact mul_ne_zero (mul_ne_zero hi.1 hi.2) hz' he.symm
  intro j _ hj
  by_cases hh : trace (a j * X) * trace (b j * Y) = 0
  · rw [hh,zero_mul]
  have hv : j ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr hh)
  rw [mem_perp_hull.mp hZ j ((ht hv).resolve_left hj),mul_zero]

omit [Fintype I] in
theorem fy_focus_cut (_ht : t ⊆ w) : omitOn b (focus b s w) (w \ t) ≤ focus b s t := by
  rintro Y ⟨hy,hY⟩
  refine mem_perp_hull.mpr fun i hi => ?_
  by_cases hh : i ∈ w
  · exact mem_perp_hull.mp hY i ⟨hh,hi.2⟩
  exact mem_perp_hull.mp hy i ⟨hi.1,hh⟩

omit [Fintype I] in
theorem fy_focus_mono (ht : t ⊆ w) : focus b s t ≤ focus b s w :=
  perp_anti (hull_mono b (Set.sdiff_subset_sdiff_right ht))

omit [Fintype I] in
theorem fy_focus_read (ht : t ⊆ w) :
    finrank F₃ (focus b s w) ≤ readWidth b (focus b s w) (w \ t) + finrank F₃ (focus b s t) := by
  rw [← read_sum b (focus b s w) (w \ t)]
  exact Nat.add_le_add_left (finrank_mono (fy_focus_cut ht)) _

theorem fy_full_code (hr : t.ncard ≤ readWidth a S t) : S.map (words a t) = ⊤ :=
  Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,Module.finrank_pi,Set.fintypeCard_eq_ncard];exact hr)

theorem fy_pick (hr : t.ncard ≤ readWidth a S t) (hi : i ∈ t) :
    ∃ U ∈ S, i ∈ seen a U ∧ ∀ j ∈ t, j ∈ seen a U → j = i := by
  obtain ⟨U,hu,hU⟩ := (show Pi.single (⟨i,hi⟩ : t) (1 : F₃) ∈ S.map (words a t) by
    rw [fy_full_code hr];trivial)
  refine ⟨U,hu,fun hn => ?_,fun j hj h => by_contra fun hn => h ?_⟩
  · have := congrFun hU ⟨i,hi⟩;rw [Pi.single_eq_same] at this
    exact one_ne_zero (this.symm.trans hn)
  have := congrFun hU ⟨j,hj⟩
  rwa [Pi.single_eq_of_ne (show (⟨j,hj⟩ : t) ≠ ⟨i,hi⟩ from fun h => hn (congrArg Subtype.val h))] at this

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem basis :
    finrank F₃ (focus b s w) = 4 ∧ readWidth b (focus b s w) (w \ seen a Y) = 4 := by
  have he := fy_focus_read (b := b) (s := s) h.swap.in_x
  rw [h.zone.frozen h.mem_y.1 h.rank_y h.five_y,finrank_bot] at he
  have hh := read_le b (focus b s w) (w \ seen a Y)
  rw [h.exclusive] at hh
  have := h.focus_bound (.refl _)
  have := h.private_sum;have := h.private_dim;have := h.nine;omega

theorem all : readWidth a S w = 5 :=
  h.zone.full_projection (by rw [h.nine];decide) (by rw [h.nine,h.basis.1]) h.basis.1.ge

theorem pin (hi : i ∈ w \ seen a Y) :
    ∃ Z ∈ focus b s w, i ∈ seen b Z ∧ ∀ j ∈ w \ seen a Y, j ∈ seen b Z → j = i :=
  fy_pick (h.exclusive.le.trans h.basis.2.ge) hi

theorem hidden (hx : W ∈ S) (hx' : W ∈ byCols (cPart X)) :
    seen a W ∩ w ⊆ seen a X := by
  intro i hi
  by_contra hn
  obtain ⟨Z,hz,hi',he⟩ := h.swap.pin ⟨hi.2,hn⟩
  refine h.swap.outside ⟨hi.2,hn⟩ (fy_last h.formula ⟨hi.1,hi'⟩ ?_ ?_)
  · intro j hj
    have hu : j ∈ w := by_contra fun hn => hj.2 (mem_perp_hull.mp hz _ ⟨h.scope ⟨_,hx,hj.1⟩,hn⟩)
    exact or_iff_not_imp_right.mpr fun hn => he j ⟨hu,hn⟩ hj.2
  exact (h.formula.gives (Set.Subset.refl _)).left_space
    (cols_sends (show F₃ ∙ W ≤ byCols (cPart X) from
      (span_singleton_le_iff_mem _ _).mpr hx') (mem_span_singleton_self _) Z)

end FyNine

theorem fy_intersect {V : Type} [AddCommGroup V] [Module F₃ V] [FiniteDimensional F₃ V]
    {A B C : Submodule F₃ V} (ha : A ≤ C) (hb : B ≤ C) :
    finrank F₃ A + finrank F₃ B ≤ finrank F₃ C + finrank F₃ (A ⊓ B : Submodule F₃ V) := by
  rw [← finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (finrank_mono (sup_le ha hb)) _

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem two_line (hl : L ≤ P) (hd : finrank F₃ L = 1) :
    2 ≤ finrank F₃ (S ⊓ byCols L : Family F₃) := by
  have hh := fy_intersect h.block (cols_sub hl)
  rw [h.dim,cols_dim,cols_dim,h.plane,hd] at hh
  omega

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem front (hw : W ∈ S) (hx : W ∈ byCols (cPart X)) (hi : i ∈ seen a X ∩ seen a Y)
    (hi' : i ∉ seen a W) : W ∈ omitOn a S g := by
  refine ⟨hw,mem_perp_hull.mpr ?_⟩
  intro j hj
  by_contra hn
  have hjw : j ∈ w := h.decompose.ge (Or.inl hj)
  have he : seen a W ∩ w ⊆ w \ seen a Y := by
    refine fun k hk => ⟨hk.2,fun hy => hi' ?_⟩
    have := Set.ncard_le_one_iff_subsingleton.mp h.shared.le ⟨h.hidden hw hx hk,hy⟩ hi
    exact this ▸ hk.1
  obtain ⟨Z,hz,hj',hu⟩ := h.pin (he ⟨hn,hjw⟩)
  have hh : seen a W ∩ seen b Z ⊆ {j} := by
    intro k hk
    have hkw : k ∈ w := by_contra fun hh => hk.2
      (mem_perp_hull.mp hz _ ⟨h.scope ⟨_,hw,hk.1⟩,hh⟩)
    exact hu k (he ⟨hk.1,hkw⟩) hk.2
  obtain ⟨V,hv,hg⟩ := h.covers
  have he' := h.formula W Z V
  rw [mem_perp'.mp hv _ (cols_sends h.block hw Z),
    Finset.sum_eq_single_of_mem j (mem_univ j)] at he'
  · exact mul_ne_zero (mul_ne_zero hn hj') (hg hj) he'.symm
  intro k _ hkj
  exact mul_eq_zero_of_left (by_contra (fun he =>
    hkj (hh (not_or.mp (mt mul_eq_zero.mpr he))))) _

theorem marker :
    ∃ W ∈ omitOn a S g, W ≠ 0 ∧ cPart W = cPart X ∧
      (seen a W ∩ w).Nonempty ∧ seen a W ∩ w ⊆ (w \ seen a Y) ∩ (s \ u) := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X ∩ seen a Y).ncard ≠ 0 by
    rw [h.shared];decide)
  let U := S ⊓ byCols (cPart X)
  have hc : X ∈ U := ⟨h.mem_x.1,columns X⟩
  have hh := h.zone.two_line (cPart_le.mpr (h.block h.mem_x.1)) ((cPart_dim _).trans h.rank_x)
  have hk := dim_cut a U (seen_active a hc hi.1)
  obtain ⟨W,hw,hw0⟩ := nonzero_of_dim (A := cut a U i) (by unfold cut U at *;omega)
  have hw' : i ∉ seen a W := not_not.mpr hw.2
  have hv := h.front hw.1.1 hw.1.2 hi hw'
  have hr : cPart W = cPart X := Submodule.eq_of_le_of_finrank_le
    (cPart_le.mpr hw.1.2) (by rw [cPart_dim,cPart_dim,h.rank_x];exact rank_nonzero hw0)
  refine ⟨W,hv,hw0,hr,?_,?_⟩
  · by_contra hn
    have h₀ : W ∈ omitOn a S w :=
      ⟨hw.1.1,mem_perp_hull.mpr fun _ hj => by_contra fun hh => hn ⟨_,hh,hj⟩⟩
    have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr h₀)
    rw [finrank_span_singleton hw0] at this
    have := read_sum a S w;have := h.all;have := h.dim
    unfold omitOn at *;omega
  intro j hj
  refine ⟨⟨hj.2,fun hy => hw' ?_⟩,(h.decompose.le hj.2).resolve_left
    (fun hg => hj.1 (mem_perp_hull.mp hv.2 _ hg))⟩
  have := Set.ncard_le_one_iff_subsingleton.mp h.shared.le
    ⟨h.hidden hw.1.1 hw.1.2 hj,hy⟩ hi
  exact this ▸ hj.1

theorem rank3 : readWidth a S g ≤ 3 := by
  obtain ⟨V,hv,hv0,hv',_⟩ := h.marker
  obtain ⟨Z,hz,hz0,hz',_⟩ := h.swap.marker
  have ha : Apart F₃ V Z := by
    refine ⟨hv0,fun hZ => h.apart ?_⟩
    have hu := cPart_le.mpr ((span_singleton_le_iff_mem _ _).mpr (columns V) hZ)
    rw [hv',hz'] at hu
    exact (Submodule.eq_of_le_of_finrank_eq hu (by rw [cPart_dim,cPart_dim,h.rank_x,h.rank_y])).symm
  have ht := finrank_mono (show F₃ ∙ V ⊔ F₃ ∙ Z ≤ omitOn a S g from
    sup_le ((span_singleton_le_iff_mem _ _).mpr hv) ((span_singleton_le_iff_mem _ _).mpr hz))
  rw [ha.dim] at ht
  have := read_sum a S g;have := h.dim;unfold omitOn at *;omega

end FyNine

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem seen_at (hy : Y ∈ focus b s t) (hy0 : Y ≠ 0) :
    2 ≤ (t ∩ seen b Y ∩ s).ncard ∧ 1 ≤ finrank F₃ (focus b s (t ∩ seen b Y ∩ s)) := by
  let d := t ∩ seen b Y ∩ s
  have hh : Y ∈ focus b s d := by
    refine mem_perp_hull.mpr fun _ hi => by_contra fun hn => ?_
    exact hi.2 ⟨⟨by_contra (fun he => hn (mem_perp_hull.mp hy _ ⟨hi.1,he⟩)),hn⟩,hi.1⟩
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh)
  rw [finrank_span_singleton hy0] at he
  refine ⟨?_,he⟩
  by_contra! hsmall
  have := h.single_drop h.shape (show d ⊆ s from Set.inter_subset_right) (by exact Nat.le_of_lt_succ hsmall)
  omega

theorem overlap (_ht : t ⊆ s) (ht' : t.ncard ≤ 4)
    (hy : Y ∈ focus b s t) (hy0 : Y ≠ 0) (hz : Z ∈ focus b s t) (hz0 : Z ≠ 0) :
    (t ∩ seen b Y ∩ seen b Z).Nonempty := by
  obtain ⟨h₁,h₁'⟩ := h.seen_at hy hy0
  obtain ⟨h₂,h₂'⟩ := h.seen_at hz hz0
  by_contra hn
  let d := t ∩ seen b Y ∩ s
  let e := t ∩ seen b Z ∩ s
  have hh : Disjoint d e :=
    Set.disjoint_left.mpr fun _ hx hy => hn ⟨_,hx.1,hy.1.2⟩
  have he := Set.ncard_mono (show d ∪ e ⊆ t from fun _ hi => hi.elim (fun h => h.1.1) (fun h => h.1.1))
  rw [Set.ncard_union_eq hh] at he
  exact h.no_disjoint_pairs h.shape (show d ⊆ s from Set.inter_subset_right) (by unfold d e at *;omega)
    h₁' Set.inter_subset_right (by unfold d e at *;omega) h₂' hh

theorem read_row (ht : t.ncard ≤ readWidth a S t) (hi : i ∈ t)
    (hy : Y ∈ focus b s t) (hy' : i ∈ seen b Y) : rPart (c i) ≤ rPart Y := by
  obtain ⟨X,hx,hX,hu⟩ := fy_pick ht hi
  have he : X * Y = (trace (a i * X) * trace (b i * Y)) • c i := by
    rw [h.formula.output]
    refine Finset.sum_eq_single_of_mem i (mem_univ i) (fun j _ hn => ?_)
    apply smul_eq_zero_of_left
    by_contra h'
    obtain ⟨hv,hw⟩ := not_or.mp (mt mul_eq_zero.mpr h')
    exact hn (hu j (by_contra (fun hj => hw (mem_perp_hull.mp hy _ ⟨h.scope ⟨_,hx,hv⟩,hj⟩))) hv)
  exact rPart_le.mpr ((Submodule.smul_mem_iff _ (mul_ne_zero hX hy')).mp
    (by rw [← he];exact FiveFinite.rows_send (row_space Y) _))

theorem shared_read (ht : t ⊆ s) (hn : t.ncard ≤ 4)
    (hy : Y ∈ focus b s t) (hr : Y.rank = 1)
    (hz : Z ∈ focus b s t) (hr' : Z.rank = 1) (ha : (Y+Z).rank = 2) :
    readWidth a S t ≤ 3 := by
  by_contra! hlarge
  obtain ⟨i,⟨hi,hY⟩,hZ⟩ := h.overlap ht hn hy (fun h => by rw [h,rank_zero] at hr;omega)
    hz (fun h => by rw [h,rank_zero] at hr';omega)
  have he := rank_nonzero (h.formula.cycle.cycle.live22 h.count i)
  have h₀ : t.ncard ≤ readWidth a S t := by omega
  have hy' := Submodule.eq_of_le_of_finrank_le (h.read_row h₀ hi hy hY)
    (by rw [rPart_dim,rPart_dim,hr];exact he)
  have hz' := Submodule.eq_of_le_of_finrank_le (h.read_row h₀ hi hz hZ)
    (by rw [rPart_dim,rPart_dim,hr'];exact he)
  have hh := rank_le_rows (add_mem (row_space Y)
    (show Z ∈ byRows (rPart Y) by rw [← hy',hz'];exact row_space Z))
  rw [ha,rPart_dim,hr] at hh;omega

theorem split_four (ht : t ⊆ s) (h₄ : t.ncard ≤ 4) (hd : 2 ≤ finrank F₃ (focus b s t)) :
    t.ncard = 4 ∧ finrank F₃ (focus b s t) = 2 ∧ readWidth a S t ≤ 3 ∧
      2 ≤ finrank F₃ (leftDirs (focus b s t)) := by
  let V := focus b s t
  have hp := focus_scope b s t
  have hn := h.caps.any_twelve h.formula.cycle h.min h.count (S := V) (hs := hp)
  have := Set.ncard_union_le sᶜ t;have := h.inside
  have h₂ : finrank F₃ V = 2 := by unfold V at *;omega
  have h₉ := h.caps.heavy_nine h.formula.cycle h.count h₂ (Set.Subset.refl _)
    (fun _ _ h0 => (h.min.any_five h.formula.cycle h0).1)
  have hv : (active b V).ncard = 9 := by
    have := Set.ncard_mono hp;unfold V at *;omega
  obtain ⟨Y,hy,Z,hz,hr,hr',ha⟩ := FyAny.split h.caps h.formula.cycle h.min h.count h₂ hv
  have he := (High.split_ranks (h.caps.no_pure h.formula.cycle h₂ hv.le ha hy hz)
    hy hz h₂ ha hr hr').1
  refine ⟨by have := Set.ncard_mono hp;unfold V at *;omega,h₂,h.shared_read ht h₄ hy hr hz hr' he,?_⟩
  exact he.ge.trans (rank_le_cols ((left_min.mp (le_refl (leftDirs V))) (add_mem hy hz)))

theorem low_space (ht : t.ncard = 4) (hp : t ⊆ s) (hd : 2 ≤ finrank F₃ (focus b s t)) :
    let U := omitOn a S t
    finrank F₃ U = 2 ∧ finrank F₃ (rightDirs U) = 1 := by
  let U := omitOn a S t
  obtain ⟨_,_,hr,hl⟩ := h.split_four hp ht.le hd
  have hh : leftDirs (focus b s t) ≤ normal (rightDirs U) := left_min.mpr (h.focus_cols _)
  have h₃ := hl.trans (finrank_mono hh)
  change 2 ≤ finrank F₃ (normal (rightDirs U) : Lines F₃) at h₃
  have h₄ := normal_dim (rightDirs U)
  change finrank F₃ (rightDirs U : Lines F₃) + finrank F₃ (normal (rightDirs U) : Lines F₃) = 3 at h₄
  have hv : U ≤ byRows (rightDirs U) := right_min.mp le_rfl
  have hz := finrank_mono hv
  rw [rows_dim] at hz
  change finrank F₃ U ≤ 3 * finrank F₃ (rightDirs U : Lines F₃) at hz
  have he : readWidth a S t + finrank F₃ U = 5 := (read_sum _ _ _).trans h.dim
  have h₁ : finrank F₃ (rightDirs U : Lines F₃) = 1 := by omega
  refine ⟨?_,h₁⟩
  by_contra hn
  have hu : U = byRows (rightDirs U) := Submodule.eq_of_le_of_finrank_le hv
    (by rw [rows_dim,h₁];change 3 * 1 ≤ finrank F₃ U;change finrank F₃ U ≠ 2 at hn;omega)
  have hh := h.caps.ruling16' h.min h.formula h.count h₁ (s := s \ t)
    (by rw [← hu];exact h.on_subset _)
  have := Set.ncard_sdiff_add_ncard_of_subset hp;have := h.size;omega

theorem at_four (hk : 6 ≤ finrank F₃ (relations a c S T s)) (hz : 4 ≤ (s \ u).ncard) :
    ∃ L, FyView a b c s P S T u L (omitOn a S (s \ u)) := by
  have := h.silent_cost
  have ht : (s \ u).ncard = 4 := by omega
  obtain ⟨hd,hl⟩ := h.low_space ht Set.sdiff_subset (by omega)
  refine ⟨_,h,hl,right_min.mp le_rfl,inf_le_left,hd,?_,by have := h.silent_focus;omega⟩
  have := h.on_subset (s \ u)
  rwa [Set.sdiff_sdiff_cancel_left h.sub] at this

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem singleton_six (hp : finrank F₃ (omitOn a S (s \ w)) = 1)
    (hk : finrank F₃ (relations a c S T s) = 6) :
    (s \ u).ncard = 3 ∧ 5 ≤ g.ncard ∧ readWidth a S g = 2 := by
  obtain ⟨h₈,hw⟩ := h.private_long hp
  have hh := read_union a S g (s \ u);rw [← h.decompose] at hh
  have := h.length;have := h.d_bound;have := h.private_spread hp.ge
  have := read_le a S (s \ u)
  suffices (s \ u).ncard < 4 by omega
  by_contra! hz
  obtain ⟨L,hv⟩ := h.zone.at_four hk.ge hz
  let J := omitOn a S (s \ u)
  have hr : readWidth a J g = 2 := by
    have hd := read_drop a S w (s \ u)
    rw [h.decompose] at hd
    have he : (g ∪ (s \ u)) \ (s \ u) = g := by have := h.sub_g;grind
    rw [he,← h.decompose,hw] at hd
    have hl := read_subspace a g hv.small
    have := read_sum a S (s \ u);have := h.dim;have := hv.planeJ
    unfold J omitOn at *;omega
  have he : g ⊆ active a J := by
    intro i hi
    have hd := fy_read_restrict hv.small (by omega : readWidth a S g ≤ readWidth a J g)
      (show {i} ⊆ g from Set.singleton_subset_iff.mpr hi)
    have hl := (h.zone.limits (Set.singleton_subset_iff.mpr (h.sub (h.sub_g hi)))).1
      (by rw [Set.ncard_singleton])
    exact by_contra fun hn => (by
      have := (read_zero a J {i}).mpr (Set.singleton_subset_iff.mpr hn)
      unfold J at *;omega)
  have := hv.three h (.refl _) (by omega) he
  have := h.zone.silent_cost;omega

end FiveSlice

end

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem positive : (s \ u).Nonempty := by
  obtain ⟨_,_,_,_,⟨i,hi⟩,hh⟩ := h.marker
  exact ⟨i,(hh hi).2⟩

theorem same_axis (hi : i ∈ s \ u) :
    ∃ Z ∈ omitOn a S (s \ w), Z.rank = 1 ∧ wt a Z = 5 ∧ cPart (c i) = cPart Z := by
  have hw : i ∈ w := h.decompose.ge (Or.inr hi)
  rcases h.union.ge hw with hx|hy
  · exact ⟨X,h.mem_x,h.rank_x,h.five_x,h.zone.line_of_label h.mem_x.1 h.rank_x h.five_x hx hi⟩
  exact ⟨Y,h.mem_y,h.rank_y,h.five_y,h.zone.line_of_label h.mem_y.1 h.rank_y h.five_y hy hi⟩

theorem unique (hl : FyNine a b c s P S T u g' w' Z W) (hd : Disjoint g g') : False := by
  obtain ⟨i,hi⟩ := h.positive
  obtain ⟨A,hA,hA',ha,he⟩ := h.same_axis hi
  obtain ⟨B,hB,hB',hb,he'⟩ := hl.same_axis hi
  obtain ⟨j,hj,hj'⟩ := hl.hits hB (fun hn => by rw [hn,rank_zero] at hB';omega)
  have hap : Apart F₃ A B := by
    refine ⟨fun hn => by rw [hn,rank_zero] at hA';omega,fun hn => ?_⟩
    have hh := h.private_support (seen_active a hA ((active_line a A).le (seen_active a hn hj)))
    exact Set.disjoint_left.mp hd ((h.decompose.le hh).resolve_right (fun hs => hs.2 (hl.sub_g hj'))) hj'
  exact h.caps.no_match h.formula h.count hA' hB' ha hb hap (he.symm.trans he')

theorem order : finrank F₃ (relations a c S T s) ≤ 6 := by
  have := h.full_charge;have := h.nine;have := h.rank3;have := h.basis;omega

theorem another (hk : finrank F₃ (relations a c S T s) = 6) :
    ∃ d v, Disjoint g d ∧ FiveSlice a b c s P S T u d v ∧
      1 ≤ finrank F₃ (omitOn a S (s \ v)) := by
  obtain ⟨_,_,_,hq,hd,he,hf⟩ := h.toFiveSlice.others
  by_contra! hsmall
  have hs {d v} (hl : FiveSlice a b c s P S T u d v) (hd : Disjoint g d) : d.ncard ≤ 2 := by
    have := hsmall _ _ hd hl
    have := hl.d_bound;have := hl.zone.limits (hl.sub_g.trans h.sub);omega
  have := hs hd hq.st
  have := hs he hq.sv
  have := hs hf hq.sw
  have := hq.size;have := h.size;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.length;have := h.nine;omega

end FyNine

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem line_trap (hl : finrank F₃ L = 1) (hu : U ≤ S) (hd : 3 ≤ finrank F₃ U)
    (ht : t.ncard ≤ 10) (hv : 3 ≤ finrank F₃ (focus b s t))
    (hh : ∀ X ∈ U, ∀ Y ∈ focus b s t, X * Y ∈ byCols L) :
    S ⊓ byCols L ≤ U := by
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ normal L, x ∉ normal P := by
    by_contra! hsmall
    have := finrank_mono (show normal L ≤ normal P from hsmall)
    rw [plane_normal hl,normal_line h.plane] at this
    omega
  let Q := U.map (erow x)
  have hc : focus b s t ≤ byCols (normal Q) := by
    intro Y hy
    refine mem_cols.mpr fun j => normal_mem.mpr ?_
    rintro _ ⟨X,hX,rfl⟩
    rw [dotProduct_comm]
    have he := normal_mem.mp hx _ (mem_cols.mp (hh X hX Y hy) j)
    change (x ᵥ* X ᵥ* Y) j = 0
    rw [vecMul_vecMul];exact he
  have he : finrank F₃ Q ≤ 1 := by
    by_contra! hsmall
    have := normal_dim Q
    have hh := finrank_mono hc
    rw [cols_dim] at hh
    have h₁ : finrank F₃ (normal Q) = 1 := by omega
    have h₂ : focus b s t = byCols (normal Q) :=
      Submodule.eq_of_le_of_finrank_le hc (by rw [cols_dim,h₁];exact hv)
    have h₃ := h.caps.ruling16 h.min h.formula.cycle h.count h₁
      (s := sᶜ ∪ t) (by rw [← h₂];exact focus_scope _ _ _)
    have := Set.ncard_union_le sᶜ t;have := h.inside;omega
  have hs := dim_map (erow x) S
  rw [all_rows h.shape hx',finrank_top,dimV,h.dim] at hs
  have hm := dim_map (erow x) U
  have hw : U ⊓ (erow x).ker = S ⊓ (erow x).ker :=
    Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ hu) (by unfold Q at *;omega)
  refine le_trans (show S ⊓ byCols L ≤ S ⊓ (erow x).ker from inf_le_inf_left _ ?_) ?_
  · intro X hX
    exact LinearMap.mem_ker.mpr (funext fun j => normal_mem.mp hx _ (mem_cols.mp hX j))
  rw [← hw];exact inf_le_left

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem trap (hl : FiveSlice a b c s P S T u d v)
    (hp : finrank F₃ (omitOn a S (s \ v)) = 1) (hk : finrank F₃ (relations a c S T s) = 6)
    (hm : ((s \ u) \ seen a X).ncard ≤ 1) :
    S ⊓ byCols (cPart X) ≤ omitOn a S d := by
  obtain ⟨hz,hd,hr⟩ := hl.singleton_six hp hk
  let t := d ∪ ((s \ u) ∩ seen a X)
  have ht : t ⊆ v := by
    rw [hl.decompose];exact Set.union_subset_union (.refl _) Set.inter_subset_left
  have ht' : 7 ≤ t.ncard := by
    have he : Disjoint d ((s \ u) ∩ seen a X) := Set.disjoint_left.mpr
      fun _ hi hj => hj.1.2 (hl.sub_g hi)
    unfold t;rw [Set.ncard_union_eq he]
    have := Set.ncard_sdiff_add_ncard (s \ u) (seen a X)
    have := Set.ncard_union_add_ncard_inter (s \ u) (seen a X);omega
  have hu : 3 ≤ finrank F₃ (omitOn a S d) := by
    have := read_sum a S d;have := h.dim;unfold omitOn;omega
  refine h.zone.line_trap ((cPart_dim _).trans h.rank_x) inf_le_left hu
    (Set.ncard_mono ht |>.trans (by have := hl.sizes;omega))
    (by have := hl.focus_bound ht;have := hl.private_sum;omega) ?_
  intro W hw Y hy
  refine (h.zone.axis_five h.mem_x.1 h.rank_x h.five_x).le
    ⟨Panel.supported_output h.formula ?_,cols_sends h.block hw.1 _⟩
  intro i hi
  have h₀ : i ∈ t := by_contra fun hn =>
    hi.2 (mem_perp_hull.mp hy _ ⟨h.scope ⟨_,hw.1,hi.1⟩,hn⟩)
  exact (h₀.resolve_left (fun hn => hi.1 (mem_perp_hull.mp hw.2 _ hn))).2

end FyNine

end

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem cover_other (hl : FiveSlice a b c s P S T u d v)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (he : seen (maskList c s) Z = u \ g) (hn : d ≠ g) :
    d ⊆ seen (maskList c s) Z := by
  obtain ⟨Y,hy,hy',hd,_⟩ := hl.witness
  have ha : Apart F₃ Z Y := by
    refine ⟨hz0,fun h' => hn ?_⟩
    have hh := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr h')
      ((finrank_span_singleton hy').trans (finrank_span_singleton hz0).symm)
    rw [hd,← active_line,hh,active_line,he,Set.sdiff_sdiff_cancel_left h.sub_g]
  have hu := (ha.seen_union h.two hz hy (maskList c s)).trans h.total
  exact fun _ hi => (hu.ge (hl.sub_g hi)).resolve_right (hd.le hi).2

theorem disjoint (hl : FiveSlice a b c s P S T u d v) (hn : d ≠ g) : Disjoint g d := by
  obtain ⟨Z,hz,hz',he,he'⟩ := h.outer
  have hh := h.cover_other hl hz hz' (he.trans he') hn
  rw [he,he'] at hh
  exact Set.disjoint_left.mpr fun _ hi hj => (hh hj).2 hi

theorem joint (hl : FiveSlice a b c s P S T u d v) (hn : d ≠ g) :
    readWidth a S g + readWidth a S d ≤ finrank F₃ (relations a c S T (g ∪ d)) := by
  obtain ⟨Z,hz,hz',he,he'⟩ := h.outer
  obtain ⟨Y,hy,hy',hf,hf'⟩ := hl.outer
  have hg := hl.cover_other h hy hy' (hf.trans hf') hn.symm
  have hd := h.cover_other hl hz hz' (he.trans he') hn
  rw [mask_seen] at hg hd
  refine rank_pair _ _ _ Set.subset_union_left hy
    (hg.trans Set.inter_subset_right) hz Set.subset_union_right (hd.trans Set.inter_subset_right) ?_
  intro i hi hin
  have hs : i ∈ seen (maskList c s) Z := by rw [mask_seen];exact ⟨h.sub (h.sub_g hi),hin⟩
  exact (he'.le (he.le hs)).2 hi

end FiveSlice

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem deficit (ht : t ⊆ s) (hx : X ∈ omitOn a S t) :
    finrank F₃ (relations a c S T t) + readWidth c T (u ∩ seen a X) ≤
      finrank F₃ (relations a c S T s) := by
  let R := relations a c S T s
  let f := pull ht
  have hh : rawWord c a T s X ≤ R ⊓ f.ker := by
    rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
    refine ⟨raw_sub a c S s hy ⟨_,⟨X,hx.1,rfl⟩,?_⟩,LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
    · simp [scale,mul_comm]
    exact mul_eq_zero_of_left (mem_perp_hull.mp hx.2 _ i.property) _
  have he := finrank_map_le (pull (show u ∩ seen a X ⊆ s from Set.inter_subset_left.trans h.sub))
    (rawWord c a T s X)
  rw [pull_raw,raw_size c T Set.inter_subset_right] at he
  rw [← pull_relations ht]
  exact (Nat.add_le_add (le_refl _) (he.trans (finrank_mono hh))).trans (dim_map f R).le

end FyZone

end

namespace FyNine

variable (h : FyNine a b c s P S T u g w X Y)
include h

theorem avoid (hl : FiveSlice a b c s P S T u d v)
    (hp : finrank F₃ (omitOn a S (s \ v)) = 1) (hk : finrank F₃ (relations a c S T s) = 6)
    (hd : Disjoint g d) (hm : ((s \ u) \ seen a X).ncard ≤ 1) : False := by
  obtain ⟨hz,hd₅,hr⟩ := hl.singleton_six hp hk
  obtain ⟨W,hw,hw0,hw',_⟩ := h.marker
  have hw'' := h.trap hl hp hk hm (show W ∈ (S ⊓ byCols (cPart X) : Family F₃) from
    ⟨hw.1,by rw [← hw'];exact columns W⟩)
  have he : W ∈ omitOn a S (g ∪ d) := ⟨hw.1,mem_perp_hull.mpr fun i hi =>
    hi.elim (mem_perp_hull.mp hw.2 i) (mem_perp_hull.mp hw''.2 i)⟩
  have h₃ : readWidth a S g = 3 := by
    have := h.full_charge;have := h.nine;have := h.rank3;have := h.basis;omega
  have hc := h.zone.deficit (Set.union_subset (h.sub_g.trans h.sub) (hl.sub_g.trans h.sub)) he
  have ht := h.joint hl (fun he => by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
    exact Set.disjoint_left.mp hd (he.le hi) hi)
  obtain ⟨d',v',hl',he'⟩ := h.zone.same_q Set.inter_subset_left
    (by omega : readWidth c T (u ∩ seen a W) ≤ 1)
  have hv : W ∈ omitOn a S (s \ v') := by
    refine ⟨hw.1,mem_perp_hull.mpr fun i hi => by_contra fun hn => hi.2 (hl'.decompose.ge ?_)⟩
    exact or_iff_not_imp_right.mpr fun hu => he' ⟨by_contra (fun he => hu ⟨hi.1,he⟩),hn⟩
  have hv' := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hv)
  rw [finrank_span_singleton hw0] at hv'
  have hn : 8 ≤ v'.ncard := by
    have := hl'.sizes;have := hl'.private_long;omega
  obtain ⟨i,hi,hi'⟩ := h.zone.hits_u hw.1 hw0
  have h₁ := h.disjoint hl' (fun he => hi (mem_perp_hull.mp hw.2 i (he.le (he' ⟨hi',hi⟩))))
  have h₂ := hl.disjoint hl' (fun he => hi (mem_perp_hull.mp hw''.2 i (he.le (he' ⟨hi',hi⟩))))
  have hu := Set.ncard_mono (Set.union_subset (Set.union_subset h.sub_g hl.sub_g) hl'.sub_g)
  rw [Set.ncard_union_eq (h₁.union_left h₂),Set.ncard_union_eq hd] at hu
  have := h.length;have := hl'.length;have := h.nine
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub;have := h.size;omega

theorem private_one (hl : FiveSlice a b c s P S T u d v)
    (hp : finrank F₃ (omitOn a S (s \ v)) = 1) (hk : finrank F₃ (relations a c S T s) = 6)
    (hd : Disjoint g d) : False := by
  have hz := (hl.singleton_six hp hk).1
  have hv : Disjoint ((s \ u) \ seen a X) ((s \ u) \ seen a Y) := by
    refine Set.disjoint_left.mpr fun i hi hj => ?_
    have hw := h.decompose.ge (Or.inr hi.1)
    exact (h.union.ge hw).elim hi.2 hj.2
  have hh := Set.ncard_mono (show ((s \ u) \ seen a X) ∪ ((s \ u) \ seen a Y) ⊆ s \ u from
    Set.union_subset Set.sdiff_subset Set.sdiff_subset)
  rw [Set.ncard_union_eq hv,hz] at hh
  by_cases hm : ((s \ u) \ seen a X).ncard ≤ 1
  · exact h.avoid hl hp hk hd hm
  exact h.swap.avoid hl hp hk hd (by omega)

end FyNine

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem large_pencil :
    ∃ g w, FiveSlice a b c s P S T u g w ∧ 2 ≤ finrank F₃ (omitOn a S (s \ w)) ∧
      10 ≤ w.ncard := by
  by_contra! hsmall
  have hs {d v} (hl : FiveSlice a b c s P S T u d v)
      (hp : 2 ≤ finrank F₃ (omitOn a S (s \ v))) : ∃ X Y, FyNine a b c s P S T u d v X Y := by
    have := hsmall _ _ hl hp;have := hl.sizes
    exact hl.pair (by omega) (by omega)
  obtain ⟨g,w,hl,hp⟩ := h.private_pencil h.shape
  obtain ⟨X,Y,H⟩ := hs hl hp
  have hk : finrank F₃ (relations a c S T s) = 6 := by
    have := H.order
    by_contra hn
    obtain ⟨d,v,hl',h₃⟩ := h.at_five (by omega)
    have := hsmall _ _ hl' (by omega);have := hl'.sizes;omega
  obtain ⟨d,v,hd,hl',hp'⟩ := H.another hk
  by_cases h₂ : 2 ≤ finrank F₃ (omitOn a S (s \ v))
  · obtain ⟨Z,W,H'⟩ := hs hl' h₂
    exact H.unique H' hd
  exact H.private_one hl' (by omega) hk hd

end FyZone

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem silent_sizes :
    (7 ≤ finrank F₃ (relations a c S T s) → (s \ u).ncard ≤ 2) ∧
    (8 ≤ finrank F₃ (relations a c S T s) → (s \ u).ncard = 0) := by
  have hh (t) (ht : t ⊆ s \ u) :
      t.ncard + finrank F₃ (relations a c S T s) ≤ finrank F₃ (focus b s t) + 8 := by
    obtain ⟨_,_,_,_,_,hd,_⟩ := h.four
    exact hd.silent_bound ht
  constructor
  · intro hn
    by_contra! hlarge
    obtain ⟨t,ht,ht'⟩ := Set.exists_subset_card_eq hlarge
    have := hh t ht
    have := h.three_drop h.shape (ht.trans Set.sdiff_subset) ht'.le;omega
  intro hn
  by_contra hlarge
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero hlarge
  have he := hh _ (Set.singleton_subset_iff.mpr hi)
  rw [h.single_drop h.shape (Set.singleton_subset_iff.mpr hi.1) (Set.ncard_singleton _).le,
    Set.ncard_singleton] at he;omega

end FyZone

theorem fy_extend_plane (hn : P ≠ ⊤) : ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ P ≤ Q := by
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,dimV] at ht
  have := normal_dim P
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := normal P) (by omega)
  refine ⟨normal (F₃ ∙ x),plane_normal (finrank_span_singleton hx0),?_⟩
  have hh := FyArray.reverse ((span_singleton_le_iff_mem _ _).mpr hx)
  rwa [normal_normal] at hh

structure FyWide (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) : Prop extends FiveSlice a b c s P S T u g w where
  private_dim : finrank F₃ (omitOn a S (s \ w)) = 2
  ten : 10 ≤ w.ncard
  six : 6 ≤ finrank F₃ (relations a c S T s)

namespace FyWide

variable (h : FyWide a b c s P S T u g w)
include h

theorem numbers :
    10 ≤ w.ncard ∧ w.ncard ≤ 11 ∧ 6 ≤ finrank F₃ (relations a c S T s) ∧
    finrank F₃ (relations a c S T s) ≤ 8 ∧
    readWidth a S (s \ w) = 3 ∧ readWidth a S g + 3 ≤ finrank F₃ (relations a c S T s) ∧
    (s \ u).ncard ≤ 4 ∧ 6 ≤ g.ncard ∧ g.ncard ≤ 11 ∧ 3 ≤ readWidth a S g := by
  have := h.zone.product;have := h.six;have := h.ten
  have := h.private_dim;have := h.sizes;have := h.private_sum
  have := h.margin;have := h.at_six h.six;have := h.length
  have := h.zone.limits (h.sub_g.trans h.sub);omega

theorem shortening (ht : t ⊆ w) : t.ncard ≤ finrank F₃ (focus b s t) + 5 := by
  have := h.focus_bound ht;have := h.numbers;omega

theorem projection (ht : t ⊆ w) (hn : 9 ≤ t.ncard) : readWidth a S t = 5 := by
  have := h.numbers
  exact h.zone.full_projection ((Set.ncard_mono ht).trans (by omega)) (h.shortening ht)
    (by have := h.shortening ht;omega)

theorem all : readWidth a S w = 5 := h.projection (.refl _) (by have := h.ten;omega)

theorem both :
    leftDirs (focus b s w) = ⊤ ∧ rightDirs (focus b s w) = ⊤ := by
  have hh : 5 ≤ finrank F₃ (focus b s w) := by
    have := h.shortening (.refl _);have := h.ten;omega
  have hv := Set.ncard_union_le sᶜ w;have := h.inside;have := h.numbers
  constructor
  · by_contra hn
    obtain ⟨Q,hq,hl⟩ := fy_extend_plane hn
    have := (h.caps.block h.formula.cycle hq (left_min.mp hl) (focus_scope _ _ _)).2.2 hh
    omega
  by_contra hn
  obtain ⟨Q,hq,hl⟩ := fy_extend_plane hn
  have := (h.caps.block' h.formula.cycle hq (right_min.mp hl) (focus_scope _ _ _)).2.2 hh
  omega

end FyWide

namespace FiveSlice

variable (h : FiveSlice a b c s P S T u g w)
include h

theorem width_upper : width c w ≤ 7 := by
  obtain ⟨Z,hz,hz',he,_⟩ := h.outer
  have hh : hull c w < hull c s := by
    refine lt_of_le_not_ge (hull_mono c h.sub_w) fun hn => ?_
    have ht : Z ∈ perp (hull c w) := mem_perp_hull.mpr fun i hi => by_contra fun hx =>
      (he.le (by rw [mask_seen];exact ⟨h.sub_w hi,hx⟩)).2 hi
    have hu := h.lower Z hz hz'
    have hw : seen (maskList c s) Z = ∅ := by
      rw [mask_seen]
      exact Set.eq_empty_of_forall_notMem fun _ hi => hi.2 (mem_perp'.mp ht _ (hn (mem_hull c hi.1)))
    rw [wt,hw,Set.ncard_empty] at hu;omega
  have := finrank_lt_finrank_of_lt hh
  rw [← width,← width,h.eight] at this;omega

theorem private_width (hp : 1 ≤ finrank F₃ (omitOn a S (s \ w)))
    (hr : rightDirs (focus b s w) = ⊤) : width c w = 7 := by
  have he := h.width_upper
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hp
  have hv := (seen_active a hx).trans h.private_support
  by_cases hn : X.rank = 1
  · obtain ⟨i,hi,hg⟩ := h.hits hx hx0
    have hh := h.dyad_bound hx.1 hn hv ⟨i,hg,hv hi⟩
    rw [hr,finrank_top,dimV] at hh
    omega
  have hz : X.rank = 2 := by
    have := rank_nonzero hx0;have := rank_le_cols (h.block hx.1);have := h.plane;omega
  exact he.antisymm ((h.zone.rank_two hx.1 hz).2.1.trans (width_mono c hv))

end FiveSlice

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyWide

variable (h : FyWide a b c s P S T u g w)
include h

theorem width_c : width c w = 7 := h.private_width ((by decide : 1 ≤ 2).trans h.private_dim.ge) h.both.2

theorem at_eight (hk : finrank F₃ (relations a c S T s) = 8) :
    g = w ∧ readWidth a S g = 5 := by
  have he : s \ u = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun hn => by have := (Set.ncard_pos (s := s \ u)).mpr hn;have := h.zone.silent_sizes.2 hk.ge;omega)
  have hg := h.decompose;rw [he,Set.union_empty] at hg
  exact ⟨hg.symm,hg ▸ h.all⟩

theorem at_seven (hk : finrank F₃ (relations a c S T s) = 7) :
    w.ncard = 10 ∧ (s \ u).ncard = 2 ∧ g.ncard = 8 ∧ readWidth a S g = 4 := by
  have := h.numbers
  have := h.zone.silent_sizes.1 hk.ge;have := h.length
  have hp := h.projection (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge)
  have hv := h.lift (t := g) (.refl _)
  have he := h.zone.confined (t := g) (by omega) (by omega)
  omega

end FyWide

end

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem one_ruling (hj : J ≤ S) (hu : U ≤ S) (hd : finrank F₃ J = 2) (he : finrank F₃ U = 2)
    (hl : finrank F₃ L = 1) (hq : finrank F₃ Q = 1) (hj' : J ≤ byRows L) (hu' : U ≤ byRows Q) :
    L = Q := by
  by_contra hn
  have hh : J ⊓ U = ⊥ := by
    refine eq_bot_iff.mpr fun X hx => ?_
    change X = 0
    by_contra hx0
    have hr := rank_nonzero hx0
    have hm := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (hj' hx.1))
      (by rw [rPart_dim,hl];exact hr)
    have hw := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (hu' hx.2))
      (by rw [rPart_dim,hq];exact hr)
    exact hn (hm.symm.trans hw)
  have hc : J ⊔ U ≤ rectangle P (L ⊔ Q) := by
    refine le_inf ((sup_le hj hu).trans h.block) ?_
    rw [rows_sup];exact sup_le_sup hj' hu'
  have hv := finrank_sup_add_finrank_inf_eq J U
  rw [hh,finrank_bot,hd,he] at hv
  have hw := FyArray.join_dim hl hq hn
  have hem := Submodule.eq_of_le_of_finrank_le hc (by rw [rect_dim h.plane,hw];omega)
  exact h.shape.no_square _ hw (hem.ge.trans (sup_le hj hu))

theorem ruling_eq (hj : J ≤ S) (hd : finrank F₃ J = 2)
    (hl : finrank F₃ L = 1) (hj' : J ≤ byRows L) : J = rectangle P L :=
  Submodule.eq_of_le_of_finrank_le (le_inf (hj.trans h.block) hj')
    (by rw [rect_dim h.plane,hl,hd])

end FyZone

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyWide

variable (h : FyWide a b c s P S T u g w)
include h

theorem sdim (hk : finrank F₃ (relations a c S T s) = 6) :
    readWidth a S g = 3 ∧ finrank F₃ (omitOn a S g) = 2 ∧ g.ncard ≤ 8 := by
  have := h.numbers
  have := h.projection (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge)
  have := read_sum a S g;have := h.dim
  unfold omitOn;omega

theorem top_four (hk : finrank F₃ (relations a c S T s) = 6)
    (hl : finrank F₃ L = 1) (hr : omitOn a S g ≤ byRows L) (hz : 4 ≤ (s \ u).ncard) : False := by
  obtain ⟨Q,hq⟩ := h.zone.at_four hk.ge hz
  have hd := (h.sdim hk).2.1
  have he := h.zone.one_ruling (show omitOn a S g ≤ S from inf_le_left) hq.small
    hd hq.planeJ hl hq.line hr hq.ruling
  have hh : omitOn a S g = omitOn a S (s \ u) := by
    rw [h.zone.ruling_eq (show omitOn a S g ≤ S from inf_le_left) hd hl hr,
      h.zone.ruling_eq hq.small hq.planeJ hq.line hq.ruling,he]
  have hw : omitOn a S g ≤ omitOn a S w := by
    intro X hx
    refine ⟨hx.1,mem_perp_hull.mpr fun i hi => ?_⟩
    exact (h.decompose.le hi).elim (mem_perp_hull.mp hx.2 i)
      (mem_perp_hull.mp (hh.le hx).2 i)
  have := finrank_mono hw;have := read_sum a S w;have := h.all;have := h.dim
  unfold omitOn at *;omega

end FyWide

end

structure FyTopSeven (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S T : Family F₃)
    (u g w : Set I) (L : Lines F₃) : Prop extends FyWide a b c s P S T u g w where
  k6 : finrank F₃ (relations a c S T s) = 6
  line : finrank F₃ L = 1
  top_row : omitOn a S g ≤ byRows L

namespace FyTopSeven

variable (h : FyTopSeven a b c s P S T u g w L)
include h

theorem data :
    finrank F₃ (omitOn a S g) = 2 ∧ g.ncard = 7 ∧ (s \ u).ncard = 3 ∧ w.ncard = 10 ∧
    active a (omitOn a S g) = s \ g ∧ (active a (omitOn a S g)).ncard = 10 := by
  obtain ⟨_,hd,_⟩ := h.sdim h.k6
  have hh := h.caps.pencil' h.formula h.line h.top_row hd.ge (.refl _)
  have := Set.ncard_mono (h.on_subset g)
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub_g.trans h.sub)
  have := h.size;have := h.length;have := h.ten;have hs : ¬ 4 ≤ (s \ u).ncard := h.top_four h.k6 h.line h.top_row
  exact ⟨hd,by omega,by omega,by omega,Set.eq_of_subset_of_ncard_le (h.on_subset g) (by omega),by omega⟩

theorem least : LeastSupport a (omitOn a S g) := by
  intro a' b' c' h'
  rw [h.data.2.2.2.2.2]
  exact h.caps.pencil' h' h.line h.top_row h.data.1.ge (.refl _)

theorem side (hi : i ∈ s \ u) : i ∈ active a (omitOn a S g) :=
  h.data.2.2.2.2.1.ge ⟨hi.1,fun hg => hi.2 (h.sub_g hg)⟩

theorem variation (hi : i ∈ s \ u) (hj : j ∈ s \ u) (hne : i ≠ j) :
    ∃ Y, (i ∈ seen b Y ∨ j ∈ seen b Y) ∧
      ∀ X ∈ omitOn a S g, seen a X ∩ seen b Y ⊆ {i,j} := by
  let t := g ∪ ({i,j} : Set I)
  have ht : t ⊆ w := Set.union_subset_union (.refl _) (Set.pair_subset_iff.mpr ⟨hi,hj⟩)
    |>.trans h.decompose.ge
  have hn : t.ncard = 9 := by
    have hh : Disjoint g {i,j} := Set.disjoint_left.mpr fun k hk hkj =>
      hkj.elim (fun h' => hi.2 (h' ▸ h.sub_g hk)) (fun h' => hj.2 ((show k = j from h') ▸ h.sub_g hk))
    unfold t;rw [Set.ncard_union_eq hh,Set.ncard_pair hne,h.data.2.1]
  have hu := h.shortening ht
  have hh := (h.zone.confined (t := g) (by rw [h.data.2.1];decide)
    (by rw [(h.sdim h.k6).1];decide)).1 (by rw [h.data.2.1];decide)
  obtain ⟨Y,hy,hy'⟩ := outside (A := focus b s t) (B := focus b s g) (by omega)
  have hh : ∀ X ∈ omitOn a S g, seen a X ∩ seen b Y ⊆ {i,j} := by
    intro X hx k hk
    have he : k ∈ t := by_contra fun hn =>
      hk.2 (mem_perp_hull.mp hy _ ⟨h.scope ⟨_,hx.1,hk.1⟩,hn⟩)
    exact he.resolve_left (fun hn => hk.1 (mem_perp_hull.mp hx.2 _ hn))
  refine ⟨Y,by_contra (fun he => hy' (mem_perp_hull.mpr ?_)),hh⟩
  intro k hk
  by_contra hn
  have hkt : k ∈ t := by_contra fun ht => hn (mem_perp_hull.mp hy _ ⟨hk.1,ht⟩)
  exact he ((hkt.resolve_left hk.2).elim (fun h => Or.inl (h ▸ hn))
    (fun h => Or.inr ((show k = j from h) ▸ hn)))

theorem collection (hy : i ∈ seen b Y)
    (hi : i ∈ s \ u) (hj : j ∈ s \ u)
    (ht : ∀ X ∈ omitOn a S g, seen a X ∩ seen b Y ⊆ {i,j})
    (hz : ∀ X ∈ omitOn a S g, X * Y = 0) : False := by
  have hc : i ∈ cell a (omitOn a S g) j := by
    refine ⟨h.side hi,?_⟩
    rintro ⟨X,hx,hX⟩
    have hh := h.formula.inter_relation (X := X) (Y := Y) (t := {i})
      (fun _ hk => (ht X hx.1 hk).resolve_right (fun he =>
        hk.1 ((show _ = j from he).symm ▸ (show trace (a j * X) = 0 from hx.2))))
      ⟨hX,hy⟩ (hz _ hx.1)
    have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
      (mem_hull c (show i ∈ ({i} : Set I) from rfl)))
    rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.count _),← width] at hu
    rw [Set.ncard_singleton] at hh;omega
  obtain ⟨X,hx,hX⟩ := h.side hi
  have hh := FyTen.several h.formula (hz X hx) (Set.ext fun _ => Iff.rfl)
    (FiveSwap.third h.least h.formula ((ht X hx).trans
      (Set.pair_subset_iff.mpr ⟨hc,in_cell (h.side hj)⟩))) ⟨hX,hy⟩ h.count
  have he := Set.ncard_mono (ht X hx)
  have := Set.ncard_insert_le i ({j} : Set I)
  rw [Set.ncard_singleton] at this;omega

theorem pair (hi : i ∈ s \ u) (hj : j ∈ s \ u) (hne : i ≠ j)
    (hx : X ∈ omitOn a S g) (hx0 : X ≠ 0) (hxj : j ∉ seen a X) :
    i ∈ seen a X ∧ cPart (c i) = cPart X := by
  obtain ⟨Y,hy,ht⟩ := h.variation hi hj hne
  have hr := pure_rows h.line h.top_row X hx hx0
  have hxy : X * Y ≠ 0 := by
    intro he
    have hu := fy_zero_cols he
    rw [Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (h.top_row hx))
      ((rPart_dim _).trans (hr.trans h.line.symm))] at hu
    have hz : ∀ U ∈ omitOn a S g, U * Y = 0 :=
      fun U hU => normal_product hu (by rw [normal_normal];exact h.top_row hU)
    rcases hy with hy|hy
    · exact h.collection hy hi hj ht hz
    exact h.collection hy hj hi (fun X hX => by rw [Set.pair_comm];exact ht X hX) hz
  have hh : X * Y = (trace (a i * X) * trace (b i * Y)) • c i := by
    rw [h.formula.output]
    refine Finset.sum_eq_single_of_mem i (mem_univ i) (fun k _ hn => ?_)
    apply smul_eq_zero_of_left
    by_contra h'
    have h₀ : k ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr h')
    have he : k = j := (ht X hx h₀).resolve_left hn
    exact hxj (he ▸ h₀.1)
  have h₀ : trace (a i * X) * trace (b i * Y) ≠ 0 :=
    fun hn => hxy (by rw [hh,hn,zero_smul])
  have hc := (Submodule.smul_mem_iff (byCols (cPart X)) h₀).mp (by
    rw [← hh]
    exact cols_sends ((span_singleton_le_iff_mem _ _).mpr (columns X)) (mem_span_singleton_self X) Y)
  exact ⟨(not_or.mp (mt mul_eq_zero.mpr h₀)).1,Submodule.eq_of_le_of_finrank_le
    (cPart_le.mpr hc) (by rw [cPart_dim,cPart_dim,hr];exact rank_nonzero (h.formula.cycle.cycle.live22 h.count _))⟩

theorem impossible : False := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := (Set.two_lt_ncard_iff (s := s \ u)).mp
    (by rw [h.data.2.2.1];decide)
  let J := omitOn a S g
  have hh (i) (hi : i ∈ s \ u) : ∃ X ∈ J, X ≠ 0 ∧ i ∉ seen a X := by
    have := dim_cut a J (h.side hi)
    have he : finrank F₃ J = 2 := h.data.1
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := cut a J i) (by unfold cut;omega)
    exact ⟨X,hx.1,hx0,not_not.mpr hx.2⟩
  obtain ⟨X,hx,hx0,hxj⟩ := hh _ hj
  obtain ⟨Y,hy,hy0,hyk⟩ := hh _ hk
  have hu := (h.pair hi hj hij hx hx0 hxj).2.symm.trans (h.pair hi hk hik hy hy0 hyk).2
  have he := (h.pair hj hk hjk hy hy0 hyk).1
  have ha : Apart F₃ X Y := ⟨hx0,fun h => hxj ((active_line a X).le (seen_active a h he))⟩
  have hc : J ≤ byCols (cPart Y) := by
    unfold J
    rw [← ha.basis h.data.1 hx hy]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (by rw [← hu];exact columns _))
      ((span_singleton_le_iff_mem _ _).mpr (columns _))
  have hl := column_ruling_dim ((cPart_dim _).trans (pure_rows h.line h.top_row Y hy hy0)) hc
  have hd := hl.trans (finrank_mono (right_min.mpr h.top_row))
  change finrank F₃ (omitOn a S g) ≤ finrank F₃ L at hd
  rw [h.line,h.data.1] at hd;omega

end FyTopSeven

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyWide

variable (h : FyWide a b c s P S T u g w)
include h

theorem mixed (hk : finrank F₃ (relations a c S T s) = 6) :
    2 ≤ finrank F₃ (rightDirs (omitOn a S g)) := by
  have hh := finrank_mono (right_min.mp (le_refl (rightDirs (omitOn a S g))))
  rw [rows_dim] at hh
  change finrank F₃ (omitOn a S g) ≤ 3 * finrank F₃ (rightDirs (omitOn a S g) : Lines F₃) at hh
  have he := (h.sdim hk).2.1
  by_contra! hsmall
  have hd : finrank F₃ (rightDirs (omitOn a S g) : Lines F₃) = 1 := by omega
  exact FyTopSeven.impossible ⟨h,hk,hd,right_min.mp le_rfl⟩

theorem at_six_case (hk : finrank F₃ (relations a c S T s) = 6) :
    6 ≤ g.ncard ∧ g.ncard ≤ 7 ∧ readWidth a S g = 3 ∧
    finrank F₃ (omitOn a S g) = 2 ∧ finrank F₃ (rightDirs (omitOn a S g)) = 2 ∧
    focus b s g ≤ byCols (normal (rightDirs (omitOn a S g))) ∧
    (w.ncard = 10 ∧ g.ncard = 6 ∧ (s \ u).ncard = 4 ∨
     w.ncard = 10 ∧ g.ncard = 7 ∧ (s \ u).ncard = 3 ∨
     w.ncard = 11 ∧ g.ncard = 7 ∧ (s \ u).ncard = 4) := by
  obtain ⟨hr,hd,hu⟩ := h.sdim hk
  have := h.numbers;have := h.lift (t := g) (.refl _)
  let L : Lines F₃ := rightDirs (omitOn a S g)
  have he : 2 ≤ finrank F₃ L := h.mixed hk
  have hh : focus b s g ≤ byCols (normal L) := h.focus_cols _
  have hx := finrank_mono hh;rw [cols_dim] at hx
  have h₀ := normal_dim L
  change finrank F₃ L + finrank F₃ (normal L : Lines F₃) = 3 at h₀
  have h₂ : finrank F₃ L = 2 := by omega
  have h₇ : g.ncard ≤ 7 := by
    by_contra! hn
    have hv := Submodule.eq_of_le_of_finrank_le hh (by rw [cols_dim,normal_line h₂];omega)
    have hw := h.caps.ruling16 h.min h.formula.cycle h.count (normal_line h₂)
      (s := sᶜ ∪ g) (by rw [← hv];exact focus_scope _ _ _)
    have := Set.ncard_union_le sᶜ g;have := h.inside;omega
  exact ⟨by omega,h₇,hr,hd,h₂,hh,by have := h.length;omega⟩

end FyWide

end

end Lemmata.MatmulRank23.Ternary
