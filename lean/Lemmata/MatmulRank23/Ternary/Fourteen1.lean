module

public import Lemmata.MatmulRank23.Ternary.NineLabels1

/-!
# The second cut through a ruling (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule
open scoped Classical

noncomputable section

/-- Estimates after excluding ruling pencils on eight positions. -/
structure CqCaps (I : Type) [Fintype I] : Prop extends CpCaps I where
  physical8 : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard ≤ 8
  eight : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard = 8 →
    hull a s = byRows P ∧ ∃ X Y : M F₃, X.rank = 1 ∧ Y.rank = 1 ∧ (X + Y).rank = 2 ∧
      perp (hull c sᶜ) = F₃ ∙ X ⊔ F₃ ∙ Y
  triple11 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 3 ≤ finrank F₃ S →
    active a S ⊆ s → 11 ≤ s.ncard
  four14 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 4 ≤ finrank F₃ S →
    active a S ⊆ s → 14 ≤ s.ncard
  five17 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 5 ≤ finrank F₃ S →
    active a S ⊆ s → 17 ≤ s.ncard
  pencil10 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 1 → S ≤ byCols P → 2 ≤ finrank F₃ S →
    active a S = s → 10 ≤ s.ncard ∧ (s.ncard = 10 → width c s = 6 ∧ width b s = 7)

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Cq

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- A block hyperplane missing six places. The underlying square has
support s, possibly smaller by one or two places. -/
structure Slice (a b c : I → M F₃) (u s : Set I) (P Q : Lines F₃) : Prop
    extends Five.SquareFrame a b c u s P Q where
  count : Fintype.card I ≤ 22
  caps : CpCaps I
  size : u.ncard = 6
  outer : uᶜ.ncard = 16

theorem slice_of_small (hc : CpCaps I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : 5 ≤ finrank F₃ S) (ha : active a S ⊆ s) (hs : s.ncard ≤ 16) :
    ∃ t Q, Slice a b c sᶜ t P Q := by
  have ht := h.panel_five hn hp hl hd ha
  have hh : S ≤ perp (hull a sᶜ) := by
    exact fun X hx => mem_perp_hull.mpr (fun _ hi => not_ne_iff.mp
      (fun hi' => hi (ha ⟨_,hx,hi'⟩)))
  have hw : width a sᶜ ≥ 4 := by
    have := ncard_parts s
    have := Near.twenty_two h
    have ht := (five_lb I hp hl hd).output (h.computes ha) (cols_sends hl)
    rw [cols_dim,hp] at ht
    have := dim_perp_hull c s
    obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := perp (hull c s)) (by omega)
    have hh := (h.cycle.cycle.gives ((seen_active c hZ).trans (perp_scope _ _))).right_space
    have := finrank_mono hh
    rw [rows_dim,rPart_dim,← width] at this
    have := rank_nonzero hz
    by_contra! hsmall
    have he := (Submodule.eq_of_le_of_finrank_le hh (by
      rw [rows_dim,rPart_dim,← width]
      omega)).ge
    have := Residual.row_cap h hn ((rPart_dim Z).trans (by omega)) he
    omega
  have hS := Submodule.eq_of_le_of_finrank_le hh
    (by have := dim_perp_hull a sᶜ; omega)
  subst S
  obtain ⟨Q,hq,hc'⟩ := Hyper.rectangle_case h hn hp hl hd ((Set.ncard_mono ha).trans hs)
    (by
      rw [perp_cols]
      have := Cp.ruling13' hn h.cycle.cycle (normal_line hp) (.refl _)
      omega)
  have := Near.twenty_two h
  have := dim_perp_hull a sᶜ
  have := ncard_parts s
  exact ⟨_,Q,⟨h,hp,hq,by omega,hl,
    by rw [compl_compl];exact Set.eq_of_subset_of_ncard_le ha (hs.trans (h.panel_five hn hp hl hd (.refl _))),
    hc',rfl⟩,hn,hc,by omega,by rw [compl_compl];omega⟩

/-- Minimal support among formulas, on the given test space. -/
structure Focused (a : I → M F₃) (s : Set I) (S : Family F₃) : Prop where
  scope : active a S = s
  lower : ∀ ⦃d e f : I → M F₃⦄, Formula d e f → s.ncard ≤ (active d S).ncard

namespace Focused

theorem no_loss (h : Focused a s S) (hi : i ∈ s)
    {d e f : I → M F₃} (hf : Formula d e f)
    (he : ∀ j, j ≠ i → d j = a j) (hz : ∀ X ∈ S, trace (d i * X) = 0) : False := by
  have ht : active d S ⊆ s \ {i} := by
    rintro j ⟨X,hX,hj⟩
    have hji : j ≠ i := by rintro rfl;exact hj (hz X hX)
    exact ⟨h.scope.le ⟨X,hX,by change trace (a j * X) ≠ 0;rwa [← he j hji]⟩,hji⟩
  have := (h.lower hf).trans (Set.ncard_mono ht)
  have := delete_size hi
  omega

theorem b_ne (h : Focused a s S) (hf : Formula a b c) (hi : i ∈ s) : b i ≠ 0 :=
  fun hb => h.no_loss hi (hf.erase_zero hb) (by simp_all) (by simp)

theorem b_apart (h : Focused a s S) (hf : Formula a b c) (hi : i ∈ s)
    (hj : j ∈ cell a S i) (hne : i ≠ j) : Apart F₃ (b j) (b i) := by
  refine ⟨h.b_ne hf (h.scope.le hj.1),?_⟩
  intro hb
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  obtain ⟨r,hr⟩ := cell_ratio (h.scope.ge hi) hj
  exact h.no_loss hi (hf.pair_move hne hd.symm r)
    (fun _ hn => ite_eq_right hn) (by rwa [ite_eq_left rfl])

theorem three (h : Focused a s S) (hf : Formula a b c) (ht : t ⊆ s)
    (hs : ∀ i ∈ t, ∀ j ∈ t, j ∈ cell a S i)
    (hw : width b t < t.ncard) : 3 ≤ t.ncard := by
  by_contra! hsmall
  have ht0 : t.Nonempty := by by_contra h'; rw [Set.not_nonempty_iff_eq_empty.mp h',Set.ncard_empty] at hw;omega
  obtain ⟨i,hi⟩ := ht0
  have hb : 1 ≤ width b t := by
    rw [← finrank_span_singleton (K := F₃) (h.b_ne hf (ht hi))]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ t, i ≠ j := by
    by_contra! hnone
    have := Set.ncard_mono (show t ⊆ {i} from fun _ hj => (hnone _ hj).symm)
    rw [Set.ncard_singleton] at this
    omega
  have hh : 2 ≤ width b t := by
    rw [← (h.b_apart hf (ht hi) (hs i hi j hj) hij).dim]
    exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)))
  omega

end Focused

end

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}

section

include H

theorem upper : s.ncard ≤ 16 :=
  (Set.ncard_mono H.subset).trans H.outer.le

theorem lower : 14 ≤ s.ncard :=
  H.caps.square14 H.formula H.left H.right H.scope.le

theorem focused : Focused a uᶜ (perp (hull a u)) :=
  ⟨H.full,fun _ _ _ h => H.outer.le.trans
    (h.panel_five H.count H.left H.block H.dim.ge (.refl _))⟩

theorem same_missing (hi : i ∈ uᶜ \ s) (hj : j ∈ uᶜ \ s) :
    j ∈ cell a (perp (hull a u)) i := by
  have hc : rectangle P Q = cut a (perp (hull a u)) i := by
    refine Submodule.eq_of_le_of_finrank_le
      (fun X hX => ⟨H.incl hX,not_ne_iff.mp (fun h => hi.2 (H.scope.le ⟨X,hX,h⟩))⟩) ?_
    have := dim_cut a _ (H.full.ge hi.1)
    rw [H.dim] at this
    rw [rect_dim H.left,H.right]
    unfold cut;omega
  exact ⟨H.full.ge hj.1,by rw [← hc,H.scope];exact hj.2⟩

theorem same_c : hull c s = hull c uᶜ := by
  refine le_antisymm (hull_mono c H.subset) ?_
  rw [← perp_perp (hull c s),← perp_perp (hull c uᶜ)]
  apply perp_anti
  intro Z hZ
  have hz : Z ∈ perp (byCols P) := perp_anti
    (H.short.has_plane H.left inf_le_left (by rw [rect_dim H.left,H.right])) hZ
  refine mem_perp_hull.mpr fun i hi => by_contra fun he => ?_
  obtain ⟨X,hX,hx⟩ := H.full.ge hi
  have hs : seen c Z ∩ seen a X ⊆ uᶜ \ s := by
    exact fun _ hh => ⟨H.full.le ⟨_,hX,hh.2⟩,fun hs => hh.1 (mem_perp_hull.mp hZ _ hs)⟩
  have hw := H.formula.cycle.cycle.inter_relation hs ⟨he,hx⟩ (perp_cols_mul hz (H.block hX))
  have := H.focused.three H.formula Set.sdiff_subset (fun _ hi _ hj => H.same_missing hi hj) hw
  have := Set.ncard_sdiff_add_ncard_of_subset H.subset
  have := H.lower
  have := H.outer
  omega

theorem c_full : width c s = 8 ∧ width c uᶜ = 8 := by
  have hc := H.long.has_plane H.left H.block (by rw [H.dim];decide)
  have ht : 8 ≤ width c uᶜ := by
    by_contra! hsmall
    have := dim_perp_hull c uᶜ
    have := H.formula.cycle.cycle.panel_pencil H.count (normal_line H.left)
      (perp_hull_le_rows hc) (by omega) (perp_scope c uᶜ)
    rw [compl_compl,H.size] at this
    omega
  have hf := (five_lb I H.left H.block H.dim.ge).output H.long (cols_sends H.block)
  rw [H.outer,cols_dim,H.left] at hf
  rw [width,H.same_c,← width]
  omega

theorem cutSquare : SquareCut a b c u s P Q where
  toSquareFrame := H.toSquareFrame
  tight := by rw [H.c_full.1,H.outer]
  four hl hd ha := by
    have := H.caps.four13 H.formula H.left hl hd ha
    have := H.outer
    omega
  ruling hv := by
    have := Cp.ruling13' H.count H.formula.cycle.cycle (normal_line H.left) hv
    have := H.c_full.1
    have := H.size
    omega

theorem square : Square a b c s P Q := H.cutSquare.square

theorem b_dim : width b s + 7 = s.ncard := by
  have := H.square.count
  have := H.c_full.1
  omega

theorem many : 7 ≤ (s ∩ active c (perp (byCols P))).ncard := by
  have := H.cutSquare.many
  have := H.c_full.1
  omega

theorem ruling :
    13 ≤ (active b (byCols (normal Q))).ncard :=
  Cp.ruling13 H.count H.formula.cycle (normal_line H.right) (.refl _)

theorem lower_inter (t : Set I) :
    t.ncard ≤ (t ∩ active b (byCols (normal Q))).ncard + 9 := by
  have he := Set.ncard_union_add_ncard_inter t (active b (byCols (normal Q)))
  have ht := Set.ncard_mono (Set.subset_univ (t ∪ active b (byCols (normal Q))))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at ht
  have := H.ruling
  have := H.count
  omega

theorem reads :
    readWidth b (byCols (normal Q)) s + 13 = s.ncard := by
  have := H.b_dim
  have he := read_sum b (byCols (normal Q)) s
  rw [inf_eq_right.mpr (perp_hull_le_cols H.square.rows),cols_dim,normal_line H.right] at he
  have := dim_perp_hull b s
  omega

theorem capacity (hi : i ∈ s) :
    (cell a (rectangle P Q) i).ncard + 10 ≤ s.ncard := by
  let G := cell a (rectangle P Q) i
  have hh := dim_cut a (rectangle P Q) (H.scope.ge hi)
  rw [rect_dim H.left,H.right] at hh
  have hu : active a (cut a (rectangle P Q) i) ⊆ s \ G :=
    fun k hk => ⟨H.scope.le (active_mono _ cut_le hk),fun h => h.2 hk⟩
  have := H.caps.triple10 H.formula H.left
    (S := cut a (rectangle P Q) i) (cut_le.trans inf_le_left) (by unfold cut;omega) hu
  have := Set.ncard_sdiff_add_ncard_of_subset (show G ⊆ s from cell_sub_active.trans H.scope.le)
  unfold G at *
  omega

theorem cell_threshold (hi : i ∈ s) :
    (cell a (rectangle P Q) i).ncard ≤
      3 + readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) ∧
      (cell a (rectangle P Q) i).ncard + width c (s \ cell a (rectangle P Q) i) ≤
        10 + readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) := by
  let G := cell a (rectangle P Q) i
  obtain ⟨hz,hg⟩ := H.cutSquare.cell_outside hi
  change G.ncard + width c (s \ G) + 6 ≤ _ + readWidth b _ G at hg
  change byCols P ≤ hull c (s \ G) at hz
  have heq := Set.ncard_sdiff_add_ncard_of_subset (show G ⊆ s from cell_sub_active.trans H.scope.le)
  have hw : 7 ≤ width c (s \ G) := by
    have hn : G.ncard + 10 ≤ s.ncard := H.capacity hi
    by_contra! hsmall
    have hl := (Submodule.eq_of_le_of_finrank_le hz (by
      rw [cols_dim,H.left];exact Nat.le_of_lt_succ hsmall)).ge
    have := Cp.physical9' H.count H.formula.cycle.cycle H.left hl
    omega
  have := H.outer
  change G.ncard ≤ 3 + readWidth b _ G ∧ G.ncard + width c (s \ G) ≤ 10 + readWidth b _ G
  omega

end

/-- Minimal support of a square sitting in such a block hyperplane. -/
def Optimal (I : Type) [Fintype I] (s : Set I) :=
  ∀ ⦃a b c : I → M F₃⦄ ⦃u t : Set I⦄ ⦃P Q : Lines F₃⦄,
    Slice a b c u t P Q → s.ncard ≤ t.ncard

section

include H

theorem optimize :
    ∃ (a b c : I → M F₃) (u s : Set I) (P Q : Lines F₃),
      Slice a b c u s P Q ∧ Optimal I s := by
  let S : Set (Set I) := {w | ∃ a b c u P Q, Slice a b c u w P Q}
  obtain ⟨t,⟨a',b',c',u',P',Q',H'⟩,ht⟩ := S.exists_min_image Set.ncard
    (by toFinite_tac) ⟨s,a,b,c,u,P,Q,H⟩
  exact ⟨a',b',c',u',t,P',Q',H',fun _ _ _ _ _ _ _ h' => ht _ ⟨_,_,_,_,_,_,h'⟩⟩

theorem change_outside
    {a' b' c' : I → M F₃} (h : Formula a' b' c') (he : Set.EqOn a' a u) :
    Slice a' b' c' u (active a' (rectangle P Q)) P Q := by
  have hh : hull a' u = hull a u := by rw [hull,hull,Set.EqOn.image_eq he]
  have hs : active a' (perp (hull a u)) ⊆ uᶜ := by
    conv => lhs;rw [← hh]
    exact perp_scope a' u
  have ht := h.panel_five H.count H.left H.block H.dim.ge (Set.Subset.refl _)
  have he' := Set.eq_of_subset_of_ncard_le hs (H.outer.le.trans ht)
  exact ⟨⟨h,H.left,H.right,by rw [hh];exact H.dim,by rw [hh];exact H.block,
      by rwa [hh],by rw [hh];exact H.incl,rfl⟩,H.count,H.caps,H.size,H.outer⟩

theorem minimal (hm : Optimal I s)
    {a' b' c' : I → M F₃} (h : Formula a' b' c') (he : Set.EqOn a' a u) :
    s.ncard ≤ (active a' (rectangle P Q)).ncard := hm (H.change_outside h he)

theorem no_reduce (hm : Optimal I s)
    {a' b' c' : I → M F₃} (h : Formula a' b' c') (hi : i ∈ s)
    (he : ∀ j, j ≠ i → a' j = a j) (hz : ∀ X ∈ rectangle P Q, trace (a' i * X) = 0) : False := by
  have hh := H.minimal hm h (fun j hj => he j (fun h => H.subset hi (h ▸ hj)))
  have ht : active a' (rectangle P Q) ⊆ s \ {i} := by
    rintro j ⟨X,hX,hj⟩
    have hji : j ≠ i := by rintro rfl;exact hj (hz X hX)
    exact ⟨H.scope.le ⟨X,hX,by change trace (a j * X) ≠ 0;rwa [← he j hji]⟩,hji⟩
  have := hh.trans (Set.ncard_mono ht)
  have := delete_size hi
  omega

theorem b_ne (hm : Optimal I s) (hi : i ∈ s) : b i ≠ 0 :=
  fun hb => H.no_reduce hm (H.formula.erase_zero hb) hi (by simp_all)
    (by simp)

theorem b_apart (hm : Optimal I s) (hi : i ∈ s)
    (hj : j ∈ cell a (rectangle P Q) i) (hne : i ≠ j) : Apart F₃ (b j) (b i) := by
  refine ⟨H.b_ne hm (H.scope.le hj.1),?_⟩
  intro hb
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  obtain ⟨t,ht⟩ := cell_ratio (H.scope.ge hi) hj
  exact H.no_reduce hm (H.formula.pair_move hne hd.symm t) hi
    (fun _ hn => ite_eq_right hn) (by rwa [ite_eq_left rfl])

theorem c_ne (hm : Optimal I s) (hi : i ∈ s) :
    c i ≠ 0 := by
  intro hc
  exact H.no_reduce hm (H.formula.flip.erase_zero (show flipList c i = 0 by
    simp [flipList,hc])).flip hi (by intro j hj;simp [flipList,hj]) (by simp [flipList])

theorem c_apart (hm : Optimal I s) (hi : i ∈ s)
    (hj : j ∈ cell a (rectangle P Q) i) (hne : i ≠ j) : Apart F₃ (c j) (c i) := by
  refine ⟨H.c_ne hm (H.scope.le hj.1),?_⟩
  intro hc
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hc
  obtain ⟨t,ht⟩ := cell_ratio (H.scope.ge hi) hj
  apply H.no_reduce hm (H.formula.flip.pair_move hne
    (show flipList c i = d • flipList c j by simp [flipList,← hd]) t).flip hi
  · intro j hj;simp [flipList,hj]
  simpa only [flipList,ite_true,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_transpose] using ht

end

abbrev group (a : I → M F₃) (P Q : Lines F₃) (i : I) := cell a (rectangle P Q) i
abbrev weight (a b : I → M F₃) (P Q : Lines F₃) (i : I) :=
  readWidth b (byCols (normal Q)) (group a P Q i)

include H

theorem sub (i : I) : group a P Q i ⊆ s :=
  cell_sub_active.trans H.scope.le

theorem sizes (hm : Optimal I s)
    (hi : i ∈ s) (hw : 1 ≤ weight a b P Q i) :
    (group a P Q i).ncard = 3 ∧ weight a b P Q i = 1 ∨
    4 ≤ (group a P Q i).ncard ∧ (group a P Q i).ncard ≤ 5 ∧
      (group a P Q i).ncard = 3 + weight a b P Q i ∧
      width c (s \ group a P Q i) ≤ 7 := by
  let G := group a P Q i
  have hh : weight a b P Q i + width c G ≤ G.ncard := H.cutSquare.cell_cost hi
  have ht := H.cell_threshold hi
  have hu := H.upper
  have he := H.capacity hi
  have hi' : i ∈ G := in_cell (H.scope.ge hi)
  have hc : 1 ≤ width c G := by
    rw [← finrank_span_singleton (K := F₃) (H.c_ne hm hi)]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hi'))
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ G, i ≠ j := by
    by_contra! hsmall
    have := Set.ncard_mono (show G ⊆ {i} from fun j hj => (hsmall j hj).symm)
    rw [Set.ncard_singleton] at this
    omega
  have hc' : 2 ≤ width c G := by
    rw [← (H.c_apart hm hi hj hij).dim]
    exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hi')))
  have hm' : 4 ≤ G.ncard → 2 * weight a b P Q i + 1 ≤ G.ncard := by
    intro hg
    obtain ⟨L,_,hl⟩ := H.cutSquare.special
    have hx : 1 ≤ readWidth c (perp (byCols L)) G := by
      by_contra! hsmall
      have hh := (read_zero _ _ _).mp (Nat.lt_one_iff.mp hsmall)
      have hc : hull c G ≤ byCols L := by
        rw [← perp_perp (byCols L)]
        exact hull_le.mpr fun _ hk => inactive.mp (hh hk)
      have := Residual.col_cap H.formula.cycle.cycle H.count hl.1 hc
      omega
    have hh' : weight a b P Q i + readWidth c (perp (byCols L)) G ≤ width c G :=
      H.cutSquare.savings hl (fun _ hY => H.cutSquare.full_piece hY i)
    omega
  unfold weight G group at *
  omega

theorem fifteen : 15 ≤ s.ncard := by
  by_contra! hsmall
  have := H.lower_inter s
  have := H.cutSquare.cover (t := s) (d := 4) (.refl _) (by intro i hi;have := H.capacity hi;omega)
  have := H.reads
  omega

theorem outside_cell (hi : i ∈ s) :
    ∃ k ∈ s \ group a P Q i, c k ∉ byCols P := by
  by_contra! hsmall
  have hh : s ∩ active c (perp (byCols P)) ⊆ group a P Q i := by
    intro k hk
    by_contra hn
    obtain ⟨Z,hZ,hz⟩ := hk.2
    exact hz (mem_perp'.mp hZ _ (hsmall k ⟨hk.1,hn⟩))
  have := H.many.trans (Set.ncard_mono hh)
  have := H.capacity hi
  have := H.upper
  unfold group at *;omega

theorem private_const (hi : i ∈ s)
    (hz : Z ∈ perp (byCols P)) (ht : uᶜ ∩ seen c Z ⊆ group a P Q i)
    (hj : j ∈ uᶜ ∩ seen c Z) (hl : l ∈ uᶜ ∩ seen c Z)
    (hx : X ∈ perp (hull a u)) (hxj : trace (a j * X) = 0) : trace (a l * X) = 0 := by
  by_cases hlj : l = j
  · rwa [hlj]
  obtain ⟨k,hk,hck⟩ := H.outside_cell hi
  have hkj : k ≠ j := by rintro rfl;exact hk.2 (ht hj)
  have hlk : l ≠ k := by rintro rfl;exact hk.2 (ht hl)
  let c' := along (c j) Z ∘ c
  have hs : SendsTo (rectangle P Q) (byCols P) := cols_sends inf_le_left
  have hjs := H.sub i (ht hj)
  have hc : Computes a b c' (s \ {j}) (rectangle P Q) := H.short.move hs hz hj.2
  have hk' : c' k ∉ byCols P := by
    have hh : trace (c k * Z) = 0 := by_contra fun hn => hk.2 (ht ⟨H.subset hk.1,hn⟩)
    simp only [c',Function.comp_apply,along_apply,trace_mul_comm Z (c k),hh,
      zero_div,zero_smul,sub_zero]
    exact hck
  obtain ⟨W,hW,hkW⟩ := separator hk'
  let r := (s \ {j}) \ {k}
  let v : I → F₃ := fun i => trace (a i * X) * trace (c i * Z)
  let t := uᶜ
  obtain ⟨D,hD,hiD⟩ := H.scope.ge hi
  have hrel := Panel.cross_rel (s := r) (t := t) (v := v) (b := b)
    (Set.Subset.trans Set.sdiff_subset (Set.sdiff_subset.trans H.subset)) (H.scope.ge hi)
    hD hiD (fun Y => by
      rw [← Panel.output_rel H.long (cols_sends H.block) hz hx Y]
      refine Finset.sum_congr rfl fun _ _ => ?_
      unfold v;ring) (by
      intro k' hk' hv'
      have hG := ht (show k' ∈ uᶜ ∩ seen c Z from ⟨hk',right_ne_zero_of_mul hv'⟩)
      refine ⟨⟨⟨H.sub _ hG,?_⟩,?_⟩,hG⟩
      · intro he
        subst_vars
        exact left_ne_zero_of_mul hv' hxj
      intro he
      exact hk.2 ((show k' = k from he) ▸ hG))
  have he := irreducible (square_lb I H.left H.right) (hc.move hs hW hkW) inf_le_right
    (Set.sdiff_subset.trans (Set.sdiff_subset.trans H.scope.ge)) (by
      rw [width,hc.other_hull hs ⟨hk.1,hkj⟩ (H.scope.ge hk.1) hk',
        H.short.other_hull hs hjs (H.scope.ge hjs)
          (fun h => hj.2 (mem_perp'.mp hz _ h)),← width,H.right]
      have := H.b_dim
      have := delete_size hjs
      have := delete_size (show k ∈ s \ {j} from ⟨hk.1,hkj⟩)
      omega) hrel (show l ∈ r from ⟨⟨H.sub i (ht hl),hlj⟩,hlk⟩)
  exact by_contra fun hn => div_ne_zero (mul_ne_zero hn hl.2) (cell_seen hD hiD (ht hl)) he

theorem private_three (hm : Optimal I s)
    (hi : i ∈ s) (hz : Z ∈ perp (byCols P))
    (ht : uᶜ ∩ seen c Z ⊆ group a P Q i)
    (hj : j ∈ uᶜ ∩ seen c Z) :
    (uᶜ ∩ seen c Z).ncard = 3 ∧
      ∀ k ∈ uᶜ ∩ seen c Z, ∀ X ∈ cut a (perp (hull a u)) j, trace (a k * X) = 0 := by
  let J := uᶜ ∩ seen c Z
  have hh : J.ncard ≤ 3 := H.cutSquare.small Set.inter_subset_left
    (fun _ hk _ hl X hx => ⟨H.private_const hi hz ht hk hl hx,H.private_const hi hz ht hl hk hx⟩)
  have he : width b J < J.ncard := by
    obtain ⟨X,hx,hxi⟩ := H.scope.ge hi
    have hu : seen c Z ∩ seen a X ⊆ J :=
      fun _ hk => ⟨H.subset (H.scope.le ⟨X,hx,hk.2⟩),hk.1⟩
    exact H.formula.cycle.cycle.inter_relation hu ⟨hj.2,cell_seen hx hxi (ht hj)⟩
      (perp_cols_mul hz hx.1)
  have hj' := H.sub i (ht hj)
  have he' : 1 ≤ width b J := by
    rw [← finrank_span_singleton (K := F₃) (H.b_ne hm hj')]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
  obtain ⟨k,hk,hjk⟩ : ∃ k ∈ J, j ≠ k := by
    by_contra! hsmall
    have := Set.ncard_mono (show J ⊆ {j} from fun k hk => (hsmall k hk).symm)
    rw [Set.ncard_singleton] at this
    omega
  have he'' : 2 ≤ width b J := by
    rw [← (H.b_apart hm hj' ((cell_eq (ht hj)).le (ht hk)) hjk).dim]
    exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj)))
  exact ⟨show J.ncard = 3 by omega,fun _ hk _ hX =>
    H.private_const hi hz ht hj hk hX.1 hX.2⟩

theorem large (hm : Optimal I s)
    (hi : i ∈ s) (hg : 4 ≤ (group a P Q i).ncard) :
    ∃ Z ∈ perp (byCols P), uᶜ ∩ seen c Z ⊆ group a P Q i ∧ (uᶜ ∩ seen c Z).Nonempty := by
  have ht := H.cell_threshold hi
  have hw : 1 ≤ weight a b P Q i := by unfold weight group at *;omega
  have hc : width c (s \ group a P Q i) ≤ 7 := by
    rcases H.sizes hm hi hw with ⟨h,_⟩|⟨_,_,_,h⟩
    · omega
    exact h
  obtain ⟨X,hX,hx⟩ := outside (A := perp (hull c (s \ group a P Q i)))
    (B := perp (hull c s)) (by
      have := dim_perp_hull c (s \ group a P Q i)
      have := dim_perp_hull c s
      have := H.c_full.1;omega)
  have hx' : X ∈ perp (byCols P) := by
    have hs : active a (cut a (rectangle P Q) i) ⊆ s \ group a P Q i :=
      fun k hk => ⟨H.scope.le (active_mono _ cut_le hk),fun h => h.2 hk⟩
    have hd := dim_cut a (rectangle P Q) (H.scope.ge hi)
    rw [rect_dim H.left,H.right] at hd
    exact perp_anti (square_left H.left H.right (H.formula.computes hs)
      cut_le (by unfold cut;omega)) hX
  refine ⟨X,hx',fun k hk => ?_,?_⟩
  · have hs : k ∈ s := (H.cutSquare.extras_active ⟨X,hx',hk.2⟩).resolve_right hk.1
    exact by_contra fun hn => hk.2 (mem_perp_hull.mp hX _ ⟨hs,hn⟩)
  exact by_contra fun hn => hx (mem_perp_hull.mpr fun k hk =>
    by_contra fun h => hn ⟨k,H.subset hk,h⟩)

theorem private_read (hi : i ∈ s)
    (hc : width c (s \ group a P Q i) ≤ 7) :
    ∃ Z ∈ perp (byCols P), uᶜ ∩ seen c Z ⊆ group a P Q i ∧ (uᶜ ∩ seen c Z).Nonempty := by
  obtain ⟨X,hX,hx⟩ := outside (A := perp (hull c (s \ group a P Q i)))
    (B := perp (hull c s)) (by
      have := dim_perp_hull c (s \ group a P Q i)
      have := dim_perp_hull c s
      have := H.c_full.1;omega)
  have hx' : X ∈ perp (byCols P) := by
    have hs : active a (cut a (rectangle P Q) i) ⊆ s \ group a P Q i :=
      fun k hk => ⟨H.scope.le (active_mono _ cut_le hk),fun h => h.2 hk⟩
    have hd := dim_cut a (rectangle P Q) (H.scope.ge hi)
    rw [rect_dim H.left,H.right] at hd
    exact perp_anti (square_left H.left H.right (H.formula.computes hs)
      cut_le (by unfold cut;omega)) hX
  refine ⟨X,hx',fun k hk => ?_,?_⟩
  · have hs : k ∈ s := (H.cutSquare.extras_active ⟨X,hx',hk.2⟩).resolve_right hk.1
    exact by_contra fun hn => hk.2 (mem_perp_hull.mp hX _ ⟨hs,hn⟩)
  exact by_contra fun hn => hx (mem_perp_hull.mpr fun k hk =>
    by_contra fun h => hn ⟨k,H.subset hk,h⟩)

theorem private_output (hi : i ∈ s)
    (hy : Y ∈ byCols (normal Q))
    (hv' : Y ≠ 0) :
    ∃ X ∈ perp (hull a u), trace (a i * X) = 0 ∧ X * Y ≠ 0 := by
  obtain ⟨L,_,hL,W,hW,hf⟩ := H.cutSquare.special
  obtain ⟨Z,hZ,hz⟩ := H.scope.ge hi
  let d := trace (a i * W) / trace (a i * Z)
  refine ⟨W - d • Z,sub_mem hW (smul_mem _ _ (H.incl hZ)),?_,?_⟩
  · rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self]
  rw [Matrix.sub_mul,Matrix.smul_mul,rows_zero hZ.2 hy,smul_zero,sub_zero]
  let T := byCols (normal Q)
  let f := LinearMap.mulLeft F₃ W
  have he : byCols L = T.map f := Submodule.eq_of_le_of_finrank_le hf
    ((Submodule.finrank_map_le f T).trans (by
      unfold T;rw [cols_dim,cols_dim,hL,normal_line H.right]))
  have hk : T ⊓ f.ker = ⊥ := Submodule.finrank_eq_zero.mp (by
    have hh := dim_map f T
    rw [← he,cols_dim,hL,show finrank F₃ T = 3 from by
      unfold T;rw [cols_dim,normal_line H.right]] at hh
    omega)
  exact fun hh => hv' (hk.le (show Y ∈ T ⊓ f.ker from ⟨hy,hh⟩))

theorem absent (_hi : i ∈ s)
    (hw : 1 ≤ weight a b P Q i) :
    ∃ Y ∈ byCols (normal Q), seen b Y ∩ uᶜ ⊆ group a P Q i ∧
      (seen b Y ∩ uᶜ).Nonempty := by
  have hm : ¬ group a P Q i ⊆ (active b (byCols (normal Q)))ᶜ :=
    fun ht => Nat.not_lt_of_ge ((read_zero _ _ _).mpr ht).le hw
  obtain ⟨j,hj,hJ⟩ := Set.not_subset.mp hm
  obtain ⟨Y,hY,hYj⟩ := not_not.mp hJ
  obtain ⟨V,hV,hv,he⟩ := H.cutSquare.full_piece hY i
  exact ⟨V,hV,hv,j,ne_of_eq_of_ne (he j hj) hYj,H.subset (H.sub _ hj)⟩

theorem different (hi : i ∈ s)
    (hw : 1 ≤ weight a b P Q i) :
    ∃ X ∈ cut a (perp (hull a u)) i, (seen a X ∩ group a P Q i).Nonempty := by
  obtain ⟨Y,hY,hy,j,hj⟩ := H.absent hi hw
  obtain ⟨X,hX,hx,hxY⟩ := H.private_output hi hY
    (by intro h0;exact hj.1 (by rw [h0,Matrix.mul_zero,trace_zero]))
  refine ⟨X,⟨hX,hx⟩,?_⟩
  by_contra hn
  have he : seen a X ∩ seen b Y ⊆ ∅ := by
    intro k hk
    exact (hn ⟨k,hk.1,hy ⟨hk.2,H.full.le (seen_active a hX hk.1)⟩⟩).elim
  have hh := supported_output H.formula he
  rw [hull,Set.image_empty,span_empty,mem_bot] at hh
  exact hxY hh

theorem clean (hm : Optimal I s)
    (hi : i ∈ s) (hw : 1 ≤ weight a b P Q i) (hg : (group a P Q i).ncard = 3) :
    width c (s \ group a P Q i) = 8 := by
  have := (width_mono c (Set.sdiff_subset (s := s) (t := group a P Q i))).trans H.c_full.1.le
  by_contra hne
  obtain ⟨Z,hZ,hz,l,hl⟩ := H.private_read hi (by omega)
  have he := (H.private_three hm hi hZ hz hl).1
  have hu := Set.eq_of_subset_of_ncard_le hz (by omega)
  obtain ⟨X,hX,j,hj⟩ := H.different hi hw
  exact hj.1 (H.private_const hi hZ hz (hu.ge (in_cell (H.scope.ge hi))) (hu.ge hj.2) hX.1 hX.2)

theorem clean_free (hm : Optimal I s)
    (hi : i ∈ s) (hw : 1 ≤ weight a b P Q i) (hg : (group a P Q i).ncard = 3) :
    width b (group a P Q i) = 3 := by
  let G := group a P Q i
  have ha := cols_sends (show rectangle P Q ≤ byCols P from inf_le_left)
  obtain ⟨k,hk,hck⟩ := H.outside_cell hi
  obtain ⟨Z,hZ,hz⟩ := separator hck
  let c' := along (c k) Z ∘ c
  have hc : Computes a b c' (s \ {k}) (rectangle P Q) := H.short.move ha hZ hz
  have hu : ∃ j ∈ (s \ {k}) \ G, c' j ∉ byCols P := by
    by_contra! hsmall
    have hh : hull c (s \ G) ≤ byCols P ⊔ F₃ ∙ c k := by
      refine hull_le.mpr fun j hj => ?_
      by_cases hjk : j = k
      · subst j;exact mem_sup_right (mem_span_singleton_self _)
      have he := hsmall j ⟨⟨hj.1,hjk⟩,hj.2⟩
      simp only [c',Function.comp_apply,along_apply] at he
      exact mem_sup.mpr ⟨_,he,_,smul_mem _ _ (mem_span_singleton_self _),sub_add_cancel _ _⟩
    have := (finrank_mono hh).trans (dim_join _ _)
    rw [cols_dim,H.left,← width,H.clean hm hi hw hg] at this
    have := finrank_span_singleton (K := F₃) (show c k ≠ 0 from fun h => hck (h ▸ zero_mem _))
    omega
  obtain ⟨j,hj,hcj⟩ := hu
  obtain ⟨W,hW,hw'⟩ := separator hcj
  let t := (s \ {k}) \ {j}
  have ht : G ⊆ t :=
    fun m hm => ⟨⟨H.sub _ hm,fun h => hk.2 ((show m = k from h) ▸ hm)⟩,
      fun h => hj.2 ((show m = j from h) ▸ hm)⟩
  have he : width b t = width b s := by
    rw [show t = _ from rfl,width,hc.other_hull ha hj.1 (H.scope.ge hj.1.1) hcj,
      H.short.other_hull ha hk.1 (H.scope.ge hk.1) hck]
  by_contra hne
  have := width_le b (group a P Q i)
  obtain ⟨v,⟨l,hl,hl'⟩,hv,hv'⟩ := unused_relation (show width b G < G.ncard by
    unfold G;omega) ht
  obtain ⟨X,hX,hx⟩ := H.scope.ge hi
  have hh := cross_rel (v := v) (b := b) (Set.Subset.refl t) (H.scope.ge hi) hX hx hv'
    (fun _ hl hv' => ⟨hl,hv _ hv'⟩)
  have he' := irreducible (square_lb I H.left H.right) (hc.move ha hW hw') inf_le_right
    (Set.sdiff_subset.trans (Set.sdiff_subset.trans H.scope.ge)) (by
      change t.ncard + _ ≤ _ + width b t
      rw [he,H.right]
      have := H.b_dim
      have := delete_size hj.1
      have := delete_size hk.1
      unfold t;omega) hh (ht hl)
  exact div_ne_zero hl' (cell_seen hX hx hl) he'

theorem after_pair (hm : Optimal I s)
    (hi : i ∈ s) (hw : 1 ≤ weight a b P Q i) (hg : (group a P Q i).ncard = 3)
    (hj : j ∈ s) (hw' : 1 ≤ weight a b P Q j) (hg' : (group a P Q j).ncard = 3)
    (hne : j ∉ group a P Q i) :
    2 ≤ readWidth c (perp (byCols P)) (s \ (group a P Q i ∪ group a P Q j)) := by
  let t := s \ (group a P Q i ∪ group a P Q j)
  have he : perp (byCols P) ⊓ perp (hull c t) ≤ perp (hull c s) := by
    intro Z hZ
    have hh : s ∩ seen c Z ⊆ group a P Q i ∪ group a P Q j :=
      fun k hk => by_contra fun hn => hk.2 (mem_perp_hull.mp hZ.2 k ⟨hk.1,hn⟩)
    have hji : i ∉ group a P Q j :=
      fun h => hne ((cell_eq h).le (in_cell (H.scope.ge hj)))
    obtain ⟨X,hX,hx⟩ : i ∈ active a (cut a (rectangle P Q) j) :=
      by_contra fun hn => hji ⟨H.scope.ge hi,hn⟩
    have hl : seen c Z ∩ seen a X ⊆ group a P Q i := by
      intro k hk
      exact (hh ⟨H.scope.le ⟨X,hX.1,hk.2⟩,hk.1⟩).resolve_right (fun h => h.2 ⟨X,hX,hk.2⟩)
    have hu : Z ∈ perp (hull c (s \ group a P Q j)) := by
      refine mem_perp_hull.mpr fun k hk => by_contra fun hn => ?_
      have hk' := (hh ⟨hk.1,hn⟩).resolve_right hk.2
      have := H.formula.cycle.cycle.inter_relation hl ⟨hn,cell_seen hX.1 hx hk'⟩
        (perp_cols_mul hZ.1 hX.1.1)
      rw [H.clean_free hm hi hw hg,hg] at this
      omega
    exact (Submodule.eq_of_le_of_finrank_eq (perp_anti (hull_mono c Set.sdiff_subset))
      (show finrank F₃ (perp (hull c s)) = finrank F₃ (perp (hull c (s \ group a P Q j))) by
        have := dim_perp_hull c s
        have := dim_perp_hull c (s \ group a P Q j)
        have := H.c_full.1;have := H.clean hm hj hw' hg';omega)).ge hu
  have := finrank_mono he
  have ht := read_sum c (perp (byCols P)) t
  rw [show finrank F₃ (perp (byCols P)) = 3 by rw [perp_cols,rows_dim,normal_line H.left]] at ht
  have := H.c_full.1
  have := dim_perp_hull c s
  change 2 ≤ readWidth c (perp (byCols P)) t
  omega

theorem kill_two (hi : i ∈ s) (hj : j ∈ s)
    (hne : j ∉ group a P Q i) :
    ∃ S : Family F₃, S ≤ rectangle P Q ∧ finrank F₃ S = 2 ∧
      active a S ⊆ s \ (group a P Q i ∪ group a P Q j) := by
  let T := cut a (rectangle P Q) i
  have he : finrank F₃ T = 3 := by
    have hh := dim_cut a _ (H.scope.ge hi)
    rw [rect_dim H.left,H.right] at hh
    unfold T cut;omega
  have hj' : j ∈ active a T := by_contra fun hn => hne ⟨H.scope.ge hj,hn⟩
  refine ⟨cut a T j,cut_le.trans cut_le,?_,?_⟩
  · have := dim_cut a T hj';unfold cut;omega
  rintro k ⟨X,hX,hx⟩
  exact ⟨H.scope.le ⟨X,hX.1.1,hx⟩,fun h => h.elim
    (fun h => h.2 ⟨X,hX.1,hx⟩) (fun h => h.2 ⟨X,⟨hX.1.1,hX.2⟩,hx⟩)⟩

end Slice

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- A ruling meeting the minimum length thirteen. -/
structure Ray (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends RulingFrame a b c s P where
  caps : CpCaps I
  count : Fintype.card I ≤ 22
  size : s.ncard = 13

namespace Ray

theorem least (h : Ray a b c s P) : LeastSupport a (byCols P) := by
  intro a' b' c' h'
  rw [h.scope,h.size]
  exact Cp.ruling13 h.count h' h.line (.refl _)

theorem sizes (h : Ray a b c s P) : sᶜ.ncard ≤ 9 := by
  have := ncard_parts s
  have := h.count
  have := h.size
  omega

theorem code (h : Ray a b c s P) : width c s = 7 := by
  have := (h.exterior.ruling_width h.line).2.2
  have := h.size
  have := h.sizes
  have := dim_perp_hull c s
  have hx : 3 ≤ finrank F₃ (perp (hull c s)) → 10 ≤ sᶜ.ncard := by
    intro ht
    apply h.caps.triple10 h.formula.cycle.cycle.flip h.plane (flip_subset h.block)
    · rwa [turn_dim]
    rw [flip_active]; exact perp_scope c s
  omega

theorem pencil (h : Ray a b c s P) : finrank F₃ (perp (hull c s)) = 2 := by
  have := dim_perp_hull c s
  have := h.code
  omega

theorem excess (h : Ray a b c s P) : readWidth c (perp (byCols P)) s = 4 := by
  have hh : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim h.common
  rw [h.code,h.line] at hh
  omega

theorem tight (h : Ray a b c s P) :
    width b s + readWidth c (perp (byCols P)) s = s.ncard := by
  rw [h.excess,h.full,h.size]

export TightRay (group)

theorem cap (h : Ray a b c s P) (hi : i ∈ s) : (group a P i).ncard ≤ 5 := by
  have := h.formula.panel_pencil_cols h.count h.line cut_le
    (h.cut_dim hi).ge (h.rest i).le
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size
  omega

theorem split (h : Ray a b c s P) (hi : i ∈ s) :
    width b (group a P i) + readWidth c (perp (byCols P)) (group a P i) =
      (group a P i).ncard ∧
    width b (s \ group a P i) + readWidth c (perp (byCols P)) (s \ group a P i) =
      (s \ group a P i).ncard ∧
    width b s = width b (group a P i) + width b (s \ group a P i) ∧
    readWidth c (perp (byCols P)) s = readWidth c (perp (byCols P)) (group a P i) +
      readWidth c (perp (byCols P)) (s \ group a P i) := by
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  have ht : s \ (s \ group a P i) = group a P i := Set.sdiff_sdiff_cancel_left (h.sub _)
  have hv := h.formula.split_count (cols_sends le_rfl) h.scope (h.rest i) cut_le h.tight hx
    (by rw [ht];exact cell_seen hx hxi)
  rwa [ht] at hv

theorem isolate (h : Ray a b c s P) (hi : i ∈ s) (hz : Z ∈ byRows (normal P)) :
    ∃ W ∈ byRows (normal P), (∀ j ∈ group a P i, trace (c j * W) = trace (c j * Z)) ∧
      s ∩ seen c W ⊆ group a P i := by
  have ht : s \ (s \ group a P i) = group a P i := Set.sdiff_sdiff_cancel_left (h.sub _)
  obtain ⟨W,hW,he,hw⟩ := read_isolate c _ s (s \ group a P i)
    (by rw [ht];exact (h.split hi).2.2.2) (Z := Z) (by rwa [perp_cols])
  rw [ht] at he
  rw [perp_cols] at hW
  exact ⟨W,hW,he,fun j hj => by_contra fun hg => hj.2 (hw _ ⟨hj.1,hg⟩)⟩

theorem directions (h : Ray a b c s P) (hi : i ∈ s) (hw : 3 ≤ width b (group a P i)) :
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ byRows Q = hull b (s \ group a P i) := by
  let T := cut a (byCols P) i
  have hc := h.formula.computes (h.rest i).le
  have hh := (h.split hi).2.2.1
  rw [h.full] at hh
  have hd : finrank F₃ (rightDirs T) = 2 := by
    have := hc.right_dim
    have := column_ruling_dim (S := T) h.line cut_le
    have ht : finrank F₃ T = 2 := h.cut_dim hi
    unfold T at *;omega
  refine ⟨_,hd,Submodule.eq_of_le_of_finrank_le hc.right_dirs ?_⟩
  rw [rows_dim,hd]
  change width b (s \ group a P i) ≤ 6
  omega

theorem section_ne (h : Ray a b c s P) (hs : perp (hull c s) ≤ S)
    (hz : Z ∈ byRows (normal P)) (hz' : Z ∉ S) :
    ∃ i ∈ s, ∃ W ∈ byRows (normal P), W ∉ S ∧ s ∩ seen c W ⊆ group a P i := by
  induction Z using WellFounded.induction
      (measure (fun Z : M F₃ => (s ∩ seen c Z).ncard)).wf with
  | h Z ih =>
    obtain ⟨i,hi,hiz⟩ : (s ∩ seen c Z).Nonempty := by
      by_contra hn
      exact hz' (hs (mem_perp_hull.mpr fun j hj => by_contra fun hh => hn ⟨j,hj,hh⟩))
    obtain ⟨W,hW,he,hf⟩ := h.isolate hi hz
    by_cases hw : W ∈ S
    · have hlt : s ∩ seen c (Z-W) ⊂ s ∩ seen c Z := by
        have hvan (j) (hj : j ∈ group a P i) : trace (c j * (Z-W)) = 0 := by
          rw [Matrix.mul_sub,trace_sub,he j hj,sub_self]
        refine ⟨fun j hj => ⟨hj.1,fun hz' => hj.2 ?_⟩,
          fun hh => (hh ⟨hi,hiz⟩).2 (hvan i (in_cell (h.scope.ge hi)))⟩
        rw [Matrix.mul_sub,trace_sub,show trace (c j * Z) = 0 from hz',
          show trace (c j * W) = 0 from by_contra
            (fun he' => hj.2 (hvan j (hf ⟨hj.1,he'⟩))),sub_self]
      exact ih (Z-W) (Set.ncard_lt_ncard hlt) (sub_mem hz hW) (fun hh => hz' (by
        simpa using add_mem hh hw))
    exact ⟨i,hi,W,hW,hw,hf⟩

/-- A group admitting a defect has three independent long labels.
The remaining exterior positions therefore annihilate a common vector. -/
theorem full_cut (h : Ray a b c s P) (hi : i ∈ s)
    (hw : 3 ≤ width b (group a P i)) :
    4 ≤ (group a P i).ncard ∧ width b (group a P i) = 3 ∧
    ∀ Y : M F₃, s ∩ seen c Y ⊆ s \ group a P i → ¬ Defect a b s Y := by
  obtain ⟨Q,hq,he⟩ := h.directions hi hw
  have ht := h.caps.physical9 h.formula.cycle hq he.ge
  have hh := (h.split hi).2.2.1
  have he' : width b (s \ group a P i) = 6 := by rw [width,← he,rows_dim,hq]
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size
  rw [h.full,he'] at hh
  refine ⟨by omega,by omega,fun Y hY hd => ?_⟩
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line hq];decide)
  apply hx0
  apply (h.formula.defect_width hd hY).2
  intro j hj
  exact mulVec_normal (rows_sub (show Q ≤ normal (F₃ ∙ x) by
    intro v hv u hu
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
    rw [dotProduct_smul,dotProduct_comm,normal_mem.mp hx _ hv,smul_zero])
    (he.ge (mem_hull b hj)))

/-- Two physical planes cannot have the same nine positions. -/
theorem unpaired (h : Ray a b c s P) (hQ : finrank F₃ Q = 2)
    (hb : hull b sᶜ ≤ byCols Q) : False := by
  have hs : perp (hull c s) ≤ byCols Q := by
    refine le_trans (left_min.mp le_rfl) ?_
    have hl := h.interior.left_dirs.trans hb
    exact cols_sub (by
      obtain ⟨v,hv⟩ : ∃ v : V F₃, v ≠ 0 :=
        ⟨Pi.single (0 : Axis) 1,by simp⟩
      intro q hq
      exact (dy_cols_iff hv).mp (hl (dy_cols hq v)))
  obtain ⟨Z,hZ,hz⟩ := outside (A := byRows (normal P)) (B := rectangle Q (normal P))
    (by rw [rect_dim hQ,rows_dim,h.plane];decide)
  obtain ⟨i,hi,W,_,hw,ht⟩ := h.section_ne hs hZ (fun he => hz ⟨he,hZ⟩)
  have he := h.full_cut hi (h.formula.defect_width (Defect.outside_columns hb hQ hw) ht).1
  have hface (Y : M F₃) (hY : Y ∈ byRows (normal P)) :
      ∃ V : M F₃, Y-V ∈ byCols Q ∧ s ∩ seen c V ⊆ group a P i := by
    obtain ⟨V,_,he',hf⟩ := h.isolate hi hY
    refine ⟨V,?_,hf⟩
    by_contra hv
    exact he.2.2 (Y-V) (fun j hj => ⟨hj.1,fun hg => hj.2
      (by rw [Matrix.mul_sub,trace_sub,he' j hg,sub_self])⟩) (Defect.outside_columns hb hQ hv)
  have hl : byRows (normal P) ≤ hull a (group a P i) := by
    obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line hQ];decide)
    obtain ⟨u,hu⟩ := dual_vector hr0
    refine rows_le_iff.mpr fun q hq v => ?_
    obtain ⟨U,hU,hu'⟩ := hface _ (dy_rows hq u)
    have hy : dy v r ∈ perp (byCols Q) := by rw [perp_cols];exact dy_rows hr _
    have hs : seen b (dy v r) ⊆ s := fun j hj => by_contra fun hn =>
      hj (mem_perp'.mp hy _ (hb (mem_hull b hn)))
    have hh := perp_cols_mul hy hU
    rw [Matrix.mul_sub,sub_eq_zero] at hh
    have hh' := hull_mono a hu' (h.formula.cycle.inter_product hs (Set.Subset.refl _))
    rwa [← hh,dy,dy,vecMulVec_mul_vecMulVec,hu,one_smul] at hh'
  have := (plane_width' h.plane hl).trans ((width_le _ _).trans (h.cap hi))
  omega

end Ray

theorem unpaired (hu : CpCaps I) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : hull a s ≤ byRows P) (hb : hull b s ≤ byCols Q) : s.ncard ≤ 8 := by
  by_contra! hsmall
  have hl := normal_line hp
  have hs : active a (byCols (normal P)) ⊆ sᶜ := by
    rw [← perp_rows];exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)
  have := (Cp.ruling13 hn h hl hs)
  have := ncard_parts s
  have he := Set.eq_of_subset_of_ncard_le hs
    (le_trans (show sᶜ.ncard ≤ 13 by omega) (Cp.ruling13 hn h hl (.refl _)))
  exact Ray.unpaired (a := a) (b := b) (c := c) (s := sᶜ) (P := normal P)
    ⟨⟨h,hl,he⟩,hu,hn,by omega⟩ hq (by rwa [compl_compl])

/-- A square pencil with at most one dyad cannot fit on ten positions.
At nine positions the two neighboring planes must coincide in support,
at ten each requires one extra label dimension. -/
theorem nonsecant11 (hu : CpCaps I) (h : Formula c a b)
    (hn : Fintype.card I ≤ 22) (hq : finrank F₃ Q = 2) (hp : finrank F₃ P = 2)
    (hl : S ≤ rectangle Q P) (hd : finrank F₃ S = 2)
    (hr : ∀ X ∈ S, X.rank = 1 → ∀ Y ∈ S, Y.rank = 1 → Y ∈ F₃ ∙ X)
    (hs : active c S ⊆ s) : 11 ≤ s.ncard := by
  let t := active c S
  have hc := h.computes (.refl t)
  have he := nonsecant_cost I hq hp hl hd hr
  have ht := he hc
  by_contra! hsmall
  have hm : t.ncard ≤ s.ncard := Set.ncard_mono hs
  obtain ⟨X,hx,hx'⟩ : ∃ X ∈ S, X.rank = 2 := by
    by_contra! h'
    have h₁ (X) (hx : X ∈ S) (hx' : X ≠ 0) : X.rank = 1 := by
      have := rank_nonzero hx'
      have := rank_le_cols (hl hx).1
      have := h' _ hx
      omega
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    exact hxy.2 (hr X hx (h₁ _ hx hxy.1) Y hy (h₁ _ hy hxy.symm.1))
  have hb : byCols Q ≤ hull b t := by
    rw [← Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx).1)
      ((cPart_dim _).trans (hx'.trans hq.symm))]
    exact (hc hx).left_space
  have ha : byRows P ≤ hull a t := by
    rw [← Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (hl hx).2)
      ((rPart_dim _).trans (hx'.trans hp.symm))]
    exact (hc hx).right_space
  have hw := he.joint hc (.refl _) (hl.trans inf_le_left) (hl.trans inf_le_right)
  rw [hq,hp] at hw
  have hb' : width b t ≤ 6 → hull b t ≤ byCols Q := fun hh =>
    (Submodule.eq_of_le_of_finrank_le hb (by rw [cols_dim,hq];exact hh)).ge
  have ha' : width a t ≤ 6 → hull a t ≤ byRows P := fun hh =>
    (Submodule.eq_of_le_of_finrank_le ha (by rw [rows_dim,hp];exact hh)).ge
  have := finrank_mono hb
  rw [cols_dim,hq] at this
  change 6 ≤ width b t at this
  have := finrank_mono ha
  rw [rows_dim,hp] at this
  change 6 ≤ width a t at this
  have h₁ : width b t ≤ 6 → t.ncard ≤ 9 := fun h₀ =>
    Cp.physical9' hn h.cycle.cycle hq (hb' h₀)
  have h₂ : width a t ≤ 6 → t.ncard ≤ 9 := fun h₀ =>
    hu.physical9 h.cycle hp (ha' h₀)
  have := unpaired hu h.cycle hn hp hq (ha' (by omega)) (hb' (by omega))
  omega

end

end Lemmata.MatmulRank23.Ternary.Cq

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule
open scoped Classical

noncomputable section

/-- Support estimates after the second cut through a ruling. -/
structure CqMiddle (I : Type) [Fintype I] : Prop extends CpCaps I where
  four14 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 4 ≤ finrank F₃ S →
    active a S ⊆ s → 14 ≤ s.ncard
  five17 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 5 ≤ finrank F₃ S →
    active a S ⊆ s → 17 ≤ s.ncard
  neighbor : ∀ {a b c : I → M F₃} {P L : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard = 9 →
    finrank F₃ L = 1 → (S ≤ byCols L ∨ S ≤ byRows L) → 2 ≤ finrank F₃ S →
    active c S ⊆ s → False
  peak : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard = 9 →
    ∃ (L : Lines F₃) (S : Family F₃), finrank F₃ L = 1 ∧ S ≤ byCols L ∧
      finrank F₃ S = 2 ∧ (active a S).ncard = 8

end

end Lemmata.MatmulRank23.Ternary
