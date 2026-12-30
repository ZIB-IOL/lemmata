module

public import Lemmata.MatmulRank23.Ternary.FiveSections4

/-!
# Seventeen positions outside a weight-five test
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v : Set I} {i j k l e : I}

open Hyper High

theorem AtCaps.exterior_side (B : AtCaps I) (hu : Uniform I 5)
    (h : Formula a b c) (hn : Fintype.card I ≤ 22) (hx : X.rank = 1) :
    4 ≤ width b (seen a X) ∧ (7 ≤ wt a X → 5 ≤ width b (seen a X)) ∧
    (10 ≤ wt a X → 6 ≤ width b (seen a X)) ∧ (12 ≤ wt a X → 7 ≤ width b (seen a X)) := by
  have hh := B.side h.cycle hn ((rPart_dim X).trans hx) (h.gives (Set.Subset.refl _)).right_space
  have := (hu h).fst _ hx
  have := Residual.dyad h hn hx
  unfold wt at *
  omega

theorem AtCaps.min_pair (B : AtCaps I) (hu : Uniform I 5)
    (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) : 9 ≤ s.ncard :=
  B.heavy_nine h hn hd ha (fun _ _ h0 => (hu.any_five h h0).1)

/-- The seventeen labels outside a five, and the block hyperplane H
orthogonal to the five opposite labels. -/
structure FiveOuter (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop where
  formula : Formula a b c
  min : Uniform I 5
  caps : AtCaps I
  count : Fintype.card I ≤ 22
  plane : finrank F₃ P = 2
  block : S ≤ byCols P
  dim : finrank F₃ S = 5
  scope : active a S ⊆ s
  size : s.ncard = 17
  inside : sᶜ.ncard = 5
  other : width b sᶜ = 4
  point : ∃ Z ∈ perp (byCols P), Z ≠ 0 ∧ seen c Z = sᶜ

theorem Uniform.five_outer (hu : Uniform I 5) (B : AtCaps I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hz : Z.rank = 1) (hw : wt c Z = 5) :
    FiveOuter a b c (seen c Z)ᶜ (normal (rPart Z)) (perp (hull a (seen c Z))) := by
  obtain ⟨ha,hb⟩ := h.cycle.cycle.five_width hn hz hw
  refine ⟨h,hu,B,hn,plane_normal ((rPart_dim Z).trans hz),
    perp_hull_le_cols (h.cycle.cycle.gives (Set.Subset.refl _)).right_space,
    by have := dim_perp_hull a (seen c Z);omega,perp_scope _ _,?_,?_,?_,Z,?_,?_,?_⟩
  · have := Near.twenty_two h
    have := ncard_parts (seen c Z)
    unfold wt at hw;omega
  · rw [compl_compl];exact hw
  · rwa [compl_compl]
  · rw [perp_cols,normal_normal];exact row_space Z
  · intro h;rw [h,rank_zero] at hz;omega
  rw [compl_compl]

namespace FiveOuter

theorem computes (H : FiveOuter a b c s P S) : Computes a b c s S :=
  H.formula.computes H.scope

theorem wide (H : FiveOuter a b c s P S) : width b s = 9 :=
  H.computes.right_full (block_long H.plane H.block H.dim.ge)

theorem physical (H : FiveOuter a b c s P S) : byCols P ≤ hull c s :=
  H.computes.has_plane H.plane H.block (by rw [H.dim];decide)

theorem eight (H : FiveOuter a b c s P S) : width c s = 8 := by
  obtain ⟨Z,_,hz,he⟩ := H.point
  have hh : Z ∈ perp (hull c s) := mem_perp_hull.mpr fun i hi =>
    by_contra fun hn => he.le hn hi
  have ht := dim_perp_hull c s
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh)
  rw [finrank_span_singleton hz] at hu
  by_contra hn
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := perp (hull c s)) (by omega)
  have := H.caps.min_pair H.min H.formula.cycle.cycle H.count hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans (perp_scope c s))
  have := H.inside;omega

theorem two (H : FiveOuter a b c s P S) : readWidth c (perp (byCols P)) s = 2 := by
  have he : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim H.physical
  rw [H.plane,H.eight] at he;omega

theorem on_word (H : FiveOuter a b c s P S) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z = t) : width b t + readWidth a S t ≤ t.ncard :=
  H.formula.word_cost (cols_sends H.block) H.scope hz ht

theorem on_pair (H : FiveOuter a b c s P S) (hz : Z ∈ perp (byCols P))
    (hy : Y ∈ perp (byCols P)) (ht : s ∩ seen c Z = t)
    (hu : (s ∩ seen c Y) ∪ t = u) :
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard :=
  H.formula.two_costs (cols_sends H.block) H.scope hz hy ht hu

theorem on_subset (H : FiveOuter a b c s P S) (t : Set I) :
    active a (omitOn a S t) ⊆ s \ t :=
  Set.subset_inter ((active_mono _ inf_le_left).trans H.scope)
    ((active_mono _ inf_le_right).trans (perp_scope a t))

theorem focus_cols (H : FiveOuter a b c s P S) (t : Set I) :
    focus b s t ≤ byCols (normal (rightDirs (omitOn a S t))) :=
  perp_hull_le_cols (H.formula.computes (H.on_subset t)).right_dirs

theorem focus_one (H : FiveOuter a b c s P S) (ht : t.ncard ≤ 2) :
    finrank F₃ (focus b s t) ≤ 1 := by
  by_contra! hsmall
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hsmall
  have := H.caps.min_pair H.min H.formula.cycle H.count hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans (focus_scope _ _ _))
  have := Set.ncard_union_le sᶜ t
  have := H.inside;omega

theorem reduced (H : FiveOuter a b c s P S) (_ht : t ⊆ s)
    (hh : Hyper.Shape P S) (hr : readWidth a S t ≤ 1) :
    width b (s \ t) = 9 := by
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans H.dim
  exact (H.formula.computes (H.on_subset t)).right_full (hh.wide inf_le_left (by omega))

end FiveOuter

section

open FiveOuter

section

variable {g : Set I}

/-- Three independent tests cannot be supported on the five deleted
positions together with a group of six in the exterior. -/
theorem FiveOuter.no_six (H : FiveOuter a b c s P S) (hg : g.ncard ≤ 6)
    (hd : 3 ≤ finrank F₃ (focus b s g)) : False := by
  have := H.caps.any_twelve H.formula.cycle H.min H.count hd (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ g
  have := H.inside
  omega

end

structure FiveFrame (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) : Prop extends FiveOuter a b c s P S where
  pencil : T ≤ perp (byCols P)
  two : finrank F₃ T = 2
  total : active (maskList c s) T = u
  many : 11 ≤ u.ncard
  lower : ∀ Z ∈ T, Z ≠ 0 → 5 ≤ wt (maskList c s) Z

theorem FiveOuter.frame (H : FiveOuter a b c s P S) : ∃ T u, FiveFrame a b c s P S T u := by
  obtain ⟨Z,hz,hz0,hd⟩ := H.point
  have hw : wt c Z = 5 := by rw [wt,hd,H.inside]
  let R := perp (byCols P)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen c Z).ncard ≠ 0 by unfold wt at hw;omega)
  have hp := normal_line H.plane
  have hr : finrank F₃ R = 3 := by unfold R; rw [perp_cols,rows_dim,hp]
  obtain ⟨T,hl,ht,hzt,ha⟩ := masked_pencil c hr hz hi hd.le
  let J := active (maskList c s) T
  have hj : 11 ≤ J.ncard := by
    change active c R ⊆ sᶜ ∪ J at ha
    unfold R at ha
    rw [perp_cols] at ha
    have := H.caps.ruling16' H.min H.formula.cycle.cycle H.count hp ha
    have := Set.ncard_union_le sᶜ J
    have := H.inside
    omega
  refine ⟨T,J,H,hl,ht,rfl,hj,?_⟩
  intro Y hy hy0
  rw [wt,mask_seen]
  have hzy : Apart F₃ Y Z := ⟨hy0,fun h => hzt ((span_singleton_le_iff_mem _ _).mpr hy h)⟩
  have ht : T ≤ byRows (normal P) := by rw [← perp_cols];exact hl
  have ha := (H.caps.same_row H.formula.cycle.cycle hp (ht hy) ((perp_cols P).le hz) hzy
    (Set.Subset.refl _)).1
  rw [hd] at ha
  have := Set.ncard_mono (show seen c Y ∪ sᶜ ⊆ (s ∩ seen c Y) ∪ sᶜ by grind)
  have := Set.ncard_union_le (s ∩ seen c Y) sᶜ
  have := H.inside;omega

namespace FiveFrame

theorem sub (H : FiveFrame a b c s P S T u) : u ⊆ s :=
  H.total.ge.trans (mask_sub _ _ _)

theorem sum (H : FiveFrame a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) :
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard := by
  obtain ⟨Y,hy,hzy⟩ := pair_inside H.two.ge hz hz0
  have he := hzy.symm.seen_union H.two hy hz (maskList c s)
  rw [H.total,ht,mask_seen] at he;rw [mask_seen] at ht
  exact H.toFiveOuter.on_pair (H.pencil hz) (H.pencil hy) ht he

end FiveFrame

end

namespace FiveOuter

theorem first (H : FiveOuter a b c s P S) :
    width a sᶜ = 4 ∧ S = perp (hull a sᶜ) ∧ byRows (normal P) ≤ hull a sᶜ := by
  obtain ⟨Z,hz,hz0,he⟩ := H.point
  rw [perp_cols] at hz
  have hr := pure_rows (normal_line H.plane) le_rfl _ hz hz0
  have hw : wt c Z = 5 := by rw [wt,he,H.inside]
  have hh := (H.formula.cycle.cycle.five_width H.count hr hw).1
  rw [he] at hh
  have h₁ := H.formula.cycle.cycle.gives he.le
  have h₂ : byRows (normal P) ≤ hull a sᶜ := by
    rw [← Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hz)
      ((rPart_dim _).trans (hr.trans (normal_line H.plane).symm))]
    exact h₁.right_space
  refine ⟨hh,Submodule.eq_of_le_of_finrank_eq ?_ ?_,h₂⟩
  · intro X hx
    refine mem_perp_hull.mpr fun i hi => by_contra fun hn => hi (H.scope ⟨X,hx,hn⟩)
  have := dim_perp_hull a sᶜ
  have := H.dim;omega

theorem shape_full (H : FiveOuter a b c s P S) (_hh : Shape P S) :
    active a S = s := by
  exact Set.eq_of_subset_of_ncard_le H.scope
    (H.size.le.trans ((H.caps.block H.formula H.plane H.block (.refl _)).2.2 H.dim.ge))

theorem shape_injective (H : FiveOuter a b c s P S) (hh : Shape P S) {f : I → F₃}
    (hv : Panel.Rel a c s S f) (hi : i ∈ s) : f i = 0 := by
  by_contra hfi
  have hrel : Panel.Rel (flipList a) (flipList c) s (turn S) f := by
    intro X hx Y
    simp only [flipList,read_flip]
    exact hv (turn_mem.mp hx) Yᵀ
  obtain ⟨b',hb'⟩ := hrel.erase H.computes.flip hfi
  have hc : Computes a (flipList b') c (s \ {i}) S := by
    have := hb'.flip
    rwa [turn_twice,show flipList (flipList a) = a by ext;simp [flipList],
      show flipList (flipList c) = c by ext;simp [flipList]] at this
  have ht := H.shape_full hh
  have hs : (s \ {i}).ncard = 8 + width c (s \ {i}) := by
    rw [width,hv.keep (ht.ge hi) hi hfi,← width,H.eight]
    have := H.size
    have := delete_size hi
    omega
  have hf := H.caps.ruling' H.formula.cycle.cycle H.count (normal_line H.plane) (.refl _)
  rw [← perp_cols] at hf
  have := hh.support_any hc (Set.sdiff_subset.trans ht.ge) hs
  have := width_mono c (show s \ {i} ⊆ s from Set.sdiff_subset)
  have := H.eight
  have := H.count
  omega

theorem shape_part (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hs : S ≤ omitOn a S t ⊔ omitOn a S w)
    (hy : Y+Z ∈ focus b s (t ∪ w))
    (ht : ∀ X ∈ omitOn a S t, X * Y = 0)
    (hw : ∀ X ∈ omitOn a S w, X * Z = 0) : Y ∈ focus b s t := by
  let f i := trace (b i * Y) - if i ∈ t then trace (b i * (Y+Z)) else 0
  have hf : Panel.Rel a c s S f := by
    intro X hx D
    obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp (hs hx)
    simp_rw [Matrix.mul_add (a _) U V,trace_add,add_mul,Finset.sum_add_distrib]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [show (∑ i ∈ s.toFinset, trace (a i * V) * trace (c i * D) * f i) = 0 from ?_,neg_zero]
    · have he := H.computes hU.1 Y D
      rw [ht _ hU,Matrix.zero_mul,trace_zero] at he
      rw [he]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi' : i ∈ t
      · rw [mem_perp_hull.mp hU.2 _ hi',zero_mul,zero_mul,zero_mul,zero_mul]
      simp only [f,ite_eq_right hi',sub_zero];ring
    have he := H.computes hV.1 Z D
    rw [hw _ hV,Matrix.zero_mul,trace_zero] at he
    rw [← neg_zero,he,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hi' : i ∈ t
    · simp only [f,ite_eq_left hi',Matrix.mul_add,trace_add];ring
    by_cases h : i ∈ w
    · rw [mem_perp_hull.mp hV.2 _ h];ring
    have hm := mem_perp_hull.mp hy i ⟨Set.mem_toFinset.mp hi,fun h' => h'.elim hi' h⟩
    rw [Matrix.mul_add,trace_add] at hm
    simp only [f,ite_eq_right hi',sub_zero,eq_neg_of_add_eq_zero_left hm];ring
  refine mem_perp_hull.mpr fun i hi => ?_
  simpa only [f,ite_eq_right hi.2,sub_zero] using H.shape_injective hh hf hi.1

theorem shape_divide (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hs : S ≤ omitOn a S t ⊔ omitOn a S w)
    (ht : omitOn a S t ≤ perp (byCols Q)) (hw : omitOn a S w ≤ perp (byCols L))
    (hl : focus b s (t ∪ w) ≤ byCols (Q ⊔ L)) :
    focus b s (t ∪ w) ≤ focus b s t ⊔ focus b s w := by
  rw [cols_sup] at hl
  intro X hx
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := mem_sup.mp (hl hx)
  have he (V) (hV : V ∈ omitOn a S t) : V * Y = 0 := perp_cols_mul (ht hV) hY
  have hf (V) (hV : V ∈ omitOn a S w) : V * Z = 0 := perp_cols_mul (hw hV) hZ
  exact add_mem_sup (H.shape_part hh hs hx he hf)
    (H.shape_part hh (t := w) (w := t) (by rwa [sup_comm])
      (by rw [Set.union_comm,add_comm];exact hx) hf he)

omit [Fintype I] in
theorem shape_span (hh : Shape P S) (hq : finrank F₃ Q = 1) :
    S ⊔ rectangle P (normal Q) = byCols P := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le hh.block inf_le_left)
  have he : S < S ⊔ rectangle P (normal Q) :=
    lt_of_le_not_ge le_sup_left (fun h => hh.no_square _ (plane_normal hq)
      (le_sup_right.trans h))
  have := finrank_lt_finrank_of_lt he
  rw [cols_dim,hh.plane];have := hh.dim;unfold rectangle at *;omega

theorem shape_hit (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hq : finrank F₃ Q = 1) (hy : Y ∈ byCols Q) (hy' : Y ∈ focus b s t)
    (hx : X ∈ byCols P) : X * Y ∈ hull c t := by
  rw [← shape_span hh hq] at hx
  obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp hx
  rw [Matrix.add_mul,normal_product hy hV.2,add_zero]
  exact Panel.supported_output H.formula (fun i hi =>
    by_contra fun hn => hi.2 (mem_perp_hull.mp hy' _ ⟨H.scope ⟨_,hU,hi.1⟩,hn⟩))

theorem shape_area (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hq : finrank F₃ Q = 1) (ht : focus b s t ≤ byCols Q) :
    rectangle P (rightDirs (focus b s t)) ≤ hull c t := by
  refine rect_le H.plane fun p hp q hq' => ?_
  have hu : ∀ Y ∈ focus b s t, ∀ i, dy p (Y i) ∈ hull c t := by
    intro Y hy i
    have := H.shape_hit hh hq (ht hy) hy (dy_cols hp (Pi.single i (1 : F₃)))
    simpa [dy,vecMulVec_mul,Matrix.row] using this
  have hl : rightDirs (focus b s t) ≤ (hull c t).comap (fan p) :=
    right_min.mpr fun Y hY => mem_rows.mpr fun i => hu Y hY i
  exact hl hq'

theorem axis (H : FiveOuter a b c s P S) (hr : readWidth a S t ≤ 2)
    (hd : 1 ≤ finrank F₃ (focus b s t)) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S t ≤ perp (byCols Q) ∧
      focus b s t ≤ byCols Q := by
  let L := rightDirs (omitOn a S t)
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans H.dim
  have hh : finrank F₃ (omitOn a S t) ≤ 2 * finrank F₃ L :=
    rect_bound H.plane (inf_le_left.trans H.block)
  have hm := finrank_mono (H.focus_cols t)
  rw [cols_dim] at hm
  have := normal_dim L
  change finrank F₃ L + finrank F₃ (normal L) = 3 at this
  change finrank F₃ (focus b s t) ≤ 3 * finrank F₃ (normal L) at hm
  have hl : finrank F₃ (normal L) = 1 := by omega
  refine ⟨_,hl,?_,H.focus_cols t⟩
  rw [perp_cols,normal_normal]
  exact right_min.mp le_rfl

theorem area_count (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hq : finrank F₃ Q = 1) (ht : focus b s t ≤ byCols Q)
    (hZ : Z ∈ perp (byCols P)) (hz : t ⊆ seen c Z) (ht' : 1 ≤ t.ncard) :
    2 * finrank F₃ (focus b s t) + 1 ≤ t.ncard := by
  have hm : rectangle P (rightDirs (focus b s t)) < hull c t := by
    refine lt_of_le_not_ge (H.shape_area hh hq ht) fun h => ?_
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp ht'
    exact hz hi (mem_perp'.mp hZ _ (h (mem_hull c hi)).1)
  have hd := (finrank_lt_finrank_of_lt hm).trans_le (width_le c t)
  rw [rect_dim H.plane] at hd
  have := column_ruling_dim hq ht
  change finrank F₃ (focus b s t) ≤ finrank F₃ (rightDirs (focus b s t) : Lines F₃) at this
  exact (Nat.mul_le_mul_left 2 this).trans_lt hd

theorem axis_count (H : FiveOuter a b c s P S) (hh : Shape P S) (hts : t ⊆ s)
    (hr : readWidth a S t ≤ 2) (hd : t.ncard ≤ finrank F₃ (focus b s t) + 3)
    (hZ : Z ∈ perp (byCols P)) (hz : t ⊆ seen c Z) (ht : 4 ≤ t.ncard) :
    readWidth a S t = 2 ∧ finrank F₃ (focus b s t) + 3 = t.ncard ∧ t.ncard ≤ 5 ∧
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S t ≤ perp (byCols Q) ∧
      focus b s t ≤ byCols Q := by
  have hm : 1 ≤ finrank F₃ (focus b s t) := by omega
  obtain ⟨Q,hq,h₁,h₂⟩ := H.axis hr hm
  have := H.area_count hh hq h₂ hZ hz (by omega)
  have hr' : readWidth a S t = 2 := by
    by_contra hn
    have := H.reduced (t := t) hts hh (by omega)
    have := dim_perp_hull b (s \ t)
    unfold focus at *;omega
  exact ⟨hr',by omega,by omega,Q,hq,h₁,h₂⟩

theorem shape_hiding (H : FiveOuter a b c s P S) (hh : Shape P S) (_ht : t ⊆ s)
    (ht' : t.ncard = 2) (hd : 1 ≤ finrank F₃ (focus b s t)) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ focus b s t ≤ byRows Q ∧
      hull c t = rectangle P Q := by
  obtain ⟨L,hL,_,hl⟩ := H.axis ((read_le _ _ _).trans ht'.le) hd
  let Q := rightDirs (focus b s t)
  have hu := H.shape_area hh hL hl
  have hv : 1 ≤ finrank F₃ Q := hd.trans (column_ruling_dim hL hl)
  have hx := (finrank_mono hu).trans (width_le c t)
  rw [rect_dim H.plane] at hx
  change 2 * finrank F₃ Q ≤ t.ncard at hx
  have hq : finrank F₃ Q = 1 := by omega
  refine ⟨Q,hq,right_min.mp le_rfl,(Submodule.eq_of_le_of_finrank_le hu ?_).symm⟩
  rw [rect_dim H.plane,hq]
  exact (width_le c t).trans ht'.le

theorem triple_drop (H : FiveOuter a b c s P S) (_hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard ≤ 14) :
    t.ncard ≤ width b t + 6 := by
  obtain ⟨v,hv,_,hv'⟩ := Set.exists_subsuperset_card_eq ht ht' (by rw [H.size];decide)
  have := H.caps.dimension H.formula.cycle H.min H.count hv'.ge
  have := width_drop b hv
  omega

theorem one_drop (H : FiveOuter a b c s P S) (hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard ≤ 16) :
    t.ncard ≤ width b t + 7 := by
  have hd := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [H.size] at hd
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ t).ncard ≠ 0 by omega)
  have hu : t ⊆ s \ {i} := fun l hl => ⟨ht hl,fun h => hi.2 ((show l = i from h) ▸ hl)⟩
  have := H.reduced (Set.singleton_subset_iff.mpr hi.1) hh
    ((read_le _ _ _).trans (Set.ncard_singleton _).le)
  have := width_drop b hu
  have := delete_size hi.1
  have := H.size
  omega

end FiveOuter

open FiveOuter

variable {d e f g : Set I}

/-- Rank-two normal and no nonzero test private to one direction. -/
structure FiveCrowd (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) : Prop extends FiveFrame a b c s P S T u where
  shape : Shape P S
  free : ∀ Z ∈ T, Z ≠ 0 → readWidth a S (seen (maskList c s) Z) = 5

structure FiveGroup (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) : Prop extends FiveCrowd a b c s P S T u where
  word : ∃ Z ∈ T, Z ≠ 0 ∧ g = u \ seen (maskList c s) Z

theorem FiveCrowd.four (H : FiveCrowd a b c s P S T u) :
    ∃ d e f g, Quads u d e f g ∧ FiveGroup a b c s P S T u d ∧ FiveGroup a b c s P S T u e ∧
      FiveGroup a b c s P S T u f ∧ FiveGroup a b c s P S T u g := by
  exact quad_groups H.two H.total (FiveGroup a b c s P S T u)
    fun Z hz hn => ⟨H,Z,hz,hn,rfl⟩

namespace FiveGroup

theorem sub (H : FiveGroup a b c s P S T u g) : g ⊆ u := by
  obtain ⟨_,_,_,he⟩ := H.word
  exact he.le.trans Set.sdiff_subset

theorem out (H : FiveGroup a b c s P S T u g) : g ⊆ s :=
  H.sub.trans H.toFiveFrame.sub

theorem complement (H : FiveGroup a b c s P S T u g) : readWidth a S (u \ g) = 5 := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  rw [he,Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans H.total.le),H.free Z hz hz0]

theorem covers (H : FiveGroup a b c s P S T u g) :
    ∃ Z ∈ perp (byCols P), g ⊆ seen c Z := by
  obtain ⟨Z,hz,hn,he⟩ := H.word
  obtain ⟨_,Y,hy,_,hh⟩ := group_cover H.two H.total hz hn he.le
  exact ⟨Y,H.pencil hy,hh⟩

theorem total_rank (H : FiveGroup a b c s P S T u g) :
    width b u + 5 + readWidth a S g ≤ u.ncard := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  rw [he,← H.free Z hz hz0]
  exact H.toFiveFrame.sum hz hz0 rfl

theorem focused (H : FiveGroup a b c s P S T u g) :
    g.ncard ≤ finrank F₃ (focus b s g) + 3 := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  have h₀ : s ∩ seen c Z = u \ g := by
    rw [he,Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans H.total.le),mask_seen]
  have hh := H.toFiveOuter.on_word (H.pencil hz) h₀
  rw [H.complement] at hh
  have hd := width_drop b (show u \ g ⊆ s \ g from
    Set.sdiff_subset_sdiff H.toFiveFrame.sub (.refl _))
  have := Set.ncard_sdiff_add_ncard_of_subset H.out
  have := H.size
  have := dim_perp_hull b (s \ g)
  unfold focus;omega

end FiveGroup

theorem FiveCrowd.dense (H : FiveCrowd a b c s P S T u) : 15 ≤ u.ncard := by
  by_contra! hsmall
  have he (g) (hg : FiveGroup a b c s P S T u g) : readWidth a S g ≤ 1 := by
    have := hg.total_rank
    have := H.toFiveOuter.triple_drop H.shape H.toFiveFrame.sub (Nat.le_of_lt_succ hsmall)
    omega
  obtain ⟨d,e,f,g,hq,hd,he',hf,hg⟩ := H.four
  have := he _ hd
  have := he _ he'
  have := he _ hf
  have := read_union a S d e
  have := read_union a S (d ∪ e) f
  have := hg.complement
  have hv : u \ g ⊆ d ∪ e ∪ f := fun _ h => (hq.cover.ge h.1).resolve_right h.2
  have := read_mono a S hv
  omega

theorem FiveGroup.headroom (H : FiveGroup a b c s P S T u g)
    (hu : u.ncard ≤ 16) : readWidth a S g ≤ 2 := by
  have := H.total_rank
  have := H.toFiveOuter.one_drop H.shape H.toFiveFrame.sub hu
  omega

theorem FiveGroup.medium (H : FiveGroup a b c s P S T u g)
    (hr : readWidth a S g ≤ 2) (hg : 4 ≤ g.ncard) :
    readWidth a S g = 2 ∧ finrank F₃ (focus b s g) + 3 = g.ncard ∧ g.ncard ≤ 5 ∧
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S g ≤ perp (byCols Q) ∧
      focus b s g ≤ byCols Q := by
  obtain ⟨_,hZ,hz⟩ := H.covers
  exact H.toFiveOuter.axis_count H.shape H.out hr H.focused hZ hz hg

namespace FiveCrowd

theorem on_meet (H : FiveCrowd a b c s P S T u)
    (ht : t ⊆ s) (hw : FiveGroup a b c s P S T u w) (hd : Disjoint t w) :
    t.ncard + w.ncard ≤ finrank F₃ (focus b s (t ∪ w)) + 3 + readWidth a S t := by
  obtain ⟨Z,hz,_,he⟩ := hw.word
  have hh : s ∩ seen c Z = u \ w := by
    rw [he,Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans H.total.le),mask_seen]
  let M := omitOn a S t
  let V := (u \ w) \ t
  have hu : active a M ⊆ s \ t := H.toFiveOuter.on_subset _
  have hl : V ⊆ (s \ t) := Set.sdiff_subset_sdiff
    (Set.sdiff_subset.trans H.toFiveFrame.sub) (Set.Subset.refl _)
  have hz' : V ⊆ seen c Z := Set.sdiff_subset.trans (hh.ge.trans Set.inter_subset_right)
  have hb := H.formula.projected_relations (cols_sends (show M ≤ byCols P from
    inf_le_left.trans H.block)) hu (H.pencil hz) hz'
    (show (s \ t) ∩ seen c Z ⊆ V ∪ ∅ from
      fun i hi => Or.inl ⟨hh.le ⟨hi.1.1,hi.2⟩,hi.1.2⟩) hl
  have he' : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [he',read_top] at hb
  have hr : 5 ≤ readWidth a M V + readWidth a S t := by
    rw [← hw.complement]
    exact read_drop a S (u \ w) t
  have hh' : V ⊆ s \ (t ∪ w) := fun i hi =>
    ⟨H.toFiveFrame.sub hi.1.1,fun h => h.elim hi.2 hi.1.2⟩
  have := width_drop b hh'
  have hm := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset ht hw.out)
  rw [Set.ncard_union_eq hd,H.size] at hm
  have := dim_perp_hull b (s \ (t ∪ w))
  unfold focus;omega

theorem extras (H : FiveCrowd a b c s P S T u) {W : Family F₃}
    (hl : W ≤ S) (hd : 1 ≤ finrank F₃ W) :
    2 ≤ readWidth c (perp (byCols P)) (active a W) := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hd
  refine le_trans ?_ (read_subspace c _ H.pencil)
  by_contra! hsmall
  have := read_sum c T (active a W)
  have := H.two
  obtain ⟨Z,hz,hz0⟩ := nonzero_of_dim (A := T ⊓ perp (hull c (active a W))) (by omega)
  have hh : X ∈ S ⊓ perp (hull a (seen (maskList c s) Z)) := by
    refine ⟨hl hx,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
    rw [mask_seen] at hi
    exact hi.2 (mem_perp_hull.mp hz.2 i ⟨X,hx,hn⟩)
  have he := read_sum a S (seen (maskList c s) Z)
  rw [H.dim,H.free Z hz.1 hz0] at he
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (S ⊓ perp (hull a (seen (maskList c s) Z)) : Family F₃) = 0 by omega)] at hh
  exact hx0 hh

theorem meet_row (H : FiveCrowd a b c s P S T u)
    (ht : t ⊆ s) (hw : w ⊆ s) (ht' : 4 ≤ t.ncard) (hw' : 4 ≤ w.ncard)
    (hd : Disjoint t w)
    (htr : readWidth a S t = 2) (hwr : readWidth a S w = 2)
    (hq : finrank F₃ Q = 1) (hl : finrank F₃ L = 1)
    (h₁ : omitOn a S t ≤ perp (byCols Q)) (h₂ : omitOn a S w ≤ perp (byCols L)) :
    S ≤ omitOn a S t ⊔ omitOn a S w ∧ focus b s (t ∪ w) ≤ byCols (Q ⊔ L) := by
  let D := omitOn a S t
  let E := omitOn a S w
  let U := D ⊓ E
  let K := normal (Q ⊔ L)
  have hD : finrank F₃ D = 3 := by
    have := read_sum a S t
    rw [H.dim,htr] at this
    unfold D omitOn;omega
  have hE : finrank F₃ E = 3 := by
    have := read_sum a S w
    rw [H.dim,hwr] at this
    unfold E omitOn;omega
  have ha : active a U ⊆ s \ (t ∪ w) :=
    fun i hi => ⟨H.scope (active_mono _ (inf_le_left.trans inf_le_left) hi),
      fun h => h.elim ((H.toFiveOuter.on_subset t
        (active_mono _ inf_le_left hi)).2) ((H.toFiveOuter.on_subset w
        (active_mono _ inf_le_right hi)).2)⟩
  have ht'' : (s \ (t ∪ w)).ncard ≤ 9 := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset ht hw)
    rw [Set.ncard_union_eq hd,H.size] at hh
    omega
  have hj : D ⊔ E ≤ S := sup_le inf_le_left inf_le_left
  have hu : U ≤ S := inf_le_left.trans inf_le_left
  have hv := finrank_sup_add_finrank_inf_eq D E
  have hdim := finrank_mono hj
  rw [H.dim] at hdim
  have hz : 1 ≤ finrank F₃ U := by unfold U;omega
  have hk : Q ≠ L := by
    rintro rfl
    have h₃ : finrank F₃ (D ⊔ E : Family F₃) ≤ 3 := by
      by_contra! hsmall
      have hh := H.shape.wide hj hsmall
      have hl := sup_le h₁ h₂
      rw [perp_cols] at hl
      have := finrank_mono (right_min.mpr hl)
      rw [plane_normal hq] at this
      exact (by decide : ¬3 ≤ 2) (hh.ge.trans this)
    have := (H.caps.block H.formula H.plane (hu.trans H.block) ha).1
      (by unfold U;omega)
    omega
  have hk' : finrank F₃ K = 1 := by
    have h : Q < Q ⊔ L := lt_of_le_not_ge le_sup_left (fun hn =>
      hk (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hn) (hl.trans hq.symm)).symm)
    have := finrank_lt_finrank_of_lt h
    have := dim_join Q L
    exact normal_line (by omega)
  have hU : U ≤ byRows K := by
    unfold K
    rw [← perp_cols,cols_sup]
    exact le_perp.mp (sup_le (le_perp.mp (inf_le_left.trans h₁))
      (le_perp.mp (inf_le_right.trans h₂)))
  have ht' : finrank F₃ U ≤ 1 := by
    by_contra! hsmall
    have h₂ : finrank F₃ U = 2 := by
      have := (H.caps.block H.formula H.plane (hu.trans H.block) ha).1
      omega
    have := H.caps.pencil' H.formula hk' hU h₂.ge ha
    omega
  refine ⟨(Submodule.eq_of_le_of_finrank_eq hj (by rw [H.dim];unfold U at *;omega)).ge,?_⟩
  have hr : rightDirs U = K := Submodule.eq_of_le_of_finrank_le (right_min.mpr hU) (by
    rw [hk']
    have := rect_bound H.plane (hu.trans H.block)
    omega)
  have hf := perp_hull_le_cols (H.formula.computes ha).right_dirs
  rw [hr,show K = normal (Q ⊔ L) from rfl,normal_normal] at hf
  exact hf

end FiveCrowd

theorem FiveCrowd.single (H : FiveCrowd a b c s P S T u)
    (ht : FiveGroup a b c s P S T u t) (hw : FiveGroup a b c s P S T u w)
    (hd : Disjoint t w)
    (htr : readWidth a S t ≤ 2) (hwr : readWidth a S w ≤ 2) :
    t.ncard ≤ 3 ∨ w.ncard ≤ 3 := by
  by_contra! hsmall
  obtain ⟨hr,ht',_,Q,hq,hu,_⟩ := ht.medium htr hsmall.1
  obtain ⟨hr',hw',_,L,hl,hv,_⟩ := hw.medium hwr hsmall.2
  obtain ⟨hx,hy⟩ := H.meet_row ht.out hw.out hsmall.1 hsmall.2 hd hr hr' hq hl hu hv
  have := finrank_mono (H.toFiveOuter.shape_divide H.shape hx hu hv hy)
  have := dim_join (focus b s t) (focus b s w)
  have := H.on_meet ht.out hw hd
  omega

theorem FiveCrowd.high (H : FiveCrowd a b c s P S T u) :
    ∃ g, FiveGroup a b c s P S T u g ∧ 3 ≤ readWidth a S g := by
  by_contra! hsmall
  have hr {g} (h : FiveGroup a b c s P S T u g) : readWidth a S g ≤ 2 :=
    Nat.le_of_lt_succ (hsmall g h)
  have he {t w} (ht : FiveGroup a b c s P S T u t) (hw : FiveGroup a b c s P S T u w)
      (hd : Disjoint t w) : t.ncard ≤ 3 ∨ w.ncard ≤ 3 := H.single ht hw hd (hr ht) (hr hw)
  have hm {g} (h : FiveGroup a b c s P S T u g) : g.ncard ≤ 5 := by
    rcases le_or_gt 4 g.ncard with h₁|h₁
    · exact (h.medium (hr h) h₁).2.2.1
    omega
  obtain ⟨d,e,f,g,hq,hd,he',hf,hg⟩ := H.four
  have := hq.size
  have := H.dense
  have := hm hd
  have := hm he'
  have := hm hf
  have := hm hg
  have := he hd he' hq.st
  have := he hd hf hq.sv
  have := he hd hg hq.sw
  have := he he' hf hq.tv
  have := he he' hg hq.tw
  have := he hf hg hq.vw
  omega

theorem FiveCrowd.all (H : FiveCrowd a b c s P S T u) : u = s := by
  refine Set.eq_of_subset_of_ncard_le H.toFiveFrame.sub ?_
  by_contra! hsmall
  obtain ⟨g,hg,hgr⟩ := H.high
  have := H.size
  have := hg.headroom (by omega)
  omega

namespace FiveOuter

theorem kernel (H : FiveOuter a b c s P S) (hl : T ≤ perp (byCols P)) :
    relations a c S T s ≤ ann (words b s).range :=
  H.formula.inter_ann H.block hl (Set.inter_subset_left.trans H.scope)

theorem order (H : FiveOuter a b c s P S) (hl : T ≤ perp (byCols P)) :
    finrank F₃ (relations a c S T s) ≤ 8 := by
  have := AtRead.cost (H.kernel hl)
  have := H.wide; have := H.size; omega

theorem lower (H : FiveOuter a b c s P S) (hl : T ≤ perp (byCols P)) (ht : t ⊆ s) :
    t.ncard + finrank F₃ (relations a c S T s) ≤
      finrank F₃ (focus b s t) + finrank F₃ (relations a c S T t) + 8 := by
  have hh := AtRead.lower (H.kernel hl) ht
  rw [H.size] at hh
  omega

theorem upper (H : FiveOuter a b c s P S) (hl : T ≤ perp (byCols P)) (ht : t ⊆ s) :
    finrank F₃ (focus b s t) + finrank F₃ (relations a c S T t) ≤ t.ncard :=
  AtRead.upper_focus (H.kernel hl) H.wide ht

end FiveOuter

end

end Lemmata.MatmulRank23.Ternary
