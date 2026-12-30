module

public import Lemmata.MatmulRank23.Ternary.RulingExtension1
public import Lemmata.MatmulRank23.Ternary.RulingPairs

/-!
# Relations on an eighteen-position block (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Side

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {S T : Family K}
    {X Y Z : M K} {P Q L : Lines K} {p q : V K} {s t u : Set I} {i j : I}

/-- A length-eighteen exterior block in a formula of length at most twenty-two. -/
structure Frame (a b c : I → M K) (P : Lines K) (s : Set I) : Prop where
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  plane : finrank K P = 2
  active_eq : active a (byCols P) = s
  size : s.ncard = 18

/-- All indices on the block with column values in one prescribed line. -/
def face (a : I → M K) (P : Lines K) (s : Set I) (L : Lines K) :=
  {i ∈ s | ∀ v ∈ P, a i *ᵥ v ∈ L}

abbrev labels (c : I → M K) (P : Lines K) (s : Set I) :=
  s ∩ active c (perp (byCols P))

abbrev missing (b : I → M K) (s t : Set I) := perp (hull b (s \ t))

abbrev count (b : I → M K) (s t : Set I) := finrank K (missing b s t)

/-- The ruling pencil lower bound, isolated as an input to the local analysis. -/
def Pencil (c : I → M K) := ∀ {L : Lines K} {T : Family K} {t : Set I},
  finrank K L = 1 → T ≤ byRows L → 2 ≤ finrank K T → active c T ⊆ t → 8 ≤ t.ncard

namespace Frame

theorem computes (h : Frame a b c P s) : Computes a b c s (byCols P) :=
  h.formula.computes h.active_eq.le

theorem short (h : Frame a b c P s) : width c s = 8 := by
  have := Edge.short h.formula h.length h.plane h.active_eq
  have := h.size
  have := ncard_parts s
  have := h.length
  have he : perp (hull c s) ≤ byRows (normal P) := by
    rw [← perp_cols]
    exact perp_anti (h.computes.has_plane h.plane le_rfl (by rw [cols_dim,h.plane];decide))
  have hs : active c (perp (hull c s)) ⊆ sᶜ := perp_scope _ _
  have hw := (h.formula.cycle.cycle.computes hs).flip.on_ruling (normal_line h.plane)
    (by rw [← turn_rows];exact flip_subset he)
  rw [turn_dim] at hw
  have hd : width c s + finrank K (perp (hull c s)) = 9 := perp_dim _
  omega

theorem long (h : Frame a b c P s) : width b s = 9 := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [h.plane];decide)
  exact h.computes.exterior_full hp hp0

theorem inner (h : Frame a b c P s) :
    finrank K (perp (hull c s)) = 1 ∧ perp (hull c s) ≤ perp (byCols P) := by
  have he : width c s + finrank K (perp (hull c s)) = 9 := perp_dim _
  rw [h.short] at he
  exact ⟨by omega,perp_anti (h.computes.has_plane h.plane le_rfl (by rw [cols_dim,h.plane];decide))⟩

theorem label_width (h : Frame a b c P s) : 5 ≤ width b (labels c P s) := by
  have hw := h.formula.cycle.cycle.width_row_outside (normal_line h.plane) (perp_cols P).le s
  rw [width_on,active_on,perp_cols,rows_dim,normal_line h.plane] at hw
  have := ncard_parts s
  have := h.size
  have := h.length
  unfold labels
  rw [perp_cols]
  omega

theorem label_size (h : Frame a b c P s) : 8 ≤ (labels c P s).ncard := by
  have ha : active c (byRows (normal P)) ⊆ sᶜ ∪ labels c P s := by
    rw [← perp_cols]
    exact fun i hi => by by_cases hs : i ∈ s; exact Or.inr ⟨hs,hi⟩;exact Or.inl hs
  have := h.formula.cycle.cycle.ruling_support' h.length (normal_line h.plane) ha
  have := Set.ncard_union_le sᶜ (labels c P s)
  have := ncard_parts s
  have := h.size
  have := h.length
  omega

theorem label_min (h : Frame a b c P s) (h8 : Pencil c)
    (hz : Z ∈ perp (byCols P)) (ht : s ∩ seen c Z = t) (ht' : t.Nonempty) :
    4 ≤ t.ncard := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := perp (hull c s)) (by rw [h.inner.1];decide)
  have ha : Apart K X Z := by
    refine ⟨hx0,fun hZ => ?_⟩
    obtain ⟨i,hi⟩ := ht'
    exact (ht.ge hi).2 (mem_perp_hull.mp ((span_singleton_le_iff_mem _ _).mpr hx hZ)
      i (ht.ge hi).1)
  have hl : K ∙ X ⊔ K ∙ Z ≤ byRows (normal P) := by
    rw [← perp_cols]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (h.inner.2 hx))
      ((span_singleton_le_iff_mem _ _).mpr hz)
  have hs : active c (K ∙ X ⊔ K ∙ Z) ⊆ sᶜ ∪ t := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self X))
      (mem_sup_right (mem_span_singleton_self Z))]
    refine Set.union_subset ?_ ?_
    · exact fun i hi => Or.inl (fun hs => hi (mem_perp_hull.mp hx i hs))
    intro i hi
    by_cases h : i ∈ s
    · exact Or.inr (ht.le ⟨h,hi⟩)
    exact Or.inl h
  have := h8 (normal_line h.plane) hl ha.dim.ge hs
  have := h.size
  have := h.length
  have := ncard_parts s
  have := Set.ncard_union_le sᶜ t
  omega

theorem projected (h : Frame a b c P s)
    (hz : Z ∈ perp (byCols P)) (ht : s ∩ seen c Z = t) :
    width b t + readWidth a (byCols P) t ≤ t.ncard := by
  have hh := h.formula.projected_relations (cols_sends le_rfl) h.active_eq.le hz
    (ht.ge.trans Set.inter_subset_right) (ht.le.trans (Set.subset_union_left (t := ∅)))
    (ht.ge.trans Set.inter_subset_left)
  have h0 : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rwa [h0,read_top] at hh

theorem two_reads (h : Frame a b c P s) (ht : t ⊆ s) (hm : 4 ≤ t.ncard) :
    2 ≤ readWidth a (byCols P) t := by
  by_contra! hsmall
  obtain ⟨hl,hh⟩ := Edge.one_read h.formula h.plane h.active_eq.le ht (by omega)
  have := h.size
  have he : byCols P = hull c (s \ t) := by
    refine Submodule.eq_of_le_of_finrank_le hl ?_
    change width c (s \ t) ≤ _
    rw [cols_dim,h.plane]
    omega
  have hl' : labels c P s ⊆ t := by
    rintro i ⟨hi,hi'⟩
    by_contra hn
    have hc : c i ∈ byCols P := he.ge (mem_hull c ⟨hi,hn⟩)
    have hni : i ∉ active c (perp (byCols P)) := by rwa [inactive,perp_perp]
    exact hni hi'
  have := Set.ncard_mono hl'
  have := h.label_size
  rw [width,← he,cols_dim,h.plane] at hh
  omega

end Frame

omit [Fintype I] in
theorem face_subset : face a P s L ⊆ s := fun _ h => h.1

omit [Fintype I] in
theorem count_sum (b : I → M K) (s t : Set I) :
    width b (s \ t) + count b s t = 9 := perp_dim _

namespace Frame

theorem cuts (h : Frame a b c P s) (_hl : finrank K L = 1) (ht : face a P s L = t) :
    active a (rectangle P (normal L)) = s \ t := by
  subst t
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨X,hx,hxi⟩
    refine ⟨h.active_eq.le ⟨X,hx.1,hxi⟩,fun hi => hxi ?_⟩
    have he : rectangle P (normal L) ≤ (pairing (a i)).ker := by
      refine rect_le h.plane fun p hp q hq => ?_
      change trace (a i * dy p q) = 0
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
      exact normal_mem.mp hq _ (hi.2 p hp)
    exact he hx
  intro i hi
  apply Edge.rectangle_active
  by_contra! hno
  exact hi.2 ⟨hi.1,hno⟩

theorem square_on (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    Computes a b c (s \ t) (rectangle P (normal L)) :=
  h.formula.computes (h.cuts hl ht).le

theorem face_max (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    t.ncard ≤ 5 := by
  have := h.formula.square_support h.length h.plane (plane_normal hl) (h.cuts hl ht).le
  have := Set.ncard_sdiff_add_ncard_of_subset (ht.ge.trans face_subset)
  have := h.size
  omega

theorem long_block (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    missing b s t ≤ byCols L := by
  have he := perp_hull_le_cols ((h.square_on hl ht).rect_rows h.plane)
  rwa [normal_normal] at he

theorem short_block (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    byCols P ≤ hull c (s \ t) :=
  (h.square_on hl ht).has_plane h.plane inf_le_left (by rw [rect_dim h.plane,plane_normal hl])

theorem square_count (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    t.ncard ≤ 2 + count b s t + (count c s t - 1) ∧
    2 * count b s t + (count c s t - 1) ≤ t.ncard := by
  have hc := (square_lb I h.plane (plane_normal hl)).joint (h.square_on hl ht)
    (h.cuts hl ht).ge inf_le_left inf_le_right
  rw [h.plane,plane_normal hl] at hc
  have hd := column_ruling_dim hl (h.long_block hl ht)
  have hw := Edge.shared_width c (ht.ge.trans face_subset)
    (h.computes.supported_rect h.plane t) (inf_le_left.trans (h.short_block hl ht))
  rw [rect_dim h.plane] at hw
  have he : width c s + 2 * count b s t ≤ width c t + width c (s \ t) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hd) _).trans hw
  have := width_le c t
  have := h.short
  have := h.size
  have := width_mono c (Set.sdiff_subset : s \ t ⊆ s)
  have := count_sum b s t
  have := count_sum c s t
  have := Set.ncard_sdiff_add_ncard_of_subset (ht.ge.trans face_subset)
  omega

theorem short_width (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t) :
    7 ≤ width c (s \ t) := by
  have hh := h.short_block hl ht
  by_contra! hsmall
  have he : byCols P = hull c (s \ t) := by
    refine Submodule.eq_of_le_of_finrank_le hh ?_
    change width c (s \ t) ≤ _
    rw [cols_dim,h.plane];omega
  have hl' : labels c P s ⊆ t := by
    rintro i ⟨hi,hi'⟩
    by_contra hn
    have hc : c i ∈ byCols P := he.ge (mem_hull c ⟨hi,hn⟩)
    have hni : i ∉ active c (perp (byCols P)) := by rwa [inactive,perp_perp]
    exact hni hi'
  have := Set.ncard_mono hl'
  have := h.label_size
  have := h.face_max hl ht
  omega

theorem square_five (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t)
    (hm : t.ncard = 5) : width b (s \ t) = 7 ∧ width c (s \ t) = 7 ∧ count b s t = 2 := by
  have := h.short_width hl ht
  have := h.square_count hl ht
  have := count_sum b s t
  have := count_sum c s t
  omega

end Frame

def Single (a : I → M K) (S : Family K) (t : Set I) :=
  ∀ i ∈ t, ∀ j ∈ t, Five.same a S i j

omit [Fintype I] in
theorem Single.down {E : Type} [Field E] (f : K →+* E)
    (h : Single (upList f a) (spread f S) t) : Single a S t := by
  intro i hi j hj X hx
  have he := h i hi j hj _ (in_spread f hx)
  change trace (up f (a i) * up f X) = 0 ↔ trace (up f (a j) * up f X) = 0 at he
  rwa [← up_mul,← up_mul,up_trace,up_trace,map_eq_zero_iff f f.injective,
    map_eq_zero_iff f f.injective] at he

omit [Fintype I] in
theorem Single.zero (h : Single a S t) (hi : i ∈ t) :
    active a (cut a S i) ⊆ active a S \ t := by
  rintro j ⟨X,hx,hxj⟩
  exact ⟨⟨X,hx.1,hxj⟩,fun hj => hxj ((h i hi j hj X hx.1).mp hx.2)⟩

theorem constant_on_line {f : I → K} {A : Space K I}
    (h : Hyper.Stable f A) (hd : finrank K A = 1)
    (hi : ∃ w ∈ A, w i ≠ 0) (hj : ∃ w ∈ A, w j ≠ 0) : f i = f j := by
  obtain ⟨w,hw,hwi⟩ := hi
  obtain ⟨v,hv,hvj⟩ := hj
  have hw0 : w ≠ 0 := by intro h; exact hwi (congrFun h _)
  have he : K ∙ w = A := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hw) ((finrank_span_singleton hw0).trans hd.symm)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp (he.ge hv)
  have hwj : w j ≠ 0 := right_ne_zero_of_mul (show d * w j ≠ 0 from hvj)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (he.ge (h w hw))
  exact (mul_right_cancel₀ hwi (show t * w i = f i * w i from congrFun ht i)).symm.trans
    (mul_right_cancel₀ hwj (show t * w j = f j * w j from congrFun ht j))

theorem square_division [Infinite K] (h : Formula a b c)
    (H : Five.Square a b c s P Q) (ha : active a (rectangle P Q) = s)
    (hc : width c s = 7) :
    Five.Split a b s P Q ∨
    Single a (rectangle P Q) (labels c P s) := by
  by_cases hr : Five.Rigid a b c s P Q
  · exact Or.inl (H.split hr)
  right
  unfold Five.Rigid at hr
  push Not at hr
  obtain ⟨z,p,q,C,ht⟩ := hr
  have hd : finrank K (exteriorTests c s P) = 1 := by
    have he := exteriorTests_dim H.cols
    rw [H.left,hc] at he
    omega
  intro i hi j hj X hx
  have hs := Five.extras H C ht (Five.shorten_orth h inf_le_left
    (by rw [ha];exact Set.inter_subset_left) hx)
  obtain ⟨Y,hy,hyi⟩ := hi.2
  obtain ⟨Z,hz,hzj⟩ := hj.2
  have hh := constant_on_line (I := s) (i := ⟨i,hi.1⟩) (j := ⟨j,hj.1⟩) hs hd
    ⟨_,⟨Y,hy,rfl⟩,hyi⟩ ⟨_,⟨Z,hz,rfl⟩,hzj⟩
  let l : s := ⟨i,hi.1⟩
  let k : s := ⟨j,hj.1⟩
  change (exteriorFan a s p q l)⁻¹ * trace (a i * X) =
    (exteriorFan a s p q k)⁻¹ * trace (a j * X) at hh
  exact (mul_eq_zero_iff_left (inv_ne_zero (C.full l))).symm.trans
    ((iff_of_eq (congrArg (· = 0) hh)).trans (mul_eq_zero_iff_left (inv_ne_zero (C.full k))))

theorem divide (h : Formula a b c)
    (H : Five.Square a b c s P Q) (ha : active a (rectangle P Q) = s)
    (hc : width c s = 7) :
    (∀ i, byCols (normal Q) ≤
      (byCols (normal Q) ⊓ perp (hull b (s \ cell a (rectangle P Q) i))) ⊔
      (byCols (normal Q) ⊓ perp (hull b (cell a (rectangle P Q) i)))) ∨
    Single a (rectangle P Q) (labels c P s) := by
  let f := extension K
  have ha' : active (upList f a) (rectangle (grow f P) (grow f Q)) = s := by
    rwa [← spread_rectangle,active_up]
  have H' := H.extend f
  have he := square_division (Edge.scalar_extension f h) H' ha'
    ((up_width f _ _).trans hc)
  rcases he with he|he
  · exact Or.inl (Five.split_down f he ha)
  unfold labels at he
  rw [← spread_rectangle,← spread_cols,← spread_ann,active_up] at he
  exact Or.inr (Single.down f he)

theorem split_any (h : Formula a b c)
    (H : Five.Square a b c s P Q) (ha : active a (rectangle P Q) = s)
    (hb : width b s = 7) (hc : width c s = 7) :
    Single a (rectangle P Q) (s ∩ active b (byCols (normal Q))) ∨
    Single a (rectangle P Q) (labels c P s) := by
  rcases divide h H ha hc with hm|hm
  · left
    let u := s ∩ active b (byCols (normal Q))
    have hd : readWidth b (byCols (normal Q)) u ≤ 1 :=
      (read_mono b _ Set.inter_subset_left).trans
        (by have := Five.ruling_read H.right H.rows; omega)
    have he (i) (hi : i ∈ u) : u ⊆ cell a (rectangle P Q) i := by
      obtain ⟨Y,hY,hy⟩ := hi.2
      obtain ⟨U,hu,V,hv,rfl⟩ := Submodule.mem_sup.mp (hm i hY)
      have hi' := mem_perp_hull.mp hv.2 _ (in_cell (ha.ge hi.1))
      change trace (b i * (U + V)) ≠ 0 at hy
      rw [Matrix.mul_add,trace_add,hi',add_zero] at hy
      exact fun j hj => by_contra fun hn =>
        all_if_one Set.inter_subset_right hd hi hu.1 hy hj
          (mem_perp_hull.mp hu.2 j ⟨hj.1,hn⟩)
    exact fun i hi j hj X hx =>
      ⟨fun h0 => by_contra fun h1 => (he i hi hj).2 ⟨X,⟨hx,h0⟩,h1⟩,
       fun h0 => by_contra fun h1 => (he j hj hi).2 ⟨X,⟨hx,h0⟩,h1⟩⟩
  exact Or.inr hm

namespace Frame

theorem single (h : Frame a b c P s) (hl : finrank K L = 1) (ht : face a P s L = t)
    (hm : t.ncard = 5) :
    Single a (rectangle P (normal L)) ((s \ t) ∩ active b (byCols L)) ∨
    Single a (rectangle P (normal L)) (labels c P (s \ t)) := by
  obtain ⟨hb,hc,_⟩ := h.square_five hl ht hm
  have he := h.cuts hl ht
  have H : Five.Square a b c (s \ t) P (normal L) :=
    ⟨h.plane,plane_normal hl,h.square_on hl ht,he.ge,by
      have := Set.ncard_sdiff_add_ncard_of_subset (ht.ge.trans face_subset)
      have := h.size
      omega⟩
  simpa only [normal_normal] using split_any h.formula H he hb hc

end Frame

/-- A five-term face leaves a square on thirteen positions. -/
structure FiveFace (a b c : I → M K) (P : Lines K) (s : Set I) (L : Lines K) (t : Set I)
    extends Frame a b c P s where
  line : finrank K L = 1
  at_line : face a P s L = t
  five : t.ncard = 5

abbrev spare (b : I → M K) (s t : Set I) (L : Lines K) := (s \ t) ∩ active b (byCols L)

namespace FiveFace

theorem sub (h : FiveFace a b c P s L t) : t ⊆ s := h.at_line.ge.trans face_subset

theorem thirteen (h : FiveFace a b c P s L t) : (s \ t).ncard = 13 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.size
  have := h.five
  omega

theorem data (h : FiveFace a b c P s L t) :
    width b (s \ t) = 7 ∧ width c (s \ t) = 7 ∧ count b s t = 2 :=
  h.square_five h.line h.at_line h.five

theorem min (h : FiveFace a b c P s L t) : 3 ≤ (spare b s t L).ncard := by
  have := h.formula.cycle.ruling_support h.length h.line (Set.Subset.refl _)
  have := supported_count b (byCols L) (s \ t)
  have := h.length
  have := h.thirteen
  unfold spare
  omega

theorem inner_width (h : FiveFace a b c P s L t) :
    width c t = 5 ∧ finrank K ↥(hull c t ⊓ byCols P) = 4 ∧
      finrank K ↥(hull c t ⊔ byCols P) = 7 := by
  have hc := column_ruling_dim h.line (h.long_block h.line h.at_line)
  have he := h.computes.supported_rect h.plane t
  have hh := Submodule.finrank_mono (le_inf he (show rectangle P
    (rightDirs (perp (hull b (s \ t)))) ≤ byCols P from inf_le_left))
  rw [rect_dim h.plane] at hh
  have hl := h.short_block h.line h.at_line
  have hi := Edge.shared_width c h.sub inf_le_left
    (show hull c t ⊓ byCols P ≤ hull c (s \ t) from inf_le_right.trans hl)
  have hr : 2 * count b s t ≤ finrank K ↥(hull c t ⊓ byCols P) :=
    (Nat.mul_le_mul_left 2 hc).trans hh
  have hd := finrank_sup_add_finrank_inf_eq (hull c t) (byCols P)
  rw [cols_dim,h.plane] at hd
  have hw : width c t = finrank K (hull c t) := rfl
  have := h.data
  have := h.short
  have := width_le c t
  have := h.five
  omega

theorem rows (h : FiveFace a b c P s L t) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ hull c t ⊓ byCols P = rectangle P Q := by
  let Q : Lines K := rightDirs (missing b s t)
  have hc : count b s t ≤ finrank K Q := column_ruling_dim h.line (h.long_block h.line h.at_line)
  have he : rectangle P Q ≤ hull c t ⊓ byCols P :=
    le_inf (h.computes.supported_rect h.plane t) inf_le_left
  have hh := Submodule.finrank_mono he
  rw [rect_dim h.plane,h.inner_width.2.1] at hh
  have := h.data
  exact ⟨Q,by omega,(Submodule.eq_of_le_of_finrank_eq he (by
    rw [rect_dim h.plane,h.inner_width.2.1];omega)).symm⟩

/-- Both pieces of the extra code, on and off the face, have dimension
one and are supported on disjoint sets. -/
theorem piece (h : FiveFace a b c P s L t)
    (hu : u = t ∨ u = s \ t) :
    ∃ Z ∈ perp (byCols P), s ∩ seen c Z = labels c P u ∧ (labels c P u).Nonempty := by
  let v := s \ u
  have he : u ⊆ s ∧ v ⊆ s ∧
      finrank K ↥(hull c v ⊔ byCols P) = 7 ∧ finrank K ↥(hull c u ⊔ byCols P) = 7 := by
    have hh := h.short_block h.line h.at_line
    have hv : finrank K ↥(hull c (s \ t) ⊔ byCols P) = 7 := by
      rw [sup_eq_left.mpr hh]
      exact h.data.2.1
    unfold v
    rcases hu with rfl|rfl
    · exact ⟨h.sub,Set.sdiff_subset,hv,h.inner_width.2.2⟩
    rw [Set.sdiff_sdiff_cancel_left h.sub]
    exact ⟨Set.sdiff_subset,h.sub,h.inner_width.2.2,hv⟩
  let A := perp (hull c v ⊔ byCols P)
  have hd : finrank K A = 2 := by
    have := perp_dim (hull c v ⊔ byCols P)
    rw [he.2.2.1] at this
    unfold A
    omega
  obtain ⟨Z,hz,hn⟩ := outside (A := A) (B := perp (hull c s)) (by rw [h.inner.1,hd];decide)
  have hp : Z ∈ perp (byCols P) := perp_anti le_sup_right hz
  have hv : Z ∈ perp (hull c v) := perp_anti le_sup_left hz
  have hsub : s ∩ seen c Z ⊆ labels c P u := by
    rintro i ⟨hi,hzi⟩
    exact ⟨by by_contra hu;exact hzi (mem_perp_hull.mp hv i ⟨hi,hu⟩),Z,hp,hzi⟩
  have hn' : (s ∩ seen c Z).Nonempty := by
    rw [mem_perp_hull] at hn
    push Not at hn
    obtain ⟨i,hi,hzi⟩ := hn
    exact ⟨i,hi,hzi⟩
  refine ⟨Z,hp,Set.Subset.antisymm hsub ?_,hn'.mono hsub⟩
  intro i hi
  refine ⟨he.1 hi.1,?_⟩
  have hci : c i ∉ byCols P := by
    rw [← perp_perp (byCols P),← inactive]
    exact not_not.mpr hi.2
  have hl : (byCols P ⊔ K ∙ c i) ≤ hull c u ⊔ byCols P :=
    sup_le le_sup_right ((span_singleton_le_iff_mem _ _).mpr (mem_sup_left (mem_hull c hi.1)))
  have heq := Submodule.eq_of_le_of_finrank_eq hl (by
    rw [dim_extend hci,cols_dim,h.plane,he.2.2.2])
  intro hzero
  have hu' : Z ∈ perp (hull c u) := by
    refine perp_anti ((show hull c u ≤ hull c u ⊔ byCols P from le_sup_left).trans heq.ge) ?_
    have hl : byCols P ⊔ K ∙ c i ≤ perp (K ∙ Z) := by
      rw [le_perp,span_singleton_le_iff_mem]
      apply mem_perp'.mpr
      rintro X hX
      obtain ⟨Y,hy,W,hw,rfl⟩ := mem_sup.mp hX
      obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
      rw [add_mul,smul_mul_assoc,trace_add,trace_smul,hzero,smul_zero,
        mem_perp'.mp hp _ hy,add_zero]
    exact (le_perp.mp hl) (mem_span_singleton_self _)
  obtain ⟨j,hj⟩ := hn'
  exact hj.2 (mem_perp_hull.mp hu' j (hsub hj).1)

theorem projected_on (h : FiveFace a b c P s L t) (h8 : Pencil c)
    (hu : u = t ∨ u = s \ t) :
    4 ≤ (labels c P u).ncard ∧ width b (labels c P u) +
      readWidth a (byCols P) (labels c P u) ≤ (labels c P u).ncard := by
  obtain ⟨Z,hz,he,hne⟩ := h.piece hu
  exact ⟨h.label_min h8 hz he hne,h.projected hz he⟩

theorem on_width (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    width b t ≤ 3 := by
  have he := h.projected_on h8 (Or.inl rfl)
  have := h.two_reads (Set.inter_subset_left.trans h.sub) he.1
  have := width_drop b (Set.inter_subset_left : labels c P t ⊆ t)
  have := h.five
  unfold labels at *
  omega

theorem off_width (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    2 ≤ width b (labels c P (s \ t)) := by
  have hl : labels c P s ⊆ t ∪ labels c P (s \ t) := by
    rintro i ⟨hi,hj⟩
    by_cases ht : i ∈ t
    · exact Or.inl ht
    exact Or.inr ⟨⟨hi,ht⟩,hj⟩
  have := width_mono b hl
  have := width_union b t (labels c P (s \ t))
  have := h.on_width h8
  have := h.label_width
  omega

/-- On a B word still visible outside the face, all A inputs killing
its outside support must annihilate the column line. -/
theorem annihilate (h : FiveFace a b c P s L t) (hx : X ∈ byCols P)
    (hz : X ∈ perp (hull a (spare b s t L))) :
    X ∈ rectangle P (normal L) := by
  obtain ⟨Q,hQ,hrect⟩ := h.rows
  obtain ⟨q,_,hq⟩ := outside (A := ⊤) (B := Q) (by rw [finrank_top,dimV,hQ];decide)
  have he (p : V K) (hp : p ∈ L) : X *ᵥ p = 0 := by
    have hc : dy (X *ᵥ p) q ∈ hull c t ⊓ byCols P := by
      rw [dy,← mul_vecMulVec]
      have hY := dy_cols hp q
      refine ⟨hull_mono c ?_ (h.formula.inter_product
        (Set.Subset.refl (seen a X)) (seen_active b hY)),cols_sends le_rfl hx _⟩
      rintro i ⟨hi,hj⟩
      by_contra ht
      have hA : trace (a i * X) = 0 := mem_perp_hull.mp hz i ⟨⟨h.active_eq.le (seen_active a hx hi),ht⟩,hj⟩
      exact hi hA
    rw [hrect] at hc
    exact by_contra fun hn => hq ((dy_rows_iff hn).mp hc.2)
  exact ⟨hx,mem_rows.mpr fun i => normal_mem.mpr fun p hp => congrFun (he p hp) i⟩

theorem spare_reads (h : FiveFace a b c P s L t) :
    3 ≤ readWidth a (byCols P) (spare b s t L) := by
  let W := spare b s t L
  have he : byCols P ⊓ perp (hull a W) < rectangle P (normal L) := by
    refine lt_of_le_not_ge (fun _ hx => h.annihilate hx.1 hx.2) ?_
    intro hl
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
      (show W.ncard ≠ 0 by have := h.min;unfold W;omega)
    obtain ⟨X,hx,hxi⟩ := (h.cuts h.line h.at_line).ge hi.1
    exact hxi (mem_perp_hull.mp (hl hx).2 i hi)
  have hd := finrank_lt_finrank_of_lt he
  rw [rect_dim h.plane,plane_normal h.line] at hd
  have hh := read_sum a (byCols P) W
  rw [cols_dim,h.plane] at hh
  change 3 ≤ readWidth a (byCols P) W
  omega

theorem whole_cell (h : FiveFace a b c P s L t)
    (hu : Single a (rectangle P (normal L)) u) (hs : u ⊆ s \ t) (hm : 4 ≤ u.ncard) :
    u.ncard = 4 ∧ spare b s t L ⊆ u ∧ labels c P (s \ t) ⊆ u := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show u.ncard ≠ 0 by omega)
  let S := cut a (rectangle P (normal L)) i
  have he := h.cuts h.line h.at_line
  have hl : S ≤ rectangle P (normal L) := cut_le
  have hd : finrank K S = 3 := by
    have hh := dim_cut a (rectangle P (normal L)) (he.ge (hs hi))
    rw [rect_dim h.plane,plane_normal h.line] at hh
    unfold S cut
    omega
  have ha : active a S ⊆ (s \ t) \ u := by
    rw [← he]
    exact hu.zero hi
  have hc := h.formula.computes ha
  have hb := Five.square_right h.plane (plane_normal h.line) hc hl hd.ge
  have hflip : turn S ≤ rectangle (normal L) P :=
    le_inf (by rw [← turn_rows];exact flip_subset (hl.trans inf_le_right))
      (by rw [← turn_cols];exact flip_subset (hl.trans inf_le_left))
  have hz : byCols P ≤ hull c ((s \ t) \ u) := by
    have hf := Five.square_right (plane_normal h.line) h.plane hc.flip hflip (by rw [turn_dim];exact hd.ge)
    rw [← turn_cols,turn_hull] at hf
    simpa only [turn_twice] using flip_subset hf
  have hcost := three_lb I h.plane (hl.trans inf_le_left) hd.ge
  have hcost' := hcost hc
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  have := h.thirteen
  have heB : byRows (normal L) = hull b ((s \ t) \ u) := by
    apply Submodule.eq_of_le_of_finrank_le hb
    have hh := hcost.input hc (hl.trans inf_le_right)
    rw [plane_normal h.line] at hh
    change width b _ ≤ _
    rw [rows_dim,plane_normal h.line]
    omega
  have heC : byCols P = hull c ((s \ t) \ u) := by
    apply Submodule.eq_of_le_of_finrank_le hz
    have hh := hcost.output hc (cols_sends (hl.trans inf_le_left))
    rw [cols_dim,h.plane] at hh
    change width c _ ≤ _
    rw [cols_dim,h.plane]
    omega
  refine ⟨by omega,?_,?_⟩
  · rintro j ⟨hj,hj'⟩
    by_contra hn
    have hc : b j ∈ byRows (normal L) := heB.ge (mem_hull b ⟨hj,hn⟩)
    rw [← perp_cols,← inactive] at hc
    exact hc hj'
  rintro j ⟨hj,hj'⟩
  by_contra hn
  have hc : c j ∈ byCols P := heC.ge (mem_hull c ⟨hj,hn⟩)
  have he : j ∉ active c (perp (byCols P)) := by rwa [inactive,perp_perp]
  exact he hj'

theorem no_four (h : FiveFace a b c P s L t) (h8 : Pencil c)
    (hu : Single a (rectangle P (normal L)) u) (hs : u ⊆ s \ t) :
    u.ncard ≤ 3 := by
  by_contra! hbig
  obtain ⟨hm,hb,hc⟩ := h.whole_cell hu hs hbig
  have hh := h.projected_on h8 (Or.inr rfl)
  have he : labels c P (s \ t) = u := Set.eq_of_subset_of_ncard_le hc (by omega)
  have hr := h.spare_reads.trans (read_mono _ _ hb)
  have hw := h.off_width h8
  rw [he] at hh hw
  omega

theorem triple (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    Single a (rectangle P (normal L)) (spare b s t L) ∧ (spare b s t L).ncard = 3 := by
  rcases h.single h.line h.at_line h.five with hb|hc
  · have := h.no_four h8 hb Set.inter_subset_left
    exact ⟨hb,le_antisymm this h.min⟩
  have he := h.no_four h8 hc (Set.inter_subset_left : labels c P (s \ t) ⊆ s \ t)
  have := h.projected_on h8 (Or.inr rfl)
  omega

theorem isolate (h : FiveFace a b c P s L t) (h8 : Pencil c)
    (hi : i ∈ spare b s t L) :
    ∃ X ∈ byCols P, trace (a i * X) = 1 ∧ ∀ j ∈ spare b s t L, j ≠ i → trace (a j * X) = 0 := by
  let T := spare b s t L
  let l : T := ⟨i,hi⟩
  have he : (byCols P).map (words a T) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
    have hi : 3 ≤ readWidth a (byCols P) T := h.spare_reads
    have hm : T.ncard = 3 := (h.triple h8).2
    exact le_antisymm (read_le _ _ _) (hm.le.trans hi)
  have ht : Pi.single l (1 : K) ∈ (byCols P).map (words a T) := he.ge mem_top
  obtain ⟨X,hx,hX⟩ := ht
  exact ⟨X,hx,(congrFun hX l).trans (Pi.single_eq_same _ _),fun j hj hji =>
      (congrFun hX ⟨j,hj⟩).trans (Pi.single_eq_of_ne (fun he => hji (congrArg Subtype.val he)) _)⟩

theorem spare_plain (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    Disjoint (spare b s t L) (labels c P s) := by
  refine Set.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨Z,hz,he,_⟩ := h.piece (Or.inr rfl)
  have hzi := (he.ge ⟨hi.1,hj.2⟩).2
  obtain ⟨Y,hy,hyi⟩ := hi.2
  obtain ⟨X,hx,hxi,hX⟩ := h.isolate h8 hi
  have hh := h.computes hx Y Z
  rw [mem_perp'.mp hz _ (cols_sends le_rfl hx Y),
    sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1),hxi,one_mul] at hh
  · exact mul_ne_zero hyi hzi hh.symm
  intro j hj hji
  by_cases hjz : j ∈ seen c Z
  · by_cases hjy : j ∈ seen b Y
    · have hje := he.le ⟨Set.mem_toFinset.mp hj,hjz⟩
      rw [hX j ⟨hje.1,Y,hy,hjy⟩ hji,zero_mul,zero_mul]
    rw [not_not.mp hjy,mul_zero,zero_mul]
  rw [not_not.mp hjz,mul_zero]

end FiveFace

end

end Lemmata.MatmulRank23.Ternary.Side

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}

def crossed (A Z : Space K I) : Space K I := ⨆ z ∈ Z, A.map (scale z)

omit [Fintype I] in
theorem cross_le : crossed A Z ≤ B ↔ ∀ x ∈ A, ∀ z ∈ Z, x * z ∈ B := by
  rw [crossed,iSup_le_iff]
  simp only [iSup_le_iff]
  constructor
  · intro h x hx z hz
    exact h z hz ⟨x,hx,mul_comm _ _⟩
  rintro h z hz _ ⟨x,hx,rfl⟩
  change z * x ∈ B
  exact mul_comm x z ▸ h x hx z hz

omit [Fintype I] in
theorem crossing (hx : x ∈ A) (hz : z ∈ Z) : x * z ∈ crossed A Z :=
  cross_le.mp le_rfl _ hx _ hz

omit [Fintype I] in
theorem cross_comm (A Z : Space K I) : crossed A Z = crossed Z A := by
  have he (A Z : Space K I) : crossed A Z ≤ crossed Z A :=
    cross_le.mpr fun x hx z hz => (mul_comm z x) ▸ crossing hz hx
  exact le_antisymm (he _ _) (he _ _)

omit [Fintype I] in
theorem cross_mono {A' Z' : Space K I} (h : A ≤ A') (h' : Z ≤ Z') :
    crossed A Z ≤ crossed A' Z' :=
  cross_le.mpr fun _ hx _ hz => crossing (h hx) (h' hz)

omit [Fintype I] in
theorem cross_range (m : V K →ₗ[K] (I → K)) (A : Space K I) :
    crossed m.range A = multiplied A m := by
  refine le_antisymm (cross_le.mpr ?_) ((mult_le _ _ _).mpr ?_)
  · rintro _ ⟨x,rfl⟩ _ hw;exact mult_mem _ _ hw
  exact fun v _ hw => crossing (LinearMap.mem_range_self _ v) hw

def Clean (A Z : Space K I) := ∀ x ∈ A, x ≠ 0 → ∀ z ∈ Z, z ≠ 0 → x * z ≠ 0

omit [Fintype I] in
theorem Clean.symm (h : Clean A Z) : Clean Z A :=
  fun z hz hz' x hx hx' => by rw [mul_comm];exact h x hx hx' z hz hz'

omit [Fintype I] in
theorem Clean.down {A' Z' : Space K I} (h : Clean A Z) (hl : A' ≤ A) (hr : Z' ≤ Z) :
    Clean A' Z' := fun _ hx hx0 _ hz hz0 => h _ (hl hx) hx0 _ (hr hz) hz0

theorem Clean.bound (h : Clean A Z) (ha : 0 < finrank K A) (hz : 0 < finrank K Z) :
    finrank K A + finrank K Z ≤ finrank K (crossed A Z) + 1 := by
  induction A using WellFounded.induction (measure (fun A : Space K I => finrank K A)).wf with
  | h A ih =>
    obtain ⟨x,hx,hx0⟩ := nonzero_of_dim ha
    by_cases hdim : finrank K A = 1
    · have he : Z ⊓ (scale x).ker = (⊥ : Space K I) := by
        refine (Submodule.eq_bot_iff _).mpr fun z hz => by_contra fun hn =>
          h _ hx hx0 _ hz.1 hn hz.2
      have hh := dim_map (scale x) Z
      rw [he,finrank_bot] at hh
      have := finrank_mono (show Z.map (scale x) ≤ crossed A Z by
        rintro _ ⟨z,hz,rfl⟩;exact crossing hx hz)
      omega
    obtain ⟨z,hw,hw0⟩ := nonzero_of_dim hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h x hx hx0 z hw hw0)
    have h₁ := silent_loss A i
    have h₂ : A ⊓ silent i < A := lt_of_le_not_ge inf_le_left
      fun ht => hi (by rw [Pi.mul_apply,show x i = 0 from (ht hx).2,zero_mul];rfl)
    have h₃ := Submodule.finrank_lt_finrank_of_lt h₂
    have h₄ := ih _ h₃ (h.down inf_le_left le_rfl) (by omega)
    have h₅ : crossed (A ⊓ silent i) Z ≤ silent i :=
      cross_le.mpr fun x hx z _ => by
        change x i * z i = 0
        rw [show x i = 0 from hx.2,zero_mul]
    have := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (cross_mono h₂.le (le_refl Z)) fun ht =>
        hi (h₅ (ht (crossing hx hw))))
    omega

def Hit (A : Space K I) (i : I) := ∃ x ∈ A, x i ≠ 0

def Split (A : Space K I) (i j : I) := Hit (A ⊓ silent i) j

def Pair (A : Space K I) (i j : I) := Hit A i ∧ Split A i j

omit [Fintype I] in
theorem Hit.up {A' : Space K I} (h : Hit A i) (h' : A ≤ A') : Hit A' i :=
  h.imp fun _ hx => ⟨h' hx.1,hx.2⟩

omit [Fintype I] in
theorem Hit.shared (h : Hit A i) (h' : ¬ Split A i j) :
    ∃ r : K, ∀ x ∈ A, x j = r * x i := by
  obtain ⟨w,hw,hi⟩ := h
  refine ⟨w j / w i,fun x hx => ?_⟩
  have he : x - (x i / w i) • w ∈ A ⊓ silent i := by
    refine ⟨sub_mem hx (smul_mem _ _ hw),?_⟩
    change x i - (x i / w i)*w i = 0
    rw [div_mul_cancel₀ _ hi,sub_self]
  have hh : x j - (x i / w i)*w j = 0 := by_contra fun hn => h' ⟨_,he,hn⟩
  rw [sub_eq_zero.mp hh,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]

omit [Fintype I] in
theorem Pair.other (h : Pair A i j) : Hit A j := Hit.up h.2 inf_le_left

omit [Fintype I] in
theorem Pair.symm (h : Pair A i j) : Pair A j i := by
  refine ⟨h.other,by_contra fun hn => ?_⟩
  obtain ⟨r,hr⟩ := h.other.shared hn
  obtain ⟨w,hw,hwi⟩ := h.1
  obtain ⟨x,hx,hxj⟩ := h.2
  have hh := hr x hx.1
  rw [show x i = 0 from hx.2] at hh
  have hr0 := (mul_eq_zero.mp hh.symm).resolve_right hxj
  exact hwi (by rw [hr w hw,hr0,zero_mul])

omit [Fintype I] in
theorem Pair.ne (h : Pair A i j) : i ≠ j := by
  rintro rfl
  obtain ⟨_,hy,hy'⟩ := h.2
  exact hy' hy.2

theorem Hit.loss (h : Hit A i) : finrank K (A ⊓ silent i : Space K I) + 1 = finrank K A := by
  obtain ⟨w,hw,hwi⟩ := h
  have := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (inf_le_left (a := A) (b := silent i)) (fun he => hwi (he hw).2))
  have := silent_loss A i
  omega

theorem Pair.loss (h : Pair A i j) :
    finrank K (A ⊓ silent i ⊓ silent j : Space K I) + 2 = finrank K A :=
  (congrArg (· + 1) (Hit.loss h.2)).trans h.1.loss

omit [Fintype I] in
theorem hit_cross (hi : Hit (crossed A Z) i) : Hit A i := by
  by_contra hn
  have hh : crossed A Z ≤ silent i :=
    cross_le.mpr fun x hx z _ => by
      change x i * z i = 0
      rw [show x i = 0 from by_contra fun h => hn ⟨x,hx,h⟩,zero_mul]
  obtain ⟨_,hy,hy'⟩ := hi
  exact hy' (hh hy)

omit [Fintype I] in
theorem hit_mult (hx : Hit A i) (hz : Hit Z i) (hl : crossed A Z ≤ B) :
    Hit B i := by
  obtain ⟨x,hx,hi⟩ := hx
  obtain ⟨z,hz,hj⟩ := hz
  exact ⟨_,hl (crossing hx hz),mul_ne_zero hi hj⟩

omit [Fintype I] in
theorem silenced (A Z : Space K I) (i : I) :
    crossed (A ⊓ silent i) Z ≤ crossed A Z ⊓ silent i := by
  refine le_inf (cross_mono inf_le_left le_rfl) (cross_le.mpr ?_)
  intro x hx z _
  change x i * z i = 0
  rw [show x i = 0 from hx.2,zero_mul]

structure Arc (A Z B : Space K I) : Prop where
  dimA : finrank K A = 3
  dimZ : finrank K Z = 3
  dimB : finrank K B = 5
  clean : Clean A Z
  cross : crossed A Z ≤ B

namespace Arc

variable (h : Arc A Z B)
include h

omit [Fintype I] in
theorem rev : Arc Z A B := ⟨h.dimZ,h.dimA,h.dimB,h.clean.symm,by rw [cross_comm];exact h.cross⟩

theorem eq : crossed A Z = B := by
  apply Submodule.eq_of_le_of_finrank_le h.cross
  have hh := h.clean.bound (by rw [h.dimA];decide) (by rw [h.dimZ];decide)
  rw [h.dimA,h.dimZ] at hh
  rw [h.dimB]
  omega

theorem hit (hi : Hit B i) : Hit A i := hit_cross (Z := Z) (by rw [h.eq];exact hi)

theorem slice (hi : Hit B i) : crossed (A ⊓ silent i) Z = B ⊓ silent i := by
  have h₁ := (h.hit hi).loss
  rw [h.dimA] at h₁
  apply Submodule.eq_of_le_of_finrank_le ((silenced _ _ _).trans (inf_le_inf h.cross le_rfl))
  have hh := (h.clean.down (inf_le_left (a := A) (b := silent i)) le_rfl).bound
    (by omega) (by rw [h.dimZ];decide)
  have := hi.loss
  have := h.dimZ
  have := h.dimB
  omega

theorem pair (hij : Pair B i j) : Pair A i j :=
  ⟨h.hit hij.1, hit_cross (Z := Z) (by rw [h.slice hij.1];exact hij.2)⟩

theorem pair_b (hij : Pair A i j) (hi : Hit B i) (hj : Hit B j) : Pair B i j :=
  ⟨hi,hit_mult hij.2 (h.rev.hit hj) (h.slice hi).le⟩

theorem two (hij : Pair B i j) :
    crossed (A ⊓ silent i ⊓ silent j) Z = B ⊓ silent i ⊓ silent j := by
  have h₁ := (h.pair hij).loss
  rw [h.dimA] at h₁
  apply Submodule.eq_of_le_of_finrank_le
    ((silenced _ _ _).trans (inf_le_inf (h.slice hij.1).le le_rfl))
  have hh := (h.clean.down (show A ⊓ silent i ⊓ silent j ≤ A from inf_le_left.trans inf_le_left) le_rfl).bound
    (by omega) (by rw [h.dimZ];decide)
  have := hij.loss
  have := h.dimZ
  have := h.dimB
  omega

theorem triple (hij : Pair B i j) (hik : Pair B i k) (hjk : Pair B j k) :
    Hit (A ⊓ silent i ⊓ silent j) k := by
  refine hit_cross (Z := Z) ?_
  rw [h.two hij]
  obtain ⟨x,hx,hx'⟩ := (h.pair hik).2
  obtain ⟨z,hz,hz'⟩ := (h.rev.pair hjk).2
  exact ⟨x*z,⟨⟨h.cross (crossing hx.1 hz.1),by
    change x i * z i = 0;rw [show x i = 0 from hx.2,zero_mul]⟩,by
    change x j * z j = 0;rw [show z j = 0 from hz.2,mul_zero]⟩,mul_ne_zero hx' hz'⟩

end Arc

omit [Fintype I] in
theorem Pair.spans (h : Pair B i j) : B = B ⊓ silent i ⊔ B ⊓ silent j := by
  obtain ⟨v,hv,hv'⟩ := h.symm.2
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro w hw
  refine mem_sup.mpr ⟨w - (w i/v i) • v,⟨sub_mem hw (smul_mem _ _ hv.1),?_⟩,_,
    smul_mem _ (w i/v i) hv,sub_add_cancel _ _⟩
  change w i - (w i/v i)*v i = 0
  rw [div_mul_cancel₀ _ hv',sub_self]

omit [Fintype I] in
theorem cross_one (hi : Hit A i) (hi' : Hit B i)
    (hl : crossed (A ⊓ silent i) B ≤ N) (hr : crossed A (B ⊓ silent i) ≤ N) :
    ∃ w, crossed A B ≤ N ⊔ K ∙ w := by
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := hi'
  refine ⟨x*y,cross_le.mpr fun u hu v hv => ?_⟩
  have he : u - (u i/x i) • x ∈ A ⊓ silent i := by
    refine ⟨sub_mem hu (smul_mem _ _ hx),?_⟩
    change u i - (u i/x i)*x i = 0
    rw [div_mul_cancel₀ _ hx',sub_self]
  have hf : v - (v i/y i) • y ∈ B ⊓ silent i := by
    refine ⟨sub_mem hv (smul_mem _ _ hy),?_⟩
    change v i - (v i/y i)*y i = 0
    rw [div_mul_cancel₀ _ hy',sub_self]
  have hg := hr (crossing hx hf)
  rw [mul_sub,mul_smul_comm] at hg
  have hi : x * v ∈ N ⊔ K ∙ (x*y) :=
    (sub_add_cancel _ _ : x*v-(v i/y i) • (x*y)+(v i/y i) • (x*y)=x*v) ▸
      add_mem (mem_sup_left hg) (smul_mem _ _ (mem_sup_right (mem_span_singleton_self _)))
  have hh := hl (crossing he hv)
  rw [sub_mul,smul_mul_assoc] at hh
  simpa only [sub_add_cancel] using add_mem (mem_sup_left hh) (smul_mem _ (u i/x i) hi)

omit [Fintype I] in
theorem cross_add (A B Z : Space K I) : crossed A (B ⊔ Z) ≤ crossed A B ⊔ crossed A Z := by
  refine cross_le.mpr ?_
  intro x hx _ hz
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_sup.mp hz
  rw [mul_add]
  exact add_mem (mem_sup_left (crossing hx hw)) (mem_sup_right (crossing hx hv))

theorem cross_bound (hA : Pair A i j) (hB : Pair B i j)
    (hl : crossed (A ⊓ silent i) (B ⊓ silent j) ≤ N)
    (hr : crossed (A ⊓ silent j) (B ⊓ silent i) ≤ N) :
    finrank K (crossed A B) ≤ finrank K N + 2 := by
  have hh : crossed A (B ⊓ silent j ⊓ silent i) ≤ N := by
    rw [hA.spans,cross_comm]
    refine (cross_add _ _ _).trans (sup_le ?_ ?_)
    · rw [cross_comm];exact (cross_mono le_rfl inf_le_left).trans hl
    rw [cross_comm]
    exact (cross_mono le_rfl (inf_le_inf_left _ le_rfl |>.trans
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right))).trans hr
  obtain ⟨x,hx⟩ := cross_one hA.1 hB.symm.2 hl hh
  rw [inf_right_comm] at hh
  obtain ⟨y,hy⟩ := cross_one hA.other hB.2 hr hh
  have he : crossed A B ≤ (N ⊔ K ∙ x) ⊔ K ∙ y := by
    conv_lhs => rw [hB.spans]
    exact (cross_add _ _ _).trans (sup_le (hy.trans (sup_le_sup_right le_sup_left _))
      (hx.trans le_sup_left))
  have := finrank_mono he
  have := dim_join (N ⊔ K ∙ x) (K ∙ y)
  have := dim_join N (K ∙ x)
  have := dim_line_le (K := K) x
  have := dim_line_le (K := K) y
  omega

namespace Arc

variable (h : Arc A Z B)
include h

theorem scale_two (hij : Pair B i j)
    (hx : x ∈ A ⊓ silent i ⊓ silent j) (hx0 : x ≠ 0) :
    B ⊓ silent i ⊓ silent j = Z.map (scale x) := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rw [← h.two hij]
    rintro _ ⟨z,hz,rfl⟩
    exact crossing hx hz
  have he : Z ⊓ (scale x).ker = (⊥ : Space K I) := by
    refine (Submodule.eq_bot_iff _).mpr fun z hz => by_contra fun hn =>
      h.clean _ hx.1.1 hx0 _ hz.1 hn hz.2
  have hh := dim_map (scale x) Z
  rw [he,finrank_bot,h.dimZ] at hh
  have := hij.loss
  have := h.dimB
  omega

theorem mixed (hij : Pair B i j)
    (hx : x ∈ A ⊓ silent i ⊓ silent j) (hx0 : x ≠ 0) :
    crossed (A ⊓ silent i) (B ⊓ silent j) ≤ B.map (scale x) := by
  refine cross_le.mpr fun w hw _ hb => ?_
  have he : B ⊓ silent j ≤ (B.map (scale x)).comap (scale w) := by
    rw [← h.rev.slice hij.other]
    refine cross_le.mpr fun z hz u hu => ?_
    have hwz : w*z ∈ B ⊓ silent i ⊓ silent j := by
      refine ⟨⟨h.cross (crossing hw.1 hz.1),?_⟩,?_⟩
      · change w i * z i = 0
        rw [show w i = 0 from hw.2,zero_mul]
      change w j * z j = 0
      rw [show z j = 0 from hz.2,mul_zero]
    obtain ⟨v,hv,hv'⟩ := (h.scale_two hij hx hx0).le hwz
    change x*v = w*z at hv'
    change w*(z*u) ∈ B.map (scale x)
    refine ⟨u*v,h.cross (crossing hu hv),?_⟩
    change x*(u*v) = _
    rw [mul_left_comm,hv',mul_comm u,mul_assoc]
  exact he hb

theorem points : ∃ i j, Pair B i j := by
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := B) (by rw [h.dimB];decide)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx0
  have hi' : Hit B i := ⟨x,hx,hi⟩
  obtain ⟨y,hy,hy0⟩ := nonzero_of_dim (A := B ⊓ silent i) (by
    have := hi'.loss;have := h.dimB;omega)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy0
  exact ⟨i,j,hi',y,hy,hj⟩

/-- Two extra dimensions beyond multiplying by a word vanishing at two points. -/
theorem seven : finrank K (crossed A B) ≤ 7 := by
  obtain ⟨i,j,hij⟩ := h.points
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := A ⊓ silent i ⊓ silent j)
    (by have := (h.pair hij).loss;have := h.dimA;omega)
  have he := h.mixed hij hx hx0
  have hh := h.mixed hij.symm (x := x) (by rwa [inf_right_comm]) hx0
  have := cross_bound (h.pair hij) hij he hh
  have := finrank_map_le (scale x) B
  have := h.dimB
  omega

end Arc

theorem pair_of_dim (hd : 2 ≤ finrank K C) : ∃ i j, Pair C i j := by
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := C) (by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx0
  have hi' : Hit C i := ⟨x,hx,hi⟩
  obtain ⟨y,hy,hy0⟩ := nonzero_of_dim (A := C ⊓ silent i) (by
    have := hi'.loss;omega)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy0
  exact ⟨i,j,hi',y,hy,hj⟩

omit [Fintype I] in
theorem Pair.up {D : Space K I} (h : Pair C i j) (h' : C ≤ D) : Pair D i j :=
  ⟨h.1.up h',Hit.up h.2 (inf_le_inf h' le_rfl)⟩

omit [Fintype I] in
theorem Pair.extend (h : Pair C i j) (hk : Hit C k) : Pair C i k ∨ Pair C j k := by
  by_cases hi : Split C i k
  · exact Or.inl ⟨h.1,hi⟩
  right
  refine ⟨h.other,?_⟩
  obtain ⟨x,hx,hx'⟩ := hk
  obtain ⟨r,hr⟩ := h.1.shared hi
  obtain ⟨w,hw,hi⟩ := h.symm.2
  rw [hr x hx] at hx'
  exact ⟨w,hw,by rw [hr w hw.1];exact mul_ne_zero (left_ne_zero_of_mul hx') hi⟩

omit [Fintype I] in
theorem hit_silence (hx : Hit (A ⊓ silent i) k)
    (hz : Hit (Z ⊓ silent j) k) : Hit (crossed A Z ⊓ silent i ⊓ silent j) k := by
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨z,hz,hz'⟩ := hz
  exact ⟨x*z,⟨⟨crossing hx.1 hz.1,by
    change x i * z i = 0;rw [show x i = 0 from hx.2,zero_mul]⟩,by
    change x j * z j = 0;rw [show z j = 0 from hz.2,mul_zero]⟩,mul_ne_zero hx' hz'⟩

namespace Arc

variable (h : Arc A Z B)
include h

theorem four (hc : C ≤ B) (hij : Pair C i j) (hk : Hit C k) (hl : Hit C l)
    (hik : Pair B i k) (hjk : Pair B j k)
    (hil : Pair B i l) (hjl : Pair B j l) (hkl : Pair B k l) :
    4 ≤ finrank K (crossed A C) := by
  have hp := hij.up hc
  have h₁ : Pair (crossed A C) i j :=
    ⟨hit_mult (h.hit hp.1) hij.1 le_rfl,hit_mult (h.pair hp).2 hij.other (silenced _ _ _)⟩
  have h₂ : Hit (crossed A C ⊓ silent i ⊓ silent j) k := by
    rcases hij.extend hk with he|he
    · rw [inf_right_comm];exact hit_silence (h.pair hjk).2 he.2
    exact hit_silence (h.pair hik).2 he.2
  have h₃ : Hit (crossed A C ⊓ silent i ⊓ silent j ⊓ silent k) l := by
    rcases hij.extend hl with he|he
    · obtain ⟨x,hx,hx'⟩ := h.triple hjk hjl hkl
      obtain ⟨y,hy,hy'⟩ := he.2
      refine ⟨x*y,⟨⟨⟨crossing hx.1.1 hy.1,?_⟩,?_⟩,?_⟩,mul_ne_zero hx' hy'⟩
      · change x i*y i = 0;rw [show y i = 0 from hy.2,mul_zero]
      · change x j*y j = 0;rw [show x j = 0 from hx.1.2,zero_mul]
      change x k*y k = 0;rw [show x k = 0 from hx.2,zero_mul]
    obtain ⟨x,hx,hx'⟩ := h.triple hik hil hkl
    obtain ⟨y,hy,hy'⟩ := he.2
    refine ⟨x*y,⟨⟨⟨crossing hx.1.1 hy.1,?_⟩,?_⟩,?_⟩,mul_ne_zero hx' hy'⟩
    · change x i*y i = 0;rw [show x i = 0 from hx.1.2,zero_mul]
    · change x j*y j = 0;rw [show y j = 0 from hy.2,mul_zero]
    change x k*y k = 0;rw [show x k = 0 from hx.2,zero_mul]
  have := h₁.loss
  have := h₂.loss
  have := h₃.loss
  omega

theorem unique (hij : Pair B i j) (hik : Pair B i k) (hjk : Pair B j k)
    (hx : x ∈ A) (hi : x i = 0) (hj : x j = 0) (hk : x k = 0) : x = 0 := by
  have hh := (h.pair hij).loss
  have := (h.triple hij hik hjk).loss
  have := h.dimA
  have he : finrank K (A ⊓ silent i ⊓ silent j ⊓ silent k : Space K I) = 0 := by omega
  exact (Submodule.finrank_eq_zero.mp he).le ⟨⟨⟨hx,hi⟩,hj⟩,hk⟩

theorem five (hij : Pair B i j)
    (hik : Pair B i k) (hjk : Pair B j k)
    (hil : Pair B i l) (hjl : Pair B j l) (hkl : Pair B k l)
    (hir : Pair B i r) (hjr : Pair B j r) (hkr : Pair B k r) (hlr : Pair B l r)
    (hx : x ∈ B) (hi : x i = 0) (hj : x j = 0) (hk : x k = 0)
    (hl : x l = 0) (hr : x r = 0) : x = 0 := by
  obtain ⟨m,hm,hm0⟩ := nonzero_of_dim (A := A ⊓ silent i ⊓ silent j)
    (by have := (h.pair hij).loss;have := h.dimA;omega)
  obtain ⟨z,hz,hz'⟩ := (h.scale_two hij hm hm0).le ⟨⟨hx,hi⟩,hj⟩
  have he (k : I) (h₁ : Pair B i k) (h₂ : Pair B j k) (hk : x k = 0) : z k = 0 :=
    (mul_eq_zero.mp ((show m k * z k = x k from congrFun hz' k).trans hk)).resolve_left
      (fun hk => hm0 (h.unique hij h₁ h₂ hm.1.1 hm.1.2 hm.2 hk))
  have hs := h.rev.unique hkl hkr hlr hz (he _ hik hjk hk) (he _ hil hjl hl) (he _ hir hjr hr)
  exact hz'.symm.trans (by rw [hs,map_zero])

/-- After three points in the zero locus of a plane of words, each remaining
projective value of the plane comes from just one point. -/
theorem distinguish (hc : C ≤ B) (hd : finrank K C = 2)
    (hij : Pair B i j) (hik : Pair B i k) (hjk : Pair B j k)
    (hi : ¬Hit C i) (hj : ¬ Hit C j) (hk : ¬ Hit C k)
    (hl : Hit C l) (hr : Hit C r) (hlr : Pair B l r) :
    Pair C l r := by
  have he (t : I) (ht : Hit C t) (u : I) (hu : ¬Hit C u) (hu' : Hit B u) :
      Pair B u t := ⟨hu',by
    obtain ⟨w,hw,hw'⟩ := ht
    exact ⟨w,⟨hc hw,by_contra fun hn => hu ⟨w,hw,hn⟩⟩,hw'⟩⟩
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := C ⊓ silent l)
    (by have := hl.loss;omega)
  exact ⟨hl,x,hx,fun h0 => hx0 (h.five hij hik hjk (he _ hl _ hi hij.1)
    (he _ hl _ hj hij.other) (he _ hl _ hk hik.other) (he _ hr _ hi hij.1)
    (he _ hr _ hj hij.other) (he _ hr _ hk hik.other) hlr (hc hx.1)
    (by_contra fun hn => hi ⟨x,hx.1,hn⟩) (by_contra fun hn => hj ⟨x,hx.1,hn⟩)
    (by_contra fun hn => hk ⟨x,hx.1,hn⟩) hx.2 h0)⟩

end Arc

def spots (A : Space K I) : Set I := {i | Hit A i}

def packet (A B : Space K I) (i : I) := {j ∈ spots A | ¬Pair B i j}

def Small (A B : Space K I) := ∀ i, Hit A i → (packet A B i).ncard ≤ 2

theorem Pair.sparse (h : Pair C i j) (hd : finrank K C = 2)
    (hx : x ∈ C) (hi : x i = 0) (hj : x j = 0) : x = 0 := by
  have he := h.loss
  have hh : finrank K (C ⊓ silent i ⊓ silent j : Space K I) = 0 := by omega
  exact (Submodule.finrank_eq_zero.mp hh).le ⟨⟨hx,hi⟩,hj⟩

namespace Arc

variable (h : Arc A Z B)
include h

theorem four_many (hc : C ≤ B) (hd : finrank K C = 2)
    (hs : 7 ≤ (spots C).ncard) (ht : Small C B) :
    4 ≤ finrank K (crossed A C) := by
  obtain ⟨i,j,hij⟩ := pair_of_dim hd.ge
  obtain ⟨k,hk,hik,hjk⟩ : ∃ k, Hit C k ∧ Pair B i k ∧ Pair B j k := by
    by_contra! h
    have hu : spots C ⊆ packet C B i ∪ packet C B j := by
      intro k hk
      by_cases he : Pair B i k
      · exact Or.inr ⟨hk,h k hk he⟩
      exact Or.inl ⟨hk,he⟩
    have := (Set.ncard_mono hu).trans (Set.ncard_union_le _ _)
    have := ht _ hij.1
    have := ht _ hij.other
    omega
  by_contra! hsmall
  have hu : spots C ⊆ packet C B i ∪ packet C B j ∪ packet C B k := by
    intro l hl
    by_cases hil : Pair B i l
    · by_cases hjl : Pair B j l
      · exact Or.inr ⟨hl,fun hkl => (h.four hc hij hk hl hik hjk hil hjl hkl).not_gt hsmall⟩
      exact Or.inl (Or.inr ⟨hl,hjl⟩)
    exact Or.inl (Or.inl ⟨hl,hil⟩)
  have := (Set.ncard_mono hu).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (packet C B i) (packet C B j)
  have := ht _ hij.1
  have := ht _ hij.other
  have := ht _ hk
  omega

theorem sparse (hc : C ≤ B) (hd : finrank K C = 2)
    (ht : Small C B) (hij : Pair B i j) (hik : Pair B i k) (hjk : Pair B j k)
    (hi : ¬Hit C i) (hj : ¬Hit C j) (hk : ¬Hit C k)
    (hx : x ∈ C) (hx0 : x ≠ 0) : (QCount.missed (spots C) x).ncard ≤ 2 := by
  rcases (QCount.missed (spots C) x).eq_empty_or_nonempty with h0 | ⟨l,hl⟩
  · simp [h0]
  have hs : QCount.missed (spots C) x ⊆ packet C B l := by
    intro r hr
    exact ⟨hr.1,fun hlr => hx0 ((h.distinguish hc hd hij hik hjk hi hj hk hl.1 hr.1 hlr).sparse
      hd hx hl.2 hr.2)⟩
  exact (Set.ncard_mono hs).trans (ht l hl.1)

end Arc

section

variable {D : Space K I}

def Localized (A : Space K I) (i : I) (w : I → K) :=
  ∀ j, Pair A i j → w j = 0

def Stable (A D : Space K I) := crossed A D ≤ D

omit [Fintype I] in
theorem hit_all (h1 : (1 : I → K) ∈ A) (i : I) : Hit A i := ⟨_,h1,one_ne_zero⟩

omit [Fintype I] in
theorem hit_eq (h1 : (1 : I → K) ∈ A) (hn : ¬Pair A i j) :
    ∀ x ∈ A, x j = x i := by
  obtain ⟨r,hr⟩ := (hit_all h1 i).shared (fun h => hn ⟨hit_all h1 i,h⟩)
  have he := hr _ h1
  simp at he
  simpa only [← he,one_mul] using hr

theorem Stable.project (h : Stable A D) (h1 : (1 : I → K) ∈ A) (i : I)
    (hx : x ∈ D) :
    ∃ z ∈ D, Localized A i z ∧ ∀ j, ¬Pair A i j → z j = x j := by
  suffices hh : ∀ s : Finset I, ∃ z ∈ D, (∀ j ∈ s, Pair A i j → z j = 0) ∧
      ∀ j, ¬Pair A i j → z j = x j by
    obtain ⟨z,hz,hz',he⟩ := hh univ
    exact ⟨z,hz,fun j => hz' j (mem_univ _),he⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp,fun _ _ => rfl⟩
  | @insert j s hj ih =>
    obtain ⟨z,hz,hz',he⟩ := ih
    by_cases h' : Pair A i j
    · obtain ⟨y,hy,hy'⟩ := h'.symm.2
      refine ⟨(y i)⁻¹ • (y * z),smul_mem _ _ (h (crossing hy.1 hz)),?_,?_⟩
      · intro k hk hk'
        rw [Pi.smul_apply,Pi.mul_apply]
        rcases mem_insert.mp hk with rfl|hs
        · rw [show y k = 0 from hy.2,zero_mul,smul_zero]
        rw [hz' k hs hk',mul_zero,smul_zero]
      intro k hk
      rw [Pi.smul_apply,Pi.mul_apply,hit_eq h1 hk y hy.1,smul_eq_mul,inv_mul_cancel_left₀ hy',he _ hk]
    exact ⟨z,hz,fun k hk hk' => hz' k ((mem_insert.mp hk).resolve_left
      (fun he => h' (he ▸ hk'))) hk',he⟩

omit [Fintype I] in
theorem not_pair_self (A : Space K I) (i : I) : ¬Pair A i i := fun h => h.ne rfl

theorem Stable.project_hit (h : Stable A D) (h1 : (1 : I → K) ∈ A)
    (hi : Hit D i) : ∃ z ∈ D, Localized A i z ∧ z i ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨z,hz,hz',he⟩ := h.project h1 i hx
  exact ⟨z,hz,hz',by rwa [he i (not_pair_self A i)]⟩

/-- Distinct projective values of a stable code force distinct multiplier
directions, provided no direction supports two independent words. -/
theorem Stable.compare (h : Stable A D) (h1 : (1 : I → K) ∈ A)
    (hs : ∀ i, ∀ x ∈ D, Localized A i x → x ≠ 0 →
      ∀ y ∈ D, Localized A i y → y ∈ K ∙ x) (hi : Pair D i j) :
    Pair A i j := by
  by_contra hn
  obtain ⟨x,hx,hx',hi'⟩ := h.project_hit h1 hi.1
  obtain ⟨y,hy,hj⟩ := hi.2
  obtain ⟨z,hz,hz',he⟩ := h.project h1 i hy.1
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp
    (hs i x hx hx' (fun h => hi' (by rw [h];rfl)) z hz hz')
  have hh : r*x i = 0 := (he _ (not_pair_self _ _)).trans hy.2
  exact hj (by rw [← he j hn,(mul_eq_zero.mp hh).resolve_right hi',zero_smul];rfl)

theorem triple_of_dim (hd : 3 ≤ finrank K D) :
    ∃ i j k, Pair D i j ∧ Pair D i k ∧ Pair D j k := by
  obtain ⟨i,j,hij⟩ := pair_of_dim (show 2 ≤ finrank K D by omega)
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := D ⊓ silent i ⊓ silent j) (by
    have := hij.loss;omega)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx'
  exact ⟨i,j,k,hij,⟨hij.1,x,hx.1,hk⟩,⟨hij.other,x,⟨hx.1.1,hx.2⟩,hk⟩⟩

/-- Values on a supported input, tested against the other physical row.
The result is nonzero for some physical output and zero on all labels. -/
def Reads (A B C D : Space K I) :=
  ∃ k : I → K,
    (∀ w ∈ D, ∀ y ∈ C, w ⬝ᵥ (k * y) = 0) ∧
    ∀ i w, w ∈ D → Localized A i w → w ≠ 0 → ∃ z ∈ B, w ⬝ᵥ (k * z) ≠ 0

namespace Arc

variable (h : Arc A Z B)
include h

theorem vanishes (hi : Hit B i) (hw : Localized A i w) (hz : z ∈ B) (hz' : z i = 0)
    (k : I → K) : w ⬝ᵥ (k * z) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : Pair A i j
  · rw [hw _ hj,zero_mul]
  have he : z j = 0 := by_contra fun hn => hj (h.pair ⟨hi,z,⟨hz,hz'⟩,hn⟩)
  rw [Pi.mul_apply,he,mul_zero,mul_zero]

theorem fixed (hi : Hit B i) (hw : Localized A i w)
    (hy : y ∈ B) (hy' : y i ≠ 0)
    (hz : z ∈ B) (k : I → K) :
    w ⬝ᵥ (k * z) = z i / y i * (w ⬝ᵥ (k * y)) := by
  let r := z i / y i
  have he := h.vanishes hi hw (sub_mem hz (smul_mem _ r hy)) (by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r,div_mul_cancel₀ _ hy',sub_self]) k
  rwa [mul_sub,mul_smul_comm,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at he

theorem unmarked (hc : C ≤ B) (hr : Reads A B C D)
    (hw : w ∈ D) (hw' : Localized A i w) (hw0 : w ≠ 0) : ¬Hit C i := by
  rintro ⟨y,hy,hy'⟩
  obtain ⟨k,hk,hk'⟩ := hr
  obtain ⟨z,hz,hz'⟩ := hk' i w hw hw' hw0
  exact hz' (by rw [h.fixed ⟨y,hc hy,hy'⟩ hw' (hc hy) hy' hz,hk w hw y hy,mul_zero])

theorem simple (hi : Hit B i) (hr : Reads A B C D)
    (hw : w ∈ D) (hw' : Localized A i w) (hw0 : w ≠ 0)
    (hx : x ∈ D) (hx' : Localized A i x) : x ∈ K ∙ w := by
  obtain ⟨k,_,hk⟩ := hr
  obtain ⟨y,hy,hy'⟩ := hk i w hw hw' hw0
  have hyi : y i ≠ 0 := fun h0 => hy' (h.vanishes hi hw' hy h0 _)
  let r := (x ⬝ᵥ (k*y))/(w ⬝ᵥ (k*y))
  refine mem_span_singleton.mpr ⟨r,(sub_eq_zero.mp ?_).symm⟩
  by_contra hn
  have he : Localized A i (x-r • w) := fun j hj => by
    simp [hx' j hj,hw' j hj]
  obtain ⟨z,hz,hz'⟩ := hk _ _ (sub_mem hx (smul_mem _ r hw)) he hn
  apply hz'
  rw [h.fixed hi he hy hyi hz,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    show r * _ = _ from div_mul_cancel₀ _ hy',sub_self,mul_zero]

end Arc

structure Codes (A Z B C D : Space K I) : Prop where
  dimA : finrank K A = 3
  dimB : finrank K B = 5
  dimC : finrank K C = 2
  total : 6 ≤ finrank K D + finrank K Z
  gap : finrank K (crossed A D) + finrank K (crossed A C) ≤ finrank K (crossed A B)
  one : (1 : I → K) ∈ A
  sub : C ≤ B
  cross : crossed A Z ≤ B
  read : Reads A B C D
  full : ∀ i, Hit B i
  labels : 8 ≤ (spots C).ncard
  local_cost : 5 + finrank K (crossed A C) ≤ (spots C).ncard
  ternary : (∀ x ∈ C, x ≠ 0 → (QCount.missed (spots C) x).ncard ≤ 2) → (spots C).ncard ≤ 8
  small : Small C B

namespace Codes

variable (H : Codes A Z B C D)
include H

theorem advance : D ≤ crossed A D := by
  intro d hd
  simpa only [one_mul] using crossing H.one hd

theorem not_arc (h : Arc A Z B) : False := by
  have hh := h.four_many H.sub H.dimC (by have := H.labels;omega) H.small
  have := H.total
  have := H.gap
  have := h.seven
  have := finrank_mono H.advance
  have := h.dimZ
  have hd : Stable A D := (Submodule.eq_of_le_of_finrank_le H.advance (by omega)).ge
  obtain ⟨i,j,k,hij,hik,hjk⟩ := triple_of_dim (D := D) (by omega)
  have he (i j : I) (hij : Pair D i j) := h.pair_b (hd.compare H.one
    (fun d _ h1 h2 h3 _ => h.simple (H.full d) H.read h1 h2 h3) hij) (H.full _) (H.full _)
  have hz (i : I) (hi : Hit D i) : ¬Hit C i := by
    obtain ⟨x,hx,hx',hi⟩ := hd.project_hit H.one hi
    exact h.unmarked H.sub H.read hx hx' (fun h => hi (h ▸ rfl))
  have := H.ternary (fun _ hx hx' => h.sparse H.sub H.dimC H.small
    (he i j hij) (he i k hik) (he j k hjk)
    (hz _ hij.1) (hz _ hij.other) (hz _ hik.other) hx hx')
  have := H.local_cost
  omega

theorem clean_bound (h : Clean A Z) : finrank K Z ≤ 2 := by
  by_contra! hsmall
  have := h.bound (by rw [H.dimA];decide) (by omega)
  have := finrank_mono H.cross
  have := H.dimA
  have := H.dimB
  exact H.not_arc ⟨H.dimA,by omega,H.dimB,h,H.cross⟩

end Codes

end

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

/-- A column avoiding coincidences of the short labels after projection. -/
structure View (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K) : Prop
    extends Frame a b c P s where
  hp : p ∈ P
  hp0 : p ≠ 0
  hq : q ≠ 0
  live : ∀ i, exteriorFan a s p q i ≠ 0
  fill : ∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t
  shape : ∀ t ⊆ s, atLine a p t → oneImage a P t ∨ oneForm a P t
  outside : ∀ i ∈ s, c i ∉ byCols (K ∙ p)
  lift : ∀ i j, c i ∉ byCols P → ∀ r : K, c j - r • c i ∈ byCols (K ∙ p) → c j = r • c i

theorem c_visible (h : Frame a b c P s) (hi : i ∈ s) : c i ≠ 0 := by
  intro hc
  have he : LeastSupport (flipList a) (turn (byCols P)) := by
    intro a' b' c' h'
    have hh := h'.flip.block_support h.length h.plane
      (s := active a' (turn (byCols P))) (by
        rw [← flip_active a' (turn (byCols P)),turn_cols,turn_rows])
    rw [flip_active,h.active_eq,h.size]
    exact hh
  exact he.nonzero h.formula.flip (by rwa [flip_active,h.active_eq]) (by simp [flipList,hc])

theorem disjoint_column (h : Apart K p x) (hp : X ∈ byCols (K ∙ p))
    (hx : X ∈ byCols (K ∙ x)) : X = 0 := by
  ext i j
  exact congrFun (h.both (hp j) (hx j)) i

omit [Fintype I] in
theorem together (hp : p ∈ P) (hx : x ∈ P)
    (hpx : Apart K p x) (hi : c i ∉ byCols P) {r : K} (hr : c j - r • c i ∈ byCols (K ∙ p))
    (hs : ∃ t : K, c j - t • c i ∈ byCols (K ∙ x)) : c j = r • c i := by
  obtain ⟨t,ht⟩ := hs
  have he : t = r := by
    by_contra hn
    apply hi
    apply ((byCols P).smul_mem_iff (sub_ne_zero.mpr hn)).mp
    convert sub_mem (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp) hr)
      (cols_sub ((span_singleton_le_iff_mem _ _).mpr hx) ht) using 1
    module
  subst t
  exact sub_eq_zero.mp (disjoint_column hpx hr ht)

def optics (a c : I → M K) (p : V K) :=
  (directionColor a c p, {i | c i ∈ byCols (K ∙ p)},
    {ij : I × I | ∃ t : K, c ij.2 - t • c ij.1 ∈ byCols (K ∙ p)})

section

variable [Infinite K]

/-- Three distinct directions with the same finite data give a test in generic position. -/
theorem single_view (h : Frame a b c P s) (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (he : optics a c p = optics a c x) (hf : optics a c p = optics a c z) :
    ∃ q, View a b c P s p q := by
  simp only [optics,directionColor,Prod.mk.injEq] at he hf
  have he' (i : I) : a i *ᵥ p = 0 ↔ a i *ᵥ x = 0 := Set.ext_iff.mp he.1.1 i
  have hf' (i : I) : a i *ᵥ p = 0 ↔ a i *ᵥ z = 0 := Set.ext_iff.mp hf.1.1 i
  have hv : ∀ i ∈ s, a i *ᵥ p ≠ 0 :=
    fun i hi => visible_at_pair h.plane hp hx hpx (h.active_eq.ge hi) (he' i).mp
  obtain ⟨q,hq,hl⟩ := h.computes.exterior_generic hp hpx.1 hv
  refine ⟨q,h,hp,hpx.1,hq,hl,?_,?_,?_,?_⟩
  · intro t _ ht
    have hh : byCols (K ∙ x) ≤ hull c t := (Set.ext_iff.mp he.1.2.2 t).mp ht
    rw [← hpx.basis h.plane hp hx,cols_sup]
    exact sup_le ht hh
  · intro t ht hl
    refine direction_shape h.plane hp hx hz hpx hpz hxz (fun i hi => ?_) hl
      ((Set.ext_iff.mp he.1.2.1 t).mp hl) ((Set.ext_iff.mp hf.1.2.1 t).mp hl)
    exact ⟨hv _ (ht hi),mt (he' i).mpr (hv _ (ht hi)),mt (hf' i).mpr (hv _ (ht hi))⟩
  · intro i hi hci
    exact c_visible h hi (disjoint_column hpx hci ((Set.ext_iff.mp he.2.1 i).mp hci))
  intro i j hi t ht
  exact together hp hx hpx hi ht ((Set.ext_iff.mp he.2.2 (i,j)).mp ⟨_,ht⟩)

theorem three_views (h : Frame a b c P s) :
    ∃ p x z q y w, View a b c P s p q ∧ View a b c P s x y ∧ View a b c P s z w ∧
      Apart K p x ∧ Apart K p z ∧ Apart K x z := by
  obtain ⟨p,hp,x,hx,z,hz,hpx,hpz,hxz,he,hf⟩ :
      ∃ p ∈ P, ∃ x ∈ P, ∃ z ∈ P, Apart K p x ∧ Apart K p z ∧ Apart K x z ∧
        optics a c p = optics a c x ∧ optics a c p = optics a c z := by
    obtain ⟨p,hp,x,hx,h⟩ := some_pair h.plane.ge
    obtain ⟨r,u,v,hru,hrv,huv,he,hf⟩ := three_colors fun t : K =>
      optics a c (p + t • x)
    exact ⟨_,add_mem hp (smul_mem _ r hx),_,add_mem hp (smul_mem _ u hx),_,
      add_mem hp (smul_mem _ v hx),slope_apart h hru,slope_apart h hrv,
      slope_apart h huv,he,hf⟩
  obtain ⟨q,hq⟩ := single_view h hp hx hz hpx hpz hxz he hf
  obtain ⟨y,hy⟩ := single_view h hx hp hz hpx.symm hxz hpz he.symm (he.symm.trans hf)
  obtain ⟨w,hw⟩ := single_view h hz hp hx hpz.symm hxz.symm hpx hf.symm (hf.symm.trans he)
  exact ⟨_,_,_,_,_,_,hq,hy,hw,hpx,hpz,hxz⟩

end

theorem view [Infinite K] (h : Frame a b c P s) :
    ∃ p q, View a b c P s p q := by
  obtain ⟨p,_,_,q,_,_,h, _⟩ := three_views h
  exact ⟨p,q,h⟩

end

section

variable {K I : Type} [Field K] [Fintype I]
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace View

variable (H : View a b c P s p q)

abbrev fan' (_ : View a b c P s p q) := exteriorFan a s p
abbrev m := ratio H.fan' q
abbrev A := H.m.range
abbrev tests (L : Lines K) := (exteriorTests c s L).map (scale (H.fan' q))
abbrev B := H.tests (K ∙ p)
abbrev C := H.tests P
abbrev N (_ : View a b c P s p q) := (words b s).range
abbrev Z := conductor H.B H.m
abbrev D := conductor H.N H.m

theorem unit : H.m q = 1 := ratio_one H.live

theorem dim_tests (hl : L ≤ P) :
    finrank K (H.tests L) + 3 * finrank K L = 8 := by
  have hc := H.computes.has_plane H.plane le_rfl (by rw [cols_dim,H.plane];decide)
  rw [tests,dim_inj _ _ (scale_inj H.live)]
  exact (exteriorTests_dim ((cols_sub hl).trans hc)).trans H.short

theorem dim_B : finrank K H.B = 5 := by
  have he := H.dim_tests ((span_singleton_le_iff_mem _ _).mpr H.hp)
  rw [finrank_span_singleton H.hp0] at he
  unfold B
  omega

theorem dim_C : finrank K H.C = 2 := by
  have he := H.dim_tests le_rfl
  rw [H.plane] at he
  unfold C
  omega

theorem sub : H.C ≤ H.B :=
  Submodule.map_mono (exteriorTests_anti c s ((span_singleton_le_iff_mem _ _).mpr H.hp))

theorem fill_scaled (w : s → K) (hw : w ∈ H.B)
    (v : V K) (hv : v ≠ 0) (hz : H.m v * w = 0) : w ∈ H.C := by
  obtain ⟨y,hy,rfl⟩ := hw
  rw [ratio_product H.live] at hz
  obtain ⟨Z,hz',rfl⟩ := hy
  exact ⟨_,H.computes.exterior_fill H.hp H.fill _ ⟨Z,rfl⟩ v hv hz,rfl⟩

theorem injective : Function.Injective H.m := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hn
  have he : H.B ≤ H.C := fun w hw => H.fill_scaled w hw v hn (by rw [hv,zero_mul])
  have := finrank_mono he
  rw [H.dim_B,H.dim_C] at this
  omega

theorem dim_A : finrank K H.A = 3 :=
  (LinearMap.finrank_range_of_inj H.injective).trans dimV

theorem dim_N : finrank K H.N = 9 := (read_rank b s).trans H.long

end View

end

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace View

variable (H : View a b c P s p q)

theorem left : H.D ≤ H.N := conductor_le _ _ H.unit

theorem product : crossed H.A H.Z ≤ H.B := by
  rw [cross_range]
  exact (mult_le _ _ _).mpr fun q _ hu => hu q

theorem orth (v : V K) (x) (hx : x ∈ H.N) (w) (hw : w ∈ H.B) :
    x ⬝ᵥ (H.m v * w) = 0 := by
  obtain ⟨y,hy,rfl⟩ := hw
  rw [ratio_product H.live]
  exact H.computes.exterior_zero H.hp (mem_span_singleton_self p) v x hx y hy

theorem lower_bound : 6 ≤ finrank K H.D + finrank K H.Z := by
  have he := conductor_bound _ _ _ H.unit H.hq H.orth
  rw [H.dim_B,H.dim_N,Set.fintypeCard_eq_ncard,H.size] at he
  unfold D Z
  omega

theorem tests_cross (L : Lines K) :
    crossed H.A (H.tests L) = multiplied (exteriorTests c s L) H.fan' :=
  (cross_range _ _).trans (ratio_multiplied H.live _)

theorem gap : finrank K (crossed H.A H.D) + finrank K (crossed H.A H.C) ≤
    finrank K (crossed H.A H.B) := by
  rw [C,B,H.tests_cross,H.tests_cross,cross_range]
  exact H.computes.exterior_gap H.plane H.hp H.hp0 _

theorem max_B : finrank K (crossed H.A H.B) ≤ 9 := by
  rw [cross_range]
  have he := code_orth (mult_orth _ _ _ H.orth)
  rw [H.dim_N,Set.fintypeCard_eq_ncard,H.size] at he
  omega

theorem hit_iff (i : s) : Hit (H.tests L) i ↔ c i ∉ byCols L := by
  constructor
  · rintro ⟨_,⟨_,⟨Z,hz,rfl⟩,rfl⟩,hi⟩ he
    exact hi (by
      change H.fan' q i * trace (c i*Z) = 0
      rw [mem_perp'.mp hz _ he,mul_zero])
  intro he
  obtain ⟨Z,hz,hi⟩ := separator he
  exact ⟨_,⟨_,⟨Z,hz,rfl⟩,rfl⟩,mul_ne_zero (H.live i) hi⟩

theorem hit_B (i : s) : Hit H.B i := (H.hit_iff _).mpr (H.outside _ i.property)

theorem hit_C (i : s) : Hit H.C i ↔ i.val ∈ active c (perp (byCols P)) := by
  rw [← not_iff_not,H.hit_iff,inactive,perp_perp,not_not]

theorem spots_C : Subtype.val '' spots H.C = labels c P s := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.property,(H.hit_C j).mp hj⟩
  intro hi
  exact ⟨⟨i,hi.1⟩,(H.hit_C _).mpr hi.2,rfl⟩

theorem size_C : (spots H.C).ncard = (labels c P s).ncard := by
  rw [← H.spots_C,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem cost_C : 5 + finrank K (crossed H.A H.C) ≤ (spots H.C).ncard := by
  have he := QCount.local_orth (b := onSet b s) (H := crossed H.A H.C)
    (J := spots H.C) (by
      rw [C,H.tests_cross]
      exact fun Y w hw => H.computes.exterior_orth H.hp _ ⟨Y,rfl⟩ w hw)
    (by
      intro w hw i hi
      have hh : crossed H.A H.C ≤ silent i :=
        cross_le.mpr (fun x _ y hy => by
          change x i * y i = 0
          rw [show y i = 0 from by_contra fun hn => hi ⟨y,hy,hn⟩,mul_zero])
      exact hh hw)
  rw [width_on,H.spots_C] at he
  exact (Nat.add_le_add_right H.label_width _).trans he

end View

theorem idx_member (hi : i ∈ s.toFinset) : i ∈ s := Set.mem_toFinset.mp hi

/-- Projection from a label outside the output space deletes all its copies. -/
theorem packet_size (H : Frame a b c P s) (hi : c i ∉ byCols P)
    (ht : t ⊆ s) (hi' : i ∈ t) (hd : ∀ j ∈ t, c j ∈ K ∙ c i) : t.ncard ≤ 2 := by
  obtain ⟨Z,hz,hiZ⟩ := separator hi
  let c' := along (c i) Z ∘ c
  have hc : ∀ j ∈ t, c' j = 0 := by
    intro j hj
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (hd j hj)
    rw [show c' j = along _ _ (c j) from rfl,← hr,map_smul,along_self hiZ,smul_zero]
  have hs : s \ t ⊆ s \ {i} := Set.sdiff_subset_sdiff (Set.Subset.refl _)
    (Set.singleton_subset_iff.mpr hi')
  have he : Computes a b c' (s \ t) (byCols P) := by
    intro X hx
    apply gives_iff_out.mpr
    intro Y
    rw [(H.computes.move (cols_sends le_rfl) hz hiZ hx).out]
    symm
    apply sum_subset (idx_sub hs)
    intro j hj hj'
    have hj := idx_member hj
    have hm : j ∈ t := by_contra fun hn => hj' (idx_in ⟨hj.1,hn⟩)
    rw [hc _ hm,smul_zero]
  have hh : hull c' (s \ {i}) ≤ hull c' (s \ t) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases h : j ∈ t
    · rw [hc j h];exact zero_mem _
    exact mem_hull c' ⟨hj.1,h⟩
  have hl := (block_lb I H.plane).output he (cols_sends le_rfl)
  rw [cols_dim,H.plane] at hl
  have := along_width c s i Z (c_visible H (ht hi'))
  have hn : width c' (s \ {i}) ≤ width c' (s \ t) := finrank_mono hh
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := H.size
  have := H.short
  unfold c' at *
  omega

namespace View

variable (H : View a b c P s p q)

theorem same_label (i j : s) (hi : Hit H.C i) (hj : ¬Pair H.B i j) :
    c j ∈ K ∙ c i := by
  obtain ⟨r,hr⟩ := (H.hit_B i).shared (fun h => hj ⟨H.hit_B i,h⟩)
  let t := r * H.fan' q i / H.fan' q j
  refine mem_span_singleton.mpr ⟨t,(H.lift _ _ ((H.hit_iff _).mp hi) t ?_).symm⟩
  rw [← perp_perp (byCols _),mem_perp]
  intro Z hz
  have he := hr _ ⟨_,⟨Z,hz,rfl⟩,rfl⟩
  change H.fan' q j * trace (c j * Z) = r * (H.fan' q i * trace (c i * Z)) at he
  rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero]
  unfold t
  rw [div_mul_eq_mul_div,eq_div_iff (H.live j)]
  linear_combination he

theorem small : Small H.C H.B := by
  intro i hi
  let t := packet H.C H.B i
  have ht : Subtype.val '' t ⊆ s := by rintro _ ⟨j,_,rfl⟩;exact j.property
  have hi' : i.val ∈ Subtype.val '' t := ⟨i,⟨hi,not_pair_self _ _⟩,rfl⟩
  have hh := packet_size H.toFrame ((H.hit_iff i).mp hi) ht hi' (by
    rintro _ ⟨j,hj,rfl⟩
    exact H.same_label i j hi hj.2)
  rwa [Set.ncard_image_of_injective t Subtype.val_injective] at hh

theorem supported (i : s) (hw : Localized H.A i (words b s Y)) (v : V K) :
    dy p v * Y = H.m v i • (dy p q * Y) := by
  have he : words a s (dy p v) * words b s Y =
      H.m v i • (words a s (dy p q) * words b s Y) := by
    rw [← exteriorFan_apply,← exteriorFan_apply,← ratio_mul H.live v]
    funext j
    rw [Pi.mul_apply,Pi.mul_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    by_cases hj : Pair H.A i j
    · rw [hw _ hj,mul_zero,mul_zero,mul_zero]
    have hv := hit_eq (A := H.A) ⟨q,H.unit⟩ hj _ (LinearMap.mem_range_self H.m v)
    change H.m v j * _ * _ = _
    rw [hv,mul_assoc]
  rw [← (H.computes (dy_cols H.hp v)).factor,← (H.computes (dy_cols H.hp q)).factor,
    he,map_smul]

theorem supported_nonzero (i : s) (hw : Localized H.A i (words b s Y))
    (hw' : words b s Y ≠ 0) : q ᵥ* Y ≠ 0 := by
  intro hn
  have ht (v : V K) : v ᵥ* Y = 0 := by
    have he := H.supported i hw v
    rw [dy,dy,vecMulVec_mul,vecMulVec_mul,hn,vecMulVec_zero,smul_zero] at he
    exact dy_inj H.hp0 (he.trans (vecMulVec_zero _).symm)
  have he : Y = 0 := by
    ext j k
    simpa using congrFun (ht (Pi.single j 1)) k
  exact hw' (by rw [he,map_zero])

theorem reads : Reads H.A H.B H.C H.D := by
  obtain ⟨x,hx,hpx⟩ := pair_inside H.plane.ge H.hp H.hp0
  let k := (H.fan' q)⁻¹ * words a s (dy x q)
  have he (y : s → K) : k * scale (H.fan' q) y = words a s (dy x q) * y := by
    funext i
    change ((H.fan' q i)⁻¹ * words a s (dy x q) i) * (H.fan' q i * y i) = _
    rw [Pi.mul_apply]
    have hh := inv_mul_cancel₀ (H.live i)
    linear_combination words a s (dy x q) i * y i * hh
  refine ⟨k,?_,?_⟩
  · intro w hw z hz
    obtain ⟨Y,rfl⟩ := H.left hw
    obtain ⟨_,⟨Z,hz,rfl⟩,rfl⟩ := hz
    rw [he,(H.computes (dy_cols hx q)).words_dot]
    exact mem_perp'.mp hz _ (cols_sends le_rfl (dy_cols hx q) Y)
  intro i w hw hw' hw0
  obtain ⟨Y,rfl⟩ := H.left hw
  have hn := H.supported_nonzero i hw' hw0
  have ht : dy x q * Y ∉ byCols (K ∙ p) := by
    rw [dy,vecMulVec_mul]
    exact fun ht => dy_ne hpx.symm.1 hn (disjoint_column hpx ht
      (dy_cols (mem_span_singleton_self _) _))
  obtain ⟨Z,hz,hz'⟩ := separator ht
  exact ⟨_,⟨_,⟨Z,hz,rfl⟩,rfl⟩,by
    rw [he,(H.computes (dy_cols hx q)).words_dot]
    exact hz'⟩

end View

variable {E : Type} [Field E] (f : K →+* E)

theorem extend (h : Frame a b c P s) :
    Frame (upList f a) (upList f b) (upList f c) (grow f P) s := by
  refine ⟨?_,h.length,(grow_dim f _).trans h.plane,?_,h.size⟩
  · have he := (h.formula.computes (Set.subset_univ (active a ⊤))).extend f
    have hh : spread f (⊤ : Family K) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [spread_dim,finrank_top,dimM,dimM])
    rw [hh] at he
    intro X Y Z
    simpa using he (X := X) mem_top Y Z
  rw [← spread_cols,active_up,h.active_eq]

omit [Fintype I] in
theorem lift_test {x : s → K} (hx : x ∈ exteriorTests c s P) :
    f ∘ x ∈ exteriorTests (upList f c) s (grow f P) := by
  obtain ⟨X,hx,rfl⟩ := hx
  refine ⟨up f X,?_,?_⟩
  · rw [← spread_cols,← spread_ann]
    exact in_spread f hx
  funext i
  change trace (up f (c i) * up f X) = f (trace (c i * X))
  rw [← up_mul,up_trace]

omit [Fintype I] in
theorem lift_scaled (u : s → E) (hu : ∀ i, u i ≠ 0)
    {x : s → K} (hx : x ∈ exteriorTests c s P) (hx0 : x ≠ 0) :
    ∃ y ∈ (exteriorTests (upList f c) s (grow f P)).map (scale u),
      y ≠ 0 ∧ ∀ i, y i = 0 ↔ x i = 0 := by
  let y := scale u (f ∘ x)
  have he (i : s) : y i = 0 ↔ x i = 0 := by
    change u i * f (x i) = 0 ↔ x i = 0
    simp [hu i,map_eq_zero_iff f f.injective]
  exact ⟨y,⟨_,lift_test f hx,rfl⟩,fun h => hx0 (funext fun i => (he i).mp (congrFun h i)),he⟩

theorem ternary_count {a b c : I → M F₃} {P : Lines F₃}
    (f : F₃ →+* E) (h : Frame a b c P s) {J : Set s} {u : s → E} {k : ℕ}
    (hu : ∀ i, u i ≠ 0)
    (hh : ∀ y ∈ (exteriorTests (upList f c) s (grow f P)).map (scale u), y ≠ 0 →
      (QCount.missed J y).ncard ≤ k) : J.ncard ≤ 4*k := by
  have hd := h.computes.exterior_dim h.plane
  rw [h.short] at hd
  refine QCount.four_words (Q := exteriorTests c s P) (by omega) ?_
  intro x hx hx'
  obtain ⟨y,hy,hy',he⟩ := lift_scaled f u hu hx hx'
  exact (Set.ncard_mono (show QCount.missed J x ⊆ QCount.missed J y from
    fun i hi => ⟨hi.1,(he i).mpr hi.2⟩)).trans (hh _ hy hy')

theorem codes {a b c : I → M F₃} {P : Lines F₃} {p q : V E}
    (f : F₃ →+* E) (h : Frame a b c P s)
    (H : View (upList f a) (upList f b) (upList f c) (grow f P) s p q) :
    Codes H.A H.Z H.B H.C H.D :=
  ⟨H.dim_A,H.dim_B,H.dim_C,H.lower_bound,H.gap,⟨q,H.unit⟩,H.sub,H.product,
    H.reads,H.hit_B,by rw [H.size_C];exact H.label_size,H.cost_C,
    ternary_count f h (k := 2) H.live,H.small⟩

theorem clean_bound {a b c : I → M F₃} {P : Lines F₃} {p q : V E}
    (f : F₃ →+* E) (h : Frame a b c P s)
    (H : View (upList f a) (upList f b) (upList f c) (grow f P) s p q)
    (hc : Clean H.A H.Z) : finrank E H.Z ≤ 2 :=
  (codes f h H).clean_bound hc

end

def Free (A C : Space K I) := ∀ i w, w ∈ C → w ≠ 0 → ∃ j, Pair A i j ∧ w j ≠ 0

def action (A : Space K I) (y : I → K) := A.map (scale y)

omit [Fintype I] in
theorem Free.many (h : Free A C) (hy : y ∈ C) (hy0 : y ≠ 0) : ∃ i j, Pair A i j ∧ y i ≠ 0 ∧ y j ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy0
  obtain ⟨j,hj,hj'⟩ := h i y hy hy0
  exact ⟨i,j,hj,hi,hj'⟩

omit [Fintype I] in
theorem pair_scale (h : Pair A i j) (hi : y i ≠ 0) (hj : y j ≠ 0) : Pair (action A y) i j := by
  obtain ⟨⟨x,hx,hx'⟩,z,hz,hz'⟩ := h
  exact ⟨⟨_,⟨x,hx,rfl⟩,mul_ne_zero hi hx'⟩,_,⟨⟨z,hz.1,rfl⟩,show y i * z i = 0 by
    rw [show z i = 0 from hz.2,mul_zero]⟩,mul_ne_zero hj hz'⟩

theorem Free.two (h : Free A C) (hy : y ∈ C) (hy0 : y ≠ 0) : 2 ≤ finrank K (action A y) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.many hy hy0
  have := (pair_scale hij hi hj).loss
  omega

structure Close (A C : Space K I) : Prop where
  free : Free A C
  dim : finrank K (crossed A C) ≤ 3
  one : (1 : I → K) ∈ A

namespace Close

variable (h : Close A C)
include h

omit [Fintype I] in
theorem sub : C ≤ crossed A C := fun _ hx => by simpa only [one_mul] using crossing h.one hx

theorem equality (hi : Hit C i) (hy : y ∈ C) (hy0 : y ≠ 0) (hy' : y i = 0) :
    action A y = crossed A C ⊓ silent i := by
  have := h.free.two hy hy0
  have := (hi.up h.sub).loss
  have := h.dim
  apply Submodule.eq_of_le_of_finrank_le _ (by omega)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨show y*x ∈ crossed A C by rw [mul_comm];exact crossing hx hy,
    show y i * x i = 0 by rw [hy',zero_mul]⟩

theorem agree (hi : Hit C i) (hj : Hit C j)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hyi : y i = 0) (hyj : y j = 0) : ¬Pair A i j := by
  rintro ⟨_,x,hx,hx'⟩
  obtain ⟨w,hw,hw'⟩ := hj
  obtain ⟨v,hv,he⟩ := (h.equality hi hy hy0 hyi).ge (show x*w ∈ crossed A C ⊓ silent i from
    ⟨crossing hx.1 hw,show x i * w i = 0 by rw [show x i = 0 from hx.2,zero_mul]⟩)
  exact mul_ne_zero hx' hw' ((congrFun he.symm j).trans (show y j*v j = 0 by rw [hyj,zero_mul]))

end Close

theorem can_kill (hd : finrank K C = 2) (i : I) :
    ∃ x ∈ C, x ≠ 0 ∧ x i = 0 := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := C ⊓ silent i) (by have := silent_loss C i;omega)
  exact ⟨x,hx.1,hx',hx.2⟩

namespace Close

variable (h : Close A C)
include h

theorem different (hd : finrank K C = 2) (hij : Pair C i j) : Pair A i j := by
  by_contra ht
  obtain ⟨k,hik,hk⟩ := h.free i _ hij.2.choose_spec.1.1
    (fun h => hij.2.choose_spec.2 (h ▸ rfl))
  have hk' : Hit C k := ⟨_,hij.2.choose_spec.1.1,hk⟩
  obtain ⟨y,hy,hy',hyk⟩ := can_kill hd k
  obtain ⟨l,hil,hl⟩ := h.free i y hy hy'
  have he (r : I) (hr : Pair A i r) (z : I → K) (hz : z ∈ C) (hz' : z r ≠ 0) :
      Hit (crossed A C ⊓ silent i ⊓ silent j) r := by
    obtain ⟨x,hx,hx'⟩ := hr.2
    have hh : x j = 0 := (hit_eq h.one ht _ hx.1).trans hx.2
    exact ⟨x*z,⟨⟨crossing hx.1 hz,show x i*z i = 0 by rw [show x i = 0 from hx.2,zero_mul]⟩,
      show x j * z j = 0 by rw [hh,zero_mul]⟩,mul_ne_zero hx' hz'⟩
  obtain ⟨x,hx,hx'⟩ := hil.2
  have hh : x j = 0 := (hit_eq h.one ht _ hx.1).trans hx.2
  have ha : Hit (crossed A C ⊓ silent i ⊓ silent j ⊓ silent k) l :=
    ⟨x*y,⟨⟨⟨crossing hx.1 hy,show x i*y i = 0 by rw [show x i = 0 from hx.2,zero_mul]⟩,
    show x j*y j = 0 by rw [hh,zero_mul]⟩,show x k*y k = 0 by rw [hyk,mul_zero]⟩,mul_ne_zero hx' hl⟩
  have := ha.loss
  have := (he k hik _ hij.2.choose_spec.1.1 hk).loss
  have := (hij.up h.sub).loss
  have := h.dim
  omega

theorem zero_on (hd : finrank K A = 3) (hi : Hit C i)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hy' : y i = 0) :
    ∃ x ∈ A, x ≠ 0 ∧ y*x = 0 := by
  have := dim_map (scale y) A
  rw [← action,h.equality hi hy hy0 hy'] at this
  have := (hi.up h.sub).loss
  have := h.dim
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := A ⊓ (scale y).ker) (by omega)
  exact ⟨x,hx.1,hx',hx.2⟩

end Close

theorem Close.line (h : Close A C) (hA : finrank K A = 3) (hd : finrank K C = 2)
    (hij : Pair C i j) (hik : Pair C i k) (hjk : Pair C j k)
    (hil : Pair C i l) (hjl : Pair C j l) (hkl : Pair C k l) :
    ∃ x ∈ A, x ≠ 0 ∧ ∀ i, Hit C i → x i = 0 := by
  obtain ⟨y,hy,hy',hyk⟩ := can_kill hd k
  obtain ⟨z,hz,hz',hzl⟩ := can_kill hd l
  obtain ⟨x,hx,hx',hxy⟩ := h.zero_on hA hkl.1 hy hy' hyk
  obtain ⟨w,hw,hw',hwz⟩ := h.zero_on hA hkl.other hz hz' hzl
  have he (r : I) (ha : Pair C r k) (hb : Pair C r l) : x r = 0 ∧ w r = 0 :=
    ⟨(mul_eq_zero.mp (congrFun hxy r)).resolve_left (fun hn => hy' (ha.sparse hd hy hn hyk)),
      (mul_eq_zero.mp (congrFun hwz r)).resolve_left (fun hn => hz' (hb.sparse hd hz hn hzl))⟩
  have hi := he i hik hil
  have hj := he j hjk hjl
  have hm := (h.different hd hij).loss
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (Twin.line_of_mem (A := A ⊓ silent i ⊓ silent j)
    (by omega) ⟨⟨hw,hi.2⟩,hj.2⟩ hw' (show x ∈ A ⊓ silent i ⊓ silent j from ⟨⟨hx,hi.1⟩,hj.1⟩))
  refine ⟨x,hx,hx',fun r hr => ?_⟩
  rcases hkl.extend hr with hs|hs
  · exact (mul_eq_zero.mp (congrFun hxy r)).resolve_left (fun hn => hy' (hs.sparse hd hy hyk hn))
  have hr' : w r = 0 := (mul_eq_zero.mp (congrFun hwz r)).resolve_left
    (fun hn => hz' (hs.sparse hd hz hzl hn))
  rw [← ht,Pi.smul_apply,hr',smul_zero]

omit [Fintype I] in
theorem triple {x y : I → K} (_ha : x ∈ A) (_hb : y ∈ A)
    (hz : ∀ a ∈ A, a*z ∈ C)
    (hbasis : ∀ c ∈ C, ∃ d e : K, c = d • (x*z) + e • (y*z)) :
    crossed A C ≤ K ∙ (x*(x*z)) ⊔ K ∙ (x*(y*z)) ⊔ K ∙ (y*(y*z)) := by
  let T := K ∙ (x*(x*z)) ⊔ K ∙ (x*(y*z)) ⊔ K ∙ (y*(y*z))
  have he (c : I → K) (hc : c ∈ C) : x*c ∈ T ∧ y*c ∈ T := by
    obtain ⟨d,e,rfl⟩ := hbasis c hc
    rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      mul_left_comm y x]
    exact ⟨mem_sup_left (add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))),
      add_mem (mem_sup_left (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))))
        (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))⟩
  apply cross_le.mpr
  intro a ha c hc
  obtain ⟨d,e,rfl⟩ := hbasis c hc
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_left_comm a x,mul_left_comm a y]
  exact add_mem (smul_mem _ _ (he _ (hz a ha)).1) (smul_mem _ _ (he _ (hz a ha)).2)

theorem Free.outside (h : Free A C) (h1 : (1 : I → K) ∈ A)
    (hc : finrank K C = 2) (hd : 4 ≤ finrank K (crossed A C))
    (hz : ∀ a ∈ A, a*z ∈ C) : z = 0 := by
  by_contra hn
  have he : z ∈ C := by simpa only [one_mul] using hz 1 h1
  have hl : action A z ≤ C := by
    rintro _ ⟨a,ha,rfl⟩
    change z * a ∈ C
    exact (mul_comm a z) ▸ hz a ha
  have hh := Submodule.eq_of_le_of_finrank_le hl (by rw [hc];exact h.two he hn)
  obtain ⟨u,hu,v,hv,huv⟩ := some_pair hc.ge
  obtain ⟨x,hx,hx'⟩ := hh.ge hu
  obtain ⟨y,hy,hy'⟩ := hh.ge hv
  have ht := triple hx hy hz (fun _ hw => by
    rw [mul_comm x,mul_comm y,show z*x = u from hx',show z*y = v from hy']
    exact huv.expand hc hu hv hw)
  have := finrank_mono ht
  have := dim_join (K ∙ (x*(x*z)) ⊔ K ∙ (x*(y*z))) (K ∙ (y*(y*z)))
  have := Twin.two (K := K) (x*(x*z)) (x*(y*z))
  have := Twin.one K (y*(y*z))
  omega

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace View

variable (H : View a b c P s p q)

theorem clean (h : Free H.A H.C) (hd : 4 ≤ finrank K (crossed H.A H.C)) : Clean H.A H.Z := by
  rintro _ ⟨v,rfl⟩ hv z hz hz' he
  have hv0 : v ≠ 0 := fun h => hv (by rw [h,map_zero])
  apply hz'
  apply h.outside ⟨_,H.unit⟩ H.dim_C hd
  rintro _ ⟨t,rfl⟩
  apply H.fill_scaled _ (hz t) v hv0
  rw [mul_left_comm,he,mul_zero]

end View

section

variable {E : Type} [Field E] (f : K →+* E) {U : Lines E}

def pull (U : Lines E) : Lines K where
  carrier := {x | upVec f x ∈ U}
  zero_mem' := by
    change upVec f (0 : V K) ∈ U
    simp [upVec]
  add_mem' {x y} hx hy := by
    change upVec f (x+y) ∈ U
    rw [show upVec f (x+y) = upVec f x + upVec f y by ext;simp [upVec]]
    exact add_mem hx hy
  smul_mem' a x hx := by
    change upVec f (a • x) ∈ U
    rw [show upVec f (a • x) = f a • upVec f x by ext;simp [upVec]]
    exact smul_mem _ _ hx

omit [Fintype I] in
theorem pull_dim (U : Lines E) : finrank K (pull f U) ≤ finrank E U := by
  rw [← grow_dim f]
  exact finrank_mono ((grow_le _).mpr (fun _ hx => hx))

omit [Fintype I] in
theorem up_act (X : M K) (x : V K) : upVec f (X *ᵥ x) = up f X *ᵥ upVec f x := by
  ext i
  simp [upVec,mulVec,dotProduct,map_sum,up]

omit [Fintype I] in
theorem pull_act (ha : ∀ i ∈ t, ∀ v ∈ grow f P, upList f a i *ᵥ v ∈ U) :
    ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ pull f U := by
  intro i hi v hv
  change upVec f (a i *ᵥ v) ∈ U
  rw [up_act]
  exact ha i hi _ ((grow_le _).mp le_rfl _ hv)

omit [Fintype I] in
theorem pull_test (hz : ∃ Z ∈ perp (byCols (grow f P)), (s ∩ seen (upList f c) Z).Nonempty ∧
      s ∩ seen (upList f c) Z ⊆ t) :
    ∃ Z ∈ perp (byCols P), (s ∩ seen c Z).Nonempty ∧ s ∩ seen c Z ⊆ t := by
  by_contra! h
  have he : perp (byCols P) ⊓ perp (hull c (s \ t)) ≤ perp (hull c s) := by
    intro Z hZ
    apply mem_perp_hull.mpr
    intro i hi
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (h Z hZ.1 ⟨i,hi,hn⟩)
    exact hj.2 (mem_perp_hull.mp hZ.2 _ ⟨hj.1,hj'⟩)
  have he' := spread_mono f he
  rw [spread_inf,spread_ann,spread_ann,spread_ann,spread_cols,← up_hull,← up_hull] at he'
  obtain ⟨Z,hZ,⟨i,hi⟩,hu⟩ := hz
  exact hi.2 (mem_perp_hull.mp (he' ⟨hZ,mem_perp_hull.mpr fun j hj => by_contra
    fun hn => hj.2 (hu ⟨hj.1,hn⟩)⟩) _ hi.1)

end

namespace View

variable (H : View a b c P s p q)

theorem ordered (i j : s) (h : ¬Pair H.A i j) :
    a j *ᵥ p ∈ K ∙ (a i *ᵥ p) := by
  apply QCount.proportional (a := onSet a s) (i := i) (j := j) (p := p)
    (fun _ _ => exteriorFan_at _ _ _ _ _) H.live
  intro v
  have he := hit_eq (A := H.A) ⟨_,H.unit⟩ h (H.m v) (LinearMap.mem_range_self _ v)
  have he' : H.m v * H.fan' q = H.fan' v := ratio_mul H.live v
  change H.fan' v j * H.fan' q i = H.fan' v i * H.fan' q j
  rw [← he',Pi.mul_apply,Pi.mul_apply,he,mul_right_comm]

theorem same (i j : s) (h : a j *ᵥ p ∈ K ∙ (a i *ᵥ p)) :
    ¬ Pair H.A i j := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  rintro ⟨_,w,⟨⟨v,rfl⟩,hi⟩,hj⟩
  have he := ratio_mul H.live v
  have hh : H.fan' v i = 0 := (congrFun he.symm i).trans (show H.m v i * H.fan' q i = 0 by
    rw [show H.m v i = 0 from hi,zero_mul])
  have ht := congrFun he j
  rw [Pi.mul_apply,exteriorFan_at _ _ _ v,← hr,smul_dotProduct,← exteriorFan_at,show exteriorFan a s p v i = 0 from hh,smul_zero] at ht
  exact mul_ne_zero hj (H.live j) ht

include H in
theorem point (i : s) : finrank K (K ∙ (a i *ᵥ p)) = 1 :=
  QCount.direction_dim (a := onSet a s) (p := p) (fun _ _ => exteriorFan_at _ _ _ _ _) H.live i

include H in
theorem nonzero (i : s) : a i *ᵥ p ≠ 0 := by
  intro h
  exact H.live i (by rw [exteriorFan_at,h,zero_dotProduct])

theorem one (L : Lines K) (hL : finrank K L = 1) (i j : s)
    (hi : a i *ᵥ p ∈ L) (hj : a j *ᵥ p ∈ L) : ¬Pair H.A i j :=
  H.same i j (mem_span_singleton.mpr (direction_multiple hL hi (H.nonzero i) hj))

end View

end

end Lemmata.MatmulRank23.Ternary.Splice
