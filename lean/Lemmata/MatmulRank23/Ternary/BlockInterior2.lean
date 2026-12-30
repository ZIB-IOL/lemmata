module

public import Lemmata.MatmulRank23.Ternary.BlockSections1
public import Lemmata.MatmulRank23.Ternary.PhysicalPlanes
public import Lemmata.MatmulRank23.Ternary.RulingExtension3

/-!
# Restrictions inside the block (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.ExactTriangle

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y Z : M F₃} {P Q L : Lines F₃} {p q : V F₃} {s t u : Set I} {i j : I}

/-- Exactness on both arms when the bound on pure positions is sharp. -/
theorem branches_eq (h : ExactTriangle c a b X Y Z)
    (he : (triExtra c X Y).ncard + (triExtra c X Z).ncard = 3) (hs : seen c X = s) :
    finrank F₃ (triProducts c b s X Y) + (triExtra c X Y).ncard =
      3 + finrank F₃ (synth a s).ker := by
  let B := triProducts (flipList c) (flipList a) s Xᵀ Zᵀ
  have hh := code_orth (A := triProducts c b s X Y)
    (B := B.map (scale (words c s X))) (by
      rintro w hw _ ⟨v,hv,rfl⟩
      exact h.tri_orth hs hw hv)
  rw [dim_inj _ _ (scale_inj (v := words c s X) (fun i => hs.ge i.property)),
    Set.fintypeCard_eq_ncard] at hh
  have ha := h.products_lower hs
  have hb := h.dual.products_lower ((seen_transpose _ _).trans hs)
  rw [triExtra_flip] at hb
  have := synth_dim a s
  have hc := synth_dim (flipList b) s
  rw [flip_width] at hc
  have ht := h.tight
  rw [hs] at ht
  unfold B at hh
  omega

theorem arm_direct (h : ExactTriangle c a b X Y Z)
    (he : (triExtra c X Y).ncard + (triExtra c X Z).ncard = 3) (hs : seen c X = s) :
    (triProducts c b s X Y).map (synth a s) ⊓ hull a (triExtra c X Y) = ⊥ ∧
      width a (triExtra c X Y) = (triExtra c X Y).ncard := by
  have hw := h.branches_eq he hs
  have hk : (synth a s).ker ≤ triProducts c b s X Y := by
    rw [← h.central_kernel hs];exact le_sup_left
  have hd := dim_map (synth a s) (triProducts c b s X Y)
  rw [inf_eq_right.mpr hk] at hd
  have hl := Submodule.finrank_mono (h.reach_arm hs)
  rw [rows_dim,rPart_dim,h.center] at hl
  have ht := finrank_sup_add_finrank_inf_eq ((triProducts c b s X Y).map (synth a s))
    (hull a (triExtra c X Y))
  have := width_le a (triExtra c X Y)
  rw [← Submodule.finrank_eq_zero]
  unfold width at *
  omega

/-- An output word annihilating the physical column plane cannot
read a pure position along the varying arm. -/
theorem no_extra_pure (h : ExactTriangle c a b X Y Z)
    (he : (triExtra c X Y).ncard + (triExtra c X Z).ncard = 3)
    {D : M F₃} (hz : D ∈ perp (byCols P)) (hp : cPart X ≤ P) (hy : cPart Y ≤ P)
    (hi : i ∈ triExtra c X Y) : i ∉ seen b D := by
  let s := seen c X
  let t := triExtra c X Y
  obtain ⟨hd,hw⟩ := h.arm_direct he (s := s) rfl
  have hx : D ∈ perp (byCols (cPart X)) := perp_anti (cols_sub hp) hz
  have hu : synth a s (words c s Y * words b s D) ∈ (triProducts c b s X Y).map (synth a s) :=
    ⟨_,mem_sup_right ⟨_,⟨D,hx,rfl⟩,rfl⟩,rfl⟩
  have hv := h.formula.tri_split s Y D
  rw [perp_cols_mul hz (cPart_le.mp hy)] at hv
  have ht : synth a t (words c t Y * words b t D) =
      ∑ j ∈ (seen c Y \ s).toFinset, (trace (c j * Y) * trace (b j * D)) • a j := by
    rw [Fintype.linearCombination_apply]
    symm
    exact sum_subtype (p := (· ∈ t)) (seen c Y \ s).toFinset (fun j => Set.mem_toFinset)
      (fun j => (trace (c j * Y) * trace (b j * D)) • a j)
  rw [← ht] at hv
  have hboth : synth a t (words c t Y * words b t D) ∈
      (triProducts c b s X Y).map (synth a s) ⊓ hull a t := by
    refine ⟨?_,?_⟩
    · rw [eq_neg_of_add_eq_zero_right hv.symm]
      exact neg_mem hu
    rw [← sum_image]
    exact ⟨_,rfl⟩
  rw [hd,Submodule.mem_bot] at hboth
  have hh := synth_dim a t
  change width a t = t.ncard at hw
  have hev : words c t Y * words b t D = 0 :=
    (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))) (hboth.trans (map_zero _).symm)
  intro hn
  exact mul_ne_zero hi.1 hn (congrFun hev ⟨i,hi⟩)

end

end Lemmata.MatmulRank23.Ternary.ExactTriangle

namespace Lemmata.MatmulRank23.Ternary.Side

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y Z : M F₃} {P Q L : Lines F₃} {p q : V F₃} {s t u : Set I} {i j : I}

abbrev deck (b : I → M F₃) (s t : Set I) (L : Lines F₃) :=
  (s \ t) \ spare b s t L

abbrev hand (a : I → M F₃) (P L : Lines F₃) (i : I) :=
  cut a (rectangle P (normal L)) i

theorem Frame.clean (h : Frame a b c P s) (hi : i ∈ s) : b i ≠ 0 := by
  intro hi'
  let a' (k : I) := if k = i then 0 else a k
  have hh : active a' (byCols P) ⊆ s \ {i} := by
    rintro k ⟨X,hx,hk⟩
    by_cases hki : k = i
    · simp [seen,a',hki] at hk
    exact ⟨h.active_eq.le ⟨X,hx,by simpa [seen,a',hki] using hk⟩,hki⟩
  have := (h.formula.erase_zero hi').block_support h.length h.plane hh
  have := delete_size hi
  have := h.size
  omega

namespace FiveFace

theorem hand_dim (h : FiveFace a b c P s L t)
    (hi : i ∈ spare b s t L) : finrank F₃ (hand a P L i) = 3 := by
  have he := dim_cut a (rectangle P (normal L)) ((h.cuts h.line h.at_line).ge hi.1)
  rw [rect_dim h.plane,plane_normal h.line] at he
  unfold hand cut
  omega

theorem extra (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    labels c P (s \ t) ⊆ deck b s t L := by
  rintro j hj
  exact ⟨hj.1,fun hh => Set.disjoint_left.mp (h.spare_plain h8) hh ⟨hj.1.1,hj.2⟩⟩

theorem ten (h : FiveFace a b c P s L t) (h8 : Pencil c) (hi : i ∈ spare b s t L) :
    NarrowBlock a b c (deck b s t L) P (normal L) (hand a P L i) := by
  let S := hand a P L i
  have hs : S ≤ rectangle P (normal L) := cut_le
  have hd := h.hand_dim hi
  have ha : active a S ⊆ deck b s t L := by
    have hh := (h.triple h8).1.zero hi
    rwa [h.cuts h.line h.at_line] at hh
  refine ⟨h.formula,h.length,plane_normal h.line,h.plane,hs,hd,ha,?_,?_⟩
  · have := Set.ncard_sdiff_add_ncard_of_subset (show spare b s t L ⊆ s \ t from Set.inter_subset_left)
    have := (h.triple h8).2
    have := h.thirteen
    unfold deck
    omega
  have hz : byCols P ≤ hull c (deck b s t L) :=
    by
      have hflip : turn S ≤ rectangle (normal L) P :=
        le_inf (by rw [← turn_rows];exact flip_subset (hs.trans inf_le_right))
          (by rw [← turn_cols];exact flip_subset (hs.trans inf_le_left))
      have hf := Five.square_right (plane_normal h.line) h.plane
        (h.formula.computes ha).flip hflip (by rw [turn_dim];exact hd.ge)
      rw [← turn_cols,turn_hull] at hf
      simpa only [turn_twice] using flip_subset hf
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (labels c P (s \ t)).ncard ≠ 0 by
    have := (h.projected_on h8 (Or.inr rfl)).1;omega)
  have he : byCols P < hull c (deck b s t L) := lt_of_le_not_ge hz (fun hl => by
    have hc := hl (mem_hull c (h.extra h8 hj))
    rw [← perp_perp (byCols P),← inactive] at hc
    exact hc hj.2)
  have hh := finrank_lt_finrank_of_lt he
  rw [cols_dim,h.plane] at hh
  have hw := width_mono c (show deck b s t L ⊆ s \ t from Set.sdiff_subset)
  rw [h.data.2.1] at hw
  change 3*2 < width c _ at hh
  omega

end FiveFace

theorem Frame.eight (h : Frame a b c P s) : Pencil c :=
  fun hp hl hd ha => h.formula.cycle.cycle.panel_pencil h.length hp hl hd ha

namespace Frame

/-- At the minimum weight four outside, two proportional long labels
would shorten the pencil by a change of expression. -/
theorem long_apart (h : Frame a b c P s) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z = t) (hm : t.ncard = 4) (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) :
    b i ∉ F₃ ∙ b j := by
  intro hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  obtain ⟨hi,hzi⟩ := ht.ge hi
  obtain ⟨hj,hzj⟩ := ht.ge hj
  have hd0 : d ≠ 0 := left_ne_zero_of_smul (hd.symm ▸ h.clean hi : d • b j ≠ 0)
  let r := -(trace (c j * Z))/(d*trace (c i * Z))
  let a' (k : I) := if k = i then a i - r • a j else a k
  let c' (k : I) := if k = j then c j + (r*d) • c i else c k
  have H : Formula a' b c' := h.formula.pair_move hij hd.symm r
  have ha : active a' (byCols P) ⊆ s := by
    rintro k ⟨X,hx,hk⟩
    by_cases hki : k = i
    · exact hki.symm ▸ hi
    exact h.active_eq.le ⟨_,hx,by simpa [a',seen,hki] using hk⟩
  have H' : Frame a' b c' P s :=
    ⟨H,h.length,h.plane,Set.eq_of_subset_of_ncard_le ha
      (h.size.le.trans (H.block_support h.length h.plane (Set.Subset.refl _))),h.size⟩
  have ht' : s ∩ seen c' Z = t \ {j} := by
    rw [← ht]
    ext k
    by_cases hkj : k = j
    · subst k
      have hh : trace (c' j * Z) = 0 := by
        rw [show c' j = _ from ite_eq_left rfl,Matrix.add_mul,trace_add,
          Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hd0 hzi),add_neg_cancel]
      simp [seen,hh]
    simp [seen,c',hkj]
  have := H'.label_min H'.eight hz ht' ⟨i,ht.le ⟨hi,hzi⟩,hij⟩
  have := delete_size (ht.le ⟨hj,hzj⟩)
  omega

/-- On a minimum local relation, a nonzero read cannot miss two entries. -/
theorem four_reads (h : Frame a b c P s) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z = t) (hm : t.ncard = 4) (hx : X ∈ byCols P)
    (hu : seen a X ∩ t = u) (hne : u.Nonempty) : 3 ≤ u.ncard := by
  let S := F₃ ∙ X
  have hl : S ≤ byCols P := (span_singleton_le_iff_mem _ _).mpr hx
  have he : active a S = seen a X := active_line _ _
  have hs : seen a X ⊆ s := (seen_active a hx).trans h.active_eq.le
  have hu' : seen a X ∩ seen c Z = u := by rw [← hu,← ht]; grind
  have hh := h.formula.projected_relations (cols_sends hl) he.le hz
    (hu'.ge.trans Set.inter_subset_right) (hu'.le.trans (Set.subset_union_left (t := ∅)))
    (hu'.ge.trans Set.inter_subset_left)
  have h0 : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [h0,read_top] at hh
  obtain ⟨i,hi⟩ := hne
  have hpos : readWidth a S u ≠ 0 := fun hno =>
    (read_zero _ _ _).mp hno hi (he.ge (hu.ge hi).1)
  have hb : 1 ≤ width b u := by
    have hl := (span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)
    exact (finrank_span_singleton (h.clean (hs (hu.ge hi).1))).ge.trans (finrank_mono hl)
  by_contra! hsmall
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := u)).mp (by omega)
  have hl : F₃ ∙ b j = hull b u := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hj)) (by
      rw [finrank_span_singleton (h.clean (hs (hu.ge hj).1))]
      change width b u ≤ 1;omega)
  exact h.long_apart hz ht hm (hu.ge hi).2 (hu.ge hj).2 hij (hl.ge (mem_hull b hi))

end Frame

/-- A face of size at least four on which the excess is not identically zero. -/
structure Confined (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (L : Lines F₃)
    (t : Set I) : Prop extends Frame a b c P s where
  line : finrank F₃ L = 1
  at_line : face a P s L = t
  large : 4 ≤ t.ncard
  live : (labels c P t).Nonempty

namespace Frame

theorem confined (h : Frame a b c P s) (hz : Z ∈ perp (byCols P))
    (hne : (s ∩ seen c Z).Nonempty) (hf : oneImage a P (s ∩ seen c Z)) :
    ∃ L t, Confined a b c P s L t ∧ s ∩ seen c Z ⊆ t := by
  obtain ⟨L,hl,hf⟩ := hf
  let t := face a P s L
  have he : s ∩ seen c Z ⊆ t := fun i hi => ⟨hi.1,hf i hi⟩
  obtain ⟨i,hi⟩ := hne
  exact ⟨L,t,⟨h,hl,rfl,(h.label_min h.eight hz rfl ⟨i,hi⟩).trans (Set.ncard_mono he),
    i,he hi,Z,hz,hi.2⟩,he⟩

end Frame

namespace Confined

variable (h : Confined a b c P s L t)
include h

theorem sub : t ⊆ s := h.at_line.ge.trans face_subset

theorem size_cases : t.ncard = 4 ∨ t.ncard = 5 := by
  have := h.large
  have := h.face_max h.line h.at_line
  omega

theorem inner_width : 2 * count b s t + 1 ≤ width c t := by
  have he := h.computes.supported_rect h.plane t
  have hh := column_ruling_dim h.line (h.long_block h.line h.at_line)
  have hl : rectangle P (rightDirs (missing b s t)) < hull c t := by
    refine lt_of_le_not_ge he ?_
    intro hl
    obtain ⟨i,hi⟩ := h.live
    have hc : c i ∈ byCols P := (hl (mem_hull c hi.1)).1
    rw [← perp_perp (byCols P),← inactive] at hc
    exact hc hi.2
  have hh' := finrank_lt_finrank_of_lt hl
  rw [rect_dim h.plane] at hh'
  exact Nat.succ_le_iff.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hh) hh')

theorem data : width c (s \ t) = 7 ∧ t.ncard = 3 + count b s t := by
  have := h.inner_width.trans (width_le _ _)
  have := h.square_count h.line h.at_line
  have := h.short_width h.line h.at_line
  have := count_sum c s t
  have := h.large
  omega

theorem witness :
    ∃ Z ∈ perp (byCols P), s ∩ seen c Z ⊆ t ∧ (s ∩ seen c Z).Nonempty := by
  have he : finrank F₃ (perp (hull c (s \ t))) = 2 := by
    have := dim_perp_hull c (s \ t)
    rw [h.data.1] at this
    omega
  obtain ⟨Z,hz,hn⟩ := outside (A := perp (hull c (s \ t))) (B := perp (hull c s))
    (by rw [he,h.inner.1];decide)
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨i,hi,hzi⟩ := hn
  exact ⟨Z,perp_anti (h.short_block h.line h.at_line) hz,
    fun j hj => by_contra fun ht => hj.2 (mem_perp_hull.mp hz j ⟨hj.1,ht⟩),i,hi,hzi⟩

end Confined

/-- Four positions have to realize every projective ratio over the base field. -/
theorem Frame.no_full_four (h : Frame a b c P s) (hz : Z ∈ perp (byCols P))
    (ht : s ∩ seen c Z = t) (hm : t.ncard = 4) (hx : X ∈ byCols P)
    (hu : t ⊆ seen a X) : False := by
  have hw : words a t X ≠ 0 := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact fun he => hu hi (congrFun he ⟨i,hi⟩)
  obtain ⟨_,⟨Y,hy,rfl⟩,hp⟩ := outside (A := (byCols P).map (words a t))
    (B := F₃ ∙ (words a t X)) (by
      rw [finrank_span_singleton hw]
      exact h.two_reads (ht.ge.trans Set.inter_subset_left) hm.ge)
  let d (j : I) := trace (a j * Y)/trace (a j * X)
  have hlt : (Set.univ : Set F₃).ncard < t.ncard := by
    rw [hm,Set.ncard_univ,Nat.card_eq_fintype_card]
    decide
  obtain ⟨j,hj,k,hk,hjk,hjk'⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    hlt (f := d) (fun _ _ => Set.mem_univ _)
  have hne : (seen a (Y - d j • X) ∩ t).Nonempty := by
    by_contra hn
    refine hp (mem_span_singleton.mpr ⟨d j,?_⟩)
    ext l
    have he : trace (a l * (Y - d j • X)) = 0 := by
      by_contra hn'
      exact hn ⟨_,hn',l.property⟩
    rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,sub_eq_zero] at he
    exact he.symm
  have hv := h.four_reads hz ht hm (sub_mem hy (smul_mem _ (d j) hx)) rfl hne
  have ha (l) (hl : l ∈ t) : l ∉ seen a (Y - d l • X) := by
    intro hh
    apply hh
    rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
      show d l = _ from rfl,div_mul_cancel₀ _ (hu hl),sub_self]
  have hs : seen a (Y - d j • X) ∩ t ⊆ t \ {j,k} := by
    refine fun l hl => ⟨hl.2,?_⟩
    rintro (rfl|hlk)
    · exact ha l hj hl.1
    have hlk : l = k := hlk
    subst l
    rw [hjk'] at hl
    exact ha k hk hl.1
  have := Set.ncard_mono hs
  have := Set.ncard_sdiff_add_ncard_of_subset (show ({j,k} : Set I) ⊆ t from
    Set.insert_subset hj (Set.singleton_subset_iff.mpr hk))
  have := Set.ncard_pair hjk
  omega

namespace FiveFace

theorem two (h : FiveFace a b c P s L t) (h8 : Pencil c) :
    4 ≤ (labels c P (s \ t)).ncard ∧ 2 ≤ readWidth a (byCols P) (labels c P (s \ t)) := by
  have he := (h.projected_on h8 (Or.inr rfl)).1
  exact ⟨he,h.two_reads (Set.inter_subset_left.trans Set.sdiff_subset) he⟩

theorem spread (h : FiveFace a b c P s L t) (hx : X ∈ byCols P)
    (hs : labels c P (s \ t) ⊆ seen a X) : 5 ≤ (labels c P (s \ t)).ncard := by
  obtain ⟨D,hD,hD',_⟩ := h.piece (Or.inr rfl)
  have := (h.two h.eight).1
  by_contra! hsmall
  exact h.no_full_four hD hD' (by omega) hx hs

theorem six (h : FiveFace a b c P s L t) (hi : i ∈ spare b s t L)
    (hx : X ∈ hand a P L i) (hr : X.rank = 2) (hw : wt a X = 6) :
    (labels c P (s \ t)).ncard = 4 ∧ Disjoint (seen a X) (labels c P (s \ t)) := by
  have H := h.ten h.eight hi
  have he := H.rank_two_six hx hr hw
  have hs : labels c P (s \ t) ⊆ deck b s t L \ seen a X := by
    refine fun j hj => ⟨h.extra h.eight hj,fun hj' => ?_⟩
    have hc : c j ∈ byCols P := he.le (mem_hull c hj')
    rw [← perp_perp (byCols P),← inactive] at hc
    exact hc hj.2
  have := Set.ncard_mono hs
  have := Set.ncard_sdiff_add_ncard_of_subset ((seen_active a hx).trans H.scope)
  have := (h.two h.eight).1
  have := H.size
  unfold wt at hw
  exact ⟨by omega,Set.disjoint_left.mpr fun _ hj hj' => (hs hj').2 hj⟩

theorem pair_count (h : FiveFace a b c P s L t)
    (hi : i ∈ spare b s t L) {W : M F₃}
    (hv : FourVertices (hand a P L i) X Y Z W) (u : Set I) :
    (seen a (X+Y) \ u).ncard + (seen a (X+Z) \ u).ncard + (seen a (X+W) \ u).ncard ≤
    2 * (deck b s t L \ u).ncard := by
  let S := hand a P L i
  have H := h.ten h.eight hi
  have hn : ∀ j ∈ active a S, b j ≠ 0 := fun _ hj => h.clean (H.scope hj).1.1
  obtain ⟨hX,hY,hZ,hW⟩ := hv.inside
  rw [← ncardSum,← ncardSum,← ncardSum,← ncardSum,← sum_add_distrib,← sum_add_distrib,
    Finset.mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hu : j ∈ u
  · simp [hu]
  by_cases hj : j ∈ deck b s t L
  · have he := edge_numbers (H.two_vanish hv hn j) (hv.total_read (a j))
    simp only [Set.mem_sdiff,hu,hj,not_false_eq_true,and_true,ite_true,mul_one,
      seen,Set.mem_ofPred,Matrix.mul_add,trace_add]
    exact he.2.1.le.trans he.1
  have he (V) (hV : V ∈ S) : trace (a j * V) = 0 :=
    Classical.byContradiction fun ht => hj (H.scope ⟨_,hV,ht⟩)
  simp [seen,he _ (add_mem hX hY),he _ (add_mem hX hZ),he _ (add_mem hX hW)]

theorem pair_min (h : FiveFace a b c P s L t) (hi : i ∈ spare b s t L)
    (hx : X ∈ hand a P L i) (hr : X.rank = 2)
    (hm : (labels c P (s \ t)).ncard = 4) :
    4 ≤ (seen a X \ labels c P (s \ t)).ncard ∧
      (wt a X = 6 → 6 ≤ (seen a X \ labels c P (s \ t)).ncard) := by
  let J := labels c P (s \ t)
  have he : seen a X ∩ J ⊂ J :=
    ⟨Set.inter_subset_right, fun hs => by
      have hh := h.spread hx.1.1 (hs.trans Set.inter_subset_left)
      omega⟩
  have hh := Set.ncard_lt_ncard he
  have ha := Set.ncard_sdiff_add_ncard_of_subset (show seen a X ∩ J ⊆ seen a X from
    Set.inter_subset_left)
  rw [show seen a X \ (seen a X ∩ J) = seen a X \ J by grind] at ha
  have hw := h.formula.weight X
  rw [hr] at hw
  change 4 ≤ (seen a X \ J).ncard ∧ (wt a X = 6 → 6 ≤ (seen a X \ J).ncard)
  change J.ncard = 4 at hm
  by_cases hd : wt a X = 6
  · rw [show seen a X \ J = seen a X by
      exact Set.Subset.antisymm Set.sdiff_subset (fun _ hj =>
        ⟨hj,Set.disjoint_left.mp (h.six hi hx hr hd).2 hj⟩)]
    unfold wt at hd
    exact ⟨by omega,fun _ => hd.ge⟩
  exact ⟨by unfold wt at *;omega,fun h6 => (hd h6).elim⟩

theorem conic (h : FiveFace a b c P s L t)
    (hi : i ∈ spare b s t L) {W : M F₃}
    (hv : FourVertices (hand a P L i) X Y Z W) : False := by
  obtain ⟨hX,hY,hZ,hW⟩ := hv.inside
  obtain ⟨hy,hz,hw⟩ := hv.pairs
  have hh := h.pair_count hi hv ∅
  simp only [Set.sdiff_empty,(h.ten h.eight hi).size] at hh
  change wt a (X+Y) + wt a (X+Z) + wt a (X+W) ≤ 2*10 at hh
  have he : wt a (X+Y) = 6 ∨ wt a (X+Z) = 6 ∨ wt a (X+W) = 6 := by
    have := h.formula.weight (X+Y)
    have := h.formula.weight (X+Z)
    have := h.formula.weight (X+W)
    omega
  have hm : (labels c P (s \ t)).ncard = 4 := by
    rcases he with he|he|he
    · exact (h.six hi (add_mem hX hY) hy he).1
    · exact (h.six hi (add_mem hX hZ) hz he).1
    exact (h.six hi (add_mem hX hW) hw he).1
  have := h.pair_count hi hv (labels c P (s \ t))
  have := Set.ncard_sdiff_add_ncard_of_subset (h.extra h.eight)
  have := (h.ten h.eight hi).size
  have := h.pair_min hi (add_mem hX hY) hy hm
  have := h.pair_min hi (add_mem hX hZ) hz hm
  have := h.pair_min hi (add_mem hX hW) hw hm
  omega

theorem split (h : FiveFace a b c P s L t) :
    ∃ i ∈ spare b s t L, ∃ p x q y, TriangleFrame (hand a P L i) p x q y := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (spare b s t L).ncard ≠ 0 from
    by rw [(h.triple h.eight).2];decide)
  refine ⟨i,hi,?_⟩
  rcases rectangle_section h.plane (plane_normal h.line) cut_le
    (h.hand_dim hi) with hh|⟨X,Y,Z,W,hv⟩
  · exact hh
  exact (h.conic hi hv).elim

end FiveFace

structure Bend (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (L : Lines F₃)
    (t : Set I) (i : I) (X Y Z : M F₃) : Prop
    extends FiveFace a b c P s L t where
  tri : TriangleData a b c X Y Z
  picked : i ∈ spare b s t L
  x : X ∈ hand a P L i
  y : Y ∈ hand a P L i
  z : Z ∈ hand a P L i

theorem FiveFace.branch (h : FiveFace a b c P s L t) :
    ∃ i X Y Z, Bend a b c P s L t i X Y Z := by
  obtain ⟨i,hi,p,x,q,y,hf⟩ := h.split
  exact ⟨i,_,_,_,h,⟨h.formula,h.length,p,x,q,y,hf.px,hf.qy,rfl,rfl,rfl⟩,
    hi,hf.center,hf.hor,hf.ver⟩

namespace Bend

variable (h : Bend a b c P s L t i X Y Z)
include h

theorem guard : NarrowBlock a b c (deck b s t L) P (normal L) (hand a P L i) :=
  h.ten h.eight h.picked

theorem scope : triSupport a X Y Z ⊆ deck b s t L :=
  Set.union_subset (Set.union_subset ((seen_active a h.x).trans h.guard.scope)
    ((seen_active a h.y).trans h.guard.scope))
    (Set.union_subset ((seen_active a h.x).trans h.guard.scope)
      ((seen_active a h.z).trans h.guard.scope))

theorem pure : triPure a X Y Z := h.tri.pure_ten h.guard h.y h.z h.scope
  (fun _ hj => h.clean (h.scope hj).1.1)

theorem sizes : 8 ≤ (triPair a X Z).ncard ∧ 8 ≤ (triPair a X Y).ncard := by
  refine ⟨h.formula.panel_pencil_cols h.length ((cPart_dim _).trans h.tri.center)
    h.tri.side.2 h.tri.side.1.dim.ge h.tri.pair_scope.le,?_⟩
  have he := h.formula.flip.panel_pencil_cols h.length
    ((cPart_dim _).trans h.tri.flip.center) h.tri.flip.side.2
    h.tri.flip.side.1.dim.ge h.tri.flip.pair_scope.le
  rwa [triPair_flip] at he

theorem count : (triSupport a X Y Z).ncard ≤ 10 :=
  (Set.ncard_mono h.scope).trans h.guard.size.le

theorem wide : 7 ≤ width c (triPair a X Y) := by
  have hc : byCols P ≤ hull c (triPair a X Y) := by
    have hh := (h.formula.gives (show seen a X ⊆ triPair a X Y from
      Set.subset_union_left)).left_space
    have hh' := (h.formula.gives (show seen a Y ⊆ triPair a X Y from
      Set.subset_union_right)).left_space
    have hp := h.x.1.1
    have hy := h.y.1.1
    obtain ⟨p,x,q,y,hp',hq,rfl,rfl,rfl⟩ := h.tri.frame
    rw [cPart_dy hq.1] at hh hh'
    refine cols_le_iff.mpr fun w hw v => ?_
    obtain ⟨d,e,rfl⟩ := hp'.expand h.plane ((dy_cols_iff hq.1).mp hp)
      ((dy_cols_iff hq.1).mp hy) hw
    unfold dy
    rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
    exact add_mem (smul_mem _ _ (cols_ray.mp hh v)) (smul_mem _ _ (cols_ray.mp hh' v))
  by_contra! hsmall
  have hw : byCols P = hull c (triPair a X Y) := Submodule.eq_of_le_of_finrank_le hc (by
    rw [cols_dim,h.plane]
    exact Nat.le_of_lt_succ hsmall)
  have hs : triPair a X Y ⊆ deck b s t L \ labels c P (s \ t) := by
    refine fun j hj => ⟨h.scope (Or.inl hj),fun hj' => ?_⟩
    have ht := hw.ge (mem_hull c hj)
    rw [← perp_perp (byCols P),← inactive] at ht
    exact ht hj'.2
  have := Set.ncard_mono hs
  have := Set.ncard_sdiff_add_ncard_of_subset (h.extra h.eight)
  have := (h.two h.eight).1
  have := h.guard.size
  have := h.sizes
  omega

theorem long : 9 ≤ (triPair a X Y).ncard := by
  have hh : byRows (rPart X) ≤ hull b (triPair a X Y) :=
    (h.formula.gives (show seen a X ⊆ triPair a X Y from Set.subset_union_left)).right_space
  have he := h.tri.flip.common
  rw [triPair_flip,flip_width,flip_width] at he
  by_contra! hsmall
  have := h.wide
  have := h.formula.cycle.panel_cut h.length ((rPart_dim _).trans h.tri.center) hh (by omega)
  have := h.sizes
  omega

theorem exact_tri : ExactTriangle a b c X Y Z :=
  h.tri.exact_of_size h.pure (by have := h.tri.varying;have := h.wide;have := h.count;omega)

theorem exact_count :
    (triExtra a X Y).ncard = 2 ∧ (triExtra a X Z).ncard = 1 ∧ (seen a X).ncard = 7 := by
  have := h.exact_tri.branches
  have := h.count
  have := h.long
  have := h.sizes
  have := h.pure.card
  have := triPair_size a X Y
  have := triPair_size a X Z
  omega

theorem exact_scope : triSupport a X Y Z = deck b s t L := by
  refine Set.eq_of_subset_of_ncard_le h.scope ?_
  have := h.pure.card
  have := h.guard.size
  have := h.exact_count
  omega

theorem middle : labels c P (s \ t) ⊆ seen a X := by
  intro j hj
  have hj' := h.exact_scope.ge (h.extra h.eight hj)
  by_contra hn
  obtain ⟨D,hD,hd⟩ := hj.2
  obtain ⟨ha,hb,_⟩ := h.exact_count
  rcases hj' with hy|hz
  · exact h.exact_tri.no_extra_pure (by omega) hD (cPart_le.mpr h.x.1.1)
      (cPart_le.mpr h.y.1.1) ⟨hy.resolve_left hn,hn⟩ hd
  exact hd (mem_perp'.mp hD _ (cols_sub (cPart_le.mpr h.x.1.1)
    (h.exact_tri.pure_b ⟨hz.resolve_left hn,hn⟩)))

theorem widths : width b (seen a X) = 5 ∧ width c (seen a X) = 5 := by
  have := h.exact_tri.tight
  have := h.exact_tri.gain_y
  have := h.exact_tri.gain_z
  have := h.tri.varying
  have := h.wide
  have := h.exact_count
  omega

theorem plus (hu : seen a X = u) (w : u → F₃) (hw : w ∈ triProjection c u X)
    (hy : words a u Y * w ∈ (synth b u).ker) (hw' : w ≠ 0) :
    ∃ d : F₃, words a u Z * w = d • (words a u X * w) := by
  have H := h.exact_tri
  obtain ⟨v,hv,he⟩ := H.quotient_product hu hw
  by_cases hn : v ∈ F₃ ∙ w
  · obtain ⟨d,rfl⟩ := mem_span_singleton.mp hn
    exact ⟨d,by rw [← he,mul_smul_comm]⟩
  have ha : Apart F₃ w v := ⟨hw',hn⟩
  have hd : finrank F₃ (triProjection c u X) = 2 := by
    change readWidth c (perp (byCols (cPart X))) u = 2
    have := h.tri.read hu.le
    rw [← hu] at *
    have := h.widths
    omega
  have hu' : words a u Y * v ∈ (synth b u).ker := by
    obtain ⟨z,hz,hz'⟩ := (H.central_kernel hu).ge hy
    have hh : words a u X * z = words a u Y * w := hz'
    have hvz : words a u Y * v = words a u Z * z := by
      apply scale_inj (v := words a u X) (fun j => hu.ge j.property)
      change words a u X * (_ * v) = words a u X * (_ * z)
      rw [mul_left_comm,he,mul_left_comm _ (words a u Z) z,hh,mul_left_comm]
    rw [hvz]
    exact H.arm_kernel hu hz
  have hl : triProducts a c u X Y ≤ (synth b u).ker := by
    refine sup_le (H.central_kernel hu).le ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨d,e,rfl⟩ := ha.expand hd hw hv hx
    change words a u Y * _ ∈ _
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact add_mem (smul_mem _ _ hy) (smul_mem _ _ hu')
  have := H.products_lower hu
  have := finrank_mono hl
  have := h.exact_count
  omega

theorem ratio :
    ∃ d : F₃, Disjoint (seen a (Z - d • X)) (labels c P (s \ t)) := by
  obtain ⟨D,hD,he,j,hj⟩ := h.piece (Or.inr rfl)
  let u := seen a X
  have hw : words c u D ∈ triProjection c u X :=
    ⟨_,perp_anti (cols_sub (cPart_le.mpr h.x.1.1)) hD,rfl⟩
  have hw' : words c u D ≠ 0 := fun hh =>
    (he.ge hj).2 (congrFun hh ⟨j,h.middle hj⟩)
  have hy : words a u Y * words c u D ∈ (synth b u).ker := by
    have hh := h.formula.tri_split u Y D
    rw [perp_cols_mul hD h.y.1.1,Finset.sum_eq_zero,add_zero] at hh
    · exact hh.symm
    intro k hk
    have hy : k ∈ seen a Y \ u := Set.mem_toFinset.mp hk
    have hn : trace (c k * D) = 0 := by
      by_contra hn
      exact hy.2 (h.middle (he.le ⟨h.active_eq.le (seen_active a h.y.1.1 hy.1),hn⟩))
    rw [hn,mul_zero,zero_smul]
  obtain ⟨d,hd⟩ := h.plus rfl _ hw hy hw'
  refine ⟨d,Set.disjoint_left.mpr ?_⟩
  intro k hk hk'
  apply hk
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,sub_eq_zero]
  have hh : trace (a k * Z) * trace (c k * D) =
      d • (trace (a k * X) * trace (c k * D)) := congrFun hd ⟨k,h.middle hk'⟩
  rw [← smul_mul_assoc] at hh
  exact mul_right_cancel₀ (he.ge hk').2 hh

theorem shift :
    ∃ Z', Bend a b c P s L t i X Y Z' ∧ Disjoint (seen a Z') (labels c P (s \ t)) := by
  obtain ⟨d,hd⟩ := h.ratio
  refine ⟨Z - d • X,⟨h.toFiveFace,?_,h.picked,h.x,h.y,sub_mem h.z (smul_mem _ d h.x)⟩,hd⟩
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
  have ha : Apart F₃ q (y - d • q) := by
    refine ⟨hq.1,fun hy => hq.2 ?_⟩
    simpa only [sub_add_cancel] using add_mem hy
      (smul_mem _ d (mem_span_singleton_self q))
  exact ⟨h.formula,h.length,p,x,q,_,hp,ha,rfl,rfl,by unfold dy;rw [vecMulVec_sub,vecMulVec_smul]⟩

end Bend

theorem FiveFace.spare_width (h : FiveFace a b c P s L t)
    (hi : i ∈ spare b s t L) : width c (spare b s t L) ≤ 2 := by
  let T := spare b s t L
  by_contra! hbig
  have he : (⊤ : Family F₃).map (words c T) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
    change readWidth c ⊤ T = T.ncard
    rw [read_top]
    have := width_le c T
    have := (h.triple h.eight).2
    unfold T at *
    omega
  let l : T := ⟨i,hi⟩
  have ht : Pi.single l (1 : F₃) ∈ (⊤ : Family F₃).map (words c T) := he.ge mem_top
  obtain ⟨D,_,hD⟩ := ht
  obtain ⟨X,hx,hxi⟩ := (h.cuts h.line h.at_line).ge hi.1
  obtain ⟨Y,hy,hyi⟩ := hi.2
  have hz : X * Y = 0 := perp_cols_mul (by rw [perp_cols];exact hx.2) hy
  have hc : trace (c i * D) = 1 := (congrFun hD l).trans (Pi.single_eq_same _ _)
  have hh := h.computes hx.1 Y D
  rw [hz,Matrix.zero_mul,trace_zero,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1.1),
    hc,mul_one] at hh
  · exact mul_ne_zero hxi hyi hh.symm
  intro j _hj hji
  by_cases hjx : j ∈ seen a X
  · by_cases hjy : j ∈ seen b Y
    · have hje := (h.cuts h.line h.at_line).le (seen_active a hx hjx)
      have hd : trace (c j * D) = 0 := (congrFun hD ⟨j,hje,Y,hy,hjy⟩).trans
        (Pi.single_eq_of_ne (fun he => hji (congrArg Subtype.val he)) _)
      rw [hd,mul_zero]
    rw [not_not.mp hjy,mul_zero,zero_mul]
  rw [not_not.mp hjx,zero_mul,zero_mul]

structure Aligned (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (L : Lines F₃)
    (t : Set I) (i : I) (X Y Z : M F₃) : Prop
    extends Bend a b c P s L t i X Y Z where
  clear : Disjoint (seen a Z) (labels c P (s \ t))

namespace Aligned

variable (h : Aligned a b c P s L t i X Y Z)
include h

theorem atom :
    wt a Z = 3 ∧ (labels c P (s \ t)).ncard = 5 ∧
    labels c P (s \ t) ∪ seen a Z = triPair a X Z := by
  have hr : Z.rank = 1 := by
    obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
    exact dy_rank hp.1 hq.symm.1
  have hh := h.formula.weight Z
  rw [hr,wt] at hh
  have hs : labels c P (s \ t) ∪ seen a Z ⊆ triPair a X Z :=
    Set.union_subset_union_left _ h.middle
  have := Set.ncard_mono hs
  have := Set.ncard_union_eq h.clear.symm
  have := h.spread h.x.1.1 h.middle
  have := triPair_size a X Z
  have := h.exact_count
  exact ⟨by unfold wt;omega,by omega,Set.eq_of_subset_of_ncard_le hs (by omega)⟩

theorem column : hull c (seen a Z) = byCols (cPart X) := by
  have hw := h.atom.1
  have hh := h.formula
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
  rw [cPart_dy hq.1,← cPart_dy (p := p) hq.symm.1]
  exact hh.left_at_min (by rw [dy_rank hp.1 hq.symm.1];exact hw)

theorem low_read : readWidth a (byCols P) (labels c P (s \ t)) = 2 := by
  have := width_drop b h.middle
  have := h.widths
  have := h.atom.2.1
  have := h.exact_count
  have := h.projected_on h.eight (Or.inr rfl)
  have := (h.two h.eight).2
  omega

theorem b_pure (hj : j ∈ triExtra a X Y) : b j ∈ byRows (rPart X) := by
  rw [← turn_cols,turn_mem]
  have hh := h.exact_tri.dual.pure_b (i := j) (by rwa [triExtra_flip])
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
  rw [rPart_dy hp.1]
  rw [show (dy p q)ᵀ = dy q p by exact transpose_vecMulVec _ _, cPart_dy hp.1] at hh
  exact hh

theorem scope' : deck b s t L = (labels c P (s \ t) ∪ seen a Z) ∪ triExtra a X Y := by
  rw [h.atom.2.2,← h.exact_scope]
  unfold triSupport triPair triExtra
  grind

theorem col_absurd (hu : width c u ≤ 2)
    (hy : byCols (cPart Y) ≤ byCols (cPart X) ⊔ hull c u) : False := by
  have hp := h.x.1.1
  have hx := h.y.1.1
  have H := h.plane
  obtain ⟨p,x,q,y,hp',hq,rfl,rfl,rfl⟩ := h.tri.frame
  rw [cPart_dy hq.1,cPart_dy hq.1] at hy
  have hl : byCols P ≤ byCols (F₃ ∙ p) ⊔ hull c u := by
    refine cols_le_iff.mpr fun w hw v => ?_
    obtain ⟨d,e,rfl⟩ := hp'.expand H ((dy_cols_iff hq.1).mp hp)
      ((dy_cols_iff hq.1).mp hx) hw
    unfold dy
    rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
    exact add_mem (smul_mem _ _ (mem_sup_left (dy_cols (mem_span_singleton_self _) _)))
      (smul_mem _ _ (cols_ray.mp hy _))
  have hh := (finrank_mono hl).trans (dim_join _ _)
  rw [cols_dim,H,cols_dim,finrank_span_singleton hp'.1] at hh
  unfold width at hu
  omega

theorem apart : Apart F₃ (words a (labels c P (s \ t)) X)
    (words a (labels c P (s \ t)) Y) := by
  let J := labels c P (s \ t)
  constructor
  · have hm := h.atom.2.1
    obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show J.ncard ≠ 0 by unfold J;omega)
    exact fun hh => h.middle hj (congrFun hh ⟨j,hj⟩)
  intro he
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  refine h.col_absurd ((width_le c (triExtra a X Y)).trans h.exact_count.1.le) ?_
  have hl : seen a (Y - d • X) ⊆ seen a Z ∪ triExtra a X Y := by
    intro j hj
    have hh := h.guard.scope (seen_active a (sub_mem h.y (smul_mem _ d h.x)) hj)
    rw [h.scope'] at hh
    rcases hh with (hj'|hj')|hj'
    · apply (hj _).elim
      rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,sub_eq_zero]
      exact (congrFun hd ⟨j,hj'⟩).symm
    · exact Or.inl hj'
    exact Or.inr hj'
  have hc : byCols (cPart (Y - d • X)) ≤ byCols (cPart X) ⊔ hull c (triExtra a X Y) := by
    refine (h.formula.gives hl).left_space.trans (hull_le.mpr ?_)
    rintro j (hj|hj)
    · exact mem_sup_left (h.column.le (mem_hull c hj))
    exact mem_sup_right (mem_hull c hj)
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
  rw [show dy x q - d • dy p q = dy (x - d • p) q by
    unfold dy;rw [sub_vecMulVec,smul_vecMulVec],cPart_dy hq.1,cPart_dy hq.1] at hc
  rw [cPart_dy hq.1,cPart_dy hq.1,cols_ray]
  intro v
  have hh := add_mem (cols_ray.mp hc v)
    (smul_mem _ d (mem_sup_left (dy_cols (mem_span_singleton_self p) v)))
  simpa only [dy,sub_vecMulVec,smul_vecMulVec,sub_add_cancel] using hh

theorem cancel (D : M F₃) (hD : D ∈ byCols P) :
    ∃ d e : F₃, ∀ j ∈ labels c P (s \ t), j ∉ seen a (D - d • X - e • Y) := by
  obtain ⟨d,e,hd⟩ := h.apart.expand h.low_read (Submodule.mem_map_of_mem h.x.1.1)
    (Submodule.mem_map_of_mem h.y.1.1) (Submodule.mem_map_of_mem hD)
  refine ⟨d,e,fun j hj hn => hn ?_⟩
  have hh : trace (a j * D) = d • trace (a j * X) + e • trace (a j * Y) :=
    congrFun hd ⟨j,hj⟩
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,
    Matrix.mul_smul,trace_smul,hh,add_sub_cancel_left,sub_self]

end Aligned

theorem Aligned.impossible (h : Aligned a b c P s L t i X Y Z) : False := by
  refine h.col_absurd (h.spare_width h.picked) ?_
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.tri.frame
  have hx : x ∈ P := (dy_cols_iff hq.1).mp h.y.1.1
  have hy : y ∈ normal L := (dy_rows_iff hp.1).mp h.z.1.2
  obtain ⟨d,e,hd⟩ := h.cancel (dy x y) (dy_cols hx _)
  let D := dy x y - d • dy p q - e • dy x q
  have hD : D ∈ rectangle P (normal L) :=
    sub_mem (sub_mem ⟨dy_cols hx _,dy_rows hy _⟩ (smul_mem _ _ h.x.1)) (smul_mem _ _ h.y.1)
  obtain ⟨v,hvy,hvq⟩ := hq.symm.dual_first
  rw [cPart_dy hq.1,cols_ray]
  intro w
  have he : D * dy v w = dy x w := by
    unfold D dy
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
      vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,hvy,hvq]
    simp
  rw [← he]
  refine hull_le.mpr ?_ (h.formula.inter_product
    (Set.Subset.refl (seen a D)) (Set.Subset.refl (seen b (dy v w))))
  intro j hj
  have hs := (h.cuts h.line h.at_line).le (seen_active a hD hj.1)
  by_cases hh : j ∈ spare b s t L
  · exact mem_sup_right (mem_hull c hh)
  have hc := h.scope'.le ⟨hs,hh⟩
  rcases hc with (hj'|hj')|hj'
  · exact (hd j hj' hj.1).elim
  · exact mem_sup_left (h.column.le (mem_hull c hj'))
  have hb := h.b_pure hj'
  rw [rPart_dy hp.1,← normal_normal (F₃ ∙ q),← perp_cols] at hb
  have hv : v ∈ normal (F₃ ∙ q) := by
    apply normal_mem.mpr
    intro u hu
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hu
    rw [dotProduct_smul,dotProduct_comm,hvq,smul_zero]
  exact (hj.2 (mem_perp.mp hb _ (dy_cols hv w))).elim

/-- A face on five terms would give an aligned triangle in a narrow block.
The missing corner then requires three independent output directions off its
main arm, but its outside triple contributes at most two. -/
theorem FiveFace.impossible (h : FiveFace a b c P s L t) : False := by
  obtain ⟨i,X,Y,Z,H⟩ := h.branch
  obtain ⟨Z',H',hZ⟩ := H.shift
  exact Aligned.impossible ⟨H',hZ⟩

/-- The nonzero excess word on one face uses precisely its four positions. -/
structure Quarter (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (L : Lines F₃)
    (t : Set I) extends Confined a b c P s L t where
  four : t.ncard = 4

theorem Confined.quarter (h : Confined a b c P s L t) : Quarter a b c P s L t := by
  refine ⟨h,h.size_cases.resolve_right ?_⟩
  exact fun hf => FiveFace.impossible ⟨h.toFrame,h.line,h.at_line,hf⟩

abbrev source (c : I → M F₃) (s t : Set I) := perp (hull c (s \ t))

abbrev target (c : I → M F₃) (s t : Set I) := rightDirs (turn (source c s t))

abbrev axis (c : I → M F₃) (s t : Set I) := normal (target c s t)

namespace Quarter

variable (h : Quarter a b c P s L t)
include h

theorem fourteen : (s \ t).ncard = 14 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.four
  have := h.size
  omega

theorem eight_out : width b (s \ t) = 8 := by
  have := h.four
  have := h.data.2
  have := count_sum b s t
  omega

theorem two_source : finrank F₃ (source c s t) = 2 := by
  have hh := dim_perp_hull c (s \ t)
  rw [h.data.1] at hh
  unfold source
  omega

theorem four_word : ∃ Z ∈ perp (byCols P), s ∩ seen c Z = t := by
  obtain ⟨Z,hz,he,hne⟩ := h.witness
  exact ⟨Z,hz,Set.eq_of_subset_of_ncard_le he (h.four.le.trans (h.label_min h.eight hz rfl hne))⟩

theorem two_inner : width b t = 2 ∧ readWidth a (byCols P) t = 2 := by
  obtain ⟨Z,hz,he⟩ := h.four_word
  have hh := h.projected hz he
  have hi := h.two_reads h.sub h.four.ge
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := t)).mp (by rw [h.four];decide)
  have he' : Apart F₃ (b j) (b i) := ⟨h.clean (h.sub hj),h.long_apart hz he h.four hi hj hij⟩
  have hl := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)))
  rw [he'.dim] at hl
  change 2 ≤ width b t at hl
  have := h.four
  omega

theorem physical :
    finrank F₃ (target c s t) = 2 ∧ byCols (target c s t) = hull b (s \ t)ᶜ := by
  have hc := (h.formula.cycle.cycle.computes (perp_scope c (s \ t))).flip
  have hz : source c s t ≤ byRows (normal P) :=
    perp_hull_le_rows (h.short_block h.line h.at_line)
  have hd := column_ruling_dim (normal_line h.plane) (flip_subset hz)
  rw [turn_dim,h.two_source] at hd
  change 2 ≤ finrank F₃ (target c s t) at hd
  have hl : byCols (target c s t) ≤ hull b (s \ t)ᶜ := by
    have hh := flip_subset hc.right_dirs
    rw [turn_rows,turn_hull,turn_twice] at hh
    exact hh
  have hw : width b (s \ t)ᶜ ≤ 6 := by
    rw [show (s \ t)ᶜ = sᶜ ∪ t by grind]
    have := width_union b sᶜ t
    have := width_le b sᶜ
    have := ncard_parts s
    have := h.size
    have := h.length
    have := h.two_inner.1
    omega
  have hh := Submodule.finrank_mono hl
  rw [cols_dim] at hh
  have hw' : 3 * finrank F₃ (target c s t) ≤ 6 := hh.trans hw
  refine ⟨by omega,Submodule.eq_of_le_of_finrank_le hl ?_⟩
  rw [cols_dim]
  exact hw.trans (Nat.mul_le_mul_left 3 hd)

theorem axis_line : finrank F₃ (axis c s t) = 1 := normal_line h.physical.1

theorem ruling : active b (byRows (axis c s t)) ⊆ s \ t := by
  rw [axis,← perp_cols,h.physical.2]
  simpa only [compl_compl] using perp_scope b (s \ t)ᶜ

theorem short_reads : readWidth b (byCols L) (s \ t) = 2 := by
  have hh := Five.ruling_read (plane_normal h.line) ((h.square_on h.line h.at_line).rect_rows h.plane)
  rw [normal_normal,h.eight_out] at hh
  omega

theorem spare_row : byRows (axis c s t) ≤ hull c (spare b s t L) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := L) (by rw [h.line];decide)
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := axis c s t) (by rw [h.axis_line];decide)
  have he : F₃ ∙ r = axis c s t := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hr)
    ((finrank_span_singleton hr0).trans h.axis_line.symm)
  have hs : seen b (dy p r) ⊆ spare b s t L :=
    fun _ hj => ⟨h.ruling (seen_active b (dy_rows hr p) hj),seen_active b (dy_cols hp r) hj⟩
  have hh := (h.formula.cycle.gives hs).right_space
  rwa [rPart_dy hp0,he] at hh

theorem spare_excess :
    byCols P ⊔ hull c (spare b s t L) = hull c (s \ t) := by
  have hl := sup_le (h.short_block h.line h.at_line)
    (hull_mono c (Set.inter_subset_left : spare b s t L ⊆ s \ t))
  have hh : byCols P < byCols P ⊔ hull c (spare b s t L) := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hno
    obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := axis c s t) (by rw [h.axis_line];decide)
    obtain ⟨x,_,hx⟩ := outside (A := ⊤) (B := P) (by rw [finrank_top,dimV,h.plane];decide)
    exact hx ((dy_cols_iff hr0).mp (hno (mem_sup_right (h.spare_row (dy_rows hr x)))))
  have hd := finrank_lt_finrank_of_lt hh
  rw [cols_dim,h.plane] at hd
  refine Submodule.eq_of_le_of_finrank_le hl ?_
  exact h.data.1.le.trans hd

theorem col_scope : byCols P ≤ hull c (t ∪ spare b s t L) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := L) (by rw [h.line];decide)
  obtain ⟨r,hr⟩ := dual_vector hp0
  refine cols_le_iff.mpr fun x hx y => ?_
  have hsub : s ∩ active b (byCols L) ⊆ t ∪ spare b s t L := by
    intro i hi
    by_cases ht : i ∈ t
    · exact Or.inl ht
    exact Or.inr ⟨⟨hi.1,ht⟩,hi.2⟩
  have he := hull_mono c hsub (h.formula.inter_product
    ((seen_active a (dy_cols hx r)).trans h.active_eq.le) (seen_active b (dy_cols hp y)))
  rwa [dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hr,one_smul] at he

theorem total : width c (t ∪ spare b s t L) = 8 := by
  have hd : hull c (t ∪ spare b s t L) = hull c s := by
    refine le_antisymm (hull_mono c (Set.union_subset h.sub
      (Set.inter_subset_left.trans Set.sdiff_subset))) ?_
    rw [show hull c s = hull c t ⊔ hull c (s \ t) by
      rw [← Edge.hull_add,Set.union_sdiff_cancel h.sub],← h.spare_excess]
    exact sup_le (hull_mono _ Set.subset_union_left)
      (sup_le h.col_scope (hull_mono _ Set.subset_union_right))
  rw [width,hd];exact h.short

theorem spare_lower : 4 ≤ width c (spare b s t L) := by
  have := width_union c t (spare b s t L)
  have := width_le c t
  have := h.four
  have := h.total
  omega

end Quarter

/-- Two dimensions of readings can be witnessed on two positions. -/
theorem detect_pair (hw : 2 ≤ readWidth b S s) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ readWidth b S {i,j} := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∈ active b S := by
    by_contra! hno
    have := (read_zero b S s).mpr hno
    omega
  have hd : finrank F₃ (cut b S i) + 1 = finrank F₃ S := dim_cut _ _ hi'
  have he := read_sum b S s
  obtain ⟨Y,hy,hy'⟩ := outside (A := cut b S i) (B := S ⊓ perp (hull b s)) (by omega)
  have hz : Y ∉ perp (hull b s) := fun h => hy' ⟨hy.1,h⟩
  rw [mem_perp_hull] at hz
  push Not at hz
  obtain ⟨j,hj,hjy⟩ := hz
  refine ⟨i,hi,j,hj,fun h => hjy (h ▸ hy.2),?_⟩
  have hl : S ⊓ perp (hull b {i,j}) < cut b S i := by
    refine lt_of_le_not_ge (fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ (by simp)⟩) ?_
    exact fun h => hjy (mem_perp_hull.mp (h hy).2 _ (by simp))
  have := finrank_lt_finrank_of_lt hl
  have := read_sum b S {i,j}
  omega

omit [Fintype I] in
theorem hit_both (hi : i ∈ active a S) (hj : j ∈ active a S) :
    ∃ X ∈ S, i ∈ seen a X ∧ j ∈ seen a X := by
  obtain ⟨X,hx,hxi⟩ := hi
  obtain ⟨Y,hy,hyj⟩ := hj
  by_cases hxj : j ∈ seen a X
  · exact ⟨X,hx,hxi,hxj⟩
  by_cases hyi : i ∈ seen a Y
  · exact ⟨Y,hy,hyi,hyj⟩
  refine ⟨X + Y,add_mem hx hy,?_,?_⟩
  · change trace (a i * (X + Y)) ≠ 0
    rwa [Matrix.mul_add,trace_add,show trace (a i * Y) = 0 from not_not.mp hyi,add_zero]
  change trace (a j * (X + Y)) ≠ 0
  rwa [Matrix.mul_add,trace_add,show trace (a j * X) = 0 from not_not.mp hxj,zero_add]

namespace Quarter

variable (h : Quarter a b c P s L t)
include h

theorem spare_loss : width c (spare b s t L) + 2 ≤ (spare b s t L).ncard := by
  obtain ⟨i,hi,j,hj,_,hh⟩ := detect_pair h.short_reads.ge
  obtain ⟨X,hx,hxi,hxj⟩ := hit_both ((h.cuts h.line h.at_line).ge hi)
    ((h.cuts h.line h.at_line).ge hj)
  have hsub : seen a X ⊆ s \ t := (seen_active a hx).trans (h.cuts h.line h.at_line).le
  let U := active b (byCols L) ∩ seen a X
  have he : readWidth b (byCols L) (s \ t) ≤ readWidth b (byCols L) U := by
    have hr := hh.trans (read_mono b (byCols L) (show {i,j} ⊆ (s \ t) ∩ seen a X by
      exact Set.insert_subset ⟨hi,hxi⟩ (Set.singleton_subset_iff.mpr ⟨hj,hxj⟩)))
    have hd : byCols L ⊓ perp (hull b U) ≤ byCols L ⊓ perp (hull b ((s \ t) ∩ seen a X)) := by
      refine fun Y hy => ⟨hy.1,mem_perp_hull.mpr ?_⟩
      intro k hk
      by_contra hn
      exact hn (mem_perp_hull.mp hy.2 k ⟨⟨Y,hy.1,hn⟩,hk.2⟩)
    have := finrank_mono hd
    have := read_sum b (byCols L) U
    have := read_sum b (byCols L) ((s \ t) ∩ seen a X)
    rw [h.short_reads]
    omega
  have hp := h.formula.cycle.projected_relations
    (cols_sends (show byCols L ≤ byCols L from le_rfl)) (Set.Subset.refl _)
    (show X ∈ perp (byCols L) by rw [perp_cols];exact hx.2)
    (show U ⊆ seen a X from Set.inter_subset_right)
    (Set.subset_union_left (t := (∅ : Set I))) Set.inter_subset_left
  rw [show perp (hull c ∅) = ⊤ by simp [hull,perp],read_top] at hp
  have hl : U ⊆ spare b s t L := fun _ hk => ⟨hsub hk.2,hk.1⟩
  have := width_drop c hl
  have := h.short_reads
  omega

theorem spare_min : 6 ≤ (spare b s t L).ncard := by
  have := h.spare_lower
  have := h.spare_loss
  omega

theorem extra_word :
    ∃ Z ∈ perp (byCols P), (s \ t) ∩ seen c Z = labels c P (s \ t) := by
  obtain ⟨Z,hz,hn⟩ := outside (A := perp (byCols P)) (B := source c s t)
    (by rw [perp_cols,rows_dim,normal_line h.plane,h.two_source];decide)
  refine ⟨Z,hz,Set.Subset.antisymm (fun _ hj => ⟨hj.1,Z,hz,hj.2⟩) ?_⟩
  intro i hi
  refine ⟨hi.1,fun hno => hn ?_⟩
  have hc : c i ∉ byCols P := by
    rw [← perp_perp (byCols P),← inactive]
    exact not_not.mpr hi.2
  have hl := sup_le (h.short_block h.line h.at_line)
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hi.1))
  have he := Submodule.eq_of_le_of_finrank_eq hl (by
    rw [dim_extend hc,cols_dim,h.plane]
    exact h.data.1.symm)
  unfold source
  rw [← he]
  apply mem_perp'.mpr
  intro X hx
  obtain ⟨Y,hy,W,hw,rfl⟩ := mem_sup.mp hx
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
  rw [add_mul,smul_mul_assoc,trace_add,trace_smul,hno,smul_zero,
    mem_perp'.mp hz _ hy,add_zero]

theorem extra_min : 5 ≤ (labels c P (s \ t)).ncard := by
  let J := labels c P (s \ t)
  have hl : labels c P s ⊆ t ∪ J := by
    intro i hi
    by_cases ht : i ∈ t
    · exact Or.inl ht
    exact Or.inr ⟨⟨hi.1,ht⟩,hi.2⟩
  have hm : 4 ≤ J.ncard := by
    have := (Set.ncard_mono hl).trans (Set.ncard_union_le _ _)
    have := h.label_size
    have := h.four
    omega
  have hb : 3 ≤ readWidth b (perp (hull b t)) J := by
    have hh := read_drop b ⊤ (t ∪ J) t
    have he : (t ∪ J) \ t = J :=
      Set.Subset.antisymm (fun _ hj => hj.1.resolve_left hj.2) (fun _ hj => ⟨Or.inr hj,hj.1.2⟩)
    rw [he,read_top,read_top,top_inf_eq,h.two_inner.1] at hh
    have := h.label_width.trans (width_mono b hl)
    omega
  obtain ⟨Z,hz,he⟩ := h.extra_word
  have hs : s ∩ seen c Z ⊆ J ∪ t := by
    intro i hi
    by_cases ht : i ∈ t
    · exact Or.inr ht
    exact Or.inl (he.le ⟨⟨hi.1,ht⟩,hi.2⟩)
  have hh := h.formula.projected_relations (cols_sends le_rfl) h.active_eq.le hz
    (he.ge.trans Set.inter_subset_right) hs (Set.inter_subset_left.trans Set.sdiff_subset)
  have ha := h.two_reads (t := labels c P (s \ t)) (Set.inter_subset_left.trans Set.sdiff_subset) hm
  unfold J at *
  omega

theorem cell_max (hi : i ∈ s \ t) :
    (cell a (rectangle P (normal L)) i).ncard ≤ 3 := by
  let S := rectangle P (normal L)
  let G := cell a S i
  have hs := h.cuts h.line h.at_line
  have hd : finrank F₃ (cut a S i) = 3 := by
    have hh := dim_cut a S (hs.ge hi)
    rw [show S = _ from rfl,rect_dim h.plane,plane_normal h.line] at hh
    unfold cut
    omega
  have hG : G ⊆ s \ t := cell_sub_active.trans hs.le
  have ha : active a (cut a S i) = (s \ t) \ G := by
    rw [← hs]
    exact (Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)).symm
  have hc := h.formula.computes ha.le
  have hl := Five.square_left h.plane (plane_normal h.line) hc cut_le hd.ge
  have hr := Five.square_right h.plane (plane_normal h.line) hc cut_le hd.ge
  have hh := (square_hyperplane_lb I h.plane (plane_normal h.line) cut_le hd).joint
    hc ha.ge (cut_le.trans inf_le_left) (cut_le.trans inf_le_right)
  rw [h.plane,plane_normal h.line] at hh
  have he := Set.ncard_sdiff_add_ncard_of_subset hG
  have := h.fourteen
  have hw : 6 ≤ width c ((s \ t) \ G) := plane_width h.plane hl
  have hw' : 6 ≤ width b ((s \ t) \ G) := by
    have hh := finrank_mono hr
    rw [rows_dim,plane_normal h.line] at hh
    exact hh
  have hb : 7 ≤ width b ((s \ t) \ G) := by
    by_contra! hsmall
    have hbe := Submodule.eq_of_le_of_finrank_le hr (by
      rw [rows_dim,plane_normal h.line];exact Nat.le_of_lt_succ hsmall)
    have hs : spare b s t L ⊆ G := by
      intro j hj
      by_contra hn
      have hh := hbe.ge (mem_hull b ⟨hj.1,hn⟩)
      rw [← perp_cols,← inactive] at hh
      exact hh hj.2
    have := h.spare_min.trans (Set.ncard_mono hs)
    omega
  have hz : 7 ≤ width c ((s \ t) \ G) := by
    by_contra! hsmall
    have hce := Submodule.eq_of_le_of_finrank_le hl (by
      rw [cols_dim,h.plane];exact Nat.le_of_lt_succ hsmall)
    have hs : labels c P (s \ t) ⊆ G := by
      intro j hj
      by_contra hn
      have hh := hce.ge (mem_hull c ⟨hj.1,hn⟩)
      rw [← perp_perp (byCols P),← inactive] at hh
      exact hh hj.2
    have := h.extra_min.trans (Set.ncard_mono hs)
    omega
  change G.ncard ≤ 3
  omega

end Quarter

namespace Quarter

variable (h : Quarter a b c P s L t)
include h

theorem divide_face (i : I) :
    byCols L ≤
      (byCols L ⊓ perp (hull b ((s \ t) \ cell a (rectangle P (normal L)) i))) ⊔
      (byCols L ⊓ perp (hull b (cell a (rectangle P (normal L)) i))) := by
  have he := h.cuts h.line h.at_line
  have H : Five.Square a b c (s \ t) P (normal L) :=
    ⟨h.plane,plane_normal h.line,h.square_on h.line h.at_line,he.ge,by
      have := h.data.1
      have := h.eight_out
      have := h.fourteen
      omega⟩
  rcases divide h.formula H he h.data.1 with hd|hd
  · simpa only [normal_normal] using hd i
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero
    (show (labels c P (s \ t)).ncard ≠ 0 by have := h.extra_min;omega)
  have hl : labels c P (s \ t) ⊆ cell a (rectangle P (normal L)) j :=
    fun k hk => Five.same_cell_mem (hd j hj k hk) (in_cell (he.ge hj.1))
  have := h.extra_min.trans ((Set.ncard_mono hl).trans (h.cell_max hj.1))
  omega

theorem piece (hY : Y ∈ byCols L) (i : I) :
    ∃ V ∈ byCols L, seen b V ∩ (s \ t) ⊆ cell a (rectangle P (normal L)) i ∧
      ∀ j ∈ cell a (rectangle P (normal L)) i, trace (b j * V) = trace (b j * Y) := by
  obtain ⟨V,⟨hV,hv⟩,W,⟨_,hw⟩,rfl⟩ := mem_sup.mp (h.divide_face i hY)
  refine ⟨V,hV,fun j hj => by_contra fun hn => hj.1 (mem_perp_hull.mp hv j ⟨hj.2,hn⟩),?_⟩
  intro j hj
  rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hw j hj,add_zero]

theorem mask (i : I) :
    Hyper.Stable (fun j : (s \ t : Set I) => if j.val ∈ cell a (rectangle P (normal L)) i
      then 1 else 0) ((byCols L).map (words b (s \ t))) := by
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨V,hV,hv,he⟩ := h.piece hY i
  refine ⟨V,hV,?_⟩
  funext j
  change trace (b j * V) =
    (if j.val ∈ cell a (rectangle P (normal L)) i then 1 else 0) * trace (b j * Y)
  by_cases hj : j.val ∈ cell a (rectangle P (normal L)) i
  · rw [ite_eq_left hj,one_mul];exact he _ hj
  rw [ite_eq_right hj,zero_mul]
  exact by_contra fun hh => hj (hv ⟨hh,j.property⟩)

theorem spare_six : (spare b s t L).ncard = 6 := by
  refine le_antisymm ?_ h.spare_min
  have he : (spare b s t L).ncard ≤ 3 * readWidth b (byCols L) (s \ t) := by
    unfold spare
    rw [← active_on,Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Hyper.stable_card h.mask ?_ ?_
    · rintro i ⟨Y,hY,hi⟩
      exact ⟨_,⟨Y,hY,rfl⟩,hi⟩
    intro w _ he
    rcases w.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · simp [h0]
    have hi' := in_cell ((h.cuts h.line h.at_line).ge i.property)
    rw [← Set.ncard_image_of_injective w Subtype.val_injective]
    refine (Set.ncard_mono ?_).trans (h.cell_max i.property)
    rintro _ ⟨j,hj,rfl⟩
    by_contra hn
    have hh := he i i hi j hj
    rw [ite_eq_left hi',ite_eq_right hn] at hh
    exact one_ne_zero hh
  rwa [h.short_reads] at he

theorem output_widths : width c t = 4 ∧ width c (spare b s t L) = 4 := by
  have := h.spare_six
  have := h.spare_loss
  have := h.total
  have := h.four
  have := width_le c t
  have := width_union c t (spare b s t L)
  omega

theorem deck_size : (deck b s t L).ncard = 8 := by
  have := h.spare_six
  have := h.fourteen
  have := Set.ncard_sdiff_add_ncard_of_subset (show spare b s t L ⊆ s \ t from Set.inter_subset_left)
  unfold deck
  omega

theorem pivot (hi : i ∈ t) :
    ∃ Z ∈ perp (hull c (spare b s t L)), i ∈ seen c Z ∧
      ∀ j ∈ t, j ≠ i → j ∉ seen c Z := by
  let G := (t \ {i}) ∪ spare b s t L
  let U := t ∪ spare b s t L
  have hw : width c G ≤ 7 := by
    have := width_union c (t \ {i}) (spare b s t L)
    have := width_le c (t \ {i})
    have := delete_size hi
    have := h.four
    have := h.output_widths.2
    unfold G
    omega
  have hd : width c U = 8 := h.total
  obtain ⟨Z,hZ,hz⟩ := outside (A := perp (hull c G)) (B := perp (hull c U)) (by
    have := dim_perp_hull c G
    have := dim_perp_hull c U
    omega)
  have he := mem_perp_hull.mp hZ
  refine ⟨Z,perp_anti (hull_mono c Set.subset_union_right) hZ,fun hno => hz ?_,?_⟩
  · apply mem_perp_hull.mpr
    rintro j (hj|hj)
    · by_cases hji : j = i
      · exact hji.symm ▸ hno
      exact he _ (Or.inl ⟨hj,hji⟩)
    exact he _ (Or.inr hj)
  exact fun j hj hji hh => hh (he _ (Or.inl ⟨hj,hji⟩))

theorem forced (hx : X ∈ byCols P) (hy : Y ∈ byCols L)
    (hu : X * Y ∈ hull c (spare b s t L)) (hi : i ∈ t) (hxi : i ∈ seen a X) :
    i ∉ seen b Y := by
  obtain ⟨Z,hz,hzi,hd⟩ := h.pivot hi
  have he := h.computes hx Y Z
  rw [mem_perp'.mp hz _ hu,sum_eq_single_of_mem i (Set.mem_toFinset.mpr (h.sub hi))] at he
  · exact fun hyi => mul_ne_zero (mul_ne_zero hxi hyi) hzi he.symm
  intro j hj hji
  by_cases hjt : j ∈ t
  · rw [show trace (c j * Z) = 0 from not_not.mp (hd j hjt hji),mul_zero]
  by_cases hjy : j ∈ seen b Y
  · rw [mem_perp_hull.mp hz j ⟨⟨Set.mem_toFinset.mp hj,hjt⟩,Y,hy,hjy⟩,mul_zero]
  rw [show trace (b j * Y) = 0 from not_not.mp hjy,mul_zero,zero_mul]

theorem sees (hx : X ∈ byCols P) (hy : Y ∈ byCols L)
    (hu : X * Y ∈ hull c (spare b s t L)) (hn : (seen a X ∩ t).Nonempty) :
    Y ∈ perp (hull b t) := by
  obtain ⟨Z,hz,he⟩ := h.four_word
  have hm := h.four_reads hz he h.four hx rfl hn
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := seen a X ∩ t)).mp (show 1 < (seen a X ∩ t).ncard by omega)
  have ha : Apart F₃ (b j) (b i) :=
    ⟨h.clean (h.sub hj.2),h.long_apart hz he h.four hi.2 hj.2 hij⟩
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj.2))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi.2))
  have hs := Submodule.eq_of_le_of_finrank_eq hl (ha.dim.trans h.two_inner.1.symm)
  rw [← hs]
  have hh : F₃ ∙ b j ⊔ F₃ ∙ b i ≤ perp (F₃ ∙ Y) := by
    refine sup_le ?_ ?_ <;> rw [le_perp,span_singleton_le_iff_mem]
    · apply mem_perp'.mpr
      rintro D hD
      obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
      rw [Matrix.smul_mul,trace_smul,show trace (b j * Y) = 0 from
        not_not.mp (h.forced hx hy hu hj.2 hj.1),smul_zero]
    apply mem_perp'.mpr
    rintro D hD
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
    rw [Matrix.smul_mul,trace_smul,show trace (b i * Y) = 0 from
      not_not.mp (h.forced hx hy hu hi.2 hi.1),smul_zero]
  exact (le_perp.mp hh) (mem_span_singleton_self Y)

theorem reserve :
    byCols P ⊓ perp (hull a t) = rectangle P (normal L) := by
  have hh : rectangle P (normal L) ≤ byCols P ⊓ perp (hull a t) := by
    refine fun X hx => ⟨hx.1,mem_perp_hull.mpr ?_⟩
    intro i hi
    by_contra hn
    exact ((h.cuts h.line h.at_line).le (seen_active a hx hn)).2 hi
  refine (Submodule.eq_of_le_of_finrank_eq hh ?_).symm
  have he := read_sum a (byCols P) t
  rw [h.two_inner.2,cols_dim,h.plane] at he
  rw [rect_dim h.plane,plane_normal h.line]
  omega

theorem only_axis (hp : p ∈ L) (hp0 : p ≠ 0) (hy : dy p q ∈ perp (hull b t)) :
    q ∈ axis c s t := by
  by_contra hn
  let Q := axis c s t ⊔ F₃ ∙ q
  have hd : finrank F₃ Q = 2 := by rw [show Q = _ from rfl,dim_extend hn,h.axis_line]
  have hl : rectangle P Q ≤ hull c (spare b s t L) := by
    obtain ⟨r,hr⟩ := dual_vector hp0
    refine rect_le h.plane fun x hx y hy' => ?_
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy'
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
    have hc : dy x q ∈ hull c (spare b s t L) := by
      have hh := h.formula.inter_product
        ((seen_active a (dy_cols hx r)).trans h.active_eq.le) (Set.Subset.refl (seen b (dy p q)))
      have ht : s ∩ seen b (dy p q) ⊆ spare b s t L := fun i hi =>
        ⟨⟨hi.1,fun ht => hi.2 (mem_perp_hull.mp hy i ht)⟩,_,dy_cols hp _,hi.2⟩
      rw [dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hr,one_smul] at hh
      exact hull_mono c ht hh
    rw [dy,vecMulVec_add,vecMulVec_smul]
    exact add_mem (h.spare_row (dy_rows hu x)) (smul_mem _ _ hc)
  have he := Submodule.eq_of_le_of_finrank_eq hl (by
    rw [rect_dim h.plane,hd]
    exact h.output_widths.2.symm)
  have hh := h.spare_excess
  rw [← he,sup_eq_left.mpr inf_le_left] at hh
  have hf := h.data.1
  rw [width,← hh,cols_dim,h.plane] at hf
  contradiction

theorem dyad (hp : p ∈ P) (hp0 : p ≠ 0)
    (hy : dy p q ∈ hull c (spare b s t L)) : q ∈ axis c s t := by
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := L) (by rw [h.line];decide)
  obtain ⟨r,hr⟩ := dual_vector hx0
  have he : dy p r * dy x q = dy p q := by
    rw [dy,dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hr,one_smul]
  apply h.only_axis hx hx0
  refine h.sees (dy_cols hp r) (dy_cols hx q) (he.symm ▸ hy) ?_
  by_contra hn
  have hh : dy p r ∈ byCols P ⊓ perp (hull a t) := by
    refine ⟨dy_cols hp r,mem_perp_hull.mpr fun i hi => ?_⟩
    by_contra hn'
    exact hn ⟨i,hn',hi⟩
  have hr' := (dy_rows_iff hp0).mp (h.reserve.le hh).2
  have hz := normal_mem.mp hr' x hx
  rw [dotProduct_comm,hr] at hz
  contradiction

end Quarter

abbrev response (T : Family F₃) (X : M F₃) : Family F₃ :=
  T.map (LinearMap.mulRight F₃ X)

abbrev restricted (b c : I → M F₃) (s t : Set I) (L : Lines F₃) :=
  perp (hull c (spare b s t L))

theorem response_rows : response T X ≤ byRows (rPart X) := by
  rintro _ ⟨Z,_,rfl⟩
  exact mem_rows.mpr fun i => ⟨Z i,rfl⟩

namespace Quarter

variable (h : Quarter a b c P s L t)
include h

theorem dimension : finrank F₃ (restricted b c s t L) = 5 := by
  have hh := dim_perp_hull c (spare b s t L)
  rw [h.output_widths.2] at hh
  unfold restricted
  omega

theorem physical_response (X : M F₃) :
    response (restricted b c s t L) X ≤ byCols (target c s t) := by
  have hh := perp_anti h.spare_row
  rw [perp_rows,axis,normal_normal] at hh
  rintro _ ⟨Z,hz,rfl⟩
  exact cols_sends le_rfl (hh hz) X

theorem result_two (hx : X ∈ byCols P) (hn : X ≠ 0) :
    2 ≤ finrank F₃ (response (restricted b c s t L) X) := by
  let T := restricted b c s t L
  by_contra! hsmall
  obtain ⟨_,⟨y,rfl⟩,hp⟩ := nonzero_of_dim (A := cPart X) (by
    rw [cPart_dim];exact rank_nonzero hn)
  let f : M F₃ →ₗ[F₃] V F₃ :=
    ⟨⟨fun M => M *ᵥ y,fun M N => add_mulVec M N y⟩,fun d M => smul_mulVec d M y⟩
  let Q := (response T X).map f
  have hd : finrank F₃ Q < 2 := (Submodule.finrank_map_le f _).trans_lt hsmall
  obtain ⟨q,hq,hq'⟩ := outside (A := normal Q) (B := axis c s t) (by
    have := normal_dim Q
    have := h.axis_line
    omega)
  apply hq'
  apply h.dyad (cPart_le.mpr hx (show X.mulVecLin y ∈ cPart X from ⟨y,rfl⟩)) hp
  rw [← perp_perp (hull c (spare b s t L))]
  apply mem_perp'.mpr
  intro Z hZ
  rw [dy,mulVecLin_apply,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,mulVec_mulVec]
  exact normal_mem.mp hq _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩

theorem result_three (hx : X ∈ byCols P) (hr : X.rank = 2) :
    3 ≤ finrank F₃ (response (restricted b c s t L) X) := by
  have he : cPart X = P := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx)
    (by rw [cPart_dim,hr,h.plane])
  have hl : restricted b c s t L ⊓ (LinearMap.mulRight F₃ X).ker ≤ source c s t := by
    rintro Z ⟨hz,hzx⟩
    have hh : Z ∈ perp (byCols P) := by
      rw [perp_cols]
      apply mem_rows.mpr
      intro i
      apply normal_mem.mpr
      rw [← he]
      intro p hp
      obtain ⟨y,rfl⟩ := hp
      change Z * X = 0 at hzx
      have hh := congrArg (fun M => M *ᵥ y) hzx
      rw [← mulVec_mulVec,zero_mulVec] at hh
      exact congrFun hh i
    unfold source
    rw [← h.spare_excess]
    apply mem_perp'.mpr
    intro M hM
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hM
    rw [add_mul,trace_add,mem_perp'.mp hh _ hA,mem_perp'.mp hz _ hB,zero_add]
  have hw := finrank_mono hl
  have hd := dim_map (LinearMap.mulRight F₃ X) (restricted b c s t L)
  rw [h.dimension] at hd
  rw [h.two_source] at hw
  unfold response
  omega

theorem inner_direct : hull b t ⊓ hull b sᶜ = ⊥ := by
  have he := finrank_sup_add_finrank_inf_eq (hull b t) (hull b sᶜ)
  rw [← Edge.hull_add,show t ∪ sᶜ = (s \ t)ᶜ by grind,← h.physical.2,
    cols_dim,h.physical.1] at he
  rw [← Submodule.finrank_eq_zero]
  have hw := width_le b sᶜ
  have hb := h.two_inner.1
  unfold width at hw hb
  have := ncard_parts s
  have := h.size
  have := h.length
  omega

theorem row_directions : 2 ≤ finrank F₃ (rightDirs (hull b t)) := by
  let Q := rightDirs (hull b t)
  let U := target c s t
  have hl : hull b t ≤ rectangle U Q := by
    refine le_inf ?_ (right_min.mp le_rfl)
    unfold U
    rw [h.physical.2]
    exact hull_mono _ (by grind)
  have he := finrank_mono hl
  rw [rect_dim h.physical.1] at he
  have hw : finrank F₃ (hull b t) = 2 := h.two_inner.1
  change 2 ≤ finrank F₃ Q
  by_contra! hsmall
  have hx : finrank F₃ Q = 1 := by
    refine le_antisymm (Nat.le_of_lt_succ hsmall) ?_
    have h' : 2 ≤ 2 * finrank F₃ Q := hw.ge.trans he
    omega
  have he' := Submodule.eq_of_le_of_finrank_le hl (by
    rw [rect_dim h.physical.1,hw]
    exact Nat.mul_le_mul_left 2 hx.le)
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [hx];decide)
  obtain ⟨Z,hz,hn⟩ := nonzero_of_dim (A := perp (hull c s)) (by rw [h.inner.1];decide)
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := cPart Z) (by
    rw [cPart_dim];exact rank_nonzero hn)
  have hs : seen c Z ⊆ sᶜ := (seen_active c hz).trans (perp_scope c s)
  have hd : dy p q ∈ hull b sᶜ := (h.formula.cycle.cycle.gives hs).left_space (dy_cols hp _)
  have hu : p ∈ U := by
    apply (dy_cols_iff hq0).mp
    unfold U
    rw [h.physical.2]
    exact hull_mono b (by grind) hd
  have hh : dy p q ∈ hull b t ⊓ hull b sᶜ := ⟨he'.ge (dy_rect hu hq),hd⟩
  rw [h.inner_direct,Submodule.mem_bot] at hh
  exact dy_ne hp0 hq0 hh

end Quarter

/-- In a two-space with at least two row directions all row spaces
obtained by fully sharing a rank-two test, or sharing a rank-one
matrix with a rank-one test, lie in a fixed plane. -/
theorem row_plane (ht : finrank F₃ T = 2) (hd : 2 ≤ finrank F₃ (rightDirs T)) :
    ∃ Q : Lines F₃, finrank F₃ Q ≤ 2 ∧ ∀ X : M F₃, X ≠ 0 → X.rank ≤ 2 →
      (X.rank = 2 → T ≤ byRows (rPart X)) →
      (∃ Y ∈ T, Y ≠ 0 ∧ Y ∈ byRows (rPart X)) → X ∈ byRows Q := by
  by_cases hh : finrank F₃ (rightDirs T) ≤ 2
  · refine ⟨_,hh,?_⟩
    rintro X hx hr hs ⟨Y,hy,hy',hxy⟩
    by_cases h : X.rank = 2
    · have he := Submodule.eq_of_le_of_finrank_le (right_min.mpr (hs h))
        (by rw [rPart_dim,h];exact hd)
      rw [he]
      exact rPart_le.mp le_rfl
    have := rank_nonzero hy'
    have he := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hxy)
      (by rw [rPart_dim,rPart_dim];omega)
    exact rPart_le.mp (he.ge.trans (rPart_le.mpr (right_min.mp le_rfl hy)))
  have he {X : M F₃} (hr : X.rank ≤ 2) (hs : X.rank = 2 → T ≤ byRows (rPart X))
      {Y : M F₃} (hy' : Y ≠ 0) (hxy : Y ∈ byRows (rPart X)) :
      Y.rank = 1 ∧ rPart Y = rPart X := by
    have hx : X.rank ≠ 2 := by
      intro hx
      have hh' := finrank_mono (right_min.mpr (hs hx))
      rw [rPart_dim,hx] at hh'
      exact hh hh'
    have := rank_nonzero hy'
    have hb := rank_le_rows hxy
    rw [rPart_dim] at hb
    exact ⟨by omega,Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hxy)
      (by rw [rPart_dim,rPart_dim];omega)⟩
  by_cases hn : ∃ Z ∈ T, Z.rank = 1
  · obtain ⟨Z,hz,hz'⟩ := hn
    refine ⟨rPart Z,by rw [rPart_dim,hz'];decide,?_⟩
    rintro X _ hr hs ⟨Y,hy,hy',hxy⟩
    obtain ⟨hry,hyx⟩ := he hr hs hy' hxy
    by_cases hp : Z ∈ F₃ ∙ Y
    · have hzY : Z ∈ byRows (rPart Y) :=
        (span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_rfl) hp
      have hZY := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hzY)
        (by rw [rPart_dim,rPart_dim,hry,hz'])
      rw [hZY,hyx]
      exact rPart_le.mp le_rfl
    have ha : Apart F₃ Y Z := ⟨hy',hp⟩
    have hle : T ≤ byRows (rPart Y ⊔ rPart Z) := by
      intro D hD
      obtain ⟨d,e,rfl⟩ := ha.expand ht hy hz hD
      exact add_mem (smul_mem _ _ (rPart_le.mp le_sup_left))
        (smul_mem _ _ (rPart_le.mp le_sup_right))
    have huh := (finrank_mono (right_min.mpr hle)).trans (dim_join _ _)
    rw [rPart_dim,rPart_dim,hry,hz'] at huh
    exact (hh huh).elim
  refine ⟨⊥,by simp,?_⟩
  rintro X _ hr hs ⟨Y,hy,hy',hxy⟩
  exact (hn ⟨_,hy,(he hr hs hy' hxy).1⟩).elim

namespace Quarter

variable (h : Quarter a b c P s L t)
include h

theorem exposed : 2 ≤ readWidth b (byRows (axis c s t)) (deck b s t L) := by
  let R := axis c s t
  let W := spare b s t L
  let D := deck b s t L
  let S := byRows R ⊓ perp (hull b D)
  by_contra! hsmall
  have hd : 2 ≤ finrank F₃ S := by
    have hh := read_sum b (byRows R) D
    rw [rows_dim,h.axis_line] at hh
    unfold S R D at *
    omega
  have ha : active b S ⊆ W := by
    rintro i ⟨Y,hy,hi⟩
    by_contra hn
    exact hi (mem_perp_hull.mp hy.2 i ⟨h.ruling (seen_active b hy.1 hi),hn⟩)
  have := h.formula.cycle.panel_pencil h.length h.axis_line inf_le_left hd ha
  have := h.spare_six
  unfold W at *
  omega

omit h in
theorem unblocked {m : ℕ} (hu : 2 ≤ readWidth b (byRows (axis c s t)) u) (hm : u.ncard ≤ 2 + m) :
    finrank F₃ ↥(byCols (target c s t) ⊓ hull b u) ≤ m := by
  let U := byCols (target c s t)
  have he := read_sum b (perp U) u
  have hd : finrank F₃ (perp U) + finrank F₃ U = 9 := (add_comm _ _).trans (perp_dim U)
  rw [show perp U = byRows (axis c s t) from perp_cols _] at he hd
  have hl : perp (U ⊔ hull b u) ≤ byRows (axis c s t) ⊓ perp (hull b u) := by
    rw [← show perp U = byRows (axis c s t) from perp_cols _]
    exact le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)
  have := perp_dim (U ⊔ hull b u)
  have := finrank_mono hl
  have := finrank_sup_add_finrank_inf_eq U (hull b u)
  have hw : finrank F₃ (hull b u) ≤ 2 + m := (width_le _ _).trans hm
  change finrank F₃ ↥(U ⊓ hull b u) ≤ m
  omega

theorem trim (hx : X ∈ byCols P) (hu : seen a X ∩ deck b s t L ⊆ u) :
    response (restricted b c s t L) X ≤ hull b t ⊔ (byCols (target c s t) ⊓ hull b u) := by
  rintro _ ⟨Z,hz,rfl⟩
  have ht := h.physical_response X (show Z * X ∈ response (restricted b c s t L) X from
    ⟨Z,hz,rfl⟩)
  have hc : Z * X ∈ hull b t ⊔ hull b u := by
    rw [← Edge.hull_add]
    refine hull_mono b ?_ (h.formula.cycle.cycle.inter_product
      (Set.Subset.refl (seen c Z)) (Set.Subset.refl (seen a X)))
    intro i hi
    by_cases hit : i ∈ t
    · exact Or.inl hit
    exact Or.inr (hu ⟨hi.2,⟨h.active_eq.le (seen_active a hx hi.2),hit⟩,
      fun hw => hi.1 (mem_perp_hull.mp hz i hw)⟩)
  obtain ⟨Y,hy,D,hd,he⟩ := mem_sup.mp hc
  refine mem_sup.mpr ⟨Y,hy,D,⟨?_,hd⟩,he⟩
  have hy' : Y ∈ byCols (target c s t) := h.physical.2.ge (hull_mono b (by grind) hy)
  rw [← he] at ht
  change D ∈ byCols (target c s t)
  simpa only [add_sub_cancel_left] using sub_mem ht hy'

theorem no_blank (hx : X ∈ byCols P) (hu : seen a X ∩ deck b s t L ⊆ u)
    (hu' : 2 ≤ readWidth b (byRows (axis c s t)) u) (hm : u.ncard ≤ 3) (hn : X ≠ 0) :
    (X.rank = 2 → hull b t ≤ byRows (rPart X)) ∧
    ∃ Y ∈ hull b t, Y ≠ 0 ∧ Y ∈ byRows (rPart X) := by
  let K := response (restricted b c s t L) X
  let E := byCols (target c s t) ⊓ hull b u
  have he : finrank F₃ E ≤ 1 := unblocked hu' hm
  have hh : K ⊔ hull b t ≤ hull b t ⊔ E := sup_le (h.trim hx hu) le_sup_left
  have hd := (finrank_mono hh).trans (dim_join _ _)
  have ht : finrank F₃ (hull b t) = 2 := h.two_inner.1
  refine ⟨?_,?_⟩
  · intro hx'
    have hw : 3 ≤ finrank F₃ K := h.result_three hx hx'
    have hle : K ⊔ hull b t = K :=
      (Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)).symm
    exact (sup_eq_left.mp hle).trans response_rows
  have hw : 2 ≤ finrank F₃ K := h.result_two hx hn
  have := finrank_sup_add_finrank_inf_eq K (hull b t)
  obtain ⟨Y,hY,hY'⟩ := nonzero_of_dim (A := K ⊓ hull b t) (by omega)
  exact ⟨Y,hY.2,hY',response_rows hY.1⟩

theorem injective (hx : X ∈ byCols P) (hu : seen a X ∩ deck b s t L ⊆ u)
    (hu' : 2 ≤ readWidth b (byRows (axis c s t)) u) (hm : u.ncard = 2) : X = 0 := by
  by_contra hn
  let K := response (restricted b c s t L) X
  have hh : K ≤ hull b t := by
    have H := h.trim hx hu
    have he := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero (unblocked (m := 0) hu' hm.le))
    rwa [he,sup_bot_eq] at H
  have he : K = hull b t :=
    Submodule.eq_of_le_of_finrank_le hh (h.two_inner.1.le.trans (h.result_two hx hn))
  have hr := right_min.mpr (he.ge.trans response_rows)
  have := h.row_directions.trans (finrank_mono hr)
  rw [rPart_dim] at this
  have hh' := (rank_le_cols hx).trans h.plane.le
  have hw : 3 ≤ finrank F₃ K := h.result_three hx (by omega)
  rw [he] at hw
  have ht : finrank F₃ (hull b t) = 2 := h.two_inner.1
  omega

theorem independent
    (hu' : 2 ≤ readWidth b (byRows (axis c s t)) u) (hm : u.ncard = 2) :
    readWidth a (byCols P) (deck b s t L \ u) = 6 := by
  have h0 : byCols P ⊓ perp (hull a (deck b s t L \ u)) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro X hx
    refine h.injective hx.1 ?_ hu' hm
    exact fun j hj => by_contra fun hn => hj.1 (mem_perp_hull.mp hx.2 _ ⟨hj.2,hn⟩)
  have he := read_sum a (byCols P) (deck b s t L \ u)
  rw [h0,finrank_bot,cols_dim,h.plane] at he
  omega

theorem impossible : False := by
  obtain ⟨i,hi,j,hj,hij,hij'⟩ := detect_pair h.exposed
  let G := deck b s t L
  let u := ({i,j} : Set I)
  let V := G \ u
  have hu : u ⊆ G := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
  have hm : u.ncard = 2 := Set.ncard_pair hij
  have hv : V.ncard = 6 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hu
    have he : G.ncard = 8 := h.deck_size
    unfold V
    omega
  have hw : readWidth a (byCols P) V = 6 := h.independent hij' hm
  obtain ⟨Q,hQ,hrow⟩ := row_plane h.two_inner.1 h.row_directions
  have hs : (byCols P).map (words a V) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,hv]
    exact hw
  have he : (rectangle P Q).map (words a V) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    rw [← Finset.univ_sum_single f]
    refine sum_mem fun k _ => ?_
    have ht : Pi.single k (f k) ∈ (byCols P).map (words a V) := hs.ge mem_top
    obtain ⟨X,hx,hX⟩ := ht
    refine ⟨X,⟨hx,?_⟩,hX⟩
    by_cases hn : X = 0
    · rw [hn];exact zero_mem _
    have hl : seen a X ∩ deck b s t L ⊆ insert k.val u := by
      intro l hl
      by_cases hlu : l ∈ u
      · exact Set.mem_insert_of_mem _ hlu
      by_contra he
      have hne : (⟨l,hl.2,hlu⟩ : V) ≠ k :=
        fun he' => he (Or.inl (congrArg Subtype.val he'))
      exact hl.1 ((congrFun hX ⟨l,hl.2,hlu⟩).trans (Pi.single_eq_of_ne hne _))
    have hr : 2 ≤ readWidth b (byRows (axis c s t)) (insert k.val u) :=
      hij'.trans (read_mono b _ (Set.subset_insert _ _))
    obtain ⟨h₁,h₂⟩ := h.no_blank hx hl hr
      ((Set.ncard_insert_le _ _).trans (by omega)) hn
    exact hrow X hn ((rank_le_cols hx).trans h.plane.le) h₁ h₂
  have hh := Submodule.finrank_map_le (words a V) (rectangle P Q)
  rw [he,finrank_top,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,hv,
    rect_dim h.plane] at hh
  omega

end Quarter

theorem Confined.impossible (h : Confined a b c P s L t) : False :=
  h.quarter.impossible

/-- No nonzero exterior relation can be confined to a single image line. -/
theorem Frame.unconfined (h : Frame a b c P s) :
    ∀ L : Lines F₃, finrank F₃ L = 1 → ∀ Z ∈ perp (byCols P), (s ∩ seen c Z).Nonempty →
      ¬ s ∩ seen c Z ⊆ face a P s L := by
  intro L hl Z hz hne ht
  obtain ⟨_,_,H,_⟩ := h.confined hz hne ⟨L,hl,fun _ hi => (ht hi).2⟩
  exact H.impossible

end

end Lemmata.MatmulRank23.Ternary.Side
