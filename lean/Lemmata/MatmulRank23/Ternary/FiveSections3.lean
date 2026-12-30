module

public import Lemmata.MatmulRank23.Ternary.FiveSections2

/-!
# Directions through a weight-five test (3 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

section

open TightRay FiveOuter

section

variable {R : Family F₃}

/-- The properties of a ruling pencil on ten labels needed in both orientations. -/
structure FyTen (a b c : I → M F₃) (s : Set I) (S R : Family F₃) : Prop where
  dim : finrank F₃ S = 2
  common : finrank F₃ R = 3
  scope : active a S = s
  ten : s.ncard = 10
  six : width c s = 6
  price : ∀ X ∈ S, X ≠ 0 →
    R ≤ hull c (seen a X) ∧ (wt a X = 5 ∨ wt a X = 7 ∨ 9 ≤ wt a X)
  five : ∀ X ∈ S, wt a X = 5 → width c (seen a X) = 4 ∧ FiveSwap.Distinct c (seen a X)
  project : ∀ i ∈ s, ∀ Z ∈ perp R, ∀ j ∈ cell a S i ∩ seen c Z,
    3 ≤ (cell a S i ∩ seen c Z).ncard ∧
    width b (cell a S i ∩ seen c Z) < (cell a S i ∩ seen c Z).ncard ∧
    ∀ Y, (cell a S i ∩ seen c Z ∩ seen b Y).ncard ≠ 1
  fresh : ∀ X ∈ S, wt a X = 5 → ∀ i ∉ seen a X, c i ∉ hull c (seen a X)

namespace FyTen

omit [Fintype I] in
theorem flip (h : FyTen (flipList a) (flipList b) (flipList c) s (turn S) (turn R)) :
    FyTen a b c s S R := by
  refine ⟨by rw [← turn_dim];exact h.dim,by rw [← turn_dim];exact h.common,
    (flip_active a S).symm.trans h.scope,h.ten,(flip_width _ _).symm.trans h.six,
    ?_,?_,?_,?_⟩
  · intro X hx hx'
    have hh := h.price Xᵀ (turn_mem.mpr (by rwa [transpose_transpose]))
      (fun he => hx' (transpose_eq_zero.mp he))
    rw [seen_transpose,turn_hull,wt_transpose] at hh
    exact ⟨by
      have := flip_subset hh.1
      rwa [turn_twice,turn_twice] at this,hh.2⟩
  · intro X hx hx'
    have hh := h.five Xᵀ (turn_mem.mpr (by rwa [transpose_transpose]))
      (by rwa [wt_transpose])
    rw [seen_transpose,flip_width] at hh
    refine ⟨hh.1,fun i hi j hj hij => ?_⟩
    have hu := hh.2 hi hj hij
    refine ⟨fun hn => hu.1 (by unfold flipList;rw [hn,transpose_zero]),fun hn => hu.2 ?_⟩
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
    exact mem_span_singleton.mpr ⟨d,by unfold flipList;rw [← hd,transpose_smul]⟩
  · intro i hi Z hz j hj
    have hh := h.project i hi Zᵀ
      (by rw [← turn_perp,turn_mem,transpose_transpose];exact hz) j
      (by rwa [turn_cell,seen_transpose])
    rw [turn_cell,seen_transpose,flip_width] at hh
    exact ⟨hh.1,hh.2.1,fun Y => by simpa only [seen_transpose] using hh.2.2 Yᵀ⟩
  intro X hx hx' i hi hn
  have hh := h.fresh Xᵀ (turn_mem.mpr (by rwa [transpose_transpose]))
    (by rwa [wt_transpose]) i (by rwa [seen_transpose])
  rw [seen_transpose,turn_hull,turn_mem] at hh
  exact hh (by simpa only [flipList,transpose_transpose] using hn)

theorem several (h : Formula a b c) (hx : X * Y = 0)
    (ht : seen a X ∩ seen b Y = t) (hd : FiveSwap.Distinct c t)
    (hi : i ∈ t) (hn : Fintype.card I ≤ 22) :
    3 ≤ t.ncard ∧ width c t < t.ncard ∧ ∀ Z, (t ∩ seen c Z).ncard ≠ 1 := by
  have he := h.inter_relation ht.le (ht.ge hi) hx
  refine ⟨?_,he,?_⟩
  · have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hi))
    rw [← width,finrank_span_singleton (h.cycle.cycle.live22 hn _)] at hh
    obtain ⟨j,hj,k,hk,hjk⟩ := Set.one_lt_ncard_iff_nontrivial.mp (hh.trans_lt he)
    have hu := finrank_mono (show F₃ ∙ (c j) ⊔ F₃ ∙ (c k) ≤ hull c t from
      sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj))
        ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hk)))
    rw [← width,(hd hj hk hjk).dim] at hu;omega
  intro Z hz
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp hz
  obtain ⟨⟨ha,hb⟩,hc⟩ := (show j ∈ (seen a X ∩ seen b Y) ∩ seen c Z by rw [ht,hj];exact rfl)
  have hh := h X Y Z
  rw [hx,zero_mul,trace_zero,Finset.sum_eq_single j] at hh
  · exact mul_ne_zero (mul_ne_zero ha hb) hc hh.symm
  · intro l _ hlj
    by_contra hv
    have hu := not_or.mp (mt mul_eq_zero.mpr hv)
    exact hlj (hj.le ⟨ht.le (not_or.mp (mt mul_eq_zero.mpr hu.1)),hu.2⟩)
  simp

theorem private_at (h : Formula a b c) (hl : S ≤ byCols P)
    (hs : active a S = s) (he : width b s + readWidth c (perp (byCols P)) s = s.ncard)
    (hi : i ∈ s) (hz : Z ∈ perp (byCols P)) :
    ∃ Z' ∈ perp (byCols P), s ∩ seen c Z' = cell a S i ∩ seen c Z := by
  obtain ⟨X,hx,hxi⟩ := hs.ge hi
  let G := cell a S i
  have ht : active a (cut a S i) = s \ G := by
    have hu := active_mono a (cut_le (a := a) (S := S) (i := i))
    rw [← hs];unfold G cell;rw [Set.sdiff_sdiff_cancel_left hu]
  have hg : G ⊆ s := cell_sub_active.trans hs.le
  have hh := (h.split_count (cols_sends hl) hs ht cut_le he hx
    (by rw [Set.sdiff_sdiff_cancel_left hg];exact cell_seen hx hxi)).2.2.2
  rw [Set.sdiff_sdiff_cancel_left hg] at hh
  have hd := read_drop c (perp (byCols P)) s (s \ G)
  rw [Set.sdiff_sdiff_cancel_left hg] at hd
  have hu : (perp (byCols P) ⊓ perp (hull c (s \ G)) : Family F₃).map (words c G) =
      (perp (byCols P)).map (words c G) :=
    Submodule.eq_of_le_of_finrank_le (map_mono inf_le_left) (by unfold readWidth at *;omega)
  obtain ⟨Z',hz',hv⟩ := hu.ge (show words c G Z ∈ (perp (byCols P)).map (words c G) from ⟨Z,hz,rfl⟩)
  refine ⟨Z',hz'.1,Set.Subset.antisymm ?_ ?_⟩
  · intro j hj
    have hjg : j ∈ G := by_contra fun hn => hj.2 (mem_perp_hull.mp hz'.2 _ ⟨hj.1,hn⟩)
    exact ⟨hjg,fun hn => hj.2 ((congrFun hv ⟨j,hjg⟩).trans hn)⟩
  exact fun j hj => ⟨hg hj.1,fun hn => hj.2 ((congrFun hv ⟨j,hj.1⟩).symm.trans hn)⟩

theorem from_cols (H : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (hs : active a S = s) (ht : s.ncard = 10) :
    FyTen a b c s S (byCols P) := by
  obtain ⟨hc,hb⟩ := (H.pencil hf hp hl hd.ge hs).2.1 ht
  have common (X) (hx : X ∈ S) (hx' : X ≠ 0) : byCols P ≤ hull c (seen a X) := by
    have hu := pure_cols hp hl X hx hx'
    rw [← Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx))
      ((cPart_dim _).trans (hu.trans hp.symm))]
    exact (hf.gives (Set.Subset.refl _)).left_space
  have five (X) (hx : X ∈ S) (hw : wt a X = 5) : X ≠ 0 ∧ X.rank = 1 := by
    have hx' : X ≠ 0 := by
      intro hh
      have he := hf.weight X
      have hz : seen a X = ∅ := by simp [seen,hh]
      rw [wt,hz,Set.ncard_empty] at hw;omega
    exact ⟨hx',pure_cols hp hl X hx hx'⟩
  have hm : LeastSupport a S := by
    intro A B C h
    rw [hs,ht];exact (H.pencil h hp hl hd.ge rfl).1
  refine ⟨hd,by rw [cols_dim,hp],hs,ht,hc,?_,?_,?_,?_⟩
  · intro X hx hx'
    have := H.dyad hf hn (pure_cols hp hl X hx hx')
    have := (hu.any_five hf hx').1
    exact ⟨common X hx hx',by omega⟩
  · intro X hx hw
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
      (show (seen a X).ncard ≠ 0 by unfold wt at hw;omega)
    have hh : LeastSupport a (F₃ ∙ X) := by
      intro A B C h
      rw [active_ray,active_ray]
      exact hw.le.trans ((hu.any_five h (five X hx hw).1).1)
    exact ⟨(hf.five_width hn (five X hx hw).2 hw).2,
      FiveSwap.third hh hf (fun _ hj => cell_ray hi hj)⟩
  · intro i hi Z hz j hj
    obtain ⟨X,hx,hxi⟩ := hs.ge hi
    have he : width b s + readWidth c (perp (byCols P)) s = s.ncard := by
      have hh := exteriorTests_dim (K := F₃)
        ((common X hx (fun hn => hxi (by rw [hn,mul_zero,trace_zero]))).trans
          (hull_mono c ((seen_active a hx).trans hs.le)))
      change readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s at hh
      omega
    obtain ⟨Z',hz',hh⟩ := private_at hf hl hs he hi hz
    have hv : seen c Z' ∩ seen a X = cell a S i ∩ seen c Z := by
      have := cell_seen hx hxi;have := (seen_active a hx).trans hs.le;grind
    exact several hf.cycle.cycle (perp_cols_mul hz' (hl hx)) hv
      (FiveSwap.second hm hf Set.inter_subset_left) hj hn
  intro X hx hw i hi hci
  have he : hull c (insert i (seen a X)) ≤ hull c (seen a X) := hull_le.mpr
    (fun j hj => hj.elim (fun h => h ▸ hci) (fun h => mem_hull _ h))
  have hh := H.third hf.cycle.cycle hn hp
    ((common X hx (five X hx hw).1).trans (hull_mono _ (Set.subset_insert i _)))
  have ht := hh.1 (by rw [Set.ncard_insert_of_notMem hi,← wt,hw])
  have := ht.trans ((finrank_mono he).trans (hf.five_width hn (five X hx hw).2 hw).2.le)
  omega

theorem from_rows (H : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hl : T ≤ byRows P)
    (hd : finrank F₃ T = 2) (hs : active b T = s) (ht : s.ncard = 10) :
    FyTen b a c s T (byRows P) := by
  apply flip
  rw [turn_rows]
  exact from_cols H hu hf.cycle.flip hn hp (flip_subset hl) (by rwa [turn_dim])
    (by rwa [flip_active]) ht

omit [Fintype I] in
theorem part (h : FyTen a b c s S R) (i : I) : cell a S i ⊆ s :=
  cell_sub_active.trans h.scope.le

omit [Fintype I] in
theorem owns (h : FyTen a b c s S R) (hi : i ∈ s) : i ∈ cell a S i :=
  in_cell (h.scope.ge hi)

omit [Fintype I] in
theorem blank (h : FyTen a b c s S R) (hi : i ∈ s)
    (hx : X ∈ S) (hx0 : X ≠ 0) (hxi : i ∉ seen a X) :
    seen a X = s \ cell a S i := by
  have hh : F₃ ∙ X = cut a S i := by
    refine Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr ⟨hx,not_not.mp hxi⟩) ?_
    have := dim_cut a S (h.scope.ge hi);have := h.dim
    rw [finrank_span_singleton hx0];unfold cut;omega
  have hu := active_mono a (cut_le (a := a) (S := S) (i := i))
  rw [← active_ray,hh,← h.scope,cell,Set.sdiff_sdiff_cancel_left hu]

omit [Fintype I] in
theorem excludes (h : FyTen a b c s S R) (hi : i ∈ s) :
    ∃ X ∈ S, X ≠ 0 ∧ seen a X = s \ cell a S i := by
  have := dim_cut a S (h.scope.ge hi);have := h.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := cut a S i) (by unfold cut;omega)
  exact ⟨X,hx.1,hx0,h.blank hi hx.1 hx0 (not_not.mpr hx.2)⟩

omit [Fintype I] in
theorem true_part (h : FyTen a b c s S R) : R ≤ hull c s := by
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S) (by rw [h.dim];decide)
  exact (h.price X hx hx0).1.trans (hull_mono c ((seen_active a hx).trans h.scope.le))

theorem sizes (h : FyTen a b c s S R) (hi : i ∈ s) :
    (cell a S i).ncard = 1 ∨ (cell a S i).ncard = 3 ∨ (cell a S i).ncard = 5 := by
  obtain ⟨X,hx,hx0,he⟩ := h.excludes hi
  have hh := (h.price X hx hx0).2
  have := (Set.ncard_pos (s := cell a S i)).mpr ⟨i,h.owns hi⟩
  have := Set.ncard_sdiff_add_ncard_of_subset (h.part i)
  unfold wt at hh;rw [he] at hh
  have := h.ten;omega

theorem size_five (h : FyTen a b c s S R) (hi : i ∈ s) (hg : (cell a S i).ncard = 5) :
    width c (s \ cell a S i) = 4 := by
  obtain ⟨X,hx,_,he⟩ := h.excludes hi
  rw [← he]
  exact (h.five X hx (by rw [wt,he,Set.ncard_sdiff (h.part i),h.ten,hg])).1

theorem no_double (h : FyTen a b c s S R) (hi : i ∈ s) (hj : j ∈ s)
    (hd : j ∉ cell a S i) (hg : (cell a S i).ncard = 5) :
    (cell a S j).ncard ≤ 3 := by
  by_contra! hsmall
  have hj' : (cell a S j).ncard = 5 := by have := h.sizes hj;omega
  have hh : (s \ cell a S i) ∪ (s \ cell a S j) = s := by
    have := Set.disjoint_left.mp (distinct_cells hd);grind
  have he := finrank_sup_add_finrank_inf_eq (hull c (s \ cell a S i)) (hull c (s \ cell a S j))
  rw [← hull_union_eq,hh,← width,h.six,← width,h.size_five hi hg,← width,h.size_five hj hj'] at he
  have aux {i : I} (hi : i ∈ s) : R ≤ hull c (s \ cell a S i) := by
    obtain ⟨X,hx,hx0,he⟩ := h.excludes hi
    rw [← he];exact (h.price X hx hx0).1
  have := finrank_mono (le_inf (aux hi) (aux hj));have := h.common;omega

theorem singleton (h : FyTen a b c s S R) (hi : i ∈ s) (hm : (cell a S i).ncard ≤ 2) :
    c i ∈ R := by
  by_contra hn
  obtain ⟨Z,hz,hi'⟩ := separator hn
  have := (h.project i hi Z hz i ⟨h.owns hi,hi'⟩).1
  have := Set.ncard_inter_le_ncard_left (cell a S i) (seen c Z);omega

end FyTen

/-- Two opposed pencils with the same ten positions and common slot. -/
structure FyJoint (a b c : I → M F₃) (s : Set I) (S T : Family F₃) (P Q : Lines F₃) : Prop where
  caps : AtCaps I
  min : Uniform I 5
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  left_line : finrank F₃ P = 1
  right_line : finrank F₃ Q = 1
  left : FyTen a b c s S (byCols P)
  right : FyTen b a c s T (byRows Q)
  least : LeastSupport a S

namespace FyJoint

theorem short (h : FyJoint a b c s S T P Q) :
    finrank F₃ (byCols P ⊓ byRows Q : Family F₃) ≤ 1 := by
  obtain ⟨p,hp,hP⟩ := line_shape h.left_line
  obtain ⟨q,hq,hQ⟩ := line_shape h.right_line
  rw [hP,hQ]
  have hu : byCols (F₃ ∙ p) ⊓ byRows (F₃ ∙ q) ≤ F₃ ∙ (dy p q) :=
    fun _ hi => FyOrient.both_rays hq hi.2 hi.1
  exact (finrank_mono hu).trans (finrank_span_singleton (dy_ne hp hq)).le

theorem cross (h : FyJoint a b c s S T P Q) :
    5 ≤ finrank F₃ (byCols P ⊔ byRows Q : Family F₃) := by
  have hh := finrank_sup_add_finrank_inf_eq (byCols P) (byRows Q)
  have := h.short;have := h.left.common;have := h.right.common;omega

theorem signal (h : FyJoint a b c s S T P Q) :
    ∃ Z ∈ perp (byCols P), Z ∈ perp (byRows Q) ∧ 4 ≤ (s ∩ seen c Z).ncard := by
  let U := rectangle (normal Q) (normal P)
  have hu := plane_normal h.left_line
  have hv := plane_normal h.right_line
  have hs : 4 ≤ (s ∩ active c U).ncard := by
    have hh := h.caps.square16 h.min h.formula.cycle.cycle h.length hv hu rfl
    have ht := Set.ncard_mono (show active c U ⊆ sᶜ ∪ s ∩ active c U by grind)
    have := Set.ncard_union_le sᶜ (s ∩ active c U)
    have := h.left.ten;have := h.length;have := ncard_parts s;unfold U at *;omega
  have hl : perp (hull c s) ≤ U :=
    le_inf (perp_hull_le_cols h.right.true_part) (perp_hull_le_rows h.left.true_part)
  have he : readWidth c U s ≤ 1 := by
    have hh := read_sum c U s
    rw [inf_eq_right.mpr hl] at hh
    have := dim_perp_hull c s;have := h.left.six
    have hd : finrank F₃ U = 4 := by unfold U;rw [rect_dim hv,hu]
    omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (s ∩ active c U).ncard ≠ 0 by omega)
  obtain ⟨Z,hz,hi'⟩ := hi.2
  exact ⟨Z,by rw [perp_cols];exact hz.2,by rw [perp_rows];exact hz.1,
    hs.trans (Set.ncard_mono (Set.subset_inter Set.inter_subset_left
      (all_if_one Set.inter_subset_right ((read_mono _ _ Set.inter_subset_left).trans he) hi hz hi')))⟩

end FyJoint

end

/-- A five in the left pencil and a test of the common slot off both rulings. -/
structure FyStripe (a b c : I → M F₃) (s : Set I) (S T : Family F₃) (P Q : Lines F₃)
    (X Z : M F₃) (t G : Set I) : Prop extends FyJoint a b c s S T P Q where
  mem : X ∈ S
  weight : wt a X = 5
  chosen : seen a X = t
  rest : s \ t = G
  off_left : Z ∈ perp (byCols P)
  off_right : Z ∈ perp (byRows Q)
  count : 4 ≤ (s ∩ seen c Z).ncard

namespace FyStripe

theorem nz (h : FyStripe a b c s S T P Q X Z t G) : X ≠ 0 := by
  intro hn
  have hh := h.weight
  simp [wt,seen,hn] at hh

theorem five (h : FyStripe a b c s S T P Q X Z t G) : t.ncard = 5 := h.chosen ▸ h.weight

theorem inside (h : FyStripe a b c s S T P Q X Z t G) : t ⊆ s :=
  h.chosen.ge.trans ((seen_active a h.mem).trans h.left.scope.le)

theorem part (h : FyStripe a b c s S T P Q X Z t G) : G ⊆ s := h.rest.ge.trans Set.sdiff_subset

theorem size (h : FyStripe a b c s S T P Q X Z t G) : G.ncard = 5 := by
  rw [← h.rest,Set.ncard_sdiff h.inside,h.left.ten,h.five]

theorem whole (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ G) :
    cell a S i = G := by
  have hh := h.left.blank (h.part hi) h.mem h.nz (fun hn => (h.rest.ge hi).2 (h.chosen.le hn))
  rw [← h.rest,← h.chosen,hh,Set.sdiff_sdiff_cancel_left (h.left.part i)]

theorem excludes_one (h : FyStripe a b c s S T P Q X Z t G)
    (Y : M F₃) : (G ∩ seen b Y).ncard ≠ 1 := by
  intro hn
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp hn
  have hg : i ∈ G ∩ seen b Y := hi.ge rfl
  have hc : c i ∉ byCols P := by
    intro ht
    have hu := h.rest.ge hg.1
    exact h.left.fresh X h.mem h.weight _ (fun hh => hu.2 (h.chosen.le hh))
      ((h.left.price _ h.mem h.nz).1 ht)
  obtain ⟨A,hA,ha⟩ := separator hc
  have hh := h.left.project i (h.part hg.1) A hA i ⟨h.left.owns (h.part hg.1),ha⟩
  rw [h.whole hg.1] at hh
  exact hh.2.2 Y (Set.ncard_eq_one.mpr ⟨i,Set.Subset.antisymm
    (fun _ hj => hi.le ⟨hj.1.1,hj.2⟩) (Set.singleton_subset_iff.mpr ⟨⟨hg.1,ha⟩,hg.2⟩)⟩)

theorem at_most_three (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ s) :
    (G ∩ cell b T i).ncard ≤ 3 := by
  obtain ⟨Y,hy,hy',he⟩ := h.right.excludes hi
  have hh : G ∩ seen b Y = G \ (G ∩ cell b T i) := by
    rw [he];have := h.part;grind
  have hn : (G ∩ seen b Y).Nonempty := by
    by_contra hv
    have hs : seen b Y ⊆ t := fun j hj => by_contra fun hn => hv ⟨j,h.rest.le ⟨(he.le hj).1,hn⟩,hj⟩
    have hl := (h.left.price X h.mem h.nz).1
    have ht := (h.right.price Y hy hy').1
    have hu := h.cross.trans (finrank_mono (sup_le hl
      (ht.trans (hull_mono c (hs.trans h.chosen.ge)))))
    have := (h.left.five X h.mem h.weight).1;unfold width at *;omega
  have hu := Set.ncard_sdiff_add_ncard_of_subset (show G ∩ cell b T i ⊆ G from Set.inter_subset_left)
  rw [← hh,h.size] at hu
  have := h.excludes_one Y;have := (Set.ncard_pos).mpr hn;omega

theorem paint (h : FyStripe a b c s S T P Q X Z t G) :
    (t ∩ seen c Z).Nonempty := by
  by_contra hn
  have he : s ∩ seen c Z ⊆ G :=
    fun i hi => h.rest.le ⟨hi.1,fun ht => hn ⟨i,ht,hi.2⟩⟩
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (s ∩ seen c Z).ncard ≠ 0 by have := h.count;omega)
  have hc : s ∩ seen c Z ⊆ cell b T i := by
    intro j hj
    by_contra hv
    have hu := Set.ncard_union_eq (show Disjoint (cell b T i ∩ seen c Z) (cell b T j ∩ seen c Z) from
      Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp (distinct_cells hv) x.1 y.1)
    have hh := Set.ncard_mono (show (cell b T i ∩ seen c Z) ∪ (cell b T j ∩ seen c Z) ⊆ G from
      Set.union_subset (fun _ x => he ⟨h.right.part i x.1,x.2⟩)
        (fun _ x => he ⟨h.right.part j x.1,x.2⟩))
    have := (h.right.project _ hi.1 _ h.off_right _ ⟨h.right.owns hi.1,hi.2⟩).1
    have := (h.right.project _ hj.1 _ h.off_right _ ⟨h.right.owns hj.1,hj.2⟩).1
    have := h.size;omega
  have := h.count.trans ((Set.ncard_mono (Set.subset_inter he hc)).trans (h.at_most_three hi.1))
  omega

theorem small (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ t) :
    cell a S i ⊆ t ∧ (cell a S i).ncard ≤ 3 := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by rw [h.size];decide)
  exact ⟨(cell_seen h.mem (h.chosen.ge hi)).trans h.chosen.le,
    h.left.no_double (h.part hj) (h.inside hi)
      (by rw [h.whole hj];exact fun hn => (h.rest.ge hn).2 hi) (by rw [h.whole hj,h.size])⟩

theorem marked (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ t ∩ seen c Z) :
    cell a S i = t ∩ seen c Z ∧ (t ∩ seen c Z).ncard = 3 ∧
    ∀ Y, (t ∩ seen c Z ∩ seen b Y).ncard ≠ 1 := by
  have aux {i : I} (hi : i ∈ t ∩ seen c Z) :
      cell a S i = cell a S i ∩ seen c Z ∧ (cell a S i).ncard = 3 := by
    have hh := (h.left.project _ (h.inside hi.1) _ h.off_left _
      ⟨h.left.owns (h.inside hi.1),hi.2⟩).1
    have := (h.small hi.1).2
    have := Set.ncard_inter_le_ncard_left (cell a S i) (seen c Z)
    exact ⟨(Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega)).symm,by omega⟩
  obtain ⟨he,h3⟩ := aux hi
  have hh : cell a S i = t ∩ seen c Z := by
    refine Set.Subset.antisymm (Set.subset_inter (h.small hi.1).1
      (he.le.trans Set.inter_subset_right)) (fun j hj => by_contra fun hn => ?_)
    have hv := Set.ncard_union_eq (distinct_cells hn)
    have := Set.ncard_mono (Set.union_subset (h.small hi.1).1 (h.small hj.1).1)
    have := (aux hj).2;have := h.five;omega
  rw [← hh]
  exact ⟨rfl,h3,fun Y => by
    have := (h.left.project _ (h.inside hi.1) _ h.off_left _
      ⟨h.left.owns (h.inside hi.1),hi.2⟩).2.2 Y
    rwa [← he] at this⟩

theorem few_painted (h : FyStripe a b c s S T P Q X Z t G) :
    (s ∩ seen c Z).ncard ≤ 8 := by
  have he : s ∩ seen c Z ⊆ G ∪ (t ∩ seen c Z) := by have := h.rest;grind
  have := Set.ncard_mono he;have := Set.ncard_union_le G (t ∩ seen c Z)
  obtain ⟨i,hi⟩ := h.paint
  have := (h.marked hi).2.1;have := h.size;omega

theorem single_group (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ t ∩ seen c Z) :
    t ∩ seen c Z ⊆ cell b T i := by
  intro j hj
  by_contra hn
  let E := t ∩ seen c Z
  let W := s ∩ seen c Z
  let D := fun i => cell b T i ∩ seen c Z
  have he : E ⊆ W := fun _ hx => ⟨h.inside hx.1,hx.2⟩
  have sub (i : I) : D i ⊆ W := fun _ hx => ⟨h.right.part i hx.1,hx.2⟩
  have big (i : I) (hi : i ∈ W) : 3 ≤ (D i).ncard :=
    (h.right.project _ hi.1 _ h.off_right _ ⟨h.right.owns hi.1,hi.2⟩).1
  have dis {i j : I} (hn : j ∉ cell b T i) : Disjoint (D i) (D j) :=
    Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp (distinct_cells hn) x.1 y.1
  have ht : E ⊆ D i ∪ D j := by
    intro k hk
    by_contra hn'
    have hki : k ∉ cell b T i := fun hv => hn' (Or.inl ⟨hv,hk.2⟩)
    have hkj : k ∉ cell b T j := fun hv => hn' (Or.inr ⟨hv,hk.2⟩)
    have hkj' : Disjoint (D i ∪ D j) (D k) := Set.disjoint_union_left.mpr ⟨dis hki,dis hkj⟩
    have := Set.ncard_mono (Set.union_subset (Set.union_subset (sub i) (sub j)) (sub k))
    have := Set.ncard_union_eq hkj';have := Set.ncard_union_eq (dis hn)
    have := big i (he hi);have := big j (he hj);have := big k (he hk)
    have hu : W.ncard ≤ 8 := h.few_painted
    omega
  have hs : E ∩ D j = E \ D i := by
    have := Set.disjoint_left.mp (dis hn);grind
  have hh {l : I} (hl : l ∈ E) : (E \ D l).ncard ≠ 1 := by
    obtain ⟨Y,_,_,hy⟩ := h.right.excludes (h.inside hl.1)
    have hu := (h.marked hl).2.2 Y
    rw [hy,show t ∩ seen c Z ∩ (s \ cell b T l) = E \ D l by
      have := h.inside;unfold D E;grind] at hu
    exact hu
  have hsub : E ∩ D j ⊆ E := Set.inter_subset_left
  have hpos : 0 < (E \ D i).ncard :=
    (Set.ncard_pos).mpr ⟨j,hj,fun hv => hn hv.1⟩
  have hpos' : 0 < (E \ D j).ncard :=
    (Set.ncard_pos).mpr ⟨i,hi,fun hv =>
      Set.disjoint_left.mp (dis hn) (show i ∈ D i from ⟨h.right.owns (h.inside hi.1),hi.2⟩) hv⟩
  have hh' := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [show E \ (E ∩ D j) = E \ D j by grind,hs] at hh'
  have := hh hi;have := hh hj;have he : E.ncard = 3 := (h.marked hi).2.1
  omega

theorem five_group (h : FyStripe a b c s S T P Q X Z t G) (hi : i ∈ t ∩ seen c Z) :
    (cell b T i).ncard = 5 ∧ cell b T i ⊆ seen c Z := by
  let E := t ∩ seen c Z
  let H := cell b T i ∩ seen c Z
  have hh : E ⊆ H := Set.subset_inter (h.single_group hi) Set.inter_subset_right
  have hsi := h.inside hi.1
  obtain ⟨he,h3,_⟩ := h.marked hi
  have hp := h.right.project _ hsi _ h.off_right _ ⟨h.right.owns hsi,hi.2⟩
  have hp' : width a H < H.ncard := hp.2.1
  have ha : width a E = 3 := by
    have hu := (h.left.project _ hsi _ h.off_left _ ⟨h.left.owns hsi,hi.2⟩).2.1
    rw [he,Set.inter_assoc,Set.inter_self] at hu
    exact FiveSwap.three h.least h.formula he.ge h3
      (by have := FiveSwap.width_three h.least h.formula he.ge h3.ge;unfold E at *;omega)
  have he3 : E.ncard = 3 := h3
  have hm := width_mono a hh
  have hr : (H \ E).ncard ≠ 1 := by
    obtain ⟨U,_,_,hu⟩ := h.left.excludes hsi
    have hh := hp.2.2 U
    rw [hu,he,show cell b T i ∩ seen c Z ∩ (s \ (t ∩ seen c Z)) = H \ E by
      have := h.right.part i;unfold H E;grind] at hh
    exact hh
  have ht := Set.ncard_sdiff_add_ncard_of_subset hh
  have hu := h.right.sizes hsi
  have hb : H.ncard ≤ (cell b T i).ncard := Set.ncard_inter_le_ncard_left _ _
  have hx : cell b T i = H := (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (show (cell b T i).ncard ≤ H.ncard by omega)).symm
  exact ⟨by omega,hx.le.trans Set.inter_subset_right⟩

theorem eight (h : FyStripe a b c s S T P Q X Z t G) : (s ∩ seen c Z).ncard = 8 := by
  obtain ⟨i,hi⟩ := h.paint
  obtain ⟨hn,hs⟩ := h.five_group hi
  have ht : (G ∩ cell b T i).ncard = 2 := by
    have hu : cell b T i \ (t ∩ seen c Z) = G ∩ cell b T i := by
      have := h.rest;have := h.right.part i;grind
    rw [← hu,Set.ncard_sdiff (h.single_group hi),hn,(h.marked hi).2.1]
  have hv : 3 ≤ (G ∩ seen c Z).ncard := by
    obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero
      (show (G ∩ cell b T i).ncard ≠ 0 by omega)
    have hu := (h.left.project _ (h.part hj.1) _ h.off_left _
      ⟨h.left.owns (h.part hj.1),hs hj.2⟩).1
    rwa [h.whole hj.1] at hu
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp
    (show ¬ G ∩ seen c Z ⊆ G ∩ cell b T i from fun hn => by
      have := Set.ncard_mono hn;omega)
  have hji : j ∉ cell b T i := fun hh => hj' ⟨hj.1,hh⟩
  have he := (h.right.project _ (h.part hj.1) _ h.off_right _
    ⟨h.right.owns (h.part hj.1),hj.2⟩).1
  have hd : Disjoint (cell b T i) (cell b T j ∩ seen c Z) :=
    Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp (distinct_cells hji) x y.1
  have hu := Set.ncard_union_eq hd
  have := Set.ncard_mono (show (cell b T i) ∪ (cell b T j ∩ seen c Z) ⊆ s ∩ seen c Z from
    Set.union_subset (Set.subset_inter (h.right.part _) hs)
      (fun _ x => ⟨h.right.part _ x.1,x.2⟩))
  have := h.few_painted;omega

theorem unused (h : FyStripe a b c s S T P Q X Z t G) (hj : j ∈ t \ seen c Z) :
    c j ∈ (byCols P ⊓ byRows Q : Family F₃) := by
  obtain ⟨i,hi⟩ := h.paint
  obtain ⟨he,h3,_⟩ := h.marked hi
  constructor
  · have hh := Set.ncard_union_eq (distinct_cells
      (show j ∉ cell a S i from fun hn => hj.2 (he.le hn).2))
    have := Set.ncard_mono (Set.union_subset (h.small hi.1).1 (h.small hj.1).1)
    rw [he] at hh this
    exact h.left.singleton (h.inside hj.1) (by have := h.five;omega)
  obtain ⟨hf,hs⟩ := h.five_group hi
  have hh := h.right.no_double (h.inside hi.1) (h.inside hj.1) (fun hn => hj.2 (hs hn)) hf
  have hu : cell b T j ⊆ s \ (s ∩ seen c Z) := by
    intro k hk
    refine ⟨h.right.part _ hk,fun hv => ?_⟩
    have := (h.right.project _ (h.inside hj.1) _ h.off_right _ ⟨hk,hv.2⟩).1
    have hx : cell b T j ∩ seen c Z = cell b T j :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega)
    exact hj.2 (hx.ge (h.right.owns (h.inside hj.1))).2
  have := Set.ncard_mono hu
  rw [Set.ncard_sdiff Set.inter_subset_left,h.left.ten,h.eight] at this
  exact h.right.singleton (h.inside hj.1) this

theorem impossible (h : FyStripe a b c s S T P Q X Z t G) : False := by
  obtain ⟨i,hi⟩ := h.paint
  have hh : (t \ seen c Z).ncard = 2 := by
    rw [show t \ seen c Z = t \ (t ∩ seen c Z) by grind,
      Set.ncard_sdiff Set.inter_subset_left,h.five,(h.marked hi).2.1]
  obtain ⟨j,hj,k,hk,hjk⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (t \ seen c Z).ncard by omega)
  have he := (h.left.five X h.mem h.weight).2 (h.chosen.ge hj.1) (h.chosen.ge hk.1) hjk
  have hu := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.unused hj))
    ((span_singleton_le_iff_mem _ _).mpr (h.unused hk)))
  rw [he.dim] at hu
  have := h.short;omega

end FyStripe

/-- Opposed ruling pencils on the same ten positions preclude a five. -/
theorem AtCaps.no_shared_five (H : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1)
    (hl : S ≤ byCols P) (hr : T ≤ byRows Q)
    (hd : finrank F₃ S = 2) (hd' : finrank F₃ T = 2)
    (hs : active a S = s) (ht : active b T = s) (h10 : s.ncard = 10)
    (hx : X ∈ S) (hx' : wt a X = 5) : False := by
  have hh : FyJoint a b c s S T P Q :=
    ⟨H,hu,hf,hn,hp,hq,FyTen.from_cols H hu hf hn hp hl hd hs h10,
      FyTen.from_rows H hu hf hn hq hr hd' ht h10,
      fun _ _ _ h => by rw [hs,h10];exact (H.pencil h hp hl hd.ge rfl).1⟩
  obtain ⟨Z,hz,hr,hc⟩ := hh.signal
  exact (show FyStripe a b c s S T P Q X Z (seen a X) (s \ seen a X) from
    ⟨hh,hx,hx',rfl,rfl,hz,hr,hc⟩).impossible

theorem AtCaps.no_shared_five' (H : AtCaps I) (hu : Uniform I 5) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1)
    (hl : S ≤ byCols P) (hr : T ≤ byRows Q)
    (hd : finrank F₃ S = 2) (hd' : finrank F₃ T = 2)
    (hs : active a S = s) (ht : active b T = s) (h10 : s.ncard = 10)
    (hy : Y ∈ T) (hy' : wt b Y = 5) : False :=
  H.no_shared_five hu hf.cycle.flip hn hq hp (flip_subset hr) (flip_subset hl)
    (by rwa [turn_dim]) (by rwa [turn_dim]) (by rwa [flip_active]) (by rwa [flip_active])
    h10 (turn_mem.mpr (by rw [transpose_transpose];exact hy)) (by rwa [wt_transpose])

section

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}

namespace FyEdge

theorem lengths (h : FyEdge a b c s P p q t) :
    (s.ncard = 16 ∧ sᶜ.ncard = 6) ∨ (s.ncard = 17 ∧ sᶜ.ncard = 5) := by
  have := Near.twenty_two h.formula;have := h.length;have := ncard_parts s
  have := Set.ncard_mono h.confines;have := h.five;have := h.sixteen;omega

theorem five_only (h : FyEdge a b c s P p q t) (hd : s.ncard = 17) : sᶜ = t :=
  (Set.eq_of_subset_of_ncard_le h.confines (by have := h.lengths;have := h.five;omega)).symm

theorem extra (h : FyEdge a b c s P p q t) (hd : s.ncard = 16) :
    ∃ o ∈ sᶜ \ t, sᶜ = insert o t := by
  have he : (sᶜ \ t).ncard = 1 := by rw [Set.ncard_sdiff h.confines];have := h.lengths;have := h.five;omega
  obtain ⟨o,ho⟩ := Set.ncard_eq_one.mp he
  have hh := Set.sdiff_union_of_subset h.confines
  rw [ho,Set.singleton_union] at hh
  exact ⟨o,ho.ge rfl,hh.symm⟩

theorem eight (h : FyEdge a b c s P p q t) : width c s = 8 := by
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr h.initial)
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)] at hh
  have := dim_perp_hull c s;have := h.low;have := h.measured;omega

theorem exterior (h : FyEdge a b c s P p q t) :
    readWidth c (perp (byCols P)) s = 5 := by
  have := h.eight;have := h.measured;omega

theorem anchor (h : FyEdge a b c s P p q t) : perp (hull c s) = F₃ ∙ dy p q := by
  refine (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr h.initial) ?_).symm
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)]
  have := h.eight;have := dim_perp_hull c s;omega

theorem full_six (h : FyEdge a b c s P p q t) (hd : s.ncard = 16) :
    width a sᶜ = 5 ∧ width b sᶜ = 5 := by
  have hc := (h.caps.side h.formula h.length (finrank_span_singleton h.q0)
    (h.true_a.trans (hull_mono _ h.confines))).1
  have hh := (h.caps.third h.formula.cycle h.length (finrank_span_singleton h.p0)
    (h.true_b.trans (hull_mono _ h.confines))).1
  have := width_drop a h.confines;have := width_drop b h.confines
  have := h.widths;have := h.five;have := h.lengths;omega

end FyEdge

/-- Choose a shortest ruling among formulas keeping the specified five. -/
structure FyRim (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) : Prop extends FyEdge a b c s P p q t where
  minimal : ∀ {a' b' c' : I → M F₃} {s' : Set I}, FyEdge a' b' c' s' P p q t → s.ncard ≤ s'.ncard

namespace FyRim

theorem of_six (h : FyEdge a b c s P p q t) (hd : s.ncard = 16) :
    FyRim a b c s P p q t :=
  ⟨h,fun H => hd.le.trans H.sixteen⟩

theorem conserve (h : FyRim a b c s P p q t) {a' b' c' : I → M F₃}
    (hi : i ∈ s) (hf : Formula a' b' c') (hc : seen c' (dy p q) = t)
    (ha : active a' (byCols P) ⊆ s \ {i}) : False := by
  have hh : t ⊆ (active a' (byCols P))ᶜ := fun _ j hk => h.confines j (ha hk).1
  have := (h.minimal ⟨⟨⟨⟨hf,h.line,rfl⟩,h.caps,h.min,h.length⟩,h.p0,h.q0,hh,hc⟩,h.five⟩).trans
    (Set.ncard_mono ha)
  rw [Set.ncard_sdiff_singleton_of_mem hi] at this
  have := h.sixteen;omega

theorem second (h : FyRim a b c s P p q t) (i : I) : FiveSwap.Distinct b (group a P i) := by
  intro j hj k hk hjk
  have hb := h.formula.cycle.live22 h.length
  refine ⟨hb _,fun hn => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  obtain ⟨r,hr⟩ := cell_ratio (h.scope.ge (h.sub i hk)) (FiveSwap.related
    (Set.Subset.refl (group a P i)) hk hj)
  refine h.conserve (h.sub i hk) (h.formula.pair_move hjk.symm hd.symm r) ?_ ?_
  · rw [← h.word]
    ext l
    by_cases hlj : l = j
    · have h0 : trace (c k * dy p q) = 0 :=
        by_contra (fun he => h.confines (h.word.le he) (h.sub i hk))
      simp only [seen,Set.mem_ofPred,hlj,ite_true,Matrix.add_mul,Matrix.smul_mul,trace_add,
        trace_smul,h0,smul_zero,add_zero]
    simp only [seen,Set.mem_ofPred,ite_false,hlj]
  rintro l ⟨X,hx,hxl⟩
  by_cases hlk : l = k
  · exact (hxl (by simp only [hlk,ite_true];exact hr _ hx)).elim
  exact ⟨h.scope.le ⟨X,hx,by simpa only [seen,Set.mem_ofPred,ite_false,hlk] using hxl⟩,hlk⟩

theorem third (h : FyRim a b c s P p q t) (i : I) : FiveSwap.Distinct c (group a P i) := by
  intro j hj k hk hjk
  have hc := h.formula.cycle.cycle.live22 h.length
  refine ⟨hc _,fun hn => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  have hd0 : d ≠ 0 := fun h0 => hc k (by rw [← hd,h0,zero_smul])
  obtain ⟨r,hr⟩ := cell_ratio (h.scope.ge (h.sub i hj)) (FiveSwap.related
    (Set.Subset.refl (group a P i)) hj hk)
  refine h.conserve (h.sub i hj)
    ((h.formula.cycle.pair_move hjk.symm hd.symm (-r/d)).cycle.cycle) h.word ?_
  rintro l ⟨X,hx,hxl⟩
  by_cases hlj : l = j
  · exact (hxl (by simp only [hlj,ite_true,div_mul_cancel₀ _ hd0,neg_smul,← sub_eq_add_neg];exact hr _ hx)).elim
  exact ⟨h.scope.le ⟨X,hx,by simpa only [seen,Set.mem_ofPred,ite_false,hlj] using hxl⟩,hlj⟩

end FyRim

abbrev fyDim (b : I → M F₃) (s G : Set I) := finrank F₃ (focus b s G)
abbrev fyRead (c : I → M F₃) (P : Lines F₃) (G : Set I) := readWidth c (perp (byCols P)) G

structure FySpur (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t G : Set I) : Prop extends FyRim a b c s P p q t where
  cell : ∃ i ∈ s, G = group a P i

theorem FyRim.spur (h : FyRim a b c s P p q t) (hi : i ∈ s) :
    FySpur a b c s P p q t (group a P i) := ⟨h,i,hi,rfl⟩

namespace FySpur

theorem part (h : FySpur a b c s P p q t G) : G ⊆ s := by
  obtain ⟨i,_,rfl⟩ := h.cell;exact h.sub i

theorem disjoint (h : FySpur a b c s P p q t G) : Disjoint sᶜ G :=
  Set.disjoint_left.mpr fun _ hi hj => hi (h.part hj)

theorem sizes (h : FySpur a b c s P p q t G) :
    (sᶜ ∪ G).ncard = sᶜ.ncard + G.ncard ∧ 1 ≤ G.ncard ∧ sᶜ.ncard + G.ncard ≤ 12 := by
  refine ⟨Set.ncard_union_eq h.disjoint,?_⟩
  obtain ⟨i,hi,rfl⟩ := h.cell
  have := h.cap hi;have := h.lengths
  have := (Set.ncard_pos (s := group a P i)).mpr ⟨i,in_cell (h.scope.ge hi)⟩;omega

theorem right (h : FySpur a b c s P p q t G) : focus c s G ≤ byRows (normal P) := by
  obtain ⟨i,hi,rfl⟩ := h.cell;exact perp_hull_le_rows (h.accounts hi)

theorem plane (h : FySpur a b c s P p q t G) : finrank F₃ (normal P) = 2 := plane_normal h.line

theorem left (h : FySpur a b c s P p q t G) :
    ∃ L : Lines F₃, finrank F₃ L = 1 ∧ focus b s G ≤ byCols L := by
  obtain ⟨i,hi,rfl⟩ := h.cell
  obtain ⟨γ,hg,hg0⟩ := nonzero_of_dim (A := P) h.line.ge
  obtain ⟨hm,he⟩ := h.column hi hg hg0
  exact ⟨_,finrank_span_singleton hm,he⟩

theorem stats_b (h : FySpur a b c s P p q t G) :
    fyDim b s G ≤ 2 ∧ (2 ≤ fyDim b s G → 10 ≤ sᶜ.ncard + G.ncard) := by
  obtain ⟨L,hl,hb⟩ := h.left
  have hh : fyDim b s G ≤ 2 := by
    by_contra! hsmall
    have hu := Submodule.eq_of_le_of_finrank_le hb (by rw [cols_dim,hl];exact hsmall)
    have hv := h.caps.ruling16 h.min h.formula.cycle h.length hl (s := sᶜ ∪ G)
      (by rw [← hu];exact focus_scope _ _ _)
    have := h.sizes;omega
  refine ⟨hh,fun hn => ?_⟩
  rw [← h.sizes.1]
  exact (h.caps.pencil h.formula.cycle hl hb hn rfl).1.trans (Set.ncard_mono (focus_scope _ _ _))

theorem stats_c (h : FySpur a b c s P p q t G) :
    1 ≤ fyDim c s G ∧ fyDim c s G ≤ 3 ∧
    (2 ≤ fyDim c s G → 9 ≤ sᶜ.ncard + G.ncard) ∧
    (3 ≤ fyDim c s G → 12 = sᶜ.ncard + G.ncard) := by
  have hu := h.sizes
  have hp := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (h.in_focus G))
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)] at hp
  have hh := h.caps.block h.formula.cycle.cycle.flip h.plane
    (flip_subset h.right) (s := sᶜ ∪ G) (by rw [flip_active];exact focus_scope _ _ _)
  rw [turn_dim] at hh
  have h3 := h.caps.twelve_rows h.formula.cycle.cycle h.min h.length h.plane h.right
    (s := sᶜ ∪ G) (hs := focus_scope _ _ _)
  unfold fyDim
  refine ⟨hp,by omega,?_,by omega⟩
  intro hn
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hn
  rw [← hu.1]
  exact h.caps.heavy_nine h.formula.cycle.cycle h.length hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans (focus_scope _ _ _))
    (fun _ _ h0 => (h.min.any_five h.formula.cycle.cycle h0).1)

theorem read (h : FySpur a b c s P p q t G) :
    fyRead c P (s \ G) + fyDim c s G = 6 := by
  obtain ⟨i,hi,rfl⟩ := h.cell
  have := h.equation (h.accounts hi)
  have := dim_perp_hull c (s \ group a P i)
  unfold fyRead fyDim focus;omega

theorem hits (h : FySpur a b c s P p q t G) (hz : Z ∈ focus c s G)
    (hi : Apart F₃ (dy p q) Z) :
    (s ∩ seen c Z).Nonempty ∧ s ∩ seen c Z ⊆ G := by
  refine ⟨?_,fun _ hj =>
    ((focus_scope c s G) (seen_active _ hz hj.2)).resolve_left (not_not.mpr hj.1)⟩
  by_contra hn
  refine hi.2 ?_
  rw [← h.anchor]
  exact mem_perp_hull.mpr (fun k hk => by_contra fun hd => hn ⟨k,hk,hd⟩)

theorem big_width (h : FySpur a b c s P p q t G)
    (hh : S ≤ focus c s G) (ht : active c S ⊆ u)
    (hi : i ∈ s ∩ u) (hd : 2 ≤ finrank F₃ (rightDirs S)) : 7 ≤ width a u := by
  have he := (h.formula.cycle.cycle.computes ht).right_dirs
  have hl := Submodule.eq_of_le_of_finrank_le
    (right_min.mpr (hh.trans h.right)) (h.plane.le.trans hd)
  rw [hl] at he
  have hn : byRows (normal P) < hull a u :=
    lt_of_le_not_ge he (fun hn => h.beyond hi.1 (hn (mem_hull _ hi.2)))
  have hu := finrank_lt_finrank_of_lt hn
  rw [rows_dim,h.plane,← width] at hu;omega

theorem no_ten (h : FySpur a b c s P p q t G) (hn : sᶜ.ncard + G.ncard = 10)
    (hc : 2 ≤ fyDim c s G) (hb : 2 ≤ fyDim b s G) : False := by
  have h10 := h.sizes.1.trans hn
  have he : finrank F₃ (focus b s G) = 2 := le_antisymm h.stats_b.1 hb
  have he' : finrank F₃ (focus c s G) = 2 := by
    have := h.stats_c;change fyDim c s G = 2;omega
  obtain ⟨L,hl,hb'⟩ := h.left
  have hs := h.caps.pencil h.formula.cycle hl hb' hb rfl
  have hf : active b (focus b s G) = sᶜ ∪ G :=
    Set.eq_of_subset_of_ncard_le (focus_scope _ _ _) (h10.le.trans hs.1)
  have hw : width a (sᶜ ∪ G) = 6 :=
    ((h.caps.pencil h.formula.cycle hl hb' hb hf).2.1 h10).1
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by have := h.sizes;omega)
  have hu : finrank F₃ (rightDirs (focus c s G)) ≤ 1 := by
    by_contra! hsmall
    have := h.big_width le_rfl (focus_scope c s G)
      (show i ∈ s ∩ (sᶜ ∪ G) from ⟨h.part hi,Or.inr hi⟩) hsmall
    omega
  have hv := rPart_le.mpr (right_min.mp le_rfl (h.in_focus G))
  rw [rPart_dy h.p0] at hv
  have hy : focus c s G ≤ byRows (F₃ ∙ q) :=
    right_min.mp (Submodule.eq_of_le_of_finrank_le hv
      (by rw [finrank_span_singleton h.q0];exact hu)).ge
  have hq := finrank_span_singleton (K := F₃) h.q0
  have hc' : active c (focus c s G) = sᶜ ∪ G := by
    refine Set.eq_of_subset_of_ncard_le (focus_scope _ _ _) (h10.le.trans ?_)
    have := (h.caps.pencil h.formula.cycle.cycle.flip hq (flip_subset hy)
      (by rw [turn_dim,he']) rfl).1
    rwa [flip_active] at this
  exact h.caps.no_shared_five' h.min h.formula.cycle h.length hl hq hb' hy he he' hf hc'
    h10 (h.in_focus G) h.weight

end FySpur

end

theorem AtCaps.split_rows_nine (h : AtCaps I) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P)
    (hd : finrank F₃ S = 2) (hs : active a S = s) (hm : s.ncard = 9) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := h.split_nine hf.flip hp (flip_subset hl)
    (by rwa [turn_dim]) (by rwa [flip_active]) hm
  refine ⟨Xᵀ,turn_mem.mp hx,Yᵀ,turn_mem.mp hy,(rank_transpose _).trans hr,
    (rank_transpose _).trans hr',fun h => ha.1 (transpose_eq_zero.mp h),fun hn => ha.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  exact mem_span_singleton.mpr ⟨d,by simpa only [transpose_smul,transpose_transpose] using congrArg Matrix.transpose hd⟩

namespace FySpur

theorem rank_two (h : FySpur a b c s P p q t G) (hz : Z ∈ focus c s G)
    (hr : Z.rank = 2) : 8 ≤ wt c Z := by
  have ha : Apart F₃ (dy p q) Z := by
    refine ⟨dy_ne h.p0 h.q0,fun hn => ?_⟩
    have hu := rank_le_rows ((span_singleton_le_iff_mem _ _).mpr
      (dy_rows (mem_span_singleton_self q) p) hn)
    rw [finrank_span_singleton h.q0] at hu;omega
  obtain ⟨⟨i,hi⟩,_⟩ := h.hits hz ha
  have hs := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c Z))).right_space
  have hb := finrank_mono (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c Z))).left_space
  rw [cols_dim,cPart_dim,hr,← width] at hb
  have he := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (h.right hz))
    (by rw [rPart_dim,h.plane,hr])
  rw [he] at hs
  have hh : byRows (normal P) < hull a (seen c Z) :=
    lt_of_le_not_ge hs (fun hn => h.beyond hi.1 (hn (mem_hull _ hi.2)))
  have ht := finrank_lt_finrank_of_lt hh
  rw [rows_dim,h.plane,← width] at ht
  have := h.formula.cycle.cycle.factor_rank Z
  have hn : wt c Z ≠ 7 := h.caps.no_rank_two_seven h.min h.formula.cycle.cycle h.length hr
  omega

theorem partner (h : FySpur a b c s P p q t G) (hn : sᶜ.ncard + G.ncard = 9)
    (hc : 2 ≤ fyDim c s G) :
    ∃ Z ∈ focus c s G, Z.rank = 1 ∧ wt c Z = 5 ∧ Apart F₃ (dy p q) Z ∧
      t ∪ seen c Z = sᶜ ∪ G := by
  have h9 := h.sizes.1.trans hn
  have he : finrank F₃ (focus c s G) = 2 := by
    have := h.stats_c;change fyDim c s G = 2;omega
  have hmin : ∀ X ∈ focus c s G, X ≠ 0 → 5 ≤ wt c X :=
    fun _ _ h0 => (h.min.any_five h.formula.cycle.cycle h0).1
  have hs : active c (focus c s G) = sᶜ ∪ G :=
    Set.eq_of_subset_of_ncard_le (focus_scope _ _ _) (h9.le.trans
      (h.caps.heavy_nine h.formula.cycle.cycle h.length he (Set.Subset.refl _) hmin))
  obtain ⟨Y,hy,Z,hz,hy',hz',ha⟩ :=
    h.caps.split_rows_nine h.formula.cycle.cycle h.plane h.right he hs h9
  obtain ⟨W,hw,hw',ha'⟩ :
      ∃ W ∈ focus c s G, W.rank = 1 ∧ Apart F₃ (dy p q) W := by
    by_cases hn : Y ∈ F₃ ∙ dy p q
    · have hh := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hn)
        (by rw [finrank_span_singleton (dy_ne h.p0 h.q0),finrank_span_singleton ha.1])
      exact ⟨Z,hz,hz',dy_ne h.p0 h.q0,fun hv => ha.2 (hh.ge hv)⟩
    exact ⟨Y,hy,hy',dy_ne h.p0 h.q0,hn⟩
  have hh := h.caps.pair_nine h.formula.cycle.cycle h.length he (by rw [hs,h9]) hmin
    (fun _ hx hr => le_trans (by decide : 7 ≤ 8) (h.rank_two hx hr))
    (h.in_focus G) hw h.rank hw' ha'
  exact ⟨W,hw,hw',hh.2,ha',by rw [← h.word,ha'.seen_union he (h.in_focus G) hw,hs]⟩

end FySpur

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}

namespace FySpur

theorem neighbor_mark (h : FySpur a b c s P p q t G) (hn : sᶜ.ncard + G.ncard = 9)
    (hc : 2 ≤ fyDim c s G) :
    ∃ Z, FyMark a c s t G Z ∧ wt c Z = 5 ∧ t ∪ seen c Z = sᶜ ∪ G ∧
      rPart Z ≠ F₃ ∙ q := by
  obtain ⟨Z,hz,hr,hw,ha,ht⟩ := h.partner hn hc
  obtain ⟨hi,hg⟩ := h.hits hz ha
  have hh : (t ∩ seen c Z).ncard = 1 := by
    have hu := Set.ncard_inter_add_ncard_union t (seen c Z)
    rw [ht,h.five,h.sizes.1,hn,← wt,hw] at hu;omega
  have hp : hull a (seen c Z) ⊓ byRows (normal P) ≤ byRows (rPart Z) := by
    have hu : hull a (seen c Z) ⊓ byRows (normal P) < hull a (seen c Z) := by
      obtain ⟨i,hi⟩ := hi
      exact lt_of_le_not_ge inf_le_left (fun hn => h.beyond hi.1 (hn (mem_hull _ hi.2)).2)
    have he := finrank_lt_finrank_of_lt hu
    rw [← width,(h.formula.cycle.cycle.five_width h.length hr hw).1] at he
    have hd := rPart_le.mpr (h.right hz)
    exact (Submodule.eq_of_le_of_finrank_le
      (le_inf (h.formula.cycle.cycle.gives (Set.Subset.refl _)).right_space
        (fun _ hx => rPart_le.mp ((rPart_le.mpr hx).trans hd)))
      (by rw [rows_dim,rPart_dim,hr];omega)).ge
  refine ⟨Z,⟨⟨hz,hi,hr⟩,fun _ hj =>
    hp ⟨mem_hull _ hj.2,h.physical (mem_hull _ hj.1)⟩,hh.le⟩,hw,ht,fun he => ?_⟩
  have hs := (h.caps.same_row h.formula.cycle.cycle (finrank_span_singleton h.q0)
    (dy_rows (mem_span_singleton_self _) _) (rPart_le.mp he.le) ha Set.Subset.rfl).1
  rw [h.word,ht,h.sizes.1,hn] at hs;omega

theorem single_nine (h : FySpur a b c s P p q t G) (H : FySpur a b c s P p q t F)
    (hd : s.ncard = 16) (hgf : Disjoint G F) (hg : G.ncard = 3) (hf : F.ncard = 3)
    (hc : 2 ≤ fyDim c s G) (hc' : 2 ≤ fyDim c s F) : False := by
  obtain ⟨o,ho,_⟩ := h.extra hd
  obtain ⟨Z,hz,hw,he,_⟩ := h.neighbor_mark (by have := h.lengths;omega) hc
  obtain ⟨Y,hy,hw',he',_⟩ := H.neighbor_mark (by have := h.lengths;omega) hc'
  have hv : o ∈ seen c Z := (he.ge (Or.inl ho.1)).resolve_left ho.2
  have hv' : o ∈ seen c Y := (he'.ge (Or.inl ho.1)).resolve_left ho.2
  obtain ⟨i,hi⟩ := hz.hits
  have hn : i ∉ seen c Y := by
    intro ht
    have hi' : i ∉ sᶜ := not_not.mpr hi.1
    exact Set.disjoint_left.mp hgf ((he.le (Or.inr hi.2)).resolve_left hi')
      ((he'.le (Or.inr ht)).resolve_left hi')
  have hk : rPart (a o) = rPart Z := Submodule.eq_of_le_of_finrank_le
    (rPart_le.mpr (hz.off _ ⟨ho.1,hv⟩))
    (by rw [rPart_dim,rPart_dim,hz.rank];exact rank_nonzero (h.formula.live22 h.length _))
  have hk' : rPart (a o) = rPart Y := Submodule.eq_of_le_of_finrank_le
    (rPart_le.mpr (hy.off _ ⟨ho.1,hv'⟩))
    (by rw [rPart_dim,rPart_dim,hy.rank];exact rank_nonzero (h.formula.live22 h.length _))
  have hh := (h.caps.same_row h.formula.cycle.cycle ((rPart_dim _).trans hy.rank)
    (rPart_le.mp le_rfl) (rPart_le.mp (hk.symm.trans hk').le)
    (FyPick.apart hy.nz hi.2 hn) Set.Subset.rfl).1
  have := Set.ncard_inter_add_ncard_union (seen c Y) (seen c Z)
  have := (Set.ncard_pos (s := seen c Y ∩ seen c Z)).mpr ⟨o,hv',hv⟩
  unfold wt at *;omega

theorem seven_or_line (h : FySpur a b c s P p q t G) (hc : 2 ≤ fyDim c s G)
    (hw : width b (sᶜ ∪ G) ≤ 6) :
    10 ≤ sᶜ.ncard + G.ncard ∧ focus c s G ≤ byCols (F₃ ∙ p) := by
  let L : Lines F₃ := leftDirs (focus c s G)
  have he : byCols L ≤ hull b (sᶜ ∪ G) :=
    (h.formula.cycle.cycle.computes (focus_scope c s G)).left_dirs
  have hh : finrank F₃ L ≤ 1 := by
    by_contra! hsmall
    have hu := finrank_mono he
    rw [cols_dim,← width] at hu
    have hd := Submodule.eq_of_le_of_finrank_le he (by rw [cols_dim,← width];omega)
    have := h.caps.six_cols h.min h.formula.cycle h.length (show finrank F₃ L = 2 by omega) hd.ge
    have := h.sizes;have := h.stats_c;omega
  have hl : focus c s G ≤ byCols L := left_min.mp le_rfl
  have hp := cPart_le.mpr (hl (h.in_focus G))
  rw [cPart_dy h.q0] at hp
  have ht := Submodule.eq_of_le_of_finrank_le hp
    (by rw [finrank_span_singleton h.p0];exact hh)
  have hv : focus c s G ≤ byCols (F₃ ∙ p) := by rw [ht];exact hl
  have := (h.caps.pencil h.formula.cycle.cycle (finrank_span_singleton h.p0) hv hc rfl).1.trans
    (Set.ncard_mono (focus_scope _ _ _))
  rw [h.sizes.1] at this
  exact ⟨this,hv⟩

theorem nine_bound (h : FySpur a b c s P p q t G) (hc : 2 ≤ fyDim c s G)
    (hn : sᶜ.ncard + G.ncard = 9) : 7 ≤ width b (sᶜ ∪ G) := by
  by_contra! hsmall
  have := (h.seven_or_line hc (Nat.le_of_lt_succ hsmall)).1;omega

end FySpur

end

namespace FyProd

section

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {l : I → V F₃} {w : I → U} {d e f : U} {A A' : Submodule F₃ U}
    {ρ σ τ : Set I}

abbrev Mat (U : Type) [AddCommGroup U] [Module F₃ U] := V F₃ →ₗ[F₃] U
abbrev Plane (U : Type) [AddCommGroup U] [Module F₃ U] := Submodule F₃ (Mat U)

def pairingV (p : V F₃) : V F₃ →ₗ[F₃] F₃ where
  toFun x := p ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def term (p : V F₃) : U →ₗ[F₃] Mat U where
  toFun w := (pairingV p).smulRight w
  map_add' _ _ := LinearMap.ext (fun _ => smul_add _ _ _)
  map_smul' _ _ := LinearMap.ext (fun _ => smul_comm _ _ _)

omit [FiniteDimensional F₃ U] in
theorem eval_term (p : V F₃) (d : U) (x : V F₃) : term p d x = (p ⬝ᵥ x) • d := rfl

omit [FiniteDimensional F₃ U] in
theorem term_smul (t : F₃) (p : V F₃) (d : U) : term (t • p) d = t • term p d := by
  apply LinearMap.ext; intro x
  rw [LinearMap.smul_apply,eval_term,eval_term,smul_dotProduct,smul_eq_mul,smul_smul]

abbrev region (w : I → U) (s : Set I) := span F₃ (w '' s)
abbrev line (l : I → V F₃) (w : I → U) := fun i => term (l i) (w i)
abbrev products (l : I → V F₃) (w : I → U) (s : Set I) := region (line l w) s
abbrev mass (w : I → U) (s : Set I) := finrank F₃ (region w s)
abbrev cost (l : I → V F₃) (w : I → U) (s : Set I) := mass (line l w) s

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem mem (w : I → U) (hi : i ∈ s) : w i ∈ region w s :=
  subset_span (Set.mem_image_of_mem _ hi)

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem within : region w s ≤ A ↔ ∀ i ∈ s, w i ∈ A :=
  ⟨fun h _ hi => h (mem w hi),fun h => span_le.mpr (by rintro _ ⟨i,hi,rfl⟩;exact h _ hi)⟩

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem mono (w : I → U) (ht : t ⊆ s) : region w t ≤ region w s :=
  within.mpr (fun _ hi => mem w (ht hi))

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem merge (w : I → U) (s t : Set I) :
    region w (s ∪ t) = region w s ⊔ region w t := by
  rw [region,Set.image_union,span_union]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem bump (w : I → U) (s : Set I) (i : I) :
    region w (insert i s) = region w s ⊔ F₃ ∙ w i := by
  rw [region,Set.image_insert_eq,span_insert,sup_comm]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem none (w : I → U) : region w ∅ = ⊥ := by
  rw [region,Set.image_empty,span_empty]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem zero (w : I → U) : mass w ∅ = 0 := by
  rw [mass,none,finrank_bot]

omit [Fintype I] in
theorem null : mass w s = 0 ↔ ∀ i ∈ s, w i = 0 := by
  simp only [mass,Submodule.finrank_eq_zero,← le_bot_iff,within,mem_bot]

omit [Fintype I] in
theorem m_mono (w : I → U) (ht : t ⊆ s) : mass w t ≤ mass w s := finrank_mono (mono w ht)

omit [FiniteDimensional F₃ U] in
theorem m_max (w : I → U) (s : Set I) : mass w s ≤ s.ncard :=
  (finrank_span_le_ncard _ (Set.finite_range _ |>.subset (Set.image_subset_range _ _))).trans
    (Set.ncard_image_le (Set.toFinite s))

omit [Fintype I] in
theorem m_add (w : I → U) (s t : Set I) :
    mass w (s ∪ t) + finrank F₃ (region w s ⊓ region w t : Submodule F₃ U) =
      mass w s + mass w t := by
  rw [mass,merge,finrank_sup_add_finrank_inf_eq]

omit [Fintype I] in
theorem subadd (w : I → U) (s t : Set I) : mass w (s ∪ t) ≤ mass w s + mass w t := by
  have := m_add w s t;omega

omit [Fintype I] in
theorem submod (w : I → U) (s t : Set I) :
    mass w (s ∪ t) + mass w (s ∩ t) ≤ mass w s + mass w t := by
  rw [← m_add w s t]
  exact Nat.add_le_add_left (finrank_mono (le_inf (mono w Set.inter_subset_left)
    (mono w Set.inter_subset_right))) _

omit [Fintype I] in
theorem m_extra (h : w i ∉ region w s) : mass w (insert i s) = mass w s + 1 := by
  rw [mass,bump,finrank_sup_span_singleton h]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem m_stay (h : w i ∈ region w s) : mass w (insert i s) = mass w s := by
  rw [mass,bump,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]

end

section

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {l : I → V F₃} {w : I → U} {d e f : U} {A A' : Submodule F₃ U}
    {ρ σ τ H' : Set I}

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem evaluate {Y : Mat U} (hy : Y ∈ products l w s) (x : V F₃) :
    Y x ∈ region w s := by
  let f : Mat U →ₗ[F₃] U := LinearMap.applyₗ x
  have hh : products l w s ≤ (region w s).comap f :=
    within.mpr fun i hi => (region w s).smul_mem (l i ⬝ᵥ x) (mem w hi)
  exact hh hy

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem forget (hp : p ≠ 0) (hd : term p d ∈ products l w s) : d ∈ region w s := by
  obtain ⟨q,_,hq⟩ := pair_inside (K := F₃) (A := ⊤) (x := p) (by rw [finrank_top,dimV];decide) mem_top hp
  obtain ⟨x,hx,_⟩ := hq.dual_first
  have := evaluate hd x
  rwa [eval_term,hx,one_smul] at this

theorem increase (h : ∀ i ∈ s, l i ≠ 0) (w : I → U) (ht : t ⊆ s) :
    cost l w t + mass w s ≤ cost l w s + mass w t := by
  suffices hh : ∀ u : Set I, (∀ i ∈ u, l i ≠ 0) →
      cost l w t + mass w (u ∪ t) ≤ cost l w (u ∪ t) + mass w t from
    (Set.union_eq_self_of_subset_right ht) ▸ hh s h
  intro u
  induction u,Set.toFinite u using Set.Finite.induction_on with
  | empty => intro;simp
  | @insert i u _ _ ih =>
    intro hv
    have := ih (fun _ hj => hv _ (Set.mem_insert_of_mem _ hj))
    rw [Set.insert_union]
    by_cases hw : w i ∈ region w (u ∪ t)
    · rw [m_stay hw]
      exact this.trans (Nat.add_le_add_right
        (m_mono _ (Set.subset_insert _ _)) _)
    have h' : line l w i ∉ region (line l w) (u ∪ t) :=
      fun h' => hw (forget (hv _ (Set.mem_insert _ _)) h')
    rw [m_extra hw,show cost l w (insert i (u ∪ t)) = cost l w (u ∪ t) + 1 from m_extra h']
    omega

theorem lower (h : ∀ i ∈ s, l i ≠ 0) (w : I → U) : mass w s ≤ cost l w s := by
  have := increase h w (Set.empty_subset _)
  rw [cost,zero,zero] at this;omega

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem killed (h : ∀ i ∈ G, l i ⬝ᵥ x = 0) :
    products l w G ≤ (LinearMap.applyₗ x).ker := by
  refine within.mpr fun i hi => ?_
  change term (l i) (w i) x = 0
  rw [eval_term,h i hi,zero_smul]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem survives (h : ∀ i ∈ G, l i ⬝ᵥ x ≠ 0) (ht : G ⊆ s) :
    region w G ≤ (products l w s).map (LinearMap.applyₗ x) := by
  refine within.mpr fun i hi => ?_
  apply (smul_mem_iff _ (h i hi)).mp
  exact ⟨_,mem (line l w) (ht hi),rfl⟩

omit [Fintype I] in
theorem project (h : ∀ i ∈ G, l i ⬝ᵥ x = 0) (ha : ∀ i ∈ H', l i ⬝ᵥ x ≠ 0)
    (ht : G ⊆ s) (hu : H' ⊆ s) (w : I → U) :
    cost l w G + mass w H' ≤ cost l w s := by
  unfold cost mass
  rw [add_comm,← dim_map (LinearMap.applyₗ x) (region (line l w) s)]
  exact Nat.add_le_add (finrank_mono (survives ha hu))
    (finrank_mono (le_inf (mono _ ht) (killed h)))

end

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {l : I → V F₃} {w : I → U} {d e f : U} {A A' : Submodule F₃ U}
    {ρ σ τ : Set I}

theorem dual (hp : p ≠ 0) : ∃ x, p ⬝ᵥ x = 1 := by
  obtain ⟨_,_,hq⟩ := pair_inside (K := F₃) (A := ⊤) (x := p) (by rw [finrank_top,dimV];decide) mem_top hp
  obtain ⟨x,hx,_⟩ := hq.dual_first;exact ⟨x,hx⟩

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem flat (hl : ∀ i ∈ G, l i ≠ 0) (hg : ∀ i ∈ G, l i ∈ F₃ ∙ p) (w : I → U) :
    products l w G = (region w G).map (term p) := by
  apply le_antisymm
  · refine within.mpr fun i hi => ?_
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (hg _ hi)
    refine ⟨a • w i,(region w G).smul_mem _ (mem w hi),?_⟩
    rw [map_smul,line,← ha,term_smul]
  refine map_le_iff_le_comap.mpr (within.mpr fun i hi => ?_)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (hg _ hi)
  have ha0 : a ≠ 0 := fun h => hl _ hi (by rw [← ha,h,zero_smul])
  change term p (w i) ∈ products l w G
  rw [← smul_mem_iff _ ha0,← term_smul,ha]
  exact mem (line l w) hi

theorem point (hl : ∀ i ∈ G, l i ≠ 0) (hg : ∀ i ∈ G, l i ∈ F₃ ∙ p) (w : I → U) :
    cost l w G = mass w G := by
  apply le_antisymm _ (lower hl w)
  change finrank F₃ (products l w G) ≤ _
  rw [flat hl hg]
  exact finrank_map_le _ _

def fold (p x : V F₃) : V F₃ →ₗ[F₃] V F₃ :=
  LinearMap.id - (pairingV p).smulRight x

theorem fold_eval (p x q : V F₃) : fold p x q = q - (p ⬝ᵥ q) • x := rfl

theorem fold_zero (hx : p ⬝ᵥ x = 1) : fold x p q = 0 ↔ q ∈ F₃ ∙ p := by
  rw [fold_eval,sub_eq_zero]
  refine ⟨fun h => mem_span_singleton.mpr ⟨_,h.symm⟩,?_⟩
  rintro h
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h
  rw [dotProduct_smul,dotProduct_comm,hx,smul_eq_mul,mul_one]

omit [FiniteDimensional F₃ U] in
theorem fold_term (p x q : V F₃) (d : U) :
    (fold p x).lcomp F₃ U (term q d) = term (fold x p q) d := by
  apply LinearMap.ext
  intro z
  change (q ⬝ᵥ fold p x z) • d = (fold x p q ⬝ᵥ z) • d
  rw [fold_eval,fold_eval,dotProduct_sub,dotProduct_smul,sub_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,dotProduct_comm q x,mul_comm (p ⬝ᵥ z)]

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem mapped {A B : Type} [AddCommGroup A] [Module F₃ A] [AddCommGroup B] [Module F₃ B]
    {u : I → A} {v : I → B} {f : A →ₗ[F₃] B}
    (h : ∀ i ∈ s, f (u i) = v i) : (region u s).map f = region v s := by
  apply le_antisymm
  · refine map_le_iff_le_comap.mpr (within.mpr (fun i hi => ?_))
    change f (u i) ∈ region v s
    rw [h _ hi];exact mem _ hi
  exact within.mpr (fun i hi => ⟨_,mem _ hi,h i hi⟩)

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem folded (p x : V F₃) (l : I → V F₃) (w : I → U) (s : Set I) :
    (products l w s).map ((fold p x).lcomp F₃ U) = products (fold x p ∘ l) w s :=
  mapped (fun _ _ => fold_term _ _ _ _)

omit [FiniteDimensional F₃ U] [Fintype I] in
theorem hidden (hx : p ⬝ᵥ x = 1) (hg : ∀ i ∈ G, l i ∈ F₃ ∙ p) (w : I → U) :
    products l w G ≤ ((fold p x).lcomp F₃ U).ker := by
  refine within.mpr fun i hi => LinearMap.mem_ker.mpr ?_
  rw [line,fold_term,(fold_zero hx).mpr (hg i hi)]
  apply LinearMap.ext
  intro z;rw [eval_term,zero_dotProduct,zero_smul,LinearMap.zero_apply]

theorem through (hp : p ≠ 0) (hg : ∀ i ∈ G, l i ∈ F₃ ∙ p)
    (ht : ∀ i ∈ t, l i ∉ F₃ ∙ p) (hu : G ⊆ s) (hv : t ⊆ s) (w : I → U) :
    cost l w G + mass w t ≤ cost l w s := by
  obtain ⟨x,hx⟩ := dual hp
  have ha : ∀ i ∈ t, (fold x p ∘ l) i ≠ 0 := fun i hi h => ht i hi ((fold_zero hx).mp h)
  have hh := finrank_mono (le_inf (mono (line l w) hu) (hidden hx hg w))
  have hk := (lower ha w).trans (m_mono _ hv)
  have hc := dim_map ((fold p x).lcomp F₃ U) (products l w s)
  rw [folded] at hc
  rw [add_comm]
  exact (Nat.add_le_add hk hh).trans hc.le

open FiveOuter

abbrev synth (w : I → U) (s : Set I) :=
  Fintype.linearCombination F₃ (fun i : s => w i.val)

abbrev kernel (w : I → U) (s : Set I) := (synth w s).ker

omit [FiniteDimensional F₃ U] in
theorem synthesis (w : I → U) (s : Set I) (v : s → F₃) :
    synth w s v = ∑ i : s, v i • w i.val :=
  Fintype.linearCombination_apply _ _ _

omit [FiniteDimensional F₃ U] in
theorem dim_kernel (w : I → U) (s : Set I) :
    mass w s + finrank F₃ (kernel w s) = s.ncard := by
  have hh := LinearMap.finrank_range_add_finrank_ker (synth w s)
  rw [synth,Fintype.range_linearCombination,finrank_pi,Set.fintypeCard_eq_ncard] at hh
  rw [mass,region,Set.image_eq_range]
  exact hh

omit [FiniteDimensional F₃ U] in
theorem restrict {v : s → F₃} (hv : v ∈ kernel w s) (ht : t ⊆ s)
    (hz : ∀ i : s, i.val ∉ t → v i = 0) : pull ht v ∈ kernel w t := by
  apply LinearMap.mem_ker.mpr
  refine Eq.trans ?_ (LinearMap.mem_ker.mp hv)
  rw [synthesis,synthesis]
  let e : ↥t → s := fun i => ⟨i.val,ht i.property⟩
  refine Fintype.sum_of_injective e (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
    _ _ ?_ (fun _ => rfl)
  intro k hk
  rw [hz k (fun h => hk ⟨⟨k.val,h⟩,rfl⟩),zero_smul]

omit [FiniteDimensional F₃ U] in
theorem extend (ht : t ⊆ s) {v : t → F₃} (hv : v ∈ kernel w t) :
    ∃ d ∈ kernel w s, (∀ i : s, i.val ∉ t → d i = 0) ∧ pull ht d = v := by
  let d : s → F₃ := fun i => if h : i.val ∈ t then v ⟨i.val,h⟩ else 0
  refine ⟨d,LinearMap.mem_ker.mpr ?_,fun i hi => by simp [d,hi],?_⟩
  · refine Eq.trans ?_ (LinearMap.mem_ker.mp hv)
    rw [synthesis,synthesis]
    let z : t → s := fun i => ⟨i.val,ht i.property⟩
    symm
    refine Fintype.sum_of_injective z (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
      _ _ ?_ ?_
    · intro k hk
      have h : k.val ∉ t := fun he => hk ⟨⟨k.val,he⟩,rfl⟩
      rw [show d k = 0 by simp [d,h],zero_smul]
    intro i
    rw [show d (z i) = v i by simp [d,z,i.property]]
  funext i;change d ⟨i.val,ht i.property⟩ = v i
  simp [d,i.property]

omit [FiniteDimensional F₃ U] in
theorem support (ht : t ⊆ s) (w : I → U) :
    finrank F₃ ((kernel w s).map (pull ht)) + mass w s ≤ t.ncard + mass w (s \ t) := by
  let f := pull ht
  let e := pull (show s \ t ⊆ s from Set.sdiff_subset)
  let R := kernel w s
  let H := R ⊓ f.ker
  have he : H ⊓ e.ker = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    have hf : f v = 0 := hv.1.2
    have hg : e v = 0 := hv.2
    change v = 0
    funext i
    by_cases h : i.val ∈ t
    · exact congrFun hf ⟨_,h⟩
    exact congrFun hg ⟨_,i.property,h⟩
  have hu : kernel w (s \ t) ≤ H.map e := by
    intro v hv
    obtain ⟨d,hd,hz,he⟩ := extend (s := s) Set.sdiff_subset hv
    refine ⟨d,⟨hd,LinearMap.mem_ker.mpr ?_⟩,he⟩
    funext i
    exact hz ⟨i.val,ht i.property⟩ (fun h => h.2 i.property)
  have h₁ := dim_map e H
  rw [he,finrank_bot] at h₁
  have h₂ := dim_map f R
  change finrank F₃ (R.map f) + finrank F₃ H = finrank F₃ R at h₂
  have h₃ := dim_kernel w s
  change mass w s + finrank F₃ R = _ at h₃
  change finrank F₃ (R.map f) + _ ≤ _
  have := finrank_mono hu;have := dim_kernel w (s \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

omit [FiniteDimensional F₃ U] in
theorem word_bound (hall : (words b s).range ≤ kernel w s) (ht : t ⊆ s) :
    width b t + mass w s ≤ t.ncard + mass w (s \ t) := by
  have hb : (words b t).range ≤ (kernel w s).map (pull ht) := by
    rintro _ ⟨Y,rfl⟩;exact ⟨_,hall (LinearMap.mem_range_self _ Y),rfl⟩
  have hh := finrank_mono hb
  rw [read_rank] at hh
  exact (Nat.add_le_add_right hh _).trans (support ht w)

omit [FiniteDimensional F₃ U] in
theorem shortening (hall : (words b s).range ≤ kernel w s) (ht : t ⊆ s) :
    readWidth b (focus b s t) t + mass w t ≤ t.ncard := by
  have hb : (focus b s t).map (words b t) ≤ kernel w t := by
    rintro _ ⟨Y,hY,rfl⟩
    refine restrict (hall (LinearMap.mem_range_self _ Y)) ht (fun i hi => ?_)
    exact mem_perp_hull.mp hY _ ⟨i.property,hi⟩
  unfold readWidth
  have := finrank_mono hb;have := dim_kernel w t
  omega

end FyProd

open TightRay FiveOuter FyProd

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}

namespace FyAngle

abbrev lift (a : I → M F₃) (γ : V F₃) := fun i => a i *ᵥ γ

abbrev exterior (c : I → M F₃) (P : Lines F₃) := fun i => (byCols P).mkQ (c i)

abbrev price (a c : I → M F₃) (γ : V F₃) (P : Lines F₃) (s : Set I) :=
  FyProd.cost (lift a γ) (exterior c P) s

abbrev saved (a c : I → M F₃) (γ : V F₃) (P : Lines F₃) (s : Set I) :=
  FyProd.kernel (FyProd.line (lift a γ) (exterior c P)) s

omit [Fintype I] in
theorem perp_join (S T : Family F₃) : perp (S ⊔ T) = perp S ⊓ perp T := by
  refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) ?_
  intro X hx;refine mem_perp'.mpr ?_
  rintro _ hY
  obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp hY
  rw [Matrix.add_mul,trace_add,mem_perp'.mp hx.1 _ hy,mem_perp'.mp hx.2 _ hz,add_zero]

omit [Fintype I] in
theorem exterior_rank (c : I → M F₃) (P : Lines F₃) (s : Set I) :
    mass (exterior c P) s = fyRead c P s := by
  let Q := byCols P
  have he : region (exterior c P) s = (hull c s).map Q.mkQ :=
    (mapped (u := c) (s := s) (f := Q.mkQ) (v := exterior c P) (fun _ _ => rfl)).symm
  have ha := dim_map Q.mkQ (hull c s)
  rw [ker_mkQ,inf_comm] at ha
  have hb := finrank_sup_add_finrank_inf_eq Q (hull c s)
  have hc := perp_dim (Q ⊔ hull c s)
  rw [perp_join] at hc
  have hd := perp_dim Q;have ht := read_sum c (perp Q) s
  rw [mass,he]
  change _ = readWidth c (perp Q) s
  have heq : finrank F₃ Q + finrank F₃ ((hull c s).map Q.mkQ) = finrank F₃ (Q ⊔ hull c s : Family F₃) := by
    apply Nat.add_right_cancel (m := finrank F₃ (Q ⊓ hull c s : Family F₃))
    rw [add_assoc,ha,hb]
  rw [← heq,add_assoc] at hc
  have hz := Nat.add_left_cancel (hc.trans hd.symm)
  exact Nat.add_right_cancel (hz.trans ht.symm)

theorem included (h : RulingFrame a b c s P) (hg : γ ∈ P) : (words b s).range ≤ saved a c γ P s := by
  rintro _ ⟨Y,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [synthesis]
  apply LinearMap.ext
  intro x
  have hx : dy γ x ∈ byCols P := dy_cols hg x
  have hh : (byCols P).mkQ (dy γ x * Y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (cols_sends (le_refl _) hx Y)
  rw [h.formula.output,map_sum] at hh
  rw [LinearMap.sum_apply,LinearMap.zero_apply]
  refine Eq.trans ?_ hh
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have hz : trace (a i * dy γ x) = 0 := by_contra (fun he =>
      hi ⟨⟨i,h.scope.le ⟨_,hx,he⟩⟩,rfl⟩)
    rw [hz,zero_mul,zero_smul,map_zero]
  intro i
  rw [LinearMap.smul_apply,FyProd.line,eval_term,smul_smul,map_smul,dy,mul_vecMulVec,trace_vecMulVec,
    mul_comm (words b s Y i)]
  rfl

theorem bounds (h : RulingFrame a b c s P) (hg : γ ∈ P) (hu : G ⊆ s) :
    fyDim b s G + price a c γ P G ≤ G.ncard ∧
    G.ncard + 9 + price a c γ P s ≤ fyDim b s G + price a c γ P G + s.ncard ∧
    width b G + price a c γ P s ≤ G.ncard + price a c γ P (s \ G) := by
  have hh := included h hg
  have ha := word_bound hh (show s \ G ⊆ s from Set.sdiff_subset)
  rw [Set.sdiff_sdiff_cancel_left hu] at ha
  have hb := read_drop b ⊤ s (s \ G)
  rw [Set.sdiff_sdiff_cancel_left hu,read_top,h.full,read_top,top_inf_eq] at hb
  have hc := shortening hh hu
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have := dim_perp_hull b (s \ G)
  refine ⟨?_,?_,word_bound hh hu⟩ <;> unfold fyDim focus price FyProd.cost <;> unfold focus at hc <;> omega

end FyAngle

end

section

variable {I : Type} [Fintype I]
    {P Q L : Lines F₃}
    {i : I}

/-- The projective point of a nonzero first factor. -/
abbrev fyPt (x : V F₃) : Lines F₃ := F₃ ∙ x

/-- An indexed family of products, with a chosen set of positions. -/
structure FyArray (I U : Type) [Fintype I] [AddCommGroup U] [Module F₃ U]
    [FiniteDimensional F₃ U] where
  l : I → V F₃
  w : I → U
  s : Set I
  live : ∀ i ∈ s, l i ≠ 0

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

abbrev atPt (i : I) := fyPt (h.l i)
def marks (ρ : Set (Lines F₃)) : Set I := {i ∈ h.s | h.atPt i ∈ ρ}
def g (P : Lines F₃) : Set I := {i ∈ h.s | h.atPt i = P}
def band (L : Lines F₃) : Set I := {i ∈ h.s | h.l i ∈ L}

abbrev W (G : Set I) := region h.w G
abbrev S (G : Set I) := products h.l h.w G
abbrev b (G : Set I) := mass h.w G
abbrev d (G : Set I) := FyProd.cost h.l h.w G
abbrev k := h.d h.s
abbrev r := h.b h.s

abbrev a (P : Lines F₃) := h.b (h.g P)
abbrev m (P : Lines F₃) := (h.g P).ncard
def p (P : Lines F₃) := h.r - h.b (h.s \ h.g P)
def t (P : Lines F₃) := h.k - h.d (h.s \ h.g P)
def o (P : Lines F₃) := h.a P - h.p P
def part (P : Lines F₃) := h.a P - h.t P
def points : Set (Lines F₃) := {P | 0 < h.a P}
abbrev off := h.s \ h.marks h.points

theorem g_in (P : Lines F₃) : h.g P ⊆ h.s := fun _ hi => hi.1

theorem pt_dim (hi : i ∈ h.s) : finrank F₃ (h.atPt i) = 1 :=
  finrank_span_singleton (h.live _ hi)

theorem g_one (hi : i ∈ h.g P) : finrank F₃ P = 1 := hi.2 ▸ h.pt_dim hi.1

theorem in_g (hi : i ∈ h.s) : i ∈ h.g (h.atPt i) := ⟨hi,rfl⟩

theorem g_le (hi : i ∈ h.g P) : h.l i ∈ P :=
  hi.2 ▸ mem_span_singleton_self _

theorem g_of (hi : i ∈ h.s) (hp : finrank F₃ P = 1) (hl : h.l i ∈ P) : i ∈ h.g P :=
  ⟨hi,Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hl)
    ((h.pt_dim hi).trans hp.symm)⟩

theorem g_disj (hn : P ≠ Q) : Disjoint (h.g P) (h.g Q) :=
  Set.disjoint_left.mpr fun _ hi hj => hn (hi.2.symm.trans hj.2)

theorem g_band (hp : finrank F₃ P = 1) : h.g P = h.band P :=
  Set.ext fun _ => ⟨fun hi => ⟨hi.1,h.g_le hi⟩,fun hi => h.g_of hi.1 hp hi.2⟩

theorem band_in (P : Lines F₃) : h.band P ⊆ h.s := fun _ hi => hi.1

theorem in_band (hp : P ≤ L) : h.g P ⊆ h.band L :=
  fun _ hi => ⟨hi.1,hp (h.g_le hi)⟩

theorem out_band (hp : ¬ P ≤ L) : h.g P ⊆ h.s \ h.band L := by
  intro i hi;refine ⟨hi.1,fun hn => hp ?_⟩
  rw [← hi.2];exact (span_singleton_le_iff_mem _ _).mpr hn.2

theorem band_pt (hi : i ∈ h.s) : h.atPt i ≤ L ↔ i ∈ h.band L :=
  ⟨fun he => h.in_band he (h.in_g hi),fun he => (span_singleton_le_iff_mem _ _).mpr he.2⟩

theorem marks_in (ρ : Set (Lines F₃)) : h.marks ρ ⊆ h.s := fun _ hi => hi.1

theorem marks_le (hρ : ρ ⊆ σ) : h.marks ρ ⊆ h.marks σ :=
  fun _ hi => ⟨hi.1,hρ hi.2⟩

theorem marks_g (hp : P ∈ ρ) : h.g P ⊆ h.marks ρ :=
  fun _ hi => ⟨hi.1,hi.2.symm ▸ hp⟩

theorem marks_none : h.marks ∅ = ∅ := by ext;simp [marks]

theorem marks_one (P : Lines F₃) : h.marks {P} = h.g P := rfl

theorem marks_add (P : Lines F₃) (ρ : Set (Lines F₃)) :
    h.marks (insert P ρ) = h.g P ∪ h.marks ρ := by ext;simp [marks,g,and_or_left]

theorem marks_union (ρ σ : Set (Lines F₃)) :
    h.marks (ρ ∪ σ) = h.marks ρ ∪ h.marks σ := by ext;simp [marks,and_or_left]

theorem marks_diff (ρ σ : Set (Lines F₃)) :
    h.marks (ρ \ σ) = h.marks ρ \ h.marks σ := by
  ext i;simp only [marks,Set.mem_ofPred,Set.mem_sdiff];tauto

theorem marks_disj (hh : Disjoint ρ σ) : Disjoint (h.marks ρ) (h.marks σ) :=
  Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp hh hi.2 hj.2

theorem marks_omit (hp : P ∉ ρ) : Disjoint (h.g P) (h.marks ρ) :=
  h.marks_disj (Set.disjoint_singleton_left.mpr hp)

end FyArray

end

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

theorem bmono (ht : t ⊆ s) : h.b t ≤ h.b s := m_mono _ ht
theorem dmono (ht : t ⊆ s) : h.d t ≤ h.d s := m_mono _ ht
theorem bmax (G : Set I) : h.b G ≤ G.ncard := m_max _ _
theorem badd (s t : Set I) : h.b (s ∪ t) ≤ h.b s + h.b t := subadd _ _ _
theorem dadd (s t : Set I) : h.d (s ∪ t) ≤ h.d s + h.d t := subadd _ _ _
theorem bmod (s t : Set I) : h.b (s ∪ t) + h.b (s ∩ t) ≤ h.b s + h.b t := submod _ _ _
theorem dmod (s t : Set I) : h.d (s ∪ t) + h.d (s ∩ t) ≤ h.d s + h.d t := submod _ _ _

theorem excess_mono (ht : t ⊆ s) (hs : s ⊆ h.s) : h.d t + h.b s ≤ h.d s + h.b t :=
  increase (fun _ hi => h.live _ (hs hi)) _ ht

theorem excess (ht : t ⊆ h.s) : h.d t + h.r ≤ h.k + h.b t := h.excess_mono ht Set.Subset.rfl

theorem cost_ge (ht : t ⊆ h.s) : h.b t ≤ h.d t := lower (fun _ hi => h.live _ (ht hi)) _

theorem minRank : h.r ≤ h.k := h.cost_ge Set.Subset.rfl

theorem by_size (P : Lines F₃) : h.a P ≤ h.m P := h.bmax _

theorem point_nonempty (hp : P ∈ h.points) : (h.g P).Nonempty :=
  (Set.ncard_pos (s := _)).mp ((show 0 < h.a P from hp).trans_le (h.by_size _))

theorem point_dim (hp : P ∈ h.points) : finrank F₃ P = 1 := by
  obtain ⟨_,hi⟩ := h.point_nonempty hp;exact h.g_one hi

theorem g_rank (P : Lines F₃) : h.d (h.g P) = h.a P := by
  rcases (h.g P).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · rw [a,h0];exact (FyProd.zero _).trans (FyProd.zero _).symm
  exact point (fun _ hj => h.live _ (h.g_in _ hj)) (p := h.l i)
    (fun _ hj => by change _ ∈ h.atPt i;rw [hi.2];exact h.g_le hj) _

theorem g_project (P : Lines F₃) : h.a P + h.b (h.s \ h.g P) ≤ h.k := by
  rw [← h.g_rank]
  rcases (h.g P).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · have hh : h.d ∅ = 0 := FyProd.zero _
    rw [h0,hh,Set.sdiff_empty,zero_add];exact h.minRank
  refine through (h.live _ hi.1) (fun _ hj => by change _ ∈ h.atPt i;rw [hi.2];exact h.g_le hj)
    (fun j hj he => hj.2 ?_) (h.g_in P) Set.sdiff_subset _
  exact h.g_of hj.1 (h.g_one hi) (by rw [← hi.2];exact he)

theorem p_eq (P : Lines F₃) : h.p P + h.b (h.s \ h.g P) = h.r :=
  Nat.sub_add_cancel (h.bmono Set.sdiff_subset)

theorem t_eq (P : Lines F₃) : h.t P + h.d (h.s \ h.g P) = h.k :=
  Nat.sub_add_cancel (h.dmono Set.sdiff_subset)

theorem p_t (P : Lines F₃) : h.p P ≤ h.t P := by
  have ha := h.excess (show h.s \ h.g P ⊆ h.s from Set.sdiff_subset)
  unfold p t k r at *;omega

theorem t_a (P : Lines F₃) : h.t P ≤ h.a P := by
  have hh := h.dadd (h.g P) (h.s \ h.g P)
  rw [Set.union_sdiff_cancel (h.g_in P),h.g_rank] at hh
  unfold t k;omega

theorem ptam (P : Lines F₃) : h.p P ≤ h.t P ∧ h.t P ≤ h.a P ∧ h.a P ≤ h.m P :=
  ⟨h.p_t P,h.t_a P,h.by_size P⟩

theorem overlap (P : Lines F₃) : h.o P + h.p P = h.a P :=
  Nat.sub_add_cancel ((h.p_t _).trans (h.t_a _))

theorem participate (P : Lines F₃) : h.part P + h.t P = h.a P :=
  Nat.sub_add_cancel (h.t_a _)

theorem o_bound (P : Lines F₃) : h.o P + h.r ≤ h.k := by
  rw [← h.p_eq P,← add_assoc,h.overlap];exact h.g_project P

theorem inactive (P : Lines F₃) : P ∉ h.points ↔ h.a P = 0 :=
  Nat.not_lt.trans (Nat.le_zero)

theorem discard (hi : i ∈ h.off) : h.w i = 0 := by
  have hp := (h.inactive (h.atPt i)).mp (fun h => hi.2 ⟨hi.1,h⟩)
  exact FyProd.null.mp hp _ (h.in_g hi.1)

theorem b_off : h.b h.off = 0 := FyProd.null.mpr (fun _ hi => h.discard hi)

theorem d_off : h.d h.off = 0 := by
  refine FyProd.null.mpr ?_
  intro i hi
  rw [FyProd.line,h.discard hi,map_zero]

def total (ρ : Set (Lines F₃)) (f : Lines F₃ → ℕ) := ∑ x ∈ ρ.toFinset, f x

section

variable {f g' : Lines F₃ → ℕ} {n : ℕ}

theorem nil (f : Lines F₃ → ℕ) : total ∅ f = 0 := by simp [total]

theorem plus (hp : P ∉ ρ) (f : Lines F₃ → ℕ) : total (insert P ρ) f = f P + total ρ f := by
  simp [total,Set.toFinset_insert,hp]

theorem concat (hd : Disjoint ρ σ) (f : Lines F₃ → ℕ) :
    total (ρ ∪ σ) f = total ρ f + total σ f := by
  unfold total
  have hh : Disjoint ρ.toFinset σ.toFinset := Set.disjoint_toFinset.mpr hd
  rw [Set.toFinset_union,Finset.sum_union hh]

theorem diff (hρ : ρ ⊆ σ) (f : Lines F₃ → ℕ) :
    total ρ f + total (σ \ ρ) f = total σ f := by
  rw [← concat Set.disjoint_sdiff_right,Set.union_sdiff_cancel hρ]

theorem total_le (hfg : ∀ P ∈ ρ, f P ≤ g' P) : total ρ f ≤ total ρ g' :=
  Finset.sum_le_sum (fun _ hp => hfg _ (Set.mem_toFinset.mp hp))

theorem total_mono (hρ : ρ ⊆ σ) (f : Lines F₃ → ℕ) : total ρ f ≤ total σ f :=
  (Nat.le_add_right _ _).trans (diff hρ f).le

theorem total_const (ρ : Set (Lines F₃)) (n : ℕ) :
    total ρ (fun _ => n) = ρ.ncard * n := by
  rw [total,sum_const,Set.toFinset_card,Set.fintypeCard_eq_ncard,smul_eq_mul]

theorem total_add (ρ : Set (Lines F₃)) (f g' : Lines F₃ → ℕ) :
    total ρ (fun P => f P + g' P) = total ρ f + total ρ g' := Finset.sum_add_distrib

theorem total_mul (ρ : Set (Lines F₃)) (n : ℕ) (f : Lines F₃ → ℕ) :
    total ρ (fun P => n * f P) = n * total ρ f := (Finset.mul_sum _ _ _).symm

theorem total_eq (hfg : ∀ P ∈ ρ, f P = g' P) : total ρ f = total ρ g' :=
  le_antisymm (total_le fun P hp => (hfg P hp).le) (total_le fun P hp => (hfg P hp).ge)

theorem each_le (h : ∀ P ∈ ρ, f P ≤ n) : total ρ f ≤ ρ.ncard * n :=
  (total_le h).trans (total_const ρ n).le

theorem le_each (h : ∀ P ∈ ρ, n ≤ f P) : ρ.ncard * n ≤ total ρ f :=
  (total_const ρ n).ge.trans (total_le h)

theorem some_lt (h : total ρ f < total ρ g') : ∃ P ∈ ρ, f P < g' P := by
  by_contra! hh
  exact Nat.not_lt_of_ge (total_le hh) h

theorem tally (ρ : Set (Lines F₃)) : (h.marks ρ).ncard = total ρ h.m := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [h.marks_none,nil,Set.ncard_empty]
  | insert hn _ ih => rw [h.marks_add,Set.ncard_union_eq (h.marks_omit hn),plus hn,ih]

theorem population : total h.points h.m + h.off.ncard = h.s.ncard := by
  rw [← h.tally,off,add_comm]
  exact Set.ncard_sdiff_add_ncard_of_subset (h.marks_in _)

theorem on_d : h.d (h.marks h.points) = h.k := by
  have hh := h.dadd (h.marks h.points) h.off
  rw [h.d_off,Nat.add_zero,off,Set.union_sdiff_cancel (h.marks_in _)] at hh
  exact le_antisymm (h.dmono (h.marks_in _)) hh

theorem on_b : h.b (h.marks h.points) = h.r := by
  have hh := h.badd (h.marks h.points) h.off
  rw [h.b_off,Nat.add_zero,off,Set.union_sdiff_cancel (h.marks_in _)] at hh
  exact le_antisymm (h.bmono (h.marks_in _)) hh

theorem d_total (ρ : Set (Lines F₃)) : h.d (h.marks ρ) ≤ total ρ h.a := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [h.marks_none,nil];exact (FyProd.zero _).le
  | @insert P ρ hn _ ih =>
    rw [h.marks_add,plus hn,← h.g_rank P]
    exact (h.dadd _ _).trans (Nat.add_le_add_left ih _)

theorem b_total (ρ : Set (Lines F₃)) : h.b (h.marks ρ) ≤ total ρ h.a :=
  (h.cost_ge (h.marks_in _)).trans (h.d_total _)

end

omit [Fintype I] in
theorem drop_bound {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    (w : I → B) (ht : t ⊆ s) (hu : u ⊆ t) :
    mass w s + mass w (t \ u) ≤ mass w t + mass w (s \ u) := by
  have hh := submod w t (s \ u)
  have he : t ∪ s \ u = s := by
    refine le_antisymm (Set.union_subset ht Set.sdiff_subset) ?_
    intro i hi;exact or_iff_not_imp_left.mpr fun hn => ⟨hi,fun hh => hn (hu hh)⟩
  rw [he,← Set.inter_sdiff_assoc,Set.inter_eq_self_of_subset_left ht] at hh
  exact hh

theorem drop_total {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    (w : I → B) {f : Lines F₃ → ℕ} (hf : ∀ P, f P + mass w (h.s \ h.g P) = mass w h.s)
    (ht : t ⊆ h.s) (hu : h.marks ρ ⊆ t) :
    total ρ f + mass w (t \ h.marks ρ) ≤ mass w t := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on generalizing t with
  | empty => rw [nil,h.marks_none,Set.sdiff_empty,zero_add]
  | @insert P ρ hp _ ih =>
    rw [h.marks_add] at hu ⊢
    obtain ⟨he,hv⟩ := Set.union_subset_iff.mp hu
    have hh := drop_bound w ht he
    have hw := ih (t := t \ h.g P) (Set.sdiff_subset.trans ht)
      (fun i hi => ⟨hv hi,fun hn => Set.disjoint_left.mp (h.marks_omit hp) hn hi⟩)
    rw [plus hp,← Set.sdiff_sdiff]
    have := hf P;omega

theorem p_total (ht : t ⊆ h.s) (hu : h.marks ρ ⊆ t) :
    total ρ h.p + h.b (t \ h.marks ρ) ≤ h.b t :=
  h.drop_total _ h.p_eq ht hu

theorem t_total (ht : t ⊆ h.s) (hu : h.marks ρ ⊆ t) :
    total ρ h.t + h.d (t \ h.marks ρ) ≤ h.d t :=
  h.drop_total _ h.t_eq ht hu

theorem p_max (ρ : Set (Lines F₃)) : total ρ h.p ≤ h.b (h.marks ρ) :=
  (Nat.le_add_right _ _).trans (h.p_total (h.marks_in _) Set.Subset.rfl)

theorem t_max (ρ : Set (Lines F₃)) : total ρ h.t ≤ h.d (h.marks ρ) :=
  (Nat.le_add_right _ _).trans (h.t_total (h.marks_in _) Set.Subset.rfl)

theorem d_exact (hf : ∀ P ∈ ρ, h.t P = h.a P) : h.d (h.marks ρ) = total ρ h.a :=
  le_antisymm (h.d_total _) ((total_eq hf).ge.trans (h.t_max _))

theorem b_exact (hf : ∀ P ∈ ρ, h.p P = h.a P) : h.b (h.marks ρ) = total ρ h.a :=
  le_antisymm (h.b_total _) ((total_eq hf).ge.trans (h.p_max _))

theorem k_exact (hf : ∀ P ∈ h.points, h.t P = h.a P) : h.k = total h.points h.a :=
  h.on_d.symm.trans (h.d_exact hf)

theorem r_exact (hf : ∀ P ∈ h.points, h.p P = h.a P) : h.r = total h.points h.a :=
  h.on_b.symm.trans (h.b_exact hf)

theorem minimal (he : h.k ≤ h.r) (P : Lines F₃) : h.p P = h.a P ∧ h.t P = h.a P := by
  have := h.o_bound P;have := h.overlap P;have := h.ptam P;omega

theorem bump_t (ht : t ⊆ h.s) (hu : h.g P ⊆ t) :
    h.t P + h.d (t \ h.g P) ≤ h.d t := by
  have hh := drop_bound (line h.l h.w) ht hu
  have := h.t_eq P;unfold k d FyProd.cost at *;omega

abbrev transform (f : U →ₗ[F₃] B) : FyArray I B :=
  ⟨h.l,f ∘ h.w,h.s,h.live⟩

abbrev applySecond (f : U →ₗ[F₃] B) : Mat U →ₗ[F₃] Mat B :=
  LinearMap.compRight F₃ f

theorem W_transform (f : U →ₗ[F₃] B) (t : Set I) :
    (h.transform f).W t = (h.W t).map f :=
  (mapped (f := f) (u := h.w) (v := f ∘ h.w) (s := t) (fun _ _ => rfl)).symm

theorem S_transform (f : U →ₗ[F₃] B) (t : Set I) :
    (h.transform f).S t = (h.S t).map (applySecond f) := by
  refine (mapped (f := applySecond f) (u := line h.l h.w) (v := line h.l (f ∘ h.w)) (s := t) ?_).symm
  intro i _
  apply LinearMap.ext
  intro x
  exact map_smul f (h.l i ⬝ᵥ x) (h.w i)

theorem b_transform (f : U →ₗ[F₃] B) (t : Set I) :
    (h.transform f).b t + finrank F₃ (h.W t ⊓ f.ker : Submodule F₃ U) = h.b t := by
  change finrank F₃ ((h.transform f).W t) + _ = _
  rw [h.W_transform]
  exact dim_map _ _

theorem d_transform (f : U →ₗ[F₃] B) (t : Set I) :
    (h.transform f).d t + finrank F₃ (h.S t ⊓ (applySecond f).ker : Plane U) = h.d t := by
  change finrank F₃ ((h.transform f).S t) + _ = _
  rw [h.S_transform]
  exact dim_map _ _

theorem b_comp (f : U →ₗ[F₃] B) (ht : t ⊆ s) :
    (h.transform f).b s + h.b t ≤ h.b s + (h.transform f).b t := by
  rw [← h.b_transform f s,← h.b_transform f t]
  have hh := finrank_mono (inf_le_inf_left f.ker (mono h.w ht))
  rw [inf_comm f.ker,inf_comm f.ker] at hh
  unfold W
  omega

theorem d_comp (f : U →ₗ[F₃] B) (ht : t ⊆ s) :
    (h.transform f).d s + h.d t ≤ h.d s + (h.transform f).d t := by
  rw [← h.d_transform f s,← h.d_transform f t]
  have hh : finrank F₃ (h.S t ⊓ (applySecond f).ker : Plane U) ≤
      finrank F₃ (h.S s ⊓ (applySecond f).ker : Plane U) :=
    finrank_mono (inf_le_inf_right _ (mono _ ht))
  omega

theorem a_comp (f : U →ₗ[F₃] B) (P : Lines F₃) : (h.transform f).a P ≤ h.a P :=
  (Nat.le_add_right _ _).trans (h.b_transform f (h.g P)).le

theorem p_comp (f : U →ₗ[F₃] B) (P : Lines F₃) : (h.transform f).p P ≤ h.p P := by
  have hh := h.b_comp f (show h.s \ h.g P ⊆ h.s from Set.sdiff_subset)
  change (h.transform f).r + _ ≤ h.r + (h.transform f).b ((h.transform f).s \ (h.transform f).g P) at hh
  unfold p;omega

theorem t_comp (f : U →ₗ[F₃] B) (P : Lines F₃) : (h.transform f).t P ≤ h.t P := by
  have hh := h.d_comp f (show h.s \ h.g P ⊆ h.s from Set.sdiff_subset)
  change (h.transform f).k + _ ≤ h.k + (h.transform f).d ((h.transform f).s \ (h.transform f).g P) at hh
  unfold t;omega

abbrev reduce (G : Set I) := h.transform (h.W G).mkQ

theorem reduced_b (G t : Set I) :
    (h.reduce G).b t + finrank F₃ (h.W t ⊓ h.W G : Submodule F₃ U) = h.b t := by
  have hh := h.b_transform (h.W G).mkQ t
  rwa [ker_mkQ] at hh

theorem reduced_r (ht : G ⊆ h.s) : (h.reduce G).r + h.b G = h.r := by
  have hh := h.reduced_b G h.s
  rwa [inf_eq_right.mpr (mono h.w ht)] at hh

theorem reduced_k (ht : G ⊆ h.s) : (h.reduce G).k + h.d G ≤ h.k := by
  have hh : (h.reduce G).b G = 0 := by
    have := h.reduced_b G G
    rw [inf_idem] at this
    change (h.reduce G).b G + h.b G = h.b G at this
    omega
  have hz : (h.reduce G).d G = 0 := by
    refine FyProd.null.mpr ?_
    intro i hi
    rw [line,FyProd.null.mp hh i hi,map_zero]
  have hu := h.d_comp (h.W G).mkQ ht
  change (h.reduce G).k + _ ≤ h.k + (h.reduce G).d G at hu
  rwa [hz,add_zero] at hu

theorem axis (hp : finrank F₃ P = 1) : ∃ x, x ≠ 0 ∧ P = fyPt x := by
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim hp.ge
  exact ⟨x,hx0,(Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hx0).trans hp.symm)).symm⟩

theorem form (hl : finrank F₃ L = 2) : ∃ x : V F₃, x ≠ 0 ∧ ∀ y, y ∈ L ↔ y ⬝ᵥ x = 0 := by
  obtain ⟨x,hx0,hx⟩ := axis (P := normal L) (by have := normal_dim L;omega)
  refine ⟨x,hx0,fun y => ?_⟩
  rw [← normal_normal L,hx,normal_mem]
  refine ⟨fun h => h _ (mem_span_singleton_self _),?_⟩
  intro h z hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
  rw [dotProduct_smul,h,smul_zero]

theorem band_sep (hl : finrank F₃ L = 2) (ht : t ⊆ h.band L)
    (hu : u ⊆ h.s \ h.band L) : h.d t + h.b u ≤ h.d (t ∪ u) := by
  obtain ⟨x,_,hx⟩ := form hl
  exact project (fun _ hi => (hx _).mp (ht hi).2)
    (fun _ hi he => (hu hi).2 ⟨(hu hi).1,(hx _).mpr he⟩)
    Set.subset_union_left Set.subset_union_right h.w

theorem band_project (hl : finrank F₃ L = 2) : h.d (h.band L) + h.b (h.s \ h.band L) ≤ h.k := by
  have hh := h.band_sep hl Set.Subset.rfl Set.Subset.rfl
  rwa [Set.union_sdiff_cancel (h.band_in _)] at hh

theorem band_add (hl : finrank F₃ L = 2) (ht : t ⊆ h.band L) (hp : ¬ P ≤ L) :
    h.d (t ∪ h.g P) = h.d t + h.a P :=
  le_antisymm (by rw [← h.g_rank];exact h.dadd _ _) (h.band_sep hl ht (h.out_band hp))

theorem pair_add (hp : finrank F₃ P = 1) (_hq : finrank F₃ Q = 1) (hn : P ≠ Q) :
    h.d (h.g P ∪ h.g Q) = h.a P + h.a Q := by
  refine le_antisymm (by rw [← h.g_rank,← h.g_rank];exact h.dadd _ _) ?_
  obtain ⟨p,hp0,rfl⟩ := axis hp
  rw [← h.g_rank (fyPt p)]
  refine through hp0 (fun _ hi => h.g_le hi) (fun i hi he => hn ?_)
    Set.subset_union_left Set.subset_union_right h.w
  exact ((h.g_of hi.1 hp he).2.symm.trans hi.2)

theorem reduce_keeps (hg : G ⊆ h.s) (hd : Disjoint (h.g P) G) :
    (h.reduce G).p P = h.p P := by
  have ht : h.W G ≤ h.W (h.s \ h.g P) :=
    mono _ (fun i hi => ⟨hg hi,fun hn => Set.disjoint_left.mp hd hn hi⟩)
  have he := h.reduced_b G (h.s \ h.g P)
  rw [inf_eq_right.mpr ht] at he
  have hh := (h.reduce G).p_eq P
  change _ + (h.reduce G).b (h.s \ h.g P) = _ at hh
  change _ + h.b G = _ at he
  have := h.p_eq P;have := h.reduced_r hg;omega

theorem reduce_kill (hp : h.g P ⊆ G) : (h.reduce G).a P = 0 := by
  have hh := h.reduced_b G (h.g P)
  rw [inf_eq_left.mpr (mono _ hp)] at hh
  change (h.reduce G).a P + h.a P = h.a P at hh
  omega

theorem reduce_loss (hg : G ⊆ h.s) (ht : t ⊆ h.s) :
    (h.reduce G).k + h.d (G ∪ t) ≤ h.k + (h.reduce G).d t := by
  have hz : (h.reduce G).d G = 0 := by
    refine FyProd.null.mpr fun i hi => ?_
    have he : (h.reduce G).w i = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (FyProd.mem h.w hi)
    rw [line,he,map_zero]
  have hh := (h.reduce G).dadd G t
  rw [hz,zero_add] at hh
  have hh' := h.d_comp (h.W G).mkQ (Set.union_subset hg ht)
  exact hh'.trans (Nat.add_le_add_left hh _)

theorem reduce_loss_line (hl : finrank F₃ L = 2) (hp : ¬ P ≤ L) :
    (h.reduce (h.band L)).k + h.d (h.band L) + h.a P ≤ h.k + (h.reduce (h.band L)).a P := by
  have hh := h.reduce_loss (h.band_in L) (h.g_in P)
  rw [h.band_add hl Set.Subset.rfl hp,← add_assoc] at hh
  rw [← (h.reduce (h.band L)).g_rank]
  exact hh

def Peak (P : Lines F₃) := h.a P + h.b (h.s \ h.g P) = h.k

theorem peak_iff (P : Lines F₃) : h.Peak P ↔ h.o P + h.r = h.k := by
  rw [← h.p_eq P,← add_assoc,h.overlap];rfl

theorem peak_outer (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (ht : t ⊆ h.s \ h.g P) : h.d (h.g P ∪ t) = h.a P + h.b t := by
  obtain ⟨p,hp0,rfl⟩ := axis h1
  obtain ⟨x,hx⟩ := dual hp0
  let G := h.g (fyPt p)
  let L := fold x p ∘ h.l
  let f := (fold p x).lcomp F₃ U
  have hn : ∀ i ∈ h.s \ G, L i ≠ 0 := by
    intro i hi he
    exact hi.2 (h.g_of hi.1 h1 ((fold_zero hx).mp he))
  have hk : h.S G ≤ f.ker := hidden hx (fun _ hi => h.g_le hi) h.w
  have cut (s : Set I) : FyProd.cost L h.w s + finrank F₃ (h.S s ⊓ f.ker : Plane U) = h.d s := by
    have hh := dim_map ((fold p x).lcomp F₃ U) (products h.l h.w s)
    rw [folded] at hh
    exact hh
  have hh : h.a (fyPt p) ≤ finrank F₃ (h.S h.s ⊓ f.ker : Plane U) := by
    rw [← h.g_rank]
    exact finrank_mono (le_inf (mono _ (h.g_in _)) hk)
  have he : FyProd.cost L h.w (h.s \ G) ≤ FyProd.cost L h.w h.s := m_mono _ Set.sdiff_subset
  have ha : h.b (h.s \ G) ≤ FyProd.cost L h.w (h.s \ G) := lower hn _
  have hb : FyProd.cost L h.w t + h.b (h.s \ G) ≤ FyProd.cost L h.w (h.s \ G) + h.b t :=
    increase hn h.w ht
  have hc : FyProd.cost L h.w (G ∪ t) ≤ FyProd.cost L h.w t := by
    have hz : FyProd.cost L h.w G = 0 := by
      refine FyProd.null.mpr fun i hi => ?_
      rw [line,show L i = 0 from (fold_zero hx).mpr (h.g_le hi)]
      apply LinearMap.ext
      intro z;rw [eval_term,zero_dotProduct,zero_smul,LinearMap.zero_apply]
    have := subadd (line L h.w) G t
    change _ ≤ FyProd.cost L h.w G + _ at this
    rwa [hz,zero_add] at this
  have hd : finrank F₃ (h.S (G ∪ t) ⊓ f.ker : Plane U) =
      finrank F₃ (h.S h.s ⊓ f.ker : Plane U) := by
    apply le_antisymm
    · exact finrank_mono (inf_le_inf_right _ (mono _ (Set.union_subset
        (h.g_in _) (ht.trans Set.sdiff_subset))))
    have he' : h.a (fyPt p) ≤ finrank F₃ (h.S (G ∪ t) ⊓ f.ker : Plane U) := by
      rw [← h.g_rank];exact finrank_mono (le_inf (mono _ Set.subset_union_left) hk)
    have h₀ := cut h.s
    change h.a (fyPt p) + h.b (h.s \ G) = h.d h.s at hp
    omega
  have hx' : h.b t ≤ FyProd.cost L h.w t := lower (fun _ hi => hn _ (ht hi)) _
  have hy : FyProd.cost L h.w t ≤ FyProd.cost L h.w (G ∪ t) := m_mono _ Set.subset_union_right
  have h₀ := cut h.s;have h₁ := cut (G ∪ t)
  change h.a (fyPt p) + h.b (h.s \ G) = h.d h.s at hp
  change h.d (G ∪ t) = _
  omega

theorem transverse (hl : finrank F₃ L = 2) (hp : ¬ P ≤ L) :
    h.d (h.band L) + h.o P + h.r ≤ h.k + h.b (h.band L) := by
  let e := h.reduce (h.band L)
  have he : e.p P = h.p P :=
    h.reduce_keeps (h.band_in _) (Set.disjoint_left.mpr fun _ hi => (h.out_band hp hi).2)
  have ha := e.o_bound P
  have hb := e.overlap P
  have hc := h.overlap P
  have hd : e.r + h.b (h.band L) = h.r := h.reduced_r (h.band_in _)
  have hf : e.k + h.d (h.band L) + h.a P ≤ h.k + e.a P := h.reduce_loss_line hl hp
  omega

theorem peak_set (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (ht : t ⊆ h.s) (hu : h.g P ⊆ t) : h.d t = h.a P + h.b (t \ h.g P) := by
  have hh := h.peak_outer hp h1 (show t \ h.g P ⊆ h.s \ h.g P from
    fun _ hi => ⟨ht hi.1,hi.2⟩)
  rwa [Set.union_sdiff_cancel hu] at hh

abbrev segment (L P : Lines F₃) := h.band L \ h.g P

theorem peak_split (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hl : finrank F₃ L = 2) (hu : P ≤ L) :
    h.b (h.segment L P) + h.b (h.s \ h.band L) = h.b (h.s \ h.g P) := by
  have hh := h.band_project hl
  rw [h.peak_set hp h1 (h.band_in _) (h.in_band hu)] at hh
  have he : h.s \ h.g P = h.segment L P ∪ (h.s \ h.band L) := by
    ext i
    refine ⟨fun hi => or_iff_not_imp_right.mpr fun hn => ?_,fun hi => ?_⟩
    · exact ⟨by_contra (fun he => hn ⟨hi.1,he⟩),hi.2⟩
    exact hi.elim (fun hs => ⟨h.band_in _ hs.1,hs.2⟩)
      (fun hs => ⟨hs.1,fun hg => hs.2 (h.in_band hu hg)⟩)
  apply le_antisymm
  · unfold Peak at hp;unfold segment;omega
  rw [he];exact h.badd _ _

theorem peak_mark (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hl : finrank F₃ L = 2) (hu : P ≤ L) (hv : Q ≤ L) (hn : P ≠ Q) :
    h.t Q + h.b (h.segment L P \ h.g Q) = h.b (h.segment L P) := by
  have he := h.peak_split hp h1 hl hu
  have hs : h.g Q ⊆ h.segment L P :=
    fun _ hi => ⟨h.in_band hv hi,fun hj => Set.disjoint_left.mp (h.g_disj hn) hj hi⟩
  have hu' := h.peak_set hp h1 (show h.s \ h.g Q ⊆ h.s from Set.sdiff_subset)
    (show h.g P ⊆ h.s \ h.g Q from
      fun _ hi => ⟨hi.1,Set.disjoint_left.mp (h.g_disj hn) hi⟩)
  have hsub : (h.s \ h.g Q) \ h.g P ⊆ (h.segment L P \ h.g Q) ∪ (h.s \ h.band L) := by
    intro i hi
    by_cases h : i ∈ h.band L
    · exact Or.inl ⟨⟨h,hi.2⟩,hi.1.2⟩
    exact Or.inr ⟨hi.1.1,h⟩
  have hx := (h.bmono hsub).trans (h.badd _ _)
  have hy : h.segment L P ⊆ h.s \ h.g P :=
    fun _ hi => ⟨h.band_in _ hi.1,hi.2⟩
  have hz := drop_bound h.w hy hs
  rw [show (h.s \ h.g P) \ h.g Q = (h.s \ h.g Q) \ h.g P by rw [Set.sdiff_sdiff,Set.union_comm,← Set.sdiff_sdiff]] at hz
  have := h.t_eq Q;unfold Peak at hp;unfold b at *
  omega

theorem peak_part (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hl : finrank F₃ L = 2) (hu : P ≤ L) (hv : Q ≤ L) (hn : P ≠ Q)
    (hq : finrank F₃ Q = 1) :
    h.part Q + h.b (h.band L) ≤ h.d (h.band L) := by
  have he := h.peak_mark hp h1 hl hu hv hn
  have hi := h.participate Q
  have hsub : h.g Q ⊆ h.segment L P :=
    fun _ hj => ⟨h.in_band hv hj,fun hi => Set.disjoint_left.mp (h.g_disj hn) hi hj⟩
  have hh : h.a Q + h.b (h.segment L P \ h.g Q) ≤ h.d (h.segment L P) := by
    obtain ⟨q,hq0,rfl⟩ := axis hq
    rw [← h.g_rank]
    exact through hq0 (fun _ hj => h.g_le hj) (fun _ hj hu =>
      hj.2 (h.g_of (h.band_in _ hj.1.1) hq hu)) hsub Set.sdiff_subset h.w
  have := h.excess_mono (show h.segment L P ⊆ h.band L from Set.sdiff_subset) (h.band_in _)
  omega

theorem part_active (hp : h.t P < h.a P) : P ∈ h.points := Nat.zero_lt_of_lt hp

theorem two_parts (hp : h.t P < h.a P) : ∃ Q, P ≠ Q ∧ h.t Q < h.a Q := by
  by_contra! hno
  have hh : ∀ Q ∈ h.points \ {P}, h.t Q = h.a Q :=
    fun Q hQ => le_antisymm (h.t_a _) (hno Q (Ne.symm hQ.2))
  have hu := h.t_total Set.Subset.rfl (h.marks_in (h.points \ {P}))
  rw [total_eq hh] at hu
  have hs' : h.g P ⊆ h.s \ h.marks (h.points \ {P}) :=
    fun _ hi => ⟨hi.1,fun he => he.2.2 hi.2⟩
  have ha := h.dmono hs'
  rw [h.g_rank] at ha
  have hv : h.s \ h.g P ⊆ h.marks (h.points \ {P}) ∪ h.off := by
    intro i hi
    by_cases hm : h.atPt i ∈ h.points
    · exact Or.inl ⟨hi.1,hm,fun he => hi.2 ⟨hi.1,he⟩⟩
    exact Or.inr ⟨hi.1,fun he => hm he.2⟩
  have hw := (h.dmono hv).trans (h.dadd _ _)
  rw [h.d_exact hh,h.d_off] at hw
  change _ ≤ h.k at hu
  have := h.t_eq P;omega

theorem join_dim (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (hn : P ≠ Q) :
    finrank F₃ (P ⊔ Q : Lines F₃) = 2 := by
  obtain ⟨p,hp0,rfl⟩ := axis hp
  obtain ⟨q,hq0,rfl⟩ := axis hq
  have hh : Apart F₃ p q :=
    ⟨hp0,fun h => hn (Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr h) (hq.trans hp.symm)).symm⟩
  exact hh.dim

theorem codim_one (he : h.k ≤ h.r + 1) (hp : h.t P < h.a P) :
    ∃ L : Lines F₃, finrank F₃ L = 2 ∧ P ≤ L ∧ h.d (h.band L) = h.b (h.band L) + 1 ∧
      ∀ Q, ¬ Q ≤ L → h.p Q = h.a Q := by
  obtain ⟨Q,hn,hq⟩ := h.two_parts hp
  have h1 := h.point_dim (h.part_active hp)
  have h2 := h.point_dim (h.part_active hq)
  have hl := join_dim h1 h2 hn
  have hx : h.Peak P := by
    rw [h.peak_iff]
    have := h.ptam P;have := h.overlap P;have := h.o_bound P;omega
  have hh := h.peak_part hx h1 hl le_sup_left le_sup_right hn h2
  have := h.participate Q
  have := h.excess (h.band_in (P ⊔ Q))
  refine ⟨_,hl,le_sup_left,by omega,fun R hr => ?_⟩
  have := h.transverse hl hr;have := h.overlap R;omega

end FyArray

end

end Lemmata.MatmulRank23.Ternary
