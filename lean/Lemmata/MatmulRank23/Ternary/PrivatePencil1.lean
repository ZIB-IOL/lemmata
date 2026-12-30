module

public import Lemmata.MatmulRank23.Ternary.FiveExterior3

/-!
# Private tests when the product dimension is high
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
open FiveOuter

variable {d e f g : Set I}

section

open FiveFinite FiveSlope

variable {x' y' z' x₁ x₂ y₁ y₂ : V F₃} {C : I → V F₃}

/-- In a single exterior direction, g consists of the active positions of
that direction, and w consists of g and all silent positions. -/
structure FiveSlice (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) : Prop extends FiveFrame a b c s P S T u where
  shape : Shape P S
  witness : ∃ Z ∈ T, Z ≠ 0 ∧ g = u \ seen (maskList c s) Z ∧ w = s \ seen (maskList c s) Z

namespace FiveSlice

theorem outer (H : FiveSlice a b c s P S T u g w) :
    ∃ Z ∈ T, Z ≠ 0 ∧ seen (maskList c s) Z = s \ w ∧ s \ w = u \ g := by
  obtain ⟨Z,hz,hz',hg,hw⟩ := H.witness
  have hh := (seen_active _ hz).trans H.total.le
  rw [hg,hw,Set.sdiff_sdiff_cancel_left hh,Set.sdiff_sdiff_cancel_left (hh.trans H.sub)]
  exact ⟨_,hz,hz',rfl,rfl⟩

theorem sub_g (H : FiveSlice a b c s P S T u g w) : g ⊆ u := by
  obtain ⟨_,_,_,he,_⟩ := H.witness;rw [he];exact Set.sdiff_subset

theorem sub_w (H : FiveSlice a b c s P S T u g w) : w ⊆ s := by
  obtain ⟨_,_,_,_,he⟩ := H.witness;rw [he];exact Set.sdiff_subset

theorem decompose (H : FiveSlice a b c s P S T u g w) : w = g ∪ (s \ u) := by
  obtain ⟨Z,hz,_,he,hf⟩ := H.witness
  have := H.sub
  have := (seen_active _ hz).trans H.total.le
  grind

theorem covers (H : FiveSlice a b c s P S T u g w) :
    ∃ Z ∈ perp (byCols P), g ⊆ seen c Z := by
  obtain ⟨Z,hz,hz0,he,_⟩ := H.witness
  obtain ⟨Y,hy,hzy⟩ := pair_inside H.two.ge hz hz0
  have hh := (hzy.seen_union H.two hz hy (maskList c s)).trans H.total
  refine ⟨Y,H.pencil hy,?_⟩
  rw [he,← hh,mask_seen,mask_seen]
  exact fun _ h => (h.1.resolve_left h.2).2

theorem margin (H : FiveSlice a b c s P S T u g w) :
    readWidth a S g + readWidth a S (s \ w) ≤ finrank F₃ (relations a c S T s) := by
  obtain ⟨Z,hz,hz0,he,hg⟩ := H.witness
  have := (H.word_rank hz hz0 he.le).2
  rw [hg,Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans (H.total.le.trans H.sub))]
  exact this

theorem focus_bound (H : FiveSlice a b c s P S T u g w) (ht : t ⊆ w) :
    t.ncard + readWidth a S (s \ w) ≤ finrank F₃ (focus b s t) + 8 := by
  obtain ⟨Z,hz,_,he,_⟩ := H.outer
  rw [mask_seen] at he
  have h := H.toFiveOuter.on_word (H.pencil hz) he
  have hh := width_drop b (Set.sdiff_subset_sdiff (.refl s) ht)
  have := Set.ncard_sdiff_add_ncard_of_subset (ht.trans H.sub_w)
  have := dim_perp_hull b (s \ t)
  have := H.size;unfold focus;omega

theorem span_of_ranks (H : FiveSlice a b c s P S T u g w)
    (he : readWidth a S g + readWidth a S (s \ u) = readWidth a S w) :
    S ≤ omitOn a S g ⊔ omitOn a S (s \ u) := by
  have hh : omitOn a S g ⊓ omitOn a S (s \ u) ≤ omitOn a S w := by
    rintro X ⟨hx,hX⟩
    refine ⟨hx.1,mem_perp_hull.mpr ?_⟩
    rw [H.decompose]
    exact fun i hi => hi.elim (mem_perp_hull.mp hx.2 i) (mem_perp_hull.mp hX.2 i)
  apply (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_).ge
  have := finrank_sup_add_finrank_inf_eq (omitOn a S g) (omitOn a S (s \ u))
  have := finrank_mono hh
  have := read_sum a S w;have := read_sum a S g;have := read_sum a S (s \ u)
  have := H.dim
  unfold omitOn at *;omega

theorem split (H : FiveSlice a b c s P S T u g w) :
    (∀ X ∈ omitOn a S g, ∀ Y ∈ focus b s w, X * Y ∈ hull c (s \ u)) ∧
    (∀ X ∈ omitOn a S (s \ u), ∀ Y ∈ focus b s w, X * Y ∈ hull c g) := by
  constructor
  · intro X hx Y hy
    refine Panel.supported_output H.formula (fun i hi => ?_)
    have hi' : i ∈ w := by_contra fun hn =>
      hi.2 (mem_perp_hull.mp hy _ ⟨H.scope ⟨X,hx.1,hi.1⟩,hn⟩)
    rw [H.decompose] at hi'
    exact hi'.resolve_left fun h => hi.1 (mem_perp_hull.mp hx.2 _ h)
  intro X hx Y hy
  refine Panel.supported_output H.formula (fun i hi => ?_)
  have hi' : i ∈ w := by_contra fun hn =>
    hi.2 (mem_perp_hull.mp hy _ ⟨H.scope ⟨X,hx.1,hi.1⟩,hn⟩)
  rw [H.decompose] at hi'
  exact hi'.resolve_right fun h => hi.1 (mem_perp_hull.mp hx.2 _ h)

theorem row_dimensions (H : FiveSlice a b c s P S T u g w) :
    2 ≤ width b (s \ w) ∧ (5 ≤ (s \ w).ncard → 3 ≤ width b (s \ w)) := by
  obtain ⟨Z,hz,hz',he,_⟩ := H.outer
  obtain ⟨X,hx,hx',hi⟩ := H.point
  have ha : Apart F₃ X Z := by
    refine ⟨hx',fun h => ?_⟩
    have hs : seen c Z ⊆ sᶜ := (seen_active c h).trans ((active_line c X).trans hi).le
    have := H.toFiveFrame.lower Z hz hz'
    rw [wt,mask_seen,show s ∩ seen c Z = ∅ by grind,Set.ncard_empty] at this
    omega
  let V := F₃ ∙ X ⊔ F₃ ∙ Z
  let t := sᶜ ∪ (s \ w)
  have hc : active c V ⊆ t := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self X))
      (mem_sup_right (mem_span_singleton_self Z)),hi]
    rw [mask_seen] at he
    unfold t;grind
  have hl : V ≤ byRows (normal P) := by
    rw [← perp_cols]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr (H.pencil hz))
  have hd : 2 ≤ finrank F₃ (leftDirs V) := by
    have hu := column_ruling_dim (normal_line H.plane)
      (show turn V ≤ byCols (normal P) by rw [← turn_rows];exact flip_subset hl)
    rw [turn_dim,show finrank F₃ V = 2 from ha.dim] at hu
    exact hu.trans (finrank_mono (right_min.mpr (by rw [← turn_cols];exact flip_subset (left_min.mp le_rfl))))
  have h := H.formula.cycle.cycle.computes hc
  have hh : width b t ≤ 4 + width b (s \ w) := by
    have := width_union b sᶜ (s \ w)
    rwa [H.other] at this
  have := h.left_dim
  refine ⟨by omega,fun he => ?_⟩
  by_contra! hsmall
  have hp : finrank F₃ (leftDirs V) = 2 := by omega
  have hs := H.caps.physical' H.formula.cycle hp
    (Submodule.eq_of_le_of_finrank_le h.left_dirs (by
      rw [cols_dim,hp];exact show width b t ≤ 6 by omega)).ge
  rw [Set.ncard_union_eq (show Disjoint sᶜ (s \ w) from
    Set.disjoint_left.mpr fun _ h h' => h h'.1),H.inside] at hs
  omega

theorem upper (H : FiveSlice a b c s P S T u g w) (ht : t ⊆ g) :
    finrank F₃ (focus b s t) + readWidth a S t ≤ t.ncard := by
  obtain ⟨Z,hz,hz',he,_⟩ := H.witness
  have := H.toFiveOuter.upper H.pencil (ht.trans (H.sub_g.trans H.sub))
  rwa [(H.word_rank hz hz' (ht.trans he.le)).1] at this

end FiveSlice

namespace FiveOuter

theorem short_plane (H : FiveOuter a b c s P S) (ht : readWidth a S t ≤ 4) :
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ focus b s t ≤ byCols Q := by
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 :=
    (read_sum _ _ _).trans H.dim
  have hh := rect_bound H.plane (show omitOn a S t ≤ byCols P from inf_le_left.trans H.block)
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := rightDirs (omitOn a S t)) (by omega)
  refine ⟨_,plane_normal (finrank_span_singleton hp'), (H.focus_cols t).trans (cols_sub ?_)⟩
  intro q hq
  exact normal_mem.mpr fun x hx => normal_mem.mp hq _
    (((span_singleton_le_iff_mem _ _).mpr hp) hx)

end FiveOuter

section

open FiveOuter

/-- If at least four dimensions remain visible off w, any eight positions
in w span all five evaluation dimensions. Otherwise four tests on a
block would have their support inside at most thirteen positions. -/
theorem FiveSlice.full_five (H : FiveSlice a b c s P S T u g w)
    (hr : 4 ≤ readWidth a S (s \ w)) (ht : t ⊆ w) (ht' : 8 ≤ t.ncard) :
    readWidth a S t = 5 := by
  obtain ⟨v,hv,hv'⟩ := Set.exists_subset_card_eq ht'
  have := H.focus_bound (hv.trans ht)
  have := read_sum a S t
  have := H.dim
  have := read_mono a S hv
  by_contra hn
  obtain ⟨Q,hQ,hq⟩ := H.short_plane (t := v) (by omega)
  have := (H.caps.block H.formula.cycle hQ hq (focus_scope _ _ _)).2.1 (by omega)
  have := Set.ncard_union_le sᶜ v
  have := H.inside
  omega

end

namespace FiveOuter

def erow (x : V F₃) : M F₃ →ₗ[F₃] V F₃ where
  toFun Y := x ᵥ* Y
  map_add' Y Z := vecMul_add Y Z x
  map_smul' r Y := vecMul_smul x r Y

omit [Fintype I] in
theorem all_cols (hh : Shape P S) (hp : p ≠ 0) : S.map (evalColumn p) = P := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (hh.plane.le.trans (image_ge hh hp))
  rintro _ ⟨X,hx,rfl⟩
  exact cPart_le.mpr (hh.block hx) (show X *ᵥ p ∈ cPart X from ⟨p,rfl⟩)

omit [Fintype I] in
theorem all_rows (hh : Shape P S) (hx : x ∉ normal P) : S.map (erow x) = ⊤ := by
  by_contra hn
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,dimV] at ht
  have := normal_dim (S.map (erow x))
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := normal (S.map (erow x))) (by omega)
  apply hx
  rw [← all_cols hh hp']
  refine normal_mem.mpr ?_
  rintro _ ⟨X,hX,rfl⟩
  change x ⬝ᵥ (X *ᵥ p) = 0
  rw [dotProduct_mulVec,dotProduct_comm]
  exact normal_mem.mp hp _ (show x ᵥ* X ∈ S.map (erow x) from ⟨_,hX,rfl⟩)

theorem product (H : FiveOuter a b c s P S)
    (hx : X ∈ S) (hy : Y ∈ focus b s t) : X * Y ∈ hull c t :=
  Panel.supported_output H.formula (fun _ hi =>
    by_contra fun hn => hi.2 (mem_perp_hull.mp hy _ ⟨H.scope ⟨_,hx,hi.1⟩,hn⟩))

theorem dyad_rows (H : FiveOuter a b c s P S) (hh : Shape P S) (hx : X ∈ S)
    (hr : X.rank = 1) (ht : seen a X ⊆ t) :
    3 + finrank F₃ (rightDirs (focus b s t)) ≤ finrank F₃ (hull c t ⊓ byCols P : Family F₃) := by
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ normal (cPart X), v ∉ normal P := by
    by_contra! hsmall
    have := finrank_mono (show normal (cPart X) ≤ normal P from hsmall)
    rw [plane_normal ((cPart_dim _).trans hr),normal_line H.plane] at this
    omega
  let U := hull c t ⊓ byCols P
  have hl : rightDirs (focus b s t) ≤ U.map (erow v) := by
    refine right_min.mpr fun Y hY => mem_rows.mpr fun i => ?_
    obtain ⟨W,hW,he⟩ := (show Pi.single i (1 : F₃) ∈ S.map (erow v) by
      rw [all_rows hh hv'];trivial)
    refine ⟨_,⟨H.product hW hY,cols_sends H.block hW Y⟩,?_⟩
    change v ᵥ* (W * Y) = _
    rw [← vecMul_vecMul,show v ᵥ* W = _ from he,single_one_vecMul];rfl
  have hk : byCols (cPart X) ≤ U ⊓ (erow v).ker := by
    have h₀ := (H.formula.gives ht).left_space
    intro Y hy
    refine ⟨⟨h₀ hy,cols_sub (cPart_le.mpr (H.block hx)) hy⟩,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i => normal_mem.mp hv _ (mem_cols.mp hy i)
  have he := finrank_mono hk
  rw [cols_dim,cPart_dim,hr] at he
  rw [add_comm]
  exact (Nat.add_le_add (finrank_mono hl) he).trans (dim_map _ _).le

end FiveOuter

namespace FiveSlice

theorem dyad_bound (H : FiveSlice a b c s P S T u g w)
    (hx : X ∈ S) (hr : X.rank = 1) (ht : seen a X ⊆ t) (hn : (g ∩ t).Nonempty) :
    4 + finrank F₃ (rightDirs (focus b s t)) ≤ width c t := by
  obtain ⟨Z,hz,hh⟩ := H.covers
  obtain ⟨i,hi,hi'⟩ := hn
  have he : hull c t ⊓ byCols P < hull c t := lt_of_le_not_ge inf_le_left
    (fun h => hh hi (mem_perp'.mp hz _ (h (mem_hull c hi')).2))
  have hl := (H.dyad_rows H.shape hx hr ht).trans_lt (finrank_lt_finrank_of_lt he)
  rw [← width] at hl;omega

end FiveSlice

end

theorem FiveOuter.five_drop (H : FiveOuter a b c s P S) (_hh : Shape P S)
    (_ht : t ⊆ s) (ht' : t.ncard = 5) : finrank F₃ (focus b s t) ≤ 2 :=
  Nat.le_of_not_gt (H.no_six (by omega : t.ncard ≤ 6))

namespace FiveSlice

theorem silent_bound (H : FiveSlice a b c s P S T u g w) (ht : t ⊆ s \ u) :
    t.ncard + finrank F₃ (relations a c S T s) ≤ finrank F₃ (focus b s t) + 8 := by
  have he := H.toFiveOuter.lower H.pencil (ht.trans Set.sdiff_subset)
  have hz : relations a c S T t = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le (fun Z => iSup_le (fun hz => ?_)))
    have hw : words c t Z = 0 := by
      funext i
      by_contra hn
      exact (ht i.property).2 (H.total.le (seen_active _ hz (by
        rw [mask_seen];exact ⟨(ht i.property).1,hn⟩)))
    unfold rawWord;rw [hw];simp [scale]
  rwa [hz,finrank_bot,add_zero] at he

theorem at_six (H : FiveSlice a b c s P S T u g w)
    (hk : 6 ≤ finrank F₃ (relations a c S T s)) : (s \ u).ncard ≤ 4 := by
  by_contra! hsmall
  obtain ⟨t,ht,ht'⟩ := Set.exists_subset_card_eq hsmall
  have := H.five_drop H.shape (ht.trans Set.sdiff_subset) ht'
  have := H.silent_bound ht;omega

end FiveSlice

/-- A nonzero private test needs eight positions as soon as four
independent readings remain outside its group and the product dimension
is at least six. -/
theorem FiveSlice.private_weight (H : FiveSlice a b c s P S T u g w)
    (hu : 4 ≤ readWidth a S (s \ w)) (hk : 6 ≤ finrank F₃ (relations a c S T s))
    (hx : X ∈ S) (hx0 : X ≠ 0) (ht : seen a X ⊆ w) : 8 ≤ w.ncard := by
  let t := seen a X
  have ht' : 5 ≤ t.ncard := (H.min.any_five H.formula hx0).1
  have ha : (g ∩ t).Nonempty := by
    by_contra hn
    have hh : t ⊆ s \ u := by
      rw [H.decompose] at ht
      exact fun _ hi => (ht hi).resolve_left (fun h => hn ⟨_,h,hi⟩)
    have := (Set.ncard_mono hh).trans (H.at_six hk)
    omega
  by_contra! hsmall
  have hw : wt a X ≤ 7 := (Set.ncard_mono ht).trans (by omega)
  rcases (show X.rank = 1 ∨ X.rank = 2 by
    have := rank_nonzero hx0
    have := (rank_le_cols (H.block hx)).trans H.plane.le;omega) with hr|hr
  · have he := H.dyad_bound hx hr (Set.Subset.refl t) ha
    have hd := H.focus_bound ht
    have hb := H.caps.side H.formula.cycle H.count ((rPart_dim _).trans hr)
      (H.formula.gives (Set.Subset.refl t)).right_space
    have hf := H.formula.factor_rank X
    rw [hr] at hf
    have hg := H.caps.dyad H.formula H.count hr
    have hh := Residual.dyad H.formula H.count hr
    have hm := finrank_mono (right_min.mp (le_refl (rightDirs (focus b s t))))
    rw [rows_dim] at hm
    have hn : 1 ≤ finrank F₃ (rightDirs (focus b s t)) := by
      have hp : 1 ≤ finrank F₃ (focus b s t) := by
        unfold t at *;omega
      exact Nat.one_le_iff_ne_zero.mpr fun h => by rw [h,mul_zero] at hm;exact Nat.not_le_of_lt hp hm
    have hc : wt a X = 7 := by
      unfold wt at *;unfold t at *;omega
    have hL : finrank F₃ (rightDirs (focus b s t)) = 1 := by
      unfold wt at *;unfold t at *;omega
    have hq : focus b s t = byRows (rightDirs (focus b s t)) := by
      apply Submodule.eq_of_le_of_finrank_le (right_min.mp le_rfl)
      rw [rows_dim,hL];unfold wt at *;unfold t at *;omega
    have := H.caps.ruling' H.formula.cycle H.count hL (s := sᶜ ∪ t)
      (by rw [← hq];exact focus_scope _ _ _)
    have := Set.ncard_union_le sᶜ t
    have := H.inside;unfold wt at *;unfold t at *;omega
  have hl := (H.formula.gives (Set.Subset.refl t)).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (H.block hx))
    ((cPart_dim _).trans (hr.trans H.plane.symm))] at hl
  obtain ⟨i,hi,hi'⟩ := ha
  obtain ⟨Z,hZ,hz⟩ := H.covers
  have hv : byCols P < hull c t := lt_of_le_not_ge hl fun h =>
    hz hi (mem_perp'.mp hZ _ (h (mem_hull c hi')))
  have he := (finrank_lt_finrank_of_lt hv).trans_le (width_le c t)
  rw [cols_dim,H.plane] at he
  exact H.caps.no_rank_two_seven H.min H.formula H.count hr (le_antisymm hw he)

open FiveFinite FiveSlope

variable {x' y' z' x₁ x₂ y₁ y₂ : V F₃} {C : I → V F₃}

/-- The case in which every private subspace is at most a line. -/
structure FiveThin (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u : Set I) : Prop extends FiveFrame a b c s P S T u where
  shape : Shape P S
  narrow : ∀ Z ∈ T, Z ≠ 0 → 4 ≤ readWidth a S (seen (maskList c s) Z)

structure FiveThinGroup (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) : Prop extends FiveSlice a b c s P S T u g w where
  narrow : ∀ Z ∈ T, Z ≠ 0 → 4 ≤ readWidth a S (seen (maskList c s) Z)

namespace FiveThinGroup

theorem thin (H : FiveThinGroup a b c s P S T u g w) :
    FiveThin a b c s P S T u := ⟨H.toFiveFrame,H.shape,H.narrow⟩

theorem small (H : FiveThinGroup a b c s P S T u g w) : 4 ≤ readWidth a S (s \ w) := by
  obtain ⟨Z,hz,hz',he,_⟩ := H.outer
  rw [← he];exact H.narrow _ hz hz'

end FiveThinGroup

namespace FiveOuter

theorem single_drop (H : FiveOuter a b c s P S) (hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard ≤ 1) :
    finrank F₃ (focus b s t) = 0 := by
  have := H.reduced ht hh ((read_le _ _ _).trans ht')
  have := dim_perp_hull b (s \ t)
  unfold focus;omega

theorem three_drop (H : FiveOuter a b c s P S) (_hh : Shape P S)
    (ht : t ⊆ s) (ht' : t.ncard ≤ 3) : finrank F₃ (focus b s t) ≤ 1 := by
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := H.size
  have := H.caps.dimension H.formula.cycle H.min H.count (s := s \ t) (by omega)
  have := dim_perp_hull b (s \ t)
  unfold focus;omega

end FiveOuter

namespace FiveThin

theorem four (H : FiveThin a b c s P S T u) :
    ∃ d e f g, Quads u d e f g ∧
      FiveThinGroup a b c s P S T u d (d ∪ (s \ u)) ∧
      FiveThinGroup a b c s P S T u e (e ∪ (s \ u)) ∧
      FiveThinGroup a b c s P S T u f (f ∪ (s \ u)) ∧
      FiveThinGroup a b c s P S T u g (g ∪ (s \ u)) := by
  have hh (Z) (hz : Z ∈ T) (hz' : Z ≠ 0) :
      FiveThinGroup a b c s P S T u (u \ seen (maskList c s) Z)
        ((u \ seen (maskList c s) Z) ∪ (s \ u)) := by
    refine ⟨⟨H.toFiveFrame,H.shape,Z,hz,hz',rfl,?_⟩,H.narrow⟩
    have := H.sub
    have := (seen_active _ hz).trans H.total.le
    grind
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair H.two.ge
  have he := (hxy.seen_union H.two hx hy (maskList c s)).trans H.total
  exact ⟨_,_,_,_,quad _ _ _ he,hh X hx hxy.1,hh Y hy hxy.ne,
    hh _ (add_mem hx hy) hxy.add_nonzero,hh _ (sub_mem hx hy) hxy.sub_nonzero⟩

theorem six (H : FiveThin a b c s P S T u) :
    6 ≤ finrank F₃ (relations a c S T s) := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have := hd.margin;have := he.margin;have := hf.margin
  have := hd.small;have := he.small;have := hf.small
  have := read_union a S d e;have := read_union a S (d ∪ e) f
  obtain ⟨_,_,_,_,hw'⟩ := hg.outer
  have hh := hg.small
  rw [hw'] at hh
  have hv : u \ g ⊆ d ∪ e ∪ f := fun _ h => (hq.cover.ge h.1).resolve_right h.2
  have := read_mono a S hv
  omega

/-- All four private spaces have dimension at most one. Since one
is nonzero, its group together with the silent positions has size ≥ 8. -/
theorem large_group (H : FiveThin a b c s P S T u) :
    ∃ g w, FiveThinGroup a b c s P S T u g w ∧ 8 ≤ w.ncard := by
  obtain ⟨Z,hz,hz',hp⟩ := H.has_private H.shape
  let g := u \ seen (maskList c s) Z
  let w := s \ seen (maskList c s) Z
  have K : FiveThinGroup a b c s P S T u g w := ⟨⟨H.toFiveFrame,H.shape,Z,hz,hz',rfl,rfl⟩,H.narrow⟩
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hp
  exact ⟨g,w,K,K.private_weight K.small H.six hx.1 hx0 ((seen_active a hx).trans (H.on_subset _))⟩

/-- With eight products no position is silent. The group of size ≥ 8
then reads five dimensions, while its complement reads at least four. -/
theorem seven (H : FiveThin a b c s P S T u) :
    finrank F₃ (relations a c S T s) ≤ 7 := by
  by_contra! hsmall
  obtain ⟨g,w,K,hw⟩ := H.large_group
  have he : u = s := by
    refine Set.Subset.antisymm H.sub (fun i hi => by_contra fun hn => ?_)
    have := K.silent_bound (Set.singleton_subset_iff.mpr (show i ∈ s \ u from ⟨hi,hn⟩))
    have := H.single_drop H.shape (Set.singleton_subset_iff.mpr hi) (Set.ncard_singleton _).le
    have := Set.ncard_singleton i
    omega
  have he' : w = g := by rw [K.decompose,he];simp
  have := K.full_five K.small (.refl _) hw
  rw [he'] at this
  have := H.order H.pencil
  have := K.margin
  have := K.small
  omega

end FiveThin

namespace FiveThinGroup

theorem rank3 (H : FiveThinGroup a b c s P S T u g w) :
    readWidth a S g ≤ 3 := by
  have := H.margin;have := H.small;have := H.thin.seven;omega

theorem localized (H : FiveThinGroup a b c s P S T u g w)
    (ht : t ⊆ w) : t.ncard ≤ finrank F₃ (focus b s t) + 4 := by
  have := H.focus_bound ht;have := H.small;omega

theorem high (H : FiveThinGroup a b c s P S T u g w)
    (ht : t ⊆ w) (ht' : 8 ≤ t.ncard) : readWidth a S t = 5 :=
  H.full_five H.small ht ht'

theorem small_at (H : FiveThinGroup a b c s P S T u g w) (ht : t ⊆ w) (ht' : 8 ≤ t.ncard) :
    2 ≤ (t \ g).ncard ∧ 2 ≤ (s \ u).ncard := by
  have hh := H.high ht ht'
  have hu := read_union a S g (t \ g)
  have := read_mono a S (show t ⊆ g ∪ (t \ g) by grind)
  have := H.rank3
  have := read_le a S (t \ g)
  have he : t \ g ⊆ s \ u := by rw [H.decompose] at ht;grind
  have := Set.ncard_mono he;omega

theorem at_seven (H : FiveThinGroup a b c s P S T u g w)
    (hk : finrank F₃ (relations a c S T s) = 7) : (s \ u).ncard ≤ 2 := by
  by_contra! hsmall
  obtain ⟨t,ht,ht'⟩ := Set.exists_subset_card_eq hsmall
  have := H.three_drop H.shape (ht.trans Set.sdiff_subset) ht'.le
  have := H.silent_bound ht;omega

theorem six (H : FiveThinGroup a b c s P S T u g w) (hw : 8 ≤ w.ncard) : g.ncard ≤ 6 := by
  by_contra! hsmall
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (s \ u).ncard ≠ 0 by have := (H.small_at (.refl _) hw).2;omega)
  have hg : i ∉ g := fun h => hi.2 (H.sub_g h)
  have ht : insert i g ⊆ w := by rw [H.decompose];grind
  have hh := Set.ncard_insert_of_notMem hg
  have := (H.small_at ht (by omega)).1
  have he : insert i g \ g ⊆ {i} := by grind
  have := Set.ncard_mono he;have := Set.ncard_singleton i;omega

theorem tight_sizes (H : FiveThinGroup a b c s P S T u g w)
    (hk : finrank F₃ (relations a c S T s) = 7) (hw : 8 ≤ w.ncard) :
    w.ncard = 8 ∧ g.ncard = 6 ∧ (s \ u).ncard = 2 ∧
    readWidth a S g = 3 ∧ readWidth a S (s \ u) = 2 ∧ readWidth a S w = 5 := by
  have hd : Disjoint g (s \ u) := Set.disjoint_left.mpr fun _ h h' => h'.2 (H.sub_g h)
  have he : w.ncard = g.ncard + (s \ u).ncard := by rw [H.decompose,Set.ncard_union_eq hd]
  have hr := read_union a S g (s \ u)
  rw [← H.decompose] at hr
  have := H.high (.refl _) hw
  have := H.at_seven hk
  have := H.six hw
  have := H.rank3
  have := read_le a S (s \ u)
  omega

end FiveThinGroup

structure FiveTight (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) : Prop extends FiveThinGroup a b c s P S T u g w where
  products : finrank F₃ (relations a c S T s) = 7
  large : 8 ≤ w.ncard

namespace FiveTight

theorem sizes (H : FiveTight a b c s P S T u g w) :
    w.ncard = 8 ∧ g.ncard = 6 ∧ (s \ u).ncard = 2 := by
  obtain ⟨hw,hg,hf,_⟩ := H.tight_sizes H.products H.large;exact ⟨hw,hg,hf⟩

theorem ranks (H : FiveTight a b c s P S T u g w) :
    readWidth a S g = 3 ∧ readWidth a S (s \ u) = 2 ∧ readWidth a S w = 5 :=
  (H.tight_sizes H.products H.large).2.2.2

theorem private_rank (H : FiveTight a b c s P S T u g w) : readWidth a S (s \ w) = 4 := by
  have := H.products;have := H.small;have := H.margin;have := H.ranks.1;omega

theorem silent_focus (H : FiveTight a b c s P S T u g w) :
    finrank F₃ (focus b s (s \ u)) = 1 := by
  have := H.silent_bound (.refl _)
  have := H.products
  have := H.sizes.2.2
  have := H.focus_one H.sizes.2.2.le;omega

theorem low_g (H : FiveTight a b c s P S T u g w) :
    2 ≤ finrank F₃ (focus b s g) := by
  have := H.localized (Set.subset_union_left.trans H.decompose.ge : g ⊆ w)
  have := H.sizes.2.1;omega

theorem dimension (H : FiveTight a b c s P S T u g w) :
    4 ≤ finrank F₃ (focus b s w) := by
  have := H.localized (.refl _)
  have := H.large;omega

end FiveTight

/-- Deleting an active coordinate of four independent tests leaves
three independent tests. At equality every supporting coordinate is active. -/
theorem AtCaps.any_thirteen (B : AtCaps I) (h : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hd : 4 ≤ finrank F₃ S) (hs : active a S ⊆ s) :
    13 ≤ s.ncard := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (active a S).ncard ≠ 0 by
    have := B.any_twelve h hu hn (le_trans (by decide : 3 ≤ 4) hd) (.refl _)
    omega)
  have := High.cut_exact hi
  have hh : active a (High.cut a S i) ⊆ s \ {i} :=
    fun j hj => ⟨hs (active_mono _ inf_le_left hj),fun e => High.cut_ne ((show j = i from e) ▸ hj)⟩
  have := B.any_twelve h hu hn (by omega) hh
  have := delete_size (hs hi)
  omega

/-- A triple intersection consisting of one point contributes a nonzero trace. -/
theorem Formula.one_trace (h : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y ∩ seen c Z)
    (ht : seen a X ∩ seen b Y ∩ seen c Z ⊆ {i}) : trace (X * Y * Z) ≠ 0 := by
  rw [h X Y Z,Finset.sum_eq_single i]
  · exact mul_ne_zero (mul_ne_zero hi.1.1 hi.1.2) hi.2
  · intro j _ hj
    by_contra hn
    exact hj (ht ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hn),
      right_ne_zero_of_mul (left_ne_zero_of_mul hn)⟩,right_ne_zero_of_mul hn⟩)
  simp

namespace FiveTight

/-- At seven products the four tests supported on the eight marked and
five deleted positions must be active at each of those thirteen positions. -/
theorem full_support (H : FiveTight a b c s P S T u g w) :
    sᶜ ∪ w ⊆ active b (focus b s w) := by
  refine (Set.eq_of_subset_of_ncard_le (focus_scope _ _ _) ?_).ge
  have := H.caps.any_thirteen H.formula.cycle H.min H.count H.dimension (.refl _)
  have := Set.ncard_union_le sᶜ w
  have := H.inside;have := H.sizes.1;omega

/-- When the shortened inputs have a common column, take an input in S
killing it but visible on g. If the outputs on g were independent, every
position it sees in g would be missed by the shortened inputs. A ruling
pencil can miss at most one. That gives a single nonzero summand. -/
theorem small_output (H : FiveTight a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (ht : focus b s g ≤ byCols Q) :
    width c g ≤ 5 ∧ finrank F₃ (focus b s g) = 2 := by
  refine ⟨?_,le_antisymm (Nat.le_of_not_gt (H.no_six H.sizes.2.1.le)) H.low_g⟩
  by_contra! hsmall
  have hd := H.sizes.2.1
  have hj := finrank_sup_add_finrank_inf_eq S (rectangle P (normal Q))
  rw [shape_span H.shape hq,cols_dim,H.plane,rect_dim H.plane,plane_normal hq,H.dim] at hj
  have he : readWidth a S g + finrank F₃ (omitOn a S g) = 5 := (read_sum a S g).trans H.dim
  obtain ⟨X,hx,hX⟩ := outside (B := omitOn a S g) (A := S ⊓ rectangle P (normal Q))
    (by have := H.ranks.1;omega)
  let t := g ∩ seen a X
  obtain ⟨i,hi⟩ : t.Nonempty := by
    by_contra hn
    exact hX ⟨hx.1,mem_perp_hull.mpr fun i hi => by_contra fun h => hn ⟨i,hi,h⟩⟩
  have hs : active b (focus b s g) ⊆ sᶜ ∪ (g \ t) := by
    intro j h
    rcases focus_scope _ _ _ h with h'|h'
    · exact Or.inl h'
    refine Or.inr ⟨h',fun hv => ?_⟩
    obtain ⟨Y,hy,hb⟩ := h
    obtain ⟨U,hu,hU⟩ := Five.unit_input c (s := g) (i := j) (by
      have := width_le c (g \ {j});have := delete_size h';omega)
    exact H.detects hx.1 hy hv.2 hb hu hU (normal_product (ht hy) hx.2.2)
  have h₁ : t ⊆ {i} := by
    have := (H.caps.pencil H.formula.cycle hq ht H.low_g rfl).1.trans (Set.ncard_mono hs)
    have := Set.ncard_union_le sᶜ (g \ t)
    have := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ g from Set.inter_subset_left)
    have := H.inside
    exact (Set.eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => by
      by_contra hn
      have := Set.ncard_mono (Set.pair_subset_iff.mpr ⟨hj,hi⟩)
      rw [Set.ncard_pair hn] at this;omega⟩).le
  obtain ⟨Y,hy,hb⟩ := H.full_support (Or.inr (H.decompose.ge (Or.inl hi.1)))
  obtain ⟨Z,hz,hz',hg,_⟩ := H.witness
  obtain ⟨D,hd,hzd⟩ := pair_inside H.two.ge hz hz'
  have hc : g ⊆ seen c D := by
    rw [hg,← H.total,← hzd.seen_union H.two hz hd,mask_seen,mask_seen]
    exact fun _ h => (h.1.resolve_left h.2).2
  refine H.formula.one_trace (Y := Y) (Z := D) ⟨⟨hi.2,hb⟩,hc hi.1⟩ ?_
    (mem_perp'.mp (H.pencil hd) _ (cols_sends H.block hx.1 Y))
  rintro j ⟨⟨ha,hb⟩,hc⟩
  have hj := H.scope ⟨X,hx.1,ha⟩
  have hw : j ∈ w := by_contra fun h => hb (mem_perp_hull.mp hy j ⟨hj,h⟩)
  rw [H.decompose] at hw
  exact h₁ ⟨hw.resolve_right (fun h => h.2 (H.total.le (seen_active _ hd (by
    rw [mask_seen];exact ⟨hj,hc⟩)))),ha⟩

theorem true_part (H : FiveTight a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (ht : focus b s g ≤ byCols Q) :
    finrank F₃ (rightDirs (focus b s g) : Lines F₃) = 2 ∧
    hull c g ⊓ byCols P = rectangle P (rightDirs (focus b s g)) := by
  obtain ⟨Z,hZ,hz⟩ := H.covers
  have he := H.sizes.2.1
  have ha : hull c g ⊓ byCols P < hull c g := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
    exact hz hi (mem_perp'.mp hZ _ (h (mem_hull c hi)).2)
  have hl := le_inf (H.shape_area H.shape hq ht) (inf_le_left :
    rectangle P (rightDirs (focus b s g)) ≤ byCols P)
  have hm := finrank_mono hl
  rw [rect_dim H.plane] at hm
  obtain ⟨hw,hd⟩ := H.small_output hq ht
  have := (finrank_lt_finrank_of_lt ha).trans_le hw
  have hh : 2 ≤ finrank F₃ (rightDirs (focus b s g) : Lines F₃) := hd.ge.trans (column_ruling_dim hq ht)
  have h₁ := hm.trans (Nat.le_of_lt_succ this)
  have heq : finrank F₃ (rightDirs (focus b s g) : Lines F₃) = 2 :=
    le_antisymm (Nat.le_of_mul_le_mul_left h₁ (by decide)) hh
  exact ⟨heq,(Submodule.eq_of_le_of_finrank_le hl (by rw [rect_dim H.plane,heq];omega)).symm⟩

theorem output (H : FiveTight a b c s P S T u g w) :
    6 ≤ width c w := by
  have he : readWidth a S (s \ w) + finrank F₃ (omitOn a S (s \ w)) = 5 :=
    (read_sum _ _ _).trans H.dim
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := omitOn a S (s \ w))
    (by have := H.private_rank;omega)
  have ht : seen a X ⊆ w := fun i hi => by_contra fun hn =>
    hi (mem_perp_hull.mp hx.2 _ ⟨H.scope ⟨_,hx.1,hi⟩,hn⟩)
  have hr := rank_nonzero hx'
  by_cases h : 2 ≤ X.rank
  · have hm := finrank_mono (H.formula.gives ht).left_space
    rw [cols_dim,cPart_dim] at hm
    exact (Nat.mul_le_mul_left 3 h).trans hm
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show g.ncard ≠ 0 by have := H.sizes.2.1;omega)
  have hh := H.dyad_bound hx.1 (by omega) ht ⟨i,hi,by rw [H.decompose];exact Or.inl hi⟩
  have hm := finrank_mono (right_min.mp (le_refl (rightDirs (focus b s w))))
  rw [rows_dim] at hm
  have hd : 2 ≤ finrank F₃ (rightDirs (focus b s w)) := by
    by_contra! hsmall
    have := hm.trans (Nat.mul_le_mul_left 3 (show finrank F₃ (rightDirs (focus b s w)) ≤ 1 by omega))
    have := H.dimension;omega
  exact (Nat.add_le_add_left hd 4).trans hh

theorem span (H : FiveTight a b c s P S T u g w) :
    S ≤ omitOn a S g ⊔ omitOn a S (s \ u) :=
  H.span_of_ranks (by obtain ⟨_,_,_⟩ := H.ranks;omega)

section

variable {F : Lines F₃}

theorem part (H : FiveTight a b c s P S T u g w)
    (f : M F₃ →ₗ[F₃] V F₃) (hd : finrank F₃ ((focus b s w).map f) ≤ 1)
    (hk : ∀ Y ∈ focus b s w, f Y = 0 → ∀ X ∈ omitOn a S g, X * Y = 0) :
    3 ≤ finrank F₃ (focus b s g) := by
  have he : focus b s w ⊓ f.ker ≤ focus b s g := fun Y hy =>
    H.shape_part H.shape H.span (Z := 0) (by rw [add_zero,← H.decompose];exact hy.1)
      (hk _ hy.1 hy.2) (fun _ _ => Matrix.mul_zero _)
  have := finrank_mono he
  have := dim_map f (focus b s w)
  have := H.dimension;omega

theorem transverse (H : FiveTight a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (ht : focus b s g ≤ byCols Q)
    (hf : hull c (s \ u) = rectangle P F) :
    ¬ F ≤ rightDirs (focus b s g) := by
  intro hn
  have hl : hull c w ≤ hull c g := by
    refine hull_le.mpr ?_
    rw [H.decompose]
    intro i hi
    rcases hi with hi|hi
    · exact mem_hull _ hi
    have hh := hf.le (mem_hull c hi)
    exact H.shape_area H.shape hq ht ⟨hh.1,rows_sub hn hh.2⟩
  have := H.output.trans ((finrank_mono hl).trans (H.small_output hq ht).1);omega

theorem right_rank (H : FiveTight a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (ht : focus b s g ≤ byCols Q)
    (hr : r ∈ normal (rightDirs (focus b s g))) :
    finrank F₃ ((focus b s w).map (evalColumn r)) ≤ 1 := by
  let A := omitOn a S (s \ u)
  have hv : (focus b s w).map (evalColumn r) ≤ normal (rightDirs A) := by
    rintro _ ⟨Y,hy,rfl⟩
    change Y *ᵥ r ∈ normal (rightDirs A)
    have hh : A ≤ byRows (normal (F₃ ∙ (Y *ᵥ r))) := by
      intro X hx
      apply zero_at_vector
      rw [mulVec_mulVec]
      have h := (H.true_part hq ht).2.le ⟨H.split.2 X hx Y hy,cols_sends H.block hx.1 Y⟩
      exact into (show X * Y ∈ byRows (normal (normal (rightDirs (focus b s g)))) by
        rw [normal_normal];exact h.2) hr
    exact normal_mem.mpr fun x hx => by
      rw [dotProduct_comm]
      exact normal_mem.mp (right_min.mpr hh hx) _ (mem_span_singleton_self _)
  refine (finrank_mono hv).trans ?_
  have he : readWidth a S (s \ u) + finrank F₃ A = 5 :=
    (read_sum _ _ _).trans H.dim
  have hh : finrank F₃ A ≤ 2 * finrank F₃ (rightDirs A) :=
    rect_bound H.plane (inf_le_left.trans H.block)
  have := H.ranks.2.1
  have : finrank F₃ (rightDirs A) + finrank F₃ (normal (rightDirs A)) = 3 := normal_dim (rightDirs A)
  omega

end

theorem no_line (H : FiveTight a b c s P S T u g w)
    (hq : finrank F₃ Q = 1) (ht : focus b s g ≤ byCols Q) : False := by
  obtain ⟨F,hF,_,hf⟩ := H.shape_hiding H.shape Set.sdiff_subset H.sizes.2.2 H.silent_focus.ge
  have hn := H.transverse hq ht hf
  let L := rightDirs (focus b s g)
  have he : finrank F₃ (normal L) = 1 := normal_line (H.true_part hq ht).1
  obtain ⟨r,hr,hr'⟩ := nonzero_of_dim he.ge
  have hh : F₃ ∙ r = normal L := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hr) ((finrank_span_singleton hr').trans he.symm)
  have h₀ : 3 ≤ finrank F₃ (focus b s g) := by
    refine H.part (evalColumn r) (H.right_rank hq ht hr) ?_
    intro Y hy h X hx
    have hu := (hf.le (H.split.1 _ hx _ hy)).2
    have hv : X * Y ∈ byRows L := by
      have hh' : (X * Y) *ᵥ r = 0 := by
        rw [← mulVec_mulVec,show Y *ᵥ r = 0 from h,mulVec_zero]
      have := zero_at_vector hh'
      rwa [hh,normal_normal] at this
    apply Matrix.ext
    intro i j
    have hx : (X * Y) i = 0 := by
      by_contra h₁
      apply hn
      have hl := (span_singleton_le_iff_mem _ _).mpr (mem_rows.mp hu i)
      have hd := Submodule.eq_of_le_of_finrank_eq hl
        ((finrank_span_singleton h₁).trans hF.symm)
      exact hd.ge.trans ((span_singleton_le_iff_mem _ _).mpr (mem_rows.mp hv i))
    exact congrFun hx j
  have := (H.small_output hq ht).2;omega

theorem bottom (H : FiveTight a b c s P S T u g w) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S g = rectangle P Q := by
  let L := omitOn a S g
  let R := rightDirs L
  have hl : L ≤ byCols P := inf_le_left.trans H.block
  have hr := right_min.mp (le_refl R)
  have he : readWidth a S g + finrank F₃ L = 5 := (read_sum a S g).trans H.dim
  have hw := H.ranks.1
  have hn : finrank F₃ R + finrank F₃ (normal R) = 3 := normal_dim R
  have hf := H.toFiveOuter.focus_cols g
  have hm := finrank_mono hf
  rw [cols_dim] at hm
  change finrank F₃ (focus b s g) ≤ 3 * finrank F₃ (normal R) at hm
  have hh := H.low_g
  have hc : finrank F₃ L ≤ 2 * finrank F₃ R := rect_bound H.plane hl
  have hR : finrank F₃ R = 1 := by
    by_contra hno
    have hQ : finrank F₃ (normal R) = 1 := by omega
    exact H.no_line hQ hf
  exact ⟨R,hR,Submodule.eq_of_le_of_finrank_le (le_inf hl hr) (by rw [rect_dim H.plane,hR];change 2 ≤ finrank F₃ L;omega)⟩

theorem three (H : FiveTight a b c s P S T u g w) :
    finrank F₃ (focus b s g) = 3 := by
  obtain ⟨Q,hQ,hq⟩ := H.bottom
  obtain ⟨q,hq',hq₀⟩ := nonzero_of_dim hQ.ge
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := P) (by rw [H.plane];decide)
  obtain ⟨F,hF,_,hf⟩ := H.shape_hiding H.shape Set.sdiff_subset H.sizes.2.2 H.silent_focus.ge
  have hh : F₃ ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hq') ((finrank_span_singleton hq₀).trans hQ.symm)
  have he : (focus b s w).map (erow q) ≤ F := by
    rintro _ ⟨Y,hy,rfl⟩
    have := (hf.le (H.split.1 _ (hq.ge (dy_rect hp hq')) _ hy)).2
    rw [dy,vecMulVec_mul] at this
    exact (dy_rows_iff hp').mp this
  have h₀ : 3 ≤ finrank F₃ (focus b s g) := by
    refine H.part _ ((finrank_mono he).trans hF.le) ?_
    intro Y hy h X hx
    refine Panel.rows_zero (hq.le hx).2 (normal_test.mpr ?_)
    rw [← hh]
    intro x h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [smul_vecMul,show q ᵥ* Y = 0 by assumption,smul_zero]
  have := H.toFiveSlice.upper (.refl _)
  have := H.ranks.1;have := H.sizes.2.1;omega

end FiveTight

end

end Lemmata.MatmulRank23.Ternary
