module

public import Lemmata.MatmulRank23.Ternary.Fourteen2
public import Lemmata.MatmulRank23.Ternary.PencilTen2

/-!
# At most seven positions in a physical six-space
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule
open scoped Classical

noncomputable section

/-- Support estimates after excluding eight labels in a physical six-space. -/
structure RtCaps (I : Type) [Fintype I] : Prop extends CqCaps I where
  physical : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard ≤ 7
  four15 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 4 ≤ finrank F₃ S →
    active a S ⊆ s → 15 ≤ s.ncard

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Rt

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

open Oc

variable {I : Type} [Fintype I]

theorem small (hc : CqCaps I) : Oc.Small I where
  toCpCaps := hc.toCpCaps
  four14 := hc.four14
  five17 := hc.five17
  neighbor := fun hf hp ht h9 => (Nat.not_succ_le_self 8 (h9.ge.trans (hc.physical8 hf hp ht))).elim
  peak := fun hf hp ht h9 => (Nat.not_succ_le_self 8 (h9.ge.trans (hc.physical8 hf hp ht))).elim
  none := by
    intro a b c t P Q h
    have := (hc.pencil10 h.formula.cycle.cycle h.line inf_le_left h.dim.ge h.scope).1
    have := h.size
    omega

end

open Oc FiveOuter FyArray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L R U V' : Lines F₃} {X Y Z : M F₃}
    {s t u v g G H D E F w : Set I} {γ η ξ f x y z p q r m n o : V F₃} {i j k l : I}
    {S T W J : Family F₃}

structure Frame (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃) : Prop
    extends Chart a b c s P γ where
  strong : CqCaps I

theorem framed (hc : CqCaps I) (hn : Fintype.card I ≤ 22)
    (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a t ≤ byRows P) (hs : t.ncard = 8) :
    ∃ γ, Frame a b c tᶜ (normal P) γ := by
  obtain ⟨γ,h⟩ := ((small hc).physical_ray hn hf hp ht hs).chart
  exact ⟨_,h,hc⟩

namespace Frame

section

variable (h : Frame a b c s P γ)
include h

theorem price_w (_hG : G ⊆ s) :
    (h.grid.b (s \ G) ≤ 3 → 3 ≤ G.ncard) ∧ (h.grid.b (s \ G) ≤ 2 → 6 ≤ G.ncard) ∧
    (h.grid.b (s \ G) ≤ 1 → 9 ≤ G.ncard) := by
  let T := perp (byCols P) ⊓ perp (hull c (s \ G))
  have hl : T ≤ byRows (normal P) := by rw [← perp_cols];exact inf_le_left
  have ha : active (flipList c) (turn T) ⊆ sᶜ ∪ G := by
    rw [flip_active]
    exact ((active_mono _ inf_le_right).trans (perp_scope _ _)).trans (by grind)
  have he : finrank F₃ (turn T) + h.grid.b (s \ G) = 6 := by
    have hh := read_sum c (perp (byCols P)) (s \ G)
    have hd := perp_dim (byCols P)
    rw [cols_dim,h.line] at hd
    rw [turn_dim,h.Wrank]
    unfold vRank T
    omega
  have := Set.ncard_union_le sᶜ G
  have := h.spare
  refine ⟨fun h3 => ?_,fun h2 => ?_,fun h1 => ?_⟩
  · have hd : 3 ≤ finrank F₃ (turn T) := by omega
    have := h.strong.triple11 h.formula.cycle.cycle.flip h.plane (flip_subset hl) hd ha
    omega
  · have hd : 4 ≤ finrank F₃ (turn T) := by omega
    have := h.strong.four14 h.formula.cycle.cycle.flip h.plane (flip_subset hl) hd ha
    omega
  have hd : 5 ≤ finrank F₃ (turn T) := by omega
  have := h.strong.five17 h.formula.cycle.cycle.flip h.plane (flip_subset hl) hd ha
  omega

theorem private_three (hp : 1 ≤ h.grid.p Q) : 3 ≤ h.grid.m Q := by
  apply (h.price_w (h.grid.g_in Q)).1
  have hh := h.grid.p_eq Q
  have := h.four
  change _ + h.grid.b (s \ h.grid.g Q) = _ at hh
  omega

theorem in_col (hq : finrank F₃ Q = 1) (hg : G ⊆ h.grid.g Q) :
    focus b s G ≤ byCols Q :=
  h.band_scope (hg.trans (h.grid.g_band hq).le)

theorem bottom (hG : G ⊆ s) (hx : X ∈ byCols P) (hy : Y ∈ focus b s G) :
    X * Y ∈ hull c G :=
  Hyper.piece_in (Set.sdiff_sdiff_cancel_left hG).symm
    (h.formula.gives ((seen_active _ hx).trans h.scope.le))
    (funext fun i => mem_perp_hull.mp hy i i.property)

theorem width_g (hq : finrank F₃ Q = 1) (hg : G ⊆ h.grid.g Q) :
    fyDim b s G + h.grid.b G ≤ width c G := by
  obtain ⟨q,hq',hq0⟩ := nonzero_of_dim hq.ge
  obtain ⟨p,hp⟩ := dual_vector hq0
  let W := LinearMap.mulLeft F₃ (dy γ p)
  have he : focus b s G ⊓ W.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun Y hY => by_contra fun h0 => ?_
    obtain ⟨y,z,hy,hz,rfl⟩ := as_dy (pure_cols hq (h.in_col hq hg) _ hY.1 h0)
    have hw : dy γ p * dy y z = 0 := hY.2
    obtain ⟨d,hd⟩ := mem_span_singleton.mp
      (Twin.line_of_mem hq.le hq' hq0 ((dy_cols_iff hz).mp (h.in_col hq hg hY.1)))
    have hd' : d ≠ 0 := fun h => hy (by rw [← hd,h,zero_smul])
    rw [dy,dy,vecMulVec_mul,vecMul_vecMulVec,← hd,dotProduct_smul,
      dotProduct_comm p q,hp,smul_eq_mul,mul_one] at hw
    exact dy_ne h.basis0 (smul_ne_zero hd' hz) hw
  have hh : (focus b s G).map W ≤ hull c G ⊓ byCols P := by
    rintro _ ⟨Y,hY,rfl⟩
    exact ⟨h.bottom (hg.trans (h.grid.g_in Q)) (dy_cols h.basis _) hY,
      cols_sends le_rfl (dy_cols h.basis _) _⟩
  have hd := dim_map W (focus b s G)
  rw [he,finrank_bot,add_zero] at hd
  rw [fyDim,← hd,h.Wrank,vRank,← Panel.read_extra c (byCols P) G,add_comm]
  exact Nat.add_le_add_left (finrank_mono hh) _

end

variable (h : Frame a b c s P γ) (hk : h.grid.k = 5)
include h hk

theorem exact_c (hq : finrank F₃ Q = 1) (hg : G ⊆ h.grid.g Q) :
    width c G = G.ncard ∧ fyDim b s G + h.grid.b G = G.ncard := by
  have hh := h.cost_five hk (hg.trans (h.grid.g_in Q))
  have he : h.grid.d G = h.grid.b G := by
    obtain ⟨q,hq',he⟩ := axis hq
    refine FyProd.point (fun _ hi => h.grid.live _ (hg hi).1) (p := q) ?_ _
    intro i hi
    change h.grid.l i ∈ fyPt q
    rw [← he];exact h.grid.g_le (hg hi)
  have := h.width_g hq hg
  have := width_le c G;omega

theorem point_count (hq : Q ∈ h.grid.points) :
    fyDim b s (h.grid.g Q) + h.grid.a Q = h.grid.m Q :=
  (h.exact_c hk (h.grid.point_dim hq) (Set.Subset.refl _)).2

theorem missing (hQ : Q ∈ h.grid.points) (hp : h.grid.p Q = h.grid.a Q) :
    h.grid.m Q = 3 ∧ h.grid.a Q = 1 ∧ fyDim b s (h.grid.g Q) = 2 := by
  have hh := h.point_bounds hQ
  have := h.sub_bound hQ
  have := h.four
  have := h.point_count hk hQ
  have := h.private_three (Q := Q) (by omega)
  omega

end Frame

theorem triangles (h : CqCaps I) : TriangleBounds I where
  physical := h.physical8
  pencil := fun hf hp hl hd ha => (h.pencil10 hf hp hl hd ha).1

theorem narrow (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 3)
    (hs : active a S ⊆ s) (hs' : s.ncard ≤ 11)
    (ht : T ≤ S) (hT : T ≤ byCols L) (he : finrank F₃ T = 2)
    (hL : finrank F₃ L = 1) : finrank F₃ (rightDirs S) = 2 := by
  let G := active a T
  have hG : G ⊆ s := (active_mono _ ht).trans hs
  have hy : 10 ≤ G.ncard := (hc.pencil10 hf hL hT he.ge rfl).1
  obtain ⟨hl',_,hu,_⟩ := Oc.pencil_cost (small hc).toCqMiddle hf hn hL hT he
    (show active a T = G from rfl) (by omega)
  have := width_drop b hG
  have := (hf.computes hs).right_dim
  have := rect_bound hp hl
  omega

theorem col_hit (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 3)
    (hx : x ∈ P) (hx0 : x ≠ 0) : ∃ q ∈ Q, q ≠ 0 ∧ dy x q ∈ S := by
  have he : Q.map (fan x) ≤ rectangle P Q := by
    rintro _ ⟨q,hq',rfl⟩
    exact dy_rect hx hq'
  have hu := finrank_mono (sup_le hl he)
  rw [rect_dim hp,hq] at hu
  have hs := finrank_sup_add_finrank_inf_eq S (Q.map (fan x))
  rw [dim_inj _ _ (dy_inj hx0),hq] at hs
  obtain ⟨_,⟨hX,q,hq',rfl⟩,h₀⟩ := nonzero_of_dim (A := S ⊓ Q.map (fan x)) (by omega)
  exact ⟨q,hq',fun he => h₀ (by rw [he,map_zero]),hX⟩

theorem no_pencil (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 3)
    (hs : active a S ⊆ s) (hs' : s.ncard ≤ 11)
    (ht : T ≤ S) (hT : T ≤ byCols L) (he : finrank F₃ T = 2)
    (hL : finrank F₃ L = 1) : False := by
  let Q := rightDirs S
  have hq : finrank F₃ Q = 2 := narrow hc hn hf hp hl hd hs hs' ht hT he hL
  have hr : S ≤ rectangle P Q := le_inf hl (right_min.mp le_rfl)
  obtain ⟨hl',he'⟩ := ruling_plane hL hT he
  have heq : rightDirs T = Q := Submodule.eq_of_le_of_finrank_eq
    (right_min.mpr (ht.trans (right_min.mp le_rfl))) (hl'.trans hq.symm)
  rw [heq] at he'
  obtain ⟨p,hp',hp0⟩ := nonzero_of_dim hL.ge
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L) (by omega)
  have hpx : Apart F₃ p x := ⟨hp0,fun h => hx' ((span_singleton_le_iff_mem _ _).mpr hp' h)⟩
  obtain ⟨q,hq',hq0,hxq⟩ := col_hit hp hq hr hd hx hpx.ne
  obtain ⟨y,hy,hy'⟩ := outside (A := Q) (B := F₃ ∙ q) (by rw [hq,finrank_span_singleton hq0];decide)
  have hqy : Apart F₃ q y := ⟨hq0,hy'⟩
  have hpq : dy p q ∈ S := ht (he'.ge (dy_rect hp' hq'))
  have hpy : dy p y ∈ S := ht (he'.ge (dy_rect hp' hy))
  have H : TriangleData a b c (dy p q) (dy x q) (dy p y) :=
    ⟨hf,hn,p,x,q,y,hpx,hqy,rfl,rfl,rfl⟩
  refine (triangles hc).no_triangle H hp hq (hr hpq) (hr hxq) (hr hpy) ((Set.ncard_mono ?_).trans hs')
  exact (Set.union_subset (Set.union_subset (seen_active a hpq) (seen_active a hxq))
    (Set.union_subset (seen_active a hpq) (seen_active a hpy))).trans hs

omit [Fintype I] in
theorem zero_right (h : X * Y = 0) : X ∈ byRows (normal (cPart Y)) := by
  refine mem_rows.mpr fun i => normal_mem.mpr ?_
  rintro _ ⟨v,rfl⟩
  exact congrFun (show X *ᵥ Y *ᵥ v = 0 by rw [mulVec_mulVec,h,zero_mulVec]) i

omit [Fintype I] in
theorem if_right (h : X ∈ byRows (normal (cPart Y))) : X * Y = 0 :=
  perp_cols_mul (by rw [perp_cols];exact h) (columns Y)

theorem single_right (hf : Formula a b c) (h : active a S ∩ seen b Y ⊆ {i}) :
    rightDirs (cut a S i) ≤ normal (cPart Y) := by
  refine right_min.mpr fun X hX => zero_right ?_
  have hh : seen a X ∩ seen b Y ⊆ {i} :=
    (Set.inter_subset_inter_left _ (seen_active a hX.1)).trans h
  rw [Formula.single_test hf hh,show trace (a i * X) = 0 from hX.2,zero_mul,zero_smul]

theorem redundant (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : finrank F₃ S = 3)
    (hs : active a S ⊆ s) (hs' : s.ncard ≤ 11)
    (hh : active a S ∩ seen b Y ⊆ {i}) (hi : i ∈ active a S) : i ∉ seen b Y := by
  let T := cut a S i
  have ht : T ≤ S := cut_le
  have he : finrank F₃ T = 2 := by
    have := dim_cut a S hi
    unfold T cut
    omega
  have hL : rightDirs T = P := by
    have ht' := right_min.mpr (ht.trans hl)
    refine Submodule.eq_of_le_of_finrank_le ht' ?_
    by_contra! hsmall
    have hv := finrank_mono (right_min.mp (le_refl (rightDirs T)))
    rw [rows_dim] at hv
    rw [hp] at hsmall
    have hv' : finrank F₃ (rightDirs T) = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hsmall) (by
      refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
      rw [h,he] at hv
      omega)
    exact no_pencil hc hn hf.flip hp (flip_subset hl) (by rwa [turn_dim])
      (by rw [flip_active];exact hs) hs' (flip_subset ht)
      (flip_subset (right_min.mp le_rfl)) (by rwa [turn_dim]) hv'
  have hu : P ≤ normal (cPart Y) := hL ▸ single_right hf hh
  intro hi'
  obtain ⟨X,hX,hx⟩ := hi
  have hv := if_right ((rows_sub hu) (hl hX))
  rw [Formula.single_test hf ((Set.inter_subset_inter_left _ (seen_active a hX)).trans hh)] at hv
  exact smul_ne_zero (mul_ne_zero hx hi') (hf.cycle.cycle.live22 hn i) hv

theorem maintain (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : finrank F₃ S = 3)
    (hs : active a S = s) (hs' : s.ncard = 11)
    (ht : t ⊆ s) (ht' : t.ncard = 10) : hull b s ≤ hull b t := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset ht
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (show (s \ t).ncard = 1 by omega)
  have hi' : i ∈ s := (show i ∈ s \ t from hi.ge rfl).1
  rw [← perp_perp (hull b s),← perp_perp (hull b t)]
  refine perp_anti fun Y hy => mem_perp_hull.mpr ?_
  have he : active a S ∩ seen b Y ⊆ {i} := by
    intro j hj
    exact hi.le ⟨hs.le hj.1,fun ht => hj.2 (mem_perp_hull.mp hy j ht)⟩
  intro j hj
  by_contra htj
  have hj' : j = i := he ⟨hs.ge hj,htj⟩
  subst j
  exact redundant hc hn hf hp hl hd hs.le hs'.le he (hs.ge hi') htj

structure Port (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (Q : Lines F₃) : Prop extends Frame a b c s P γ where
  live : Q ∈ toFrame.toChart.grid.points
  three : toFrame.toChart.grid.m Q = 3
  priv : toFrame.toChart.grid.p Q = 1

namespace Port

variable (h : Port a b c s P γ Q)
include h

abbrev ringlet (h : Port a b c s P γ Q) := h.grid.g Q
abbrev block (h : Port a b c s P γ Q) := sᶜ ∪ h.ringlet
abbrev testsOn (h : Port a b c s P γ Q) := perp (byCols P) ⊓ perp (hull c (s \ h.ringlet))

theorem dimQ : finrank F₃ Q = 1 := h.grid.point_dim h.live

theorem eleven : h.block.ncard = 11 := by
  have hd : Disjoint sᶜ h.ringlet := Set.disjoint_left.mpr fun _ hi hj => hi hj.1
  rw [block,Set.ncard_union_eq hd,h.spare,show h.ringlet.ncard = 3 from h.three]

theorem test_dim : finrank F₃ h.testsOn = 3 := by
  have he := h.grid.p_eq Q
  rw [h.four,h.priv,h.Wrank] at he
  have hh := read_sum c (perp (byCols P)) (s \ h.ringlet)
  have := perp_dim (byCols P)
  rw [cols_dim,h.line] at this
  change _ + readWidth c (perp (byCols P)) (s \ h.ringlet) = _ at he
  unfold testsOn;omega

theorem test_plane : h.testsOn ≤ byRows (normal P) := by
  rw [← perp_cols];exact inf_le_left

theorem scope_test : active c h.testsOn = h.block := by
  have ha : active c h.testsOn ⊆ h.block :=
    ((active_mono _ inf_le_right).trans (perp_scope _ _)).trans (fun _ h => or_iff_not_imp_left.mpr fun g =>
      by_contra fun e => h ⟨not_not.mp g,e⟩)
  have hx : 11 ≤ (active c h.testsOn).ncard :=
    h.strong.triple11 h.formula.cycle.cycle.flip h.plane
      (flip_subset h.test_plane) (by rw [turn_dim,h.test_dim]) (by rw [flip_active])
  exact Set.eq_of_subset_of_ncard_le ha (h.eleven.le.trans hx)

theorem in_cell (hi : i ∈ h.ringlet) : h.ringlet ⊆ cell c h.testsOn i := by
  have he : perp (hull c s) ≤ cut c h.testsOn i :=
    fun X hx => ⟨⟨perp_anti h.common hx,perp_anti (hull_mono c Set.sdiff_subset) hx⟩,
      mem_perp_hull.mp hx i hi.1⟩
  have heq : perp (hull c s) = cut c h.testsOn i := by
    refine Submodule.eq_of_le_of_finrank_le he ?_
    have := dim_perp_hull c s
    have := dim_cut c _ (h.scope_test.ge (Or.inr hi))
    have := h.test_dim
    have := h.seven
    unfold cut;omega
  intro j hj
  refine ⟨h.scope_test.ge (Or.inr hj),?_⟩
  rw [← heq]
  exact fun hv => perp_scope _ _ hv hj.1

theorem block_least : LeastSupport (flipList c) (turn h.testsOn) := by
  intro a' b' c' h'
  rw [flip_active,h.scope_test,h.eleven]
  exact h.strong.triple11 h' h.plane (flip_subset h.test_plane)
    (by rw [turn_dim,h.test_dim]) (Set.Subset.refl _)

theorem width_b : width b h.ringlet = 2 := by
  have := h.g_min h.live
  have := h.g_costs h.live
  have := h.grid.p_t Q
  have := h.priv;have := h.three
  unfold ringlet;omega

theorem width_a : width a h.ringlet = 3 := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty h.live
  have he := FiveSwap.also_three h.block_least h.formula.cycle.cycle.flip
    (by rw [turn_cell];exact h.in_cell hi) h.three (by rw [flip_width];exact h.width_b)
  rwa [flip_width] at he

theorem sees (hi : i ∈ h.ringlet) : c i ∉ byCols P := by
  obtain ⟨X,hX,hx⟩ := h.scope_test.ge (Or.inr hi)
  exact fun he => hx (mem_perp'.mp hX.1 _ he)

end Port

structure Wing (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (Q : Lines F₃) : Prop extends Port a b c s P γ Q where
  focus_dim : fyDim b s toPort.ringlet = 2

namespace Wing

variable (h : Wing a b c s P γ Q)
include h

abbrev first (h : Wing a b c s P γ Q) := focus b s h.ringlet
abbrev second (h : Wing a b c s P γ Q) := perp (hull c h.block)

theorem first_line : h.first ≤ byCols Q := h.in_col h.dimQ (Set.Subset.refl _)

theorem nonphysical : 7 ≤ width a h.block := by
  by_contra! hsmall
  have he : byRows (normal P) ≤ hull a h.block := by
    have hh := h.strong.eight h.formula h.plane h.physical h.spare
    exact hh.1.ge.trans (hull_mono _ Set.subset_union_left)
  have := h.strong.physical8 h.formula h.plane
    (Submodule.eq_of_le_of_finrank_le he (by rw [rows_dim,h.plane];exact Nat.le_of_lt_succ hsmall)).ge
  have := h.eleven;omega

theorem needed : active b h.first = h.block := by
  have ha : active b h.first ⊆ h.block := focus_scope _ _ _
  have ⟨hl,hh⟩ := h.strong.pencil10 h.formula.cycle h.dimQ h.first_line h.focus_dim.ge rfl
  refine Set.eq_of_subset_of_ncard_le ha (by_contra fun he => ?_)
  have := h.eleven
  have hd : (active b h.first).ncard = 10 := by omega
  have hv := finrank_mono (maintain h.strong h.count h.formula.cycle.cycle h.plane
    h.test_plane h.test_dim h.scope_test h.eleven ha hd)
  have := (hh hd).1
  have := h.nonphysical
  unfold width at *;omega

theorem right : finrank F₃ (rightDirs h.first) = 2 := (ruling_plane h.dimQ h.first_line h.focus_dim).1

theorem needed_c : width c h.block = 7 := by
  obtain ⟨hl,_,hcost,_,_⟩ := Oc.pencil_cost h.caps h.formula.cycle h.count
    h.dimQ h.first_line h.focus_dim h.needed (by rw [h.eleven];decide)
  have := h.nonphysical;have := h.eleven
  refine le_antisymm (by omega) ?_
  by_contra! hsmall
  have hc := (h.formula.cycle.computes h.needed.le).right_dirs
  have := h.strong.physical8 h.formula.cycle.cycle h.right
    (Submodule.eq_of_le_of_finrank_le hc (by rw [rows_dim,h.right];exact Nat.le_of_lt_succ hsmall)).ge
  omega

theorem second_dim : finrank F₃ h.second = 2 := by
  have := dim_perp_hull c h.block
  have := h.needed_c
  unfold second;omega

theorem second_line : h.second ≤ byCols (normal (rightDirs h.first)) :=
  perp_hull_le_cols (h.formula.cycle.computes h.needed.le).right_dirs

theorem second_large : 10 ≤ (active c h.second).ncard :=
  (h.strong.pencil10 h.formula.cycle.cycle (normal_line h.right)
    h.second_line h.second_dim.ge rfl).1

theorem excluded (ht : t ⊆ s \ h.ringlet)
    (hu : ∀ i ∈ t, i ∉ active c h.second) : t.ncard ≤ 1 := by
  have hx : active c h.second ∪ t ⊆ h.blockᶜ := Set.union_subset (perp_scope _ _)
    (fun _ hi he => he.elim (fun h => h (ht hi).1) (ht hi).2)
  have hd := Set.ncard_mono hx
  rw [Set.ncard_union_eq (Set.disjoint_right.mpr hu)] at hd
  have := ncard_parts h.block
  have := h.eleven;have := h.count;have := h.second_large;omega

theorem quiet (_hi : i ∈ s) (h1 : 1 ≤ fyDim b s {i}) : i ∉ active c h.second := by
  obtain ⟨Y,hY,hY'⟩ := nonzero_of_dim (A := focus b s {i}) h1
  have hy : i ∈ seen b Y := by
    intro hy
    have hu : Y ∈ perp (hull b s) := by
      refine mem_perp_hull.mpr fun j hj => ?_
      by_cases hh : j = i
      · rw [hh];exact hy
      exact mem_perp_hull.mp hY j ⟨hj,hh⟩
    have he := dim_perp_hull b s
    rw [h.full] at he
    exact hY' ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp (by omega)) _ hu)
  have he (Z) (hZ : Z ∈ h.second) :
      Y * Z = (trace (b i * Y) * trace (c i * Z)) • a i := by
    refine Formula.single_test h.formula.cycle fun j hj => by_contra fun hh => ?_
    have hj' : j ∈ s := by_contra fun e => hj.2 (mem_perp_hull.mp hZ j (.inl e))
    exact hj.1 (mem_perp_hull.mp hY j ⟨hj',hh⟩)
  intro ha
  have hh : finrank F₃ (cut c h.second i) = 1 := by
    have := dim_cut c _ ha;have := h.second_dim;unfold cut;omega
  obtain ⟨U,hU,hU'⟩ := nonzero_of_dim hh.ge
  have hL : cPart U = normal (rightDirs h.first) := Submodule.eq_of_le_of_finrank_le
    (cPart_le.mpr (h.second_line hU.1)) (by rw [normal_line h.right,cPart_dim];exact rank_nonzero hU')
  have hz : Y ∈ perp (byCols (normal (rightDirs h.first))) := by
    rw [← hL,perp_cols]
    apply zero_right
    rw [he U hU.1,show trace (c i * U) = 0 from hU.2,mul_zero,zero_smul]
  obtain ⟨Z,hZ,hz'⟩ := ha
  exact smul_ne_zero (mul_ne_zero hy hz') (h.formula.live22 h.count i)
    ((he Z hZ).symm.trans (perp_cols_mul hz (h.second_line hZ)))

theorem hit (hY : Y ∈ h.first) (hY' : Y ≠ 0) : 2 ≤ (h.ringlet ∩ seen b Y).ncard := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∈ seen b Y := by
    by_contra! hbad
    have hu : Y ∈ perp (hull b s) := mem_perp_hull.mpr fun i hi => not_ne_iff.mp (hbad i hi)
    have he := dim_perp_hull b s
    rw [h.full] at he
    exact hY' ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp (by omega)) _ hu)
  have he : s ∩ seen b Y ⊆ h.ringlet ∩ seen b Y := by
    intro j hj
    exact ⟨by_contra (fun he => hj.2 (mem_perp_hull.mp hY j ⟨hj.1,he⟩)),hj.2⟩
  have hh := he ⟨hi,hi'⟩
  obtain ⟨X,hX,hx⟩ := h.scope.ge hi
  by_contra! hsmall
  have ht := Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hh)
    (by rw [Set.ncard_singleton];exact Nat.le_of_lt_succ hsmall)
  have hu : X * Y ∈ byCols P := cols_sends le_rfl hX Y
  rw [Formula.single_test h.formula ((Set.inter_subset_inter_left _
    ((seen_active _ hX).trans h.scope.le)).trans (he.trans ht.ge))] at hu
  exact h.sees hh.1 ((Submodule.smul_mem_iff _ (mul_ne_zero hx hi')).mp hu)

theorem aligned (w : Wing a b c s P γ R) :
    ∃ Y ∈ w.first, Y ≠ 0 ∧ Y ∈ byRows (rightDirs h.first) := by
  obtain ⟨q,hq',hq⟩ := nonzero_of_dim w.dimQ.ge
  have hd := finrank_sup_add_finrank_inf_eq (rightDirs w.first) (rightDirs h.first)
  have hb := finrank_le (rightDirs w.first ⊔ rightDirs h.first : Lines F₃)
  rw [dimV] at hb
  rw [w.right,h.right] at hd
  change finrank F₃ (rightDirs w.first ⊔ rightDirs h.first : Lines F₃) +
    finrank F₃ (rightDirs w.first ⊓ rightDirs h.first : Lines F₃) = 2 + 2 at hd
  have hh : 1 ≤ finrank F₃ (rightDirs w.first ⊓ rightDirs h.first : Lines F₃) := by omega
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim hh
  exact ⟨dy q p,(ruling_plane w.dimQ w.first_line w.focus_dim).2.ge
    (dy_rect hq' hp.1),dy_ne hq hp',dy_rows hp.2 _⟩

theorem unique (w : Wing a b c s P γ R) : Q = R := by
  by_contra hn
  obtain ⟨Y,hY,hY',he⟩ := h.aligned w
  have hh : w.ringlet ∩ seen b Y ⊆ s \ h.ringlet :=
    fun _ hi => ⟨hi.1.1,fun hp => Set.disjoint_left.mp (h.grid.g_disj hn) hp hi.1⟩
  have hb := w.hit hY hY'
  suffices (w.ringlet ∩ seen b Y).ncard ≤ 1 by omega
  apply h.excluded hh
  rintro i hi ⟨Z,hZ,hz⟩
  have hu : Y * Z = 0 :=
    perp_cols_mul (by rw [perp_cols,normal_normal];exact he) (h.second_line hZ)
  have ht : seen b Y ∩ seen c Z ⊆ w.ringlet := by
    intro j hj
    have hjs : j ∈ s := by_contra fun hn => hj.2 (mem_perp_hull.mp hZ j (.inl hn))
    exact by_contra fun hn => hj.1 (mem_perp_hull.mp hY j ⟨hjs,hn⟩)
  have := h.formula.cycle.inter_relation ht ⟨hi.2,hz⟩ hu
  rw [w.width_a,show w.ringlet.ncard = 3 from w.three] at this
  omega

theorem few_quiet (hk : h.grid.k = 5) : h.grid.off.ncard ≤ 1 := by
  have he : h.grid.off ⊆ s \ h.ringlet :=
    fun _ hi => ⟨hi.1,fun hn => hi.2 (h.grid.marks_g h.live hn)⟩
  apply h.excluded he
  intro i hi
  refine h.quiet (he hi).1 ?_
  have hi' := Set.singleton_subset_iff.mpr hi
  have hh := h.grid.dmono hi'
  rw [h.grid.d_off] at hh
  have hm := h.cost_five hk (hi'.trans (he.trans Set.sdiff_subset))
  rw [Set.ncard_singleton] at hm
  omega

end Wing

namespace Frame

variable (h : Frame a b c s P γ) (hk : h.grid.k = 5)
include h hk

omit hk in
theorem atom_leaf (hl : finrank F₃ L = 2) (ht : (s \ h.grid.band L).ncard ≤ 4) :
    (s \ h.grid.band L).ncard = 3 ∧ h.grid.b (s \ h.grid.band L) = 0 := by
  obtain ⟨x,hx,he⟩ := h.band_eq hl
  have hr := dy_rank h.basis0 hx
  have hd := (h.formula.gives (Set.Subset.refl (seen a (dy γ x)))).left_space
  rw [cPart_dy hx,show F₃ ∙ γ = P from h.regular] at hd
  have hh : wt a (dy γ x) = 3 :=
    (Residual.dyad h.formula h.count hr).resolve_right (by rw [he] at ht;unfold wt;omega)
  have hb : readWidth c (perp (byCols P)) (seen a (dy γ x)) + 3 * finrank F₃ P =
      width c (seen a (dy γ x)) := exteriorTests_dim hd
  have := width_le c (seen a (dy γ x))
  rw [he,h.Wrank]
  unfold wt at hh
  unfold vRank
  rw [h.line] at hb
  omega

theorem private_wing (hQ : Q ∈ h.grid.points) (hp : h.grid.p Q = h.grid.a Q) :
    Wing a b c s P γ Q := by
  obtain ⟨hh,hp',he⟩ := h.missing hk hQ hp
  exact ⟨⟨h,hQ,hh,hp.trans hp'⟩,he⟩

theorem aligned (hl : finrank F₃ L = 2)
    (hu : ∀ Q, ¬ Q ≤ L → h.grid.p Q = h.grid.a Q) :
    ∀ Q ∈ h.grid.points, Q ≤ L := by
  intro Q hQ
  by_contra hn
  have W := h.private_wing hk hQ (hu Q hn)
  have he : s \ h.grid.band L ⊆ W.ringlet ∪ h.grid.off := by
    intro i hi
    have hh : ¬ h.grid.atPt i ≤ L := fun ht => hi.2 ((h.grid.band_pt hi.1).mp ht)
    by_cases hpt : h.grid.atPt i ∈ h.grid.points
    · exact .inl ⟨hi.1,(W.unique (h.private_wing hk hpt (hu _ hh))).symm⟩
    exact .inr ⟨hi.1,fun hb => hpt hb.2⟩
  have hh := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have hg : W.ringlet.ncard = 3 := W.three
  have := W.few_quiet hk
  have hv := (h.atom_leaf hl (by omega)).2
  have hb : h.grid.a Q ≤ h.grid.b (s \ h.grid.band L) := h.grid.bmono (h.grid.out_band hn)
  exact (show 0 < h.grid.a Q from hQ).not_ge (hb.trans hv.le)

theorem line_of_high : ∃ L : Lines F₃, finrank F₃ L = 2 ∧ ∀ Q ∈ h.grid.points, Q ≤ L := by
  obtain ⟨Q,hQ⟩ := h.not_direct hk
  obtain ⟨L,hl,_,_,hu⟩ := h.grid.codim_one (by rw [hk,h.four]) hQ
  exact ⟨L,hl,h.aligned hk hl hu⟩

omit hk in
theorem on_line (hl : finrank F₃ L = 2) (ha : ∀ Q ∈ h.grid.points, Q ≤ L) :
    h.grid.off = s \ h.grid.band L ∧ h.grid.off.ncard = 3 := by
  have he : s \ h.grid.band L ⊆ h.grid.off := by
    intro i hi
    exact ⟨hi.1,fun ht => hi.2 ((h.grid.band_pt hi.1).mp (ha _ ht.2))⟩
  have hh := (Set.ncard_mono he).trans h.population.2
  have ht := (h.atom_leaf hl (by omega)).1
  have hu := Set.ncard_mono he
  have := h.population.2
  exact ⟨(Set.eq_of_subset_of_ncard_le he (by omega)).symm,by omega⟩

end Frame

variable {x' y' z' p' q' r' d u' v' : V F₃} {A B C X' Y' Z' : M F₃} {P' Q' L' O : Lines F₃}
variable {t₁ t₂ t₃ : Set I} {α β δ : F₃} {S₁ S₂ S₃ : Family F₃}

structure Axes (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃) : Prop
    extends Frame a b c s P γ where
  long : Apart F₃ x y
  short : Apart F₃ p q
  start : (dy x p) ∈ (perp (hull c s))
  next : (dy y q) ∈ (perp (hull c s))

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem interior_dim : finrank F₃ (perp (hull c s)) = 2 := by
  have := dim_perp_hull c s;have := h.seven;omega

theorem row_space : (hull a (sᶜ)) = (byRows (normal P)) :=
  (h.strong.eight h.formula h.plane h.physical h.spare).1

theorem axes : ∃ x y p q, (Axes a b c s P γ x y p q) := by
  obtain ⟨_,X,Y,h1,h2,hr,he⟩ := h.strong.eight h.formula h.plane h.physical h.spare
  rw [compl_compl] at he
  obtain ⟨x,p,hx,hp,rfl⟩ := as_dy h1
  obtain ⟨y,q,hy,hq,rfl⟩ := as_dy h2
  refine ⟨x,y,p,q,h,⟨hx,fun hn => ?_⟩,⟨hp,fun hn => ?_⟩,
    he.ge (mem_sup_left (mem_span_singleton_self _)),he.ge (mem_sup_right (mem_span_singleton_self _))⟩
  · have := rank_le_cols (add_mem (dy_cols (mem_span_singleton_self x) p) (dy_cols hn q))
    rw [hr,finrank_span_singleton hx] at this;omega
  have := rank_le_rows (add_mem (dy_rows (mem_span_singleton_self p) x) (dy_rows hn y))
  rw [hr,finrank_span_singleton hp] at this;omega

theorem upper (hX : X ∈ (perp (hull c s))) (hh : 7 ≤ width b (sᶜ)) (hr : X.rank = 1) :
    wt c X = 3 ∨ wt c X = 5 ∧ width a (seen c X) = 4 ∧ width b (seen c X) = 4 := by
  rcases Oc.dyad h.caps h.formula.cycle.cycle h.count hr with hh'|hh'|hw
  · exact .inl hh'
  · exact .inr hh'
  have hu := (seen_active c hX).trans (perp_scope c s)
  have he := width_union b ((sᶜ) \ seen c X) (seen c X)
  rw [Set.sdiff_union_of_subset hu] at he
  have ht := width_le b ((sᶜ) \ seen c X)
  rw [Set.ncard_sdiff hu,h.spare,← wt] at ht
  have hl := Set.ncard_mono hu;rw [h.spare,← wt] at hl
  have hf := h.formula.cycle.cycle.factor_rank X
  have hv := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c X))).right_space
  have hm := (through_rows h.caps h.formula h.count ((rPart_dim X).trans hr) hv).1
  unfold wt at *
  omega

end Frame

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem flip : Axes a b c s P γ y x q p :=
  ⟨h.toFrame,h.long.symm,h.short.symm,h.next,h.start⟩

theorem on_left : p ∈ (normal P) := (dy_rows_iff h.long.1).mp (h.toRay.block h.start)
theorem on_right : q ∈ (normal P) := h.flip.on_left

theorem left_rank : (dy x p).rank = 1 := dy_rank h.long.1 h.short.1
theorem right_rank : (dy y q).rank = 1 := h.flip.left_rank

theorem independent : Apart F₃ (dy x p) (dy y q) := by
  refine ⟨fun hm => ?_,fun hm => ?_⟩
  · have := h.left_rank;rw [hm,rank_zero] at this;omega
  have hh := (span_singleton_le_iff_mem _ _).mpr
    (dy_cols (mem_span_singleton_self x) p : (dy x p) ∈ byCols (F₃ ∙ x)) hm
  exact h.long.2 ((dy_cols_iff h.short.symm.1).mp hh)

theorem supported : (seen c (dy x p)) ∪ (seen c (dy y q)) ⊆ (sᶜ) := by
  rw [h.independent.seen_union h.interior_dim h.start h.next];exact perp_scope _ _

theorem left_sub : (seen c (dy x p)) ⊆ (sᶜ) := Set.subset_union_left.trans h.supported

theorem true_left : byCols (F₃ ∙ x) ≤ (hull b (seen c (dy x p))) := by
  have hh := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c (dy x p)))).left_space
  rw [cPart_dy h.short.1] at hh
  exact hh

theorem true_right : byRows (F₃ ∙ p) ≤ (hull a (seen c (dy x p))) := by
  have hh := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c (dy x p)))).right_space
  rw [rPart_dy h.long.1] at hh
  exact hh

theorem true_space : (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) ≤ (hull b (sᶜ)) := by
  rw [cols_sup]
  exact sup_le (h.true_left.trans (hull_mono b h.left_sub))
    (h.flip.true_left.trans (hull_mono b h.flip.left_sub))

theorem five_pair_bound (hx : wt c (dy x p) = 5) (hy : wt c (dy y q) = 5) :
    width b ((seen c (dy x p)) ∪ (seen c (dy y q))) ≤ 6 := by
  have hh := h.formula.cycle.cycle.flip.two_fives h.count (X := (dy x p)ᵀ) (Y := (dy y q)ᵀ)
    (by rw [rank_transpose,h.left_rank]) (by rw [rank_transpose,h.right_rank])
    (by rwa [wt_transpose]) (by rwa [wt_transpose])
    (by rw [seen_transpose,seen_transpose];exact (Set.ncard_mono h.supported).trans h.spare.le)
  rwa [flip_width,seen_transpose,seen_transpose] at hh

theorem combined (hx : wt c (dy x p) = 5) (hy : wt c (dy y q) = 5) : (seen c (dy x p)) ∪ (seen c (dy y q)) = (sᶜ) := by
  have hh := pair_dyads_rank h.long h.short
  have hp : Apart F₃ x (-y) := ⟨h.long.1,fun he => h.long.2 (neg_mem_iff.mp he)⟩
  have hu : ((dy x p) - (dy y q)).rank = 2 := by
    have := pair_dyads_rank hp h.short
    rwa [sub_eq_add_neg,dy,dy,← neg_vecMulVec]
  have hr (Z : M F₃) (hz : Z.rank = 2) : 6 ≤ wt c Z := by
    have := finrank_mono (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c Z))).left_space
    rw [cols_dim,cPart_dim,hz,← width] at this
    exact this.trans (width_le _ _)
  have := hr _ hh;have := hr _ hu
  have := four_weights c (dy x p) (dy y q)
  exact Set.eq_of_subset_of_ncard_le h.supported (by rw [h.spare];omega)

theorem weight_atom (hh : 7 ≤ width b (sᶜ)) : wt c (dy x p) = 3 ∨ wt c (dy y q) = 3 := by
  rcases h.toFrame.upper h.start hh h.left_rank with hx|⟨hx,_⟩
  · exact .inl hx
  rcases h.toFrame.upper h.next hh h.right_rank with hy|⟨hy,_⟩
  · exact .inr hy
  have ht := h.five_pair_bound hx hy
  rw [h.combined hx hy] at ht
  omega

theorem upper_eight (hh : width b (sᶜ) = 8) : wt c (dy x p) = 3 := by
  have hs := width_union b ((sᶜ) \ (seen c (dy x p))) (seen c (dy x p))
  rw [Set.sdiff_union_of_subset h.left_sub,hh] at hs
  have ht := width_le b ((sᶜ) \ (seen c (dy x p)))
  rw [Set.ncard_sdiff h.left_sub,h.spare,← wt] at ht
  have := h.toFrame.upper h.start (by omega) h.left_rank
  omega

end Axes

namespace Port

variable (h : (Port a b c s P γ Q))
include h

theorem inner_le : (perp (hull c s)) ≤ (h.testsOn) :=
  le_inf (perp_anti h.common) (perp_anti (hull_mono c Set.sdiff_subset))

theorem away (k' : Port a b c s P γ R) (hne : Q ≠ R) :
    Disjoint (h.ringlet) k'.ringlet :=
  Set.disjoint_left.mpr fun _ hi hj => hne (hi.2.symm.trans hj.2)

theorem through : 7 ≤ width a (h.block) := by
  by_contra! hsmall
  have he : (byRows (normal P)) ≤ hull a (h.block) := h.row_space.ge.trans (hull_mono _ Set.subset_union_left)
  have := h.strong.physical8 h.formula h.plane
    (Submodule.eq_of_le_of_finrank_le he (by rw [rows_dim,h.plane];exact Nat.le_of_lt_succ hsmall)).ge
  have := h.eleven;omega

theorem different (k' : Port a b c s P γ R) (hne : Q ≠ R) :
    ¬ (h.testsOn) ≤ k'.testsOn := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty h.live
  exact fun he => (k'.scope_test.le (active_mono _ he (h.scope_test.ge (.inr hi)))).elim
    (fun hx => hx hi.1) (fun hj => Set.disjoint_left.mp (h.away k' hne) hi hj)

theorem joined (k' : Port a b c s P γ R) (hne : Q ≠ R) :
    Cq.Four (flipList c) (flipList b) (flipList a) (h.block ∪ k'.ringlet)
      (normal P) (turn (h.testsOn ⊔ k'.testsOn)) := by
  have hd : finrank F₃ (h.testsOn ⊔ k'.testsOn : Family F₃) = 4 := by
    have hl := finrank_mono (le_inf h.inner_le k'.inner_le)
    rw [h.interior_dim] at hl
    have := finrank_sup_add_finrank_inf_eq h.testsOn k'.testsOn
    have := h.test_dim
    have := k'.test_dim
    have he : ¬ finrank F₃ (h.testsOn ⊔ k'.testsOn : Family F₃) ≤ finrank F₃ k'.testsOn :=
      fun hm => h.different k' hne (le_sup_left.trans (Submodule.eq_of_le_of_finrank_le le_sup_right hm).ge)
    omega
  refine ⟨h.formula.cycle.cycle.flip,h.count,h.strong.toCpCaps,h.plane,
    flip_subset (sup_le h.test_plane k'.test_plane),by rw [turn_dim,hd],?_,.inr ⟨?_,h.strong⟩⟩
  · rw [flip_active]
    apply Set.Subset.antisymm
    · refine (active_join c _ _).trans ?_
      rw [h.scope_test,k'.scope_test]
      unfold block;exact fun _ hi => hi.elim Or.inl (fun hj => hj.elim (.inl ∘ .inl) Or.inr)
    exact Set.union_subset (h.scope_test.ge.trans (active_mono _ le_sup_left))
      (Set.subset_union_right.trans (k'.scope_test.ge.trans (active_mono _ le_sup_right)))
  have he : Disjoint h.block k'.ringlet := Set.disjoint_left.mpr fun _ hi hj =>
    hi.elim (fun hx => hx hj.1) (fun hx => Set.disjoint_left.mp (h.away k' hne) hx hj)
  rw [Set.ncard_union_eq he,h.eleven,show k'.ringlet.ncard = 3 from k'.three]

theorem unique (k' : Port a b c s P γ R) (hne : Q ≠ R) (hl : finrank F₃ L = 2)
    (hu : (h.testsOn) ≤ byCols L) (hv : k'.testsOn ≤ byCols L) : False := by
  have H := h.joined k' hne
  have he := flip_subset (sup_le hu hv)
  rw [turn_cols] at he
  exact H.no_square hl (Submodule.eq_of_le_of_finrank_eq (le_inf H.block he)
    (by rw [H.dim,rect_dim h.plane,hl]))

theorem square_bound (hl : finrank F₃ L = 2) (hu : (h.testsOn) ≤ byCols L) :
    width b (h.block) ≤ 7 := by
  have hc := square_hyperplane_lb I hl h.plane (le_inf hu h.test_plane) h.test_dim
  have he := hc.joint (h.formula.cycle.cycle.computes h.scope_test.le)
    h.scope_test.ge hu h.test_plane
  rw [h.eleven,hl,h.plane] at he
  have := h.through
  omega

end Port

structure Bud (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (Q : Lines F₃) (z r : V F₃) : Prop extends Port a b c s P γ Q where
  long0 : z ≠ 0
  short0 : r ≠ 0
  edge : (dy z r) ∈ toPort.testsOn
  outer : (dy z r) ∉ (perp (hull c s))

namespace Bud

variable (h : (Bud a b c s P γ Q z r))
include h

theorem lies : r ∈ (normal P) := (dy_rows_iff h.long0).mp (h.test_plane h.edge)
theorem rank_one : (dy z r).rank = 1 := dy_rank h.long0 h.short0
theorem cost : (seen c (dy z r)) ⊆ (h.block) := (seen_active c h.edge).trans h.scope_test.le
theorem span : (h.testsOn) = (perp (hull c s)) ⊔ F₃ ∙ (dy z r) := by
  refine (Submodule.eq_of_le_of_finrank_le
    (sup_le h.inner_le ((span_singleton_le_iff_mem _ _).mpr h.edge)) ?_).symm
  have he : ¬ finrank F₃ ((perp (hull c s)) ⊔ F₃ ∙ (dy z r) : Family F₃) ≤ finrank F₃ (perp (hull c s)) :=
    fun ht => h.outer ((Submodule.eq_of_le_of_finrank_le le_sup_left ht).ge
      (mem_sup_right (mem_span_singleton_self _)))
  rw [h.test_dim];rw [h.interior_dim] at he;omega

theorem cover : (h.block) ⊆ active c (perp (hull c s)) ∪ (seen c (dy z r)) := by
  have ht := h.scope_test.ge
  rw [h.span] at ht
  have he := ht.trans (active_join c _ _)
  rwa [active_line] at he

theorem lit : (h.ringlet) ⊆ (seen c (dy z r)) :=
  fun _ hi => (h.cover (.inr hi)).resolve_left fun he => perp_scope _ _ he hi.1

theorem trace_s : (seen c (dy z r)) ∩ s = (h.ringlet) := by
  exact Set.Subset.antisymm (fun _ hi => (h.cost hi.1).resolve_left fun hn => hn hi.2)
    (fun _ hi => ⟨h.lit hi,hi.1⟩)

theorem extras (H : (Axes a b c s P γ x y p q)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ⊆ (seen c (dy z r)) := by
  intro i hi
  refine (h.cover (.inl hi.1)).resolve_left ?_
  rw [← H.independent.seen_union H.interior_dim H.start H.next]
  exact hi.2

theorem distinct (H : (Axes a b c s P γ x y p q)) : Apart F₃ p r := by
  refine ⟨H.short.1,fun hr => ?_⟩
  have he : Apart F₃ (dy x p) (dy z r) :=
    ⟨H.independent.1,fun hn => h.outer ((span_singleton_le_iff_mem _ _).mpr H.start hn)⟩
  exact no_pencil h.strong h.count h.formula.cycle.cycle.flip h.plane
    (flip_subset h.test_plane) (by rw [turn_dim,h.test_dim])
    (by rw [flip_active];exact h.scope_test.le) h.eleven.le
    (flip_subset (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.inner_le H.start))
      ((span_singleton_le_iff_mem _ _).mpr h.edge)))
    (flip_subset (sup_le ((span_singleton_le_iff_mem _ _).mpr
          (dy_rows (mem_span_singleton_self p) x)) ((span_singleton_le_iff_mem _ _).mpr (dy_rows hr z))))
    (by rw [turn_dim,he.dim]) (finrank_span_singleton H.short.1)

theorem different (k' : Bud a b c s P γ R z' r') (hne : Q ≠ R) :
    (dy z r) ∉ k'.testsOn := fun he => h.toPort.different k'.toPort hne (by
      rw [h.span]; exact sup_le k'.inner_le ((span_singleton_le_iff_mem _ _).mpr he))

end Bud

namespace Port

variable (h : (Port a b c s P γ Q))
include h

theorem test_basis : High.HasBasis (turn h.testsOn) := by
  have hl := flip_subset h.test_plane
  have hd : finrank F₃ (turn h.testsOn) = 3 := by rw [turn_dim,h.test_dim]
  by_cases hr : finrank F₃ (rightDirs (turn h.testsOn)) = 3
  · apply High.WideTriple.basis I h.plane hl hd hr
    intro hc
    have := hc (h.formula.cycle.cycle.flip.computes
      (show active (flipList c) (turn h.testsOn) ⊆ h.block by rw [flip_active,h.scope_test]))
    have := h.eleven;omega
  have hh := (rightDirs (turn h.testsOn)).finrank_le
  rw [dimV] at hh
  have := rect_bound h.plane hl
  rw [hd] at this
  exact Cq.Triple.face_basis h.plane (show finrank F₃ (rightDirs (turn h.testsOn)) = 2 by omega)
    (le_inf hl (right_min.mp le_rfl)) hd

theorem extend (he : (perp (hull c s)) ≤ S) (hn : ¬ (h.testsOn) ≤ S) :
    ∃ z r, (Bud a b c s P γ Q z r) ∧ (dy z r) ∉ S := by
  obtain ⟨X,hx,Y,hy,Z,hz,h₁,h₂,h₃,heq⟩ := h.test_basis
  by_contra! hno
  have ht (B : M F₃) (hb : B ∈ turn h.testsOn) (hr : B.rank = 1) : F₃ ∙ B ≤ turn S := by
    refine (span_singleton_le_iff_mem _ _).mpr (turn_mem.mpr ?_)
    obtain ⟨u,v,hu,hv,heq'⟩ := as_dy (show Bᵀ.rank = 1 by rw [rank_transpose,hr])
    rw [heq']
    by_cases hm : dy u v ∈ (perp (hull c s))
    · exact he hm
    exact hno u v ⟨h,hu,hv,heq' ▸ turn_mem.mp hb,hm⟩
  have ha := flip_subset (show turn h.testsOn ≤ turn S by
    rw [← heq];exact sup_le (sup_le (ht _ hx h₁) (ht _ hy h₂)) (ht _ hz h₃))
  rw [turn_twice,turn_twice] at ha
  exact hn ha

theorem bud : ∃ z r, (Bud a b c s P γ Q z r) := by
  obtain ⟨z,r,hb,_⟩ := h.extend (le_refl (perp (hull c s))) (fun he => by
    have := finrank_mono he;rw [h.test_dim,h.interior_dim] at this;omega)
  exact ⟨z,r,hb⟩

end Port

structure Full (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃)
    (Q : Lines F₃) (z r : V F₃) : Prop extends Axes a b c s P γ x y p q, Bud a b c s P γ Q z r where
  beyond : z ∉ ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)

structure Flat (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃)
    (Q : Lines F₃) : Prop extends Axes a b c s P γ x y p q, Port a b c s P γ Q where
  square : toPort.testsOn ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃))

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem inner : (perp (hull c s)) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by
  rw [← h.independent.basis h.interior_dim h.start h.next]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr
    (dy_cols (mem_sup_left (mem_span_singleton_self x)) p))
    ((span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_sup_right (mem_span_singleton_self y)) q))

theorem either (k' : (Port a b c s P γ Q)) : (Flat a b c s P γ x y p q Q) ∨ ∃ z r, (Full a b c s P γ x y p q Q z r) := by
  by_cases ht : k'.testsOn ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃))
  · exact .inl ⟨h,k'.live,k'.three,k'.priv,ht⟩
  obtain ⟨z,r,hb,hb'⟩ := k'.extend h.inner ht
  exact .inr ⟨z,r,h,hb.live,hb.three,hb.priv,hb.long0,hb.short0,hb.edge,hb.outer,
    fun hz => hb' (dy_cols hz r)⟩

end Axes

namespace Flat

variable (h : (Flat a b c s P γ x y p q Q))
include h

theorem upper : width b (sᶜ) ≤ 7 :=
  (width_mono b Set.subset_union_left).trans (h.square_bound h.long.dim h.square)

theorem other (k' : Port a b c s P γ R) (hne : Q ≠ R) :
    ∃ z r, Full a b c s P γ x y p q R z r := by
  rcases h.either k' with hk|hk
  · exact (h.unique k' hne h.long.dim h.square hk.square).elim
  exact hk

end Flat

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem swap : Full a b c s P γ y x q p Q z r :=
  ⟨h.toAxes.flip,h.live,h.three,h.priv,h.long0,h.short0,h.edge,h.outer,by rw [sup_comm];exact h.beyond⟩

theorem rp : Apart F₃ r p := (h.distinct h.toAxes).symm
theorem rq : Apart F₃ r q := (h.distinct h.toAxes.flip).symm
theorem xz : Apart F₃ x z := ⟨h.long.1,fun hz => h.beyond (mem_sup_left hz)⟩
theorem yz : Apart F₃ y z := ⟨h.long.ne,fun hz => h.beyond (mem_sup_right hz)⟩

theorem outside : (F₃ ∙ z ⊔ ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) : Lines F₃) = ⊤ := by
  have hh := Submodule.finrank_lt_finrank_of_lt
    (show ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) < (F₃ ∙ z ⊔ ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) : Lines F₃) from ⟨le_sup_right,fun he => h.beyond
      (he (mem_sup_left (mem_span_singleton_self _)))⟩)
  have := (F₃ ∙ z ⊔ ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) : Lines F₃).finrank_le
  rw [h.long.dim] at hh
  exact Submodule.eq_top_of_finrank_eq (by rw [dimV] at this ⊢;omega)

theorem all_long : byCols (F₃ ∙ z) ⊔ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) = ⊤ := by
  rw [← cols_sup,h.outside]
  exact Submodule.eq_top_of_finrank_eq (by rw [cols_dim,finrank_top,dimV,dimM])

theorem true_extra : byCols (F₃ ∙ z) ≤ hull b (seen c (dy z r)) := by
  have hh := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c (dy z r)))).left_space
  rw [cPart_dy h.short0] at hh;exact hh

theorem all : width b (h.block) = 9 := by
  have he := sup_le (h.true_extra.trans (hull_mono b h.cost))
    (h.true_space.trans (hull_mono b (show (sᶜ) ⊆ (h.block) from Set.subset_union_left)))
  rw [h.all_long,top_le_iff] at he
  rw [width,he,finrank_top,dimM]

theorem lower : 7 ≤ width b (sᶜ) := by
  have he := width_union b (sᶜ) (h.ringlet)
  rw [h.width_b,← Port.block,h.all] at he;omega

theorem bound : width b (sᶜ) = 7 ∨ width b (sᶜ) = 8 := by
  have := h.lower
  have := width_le b (sᶜ)
  have := h.spare;omega

end Full

def partSum (a b c : I → M F₃) (D : Set I) (Y Z : M F₃) :=
  ∑ i ∈ D.toFinset, (trace (b i * Y) * trace (c i * Z)) • a i

theorem parts (hf : Formula a b c) (D : Set I) (Y Z : M F₃) :
    Y * Z = partSum a b c D Y Z + partSum a b c Dᶜ Y Z := by
  rw [hf.cycle.output,partSum,partSum,Set.toFinset_compl,sum_add_sum_compl]

theorem part_mem (hm : ∀ i ∈ D, i ∈ seen b Y → i ∈ seen c Z → a i ∈ S) :
    partSum a b c D Y Z ∈ S := by
  apply S.sum_mem
  intro i hi
  by_cases hb : trace (b i * Y) = 0
  · rw [hb,zero_mul,zero_smul];exact zero_mem _
  by_cases hc : trace (c i * Z) = 0
  · rw [hc,mul_zero,zero_smul];exact zero_mem _
  exact S.smul_mem _ (hm i (Set.mem_toFinset.mp hi) hb hc)

theorem part_vanish (hm : ∀ i ∈ D, i ∈ seen b Y → i ∉ seen c Z) :
    partSum a b c D Y Z = 0 :=
  (Submodule.mem_bot F₃).mp (part_mem fun i hi hb hc => (hm i hi hb hc).elim)

theorem part_single (hi : i ∈ D) (hm : D ∩ seen b Y ∩ seen c Z ⊆ {i}) :
    partSum a b c D Y Z = (trace (b i * Y) * trace (c i * Z)) • a i := by
  apply sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)
  intro j hj hn
  by_cases hb : trace (b j * Y) = 0
  · rw [hb,zero_mul,zero_smul]
  rw [show trace (c j * Z) = 0 from by_contra fun he =>
    hn (hm ⟨⟨Set.mem_toFinset.mp hj,hb⟩,he⟩),mul_zero,zero_smul]

theorem part_extract (hi : i ∈ D) (hb : i ∈ seen b Y) (hc : i ∈ seen c Z)
    (hu : partSum a b c D Y Z ∈ S)
    (hm : ∀ j ∈ D, j ≠ i → j ∈ seen b Y → j ∈ seen c Z → a j ∈ S) : a i ∈ S := by
  refine (S.smul_mem_iff (mul_ne_zero (show trace (b i * Y) ≠ 0 from hb)
    (show trace (c i * Z) ≠ 0 from hc))).mp ?_
  unfold partSum at hu
  rw [← sum_erase_add _ _ (Set.mem_toFinset.mpr hi)] at hu
  refine (S.add_mem_iff_right ?_).mp hu
  apply S.sum_mem
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  by_cases hjb : trace (b j * Y) = 0
  · rw [hjb,zero_mul,zero_smul];exact zero_mem _
  by_cases hjc : trace (c j * Z) = 0
  · rw [hjc,mul_zero,zero_smul];exact zero_mem _
  exact S.smul_mem _ (hm j (Set.mem_toFinset.mp hj') hne hjb hjc)

theorem dy_product (Y : M F₃) (z r : V F₃) : Y * (dy z r) = dy (Y *ᵥ z) r := mul_vecMulVec _ _ _

namespace Bud

variable (h : (Bud a b c s P γ Q z r))
include h

theorem piece (Y : M F₃) : Y * (dy z r) - (partSum a b c (sᶜ) Y (dy z r)) ∈ (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) := by
  have he : Y * (dy z r) - (partSum a b c (sᶜ) Y (dy z r)) = partSum a b c s Y (dy z r) := by
    have := parts h.formula (sᶜ) Y (dy z r)
    rwa [compl_compl,← sub_eq_iff_eq_add'] at this
  refine ⟨he.symm ▸ ?_,sub_mem ?_ ?_⟩
  · exact part_mem fun i hi _ hc => mem_hull _ (h.trace_s.le ⟨hc,hi⟩)
  · rw [dy_product];exact dy_rows h.lies _
  exact part_mem fun _ hi _ _ => h.row_space.le (mem_hull _ hi)

theorem mark_dim : finrank F₃ (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) ≤ 2 := by
  have := finrank_sup_add_finrank_inf_eq (hull a (h.ringlet)) (byRows (normal P))
  rw [← h.row_space,sup_comm,← hull_union_eq,← width,← width,← width] at this
  have hd : width a (sᶜ) = 6 := by rw [width,h.row_space,rows_dim,h.plane]
  rw [← h.row_space];have := h.width_a;have := h.through
  unfold Port.block at *;omega

end Bud

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem killed (hY : Y ∈ (perp (hull b (sᶜ)))) (hz : Y * (dy z r) = 0) : Y = 0 := by
  have he : Y ∈ perp (byCols (F₃ ∙ z)) := by
    have := zero_right hz
    rwa [perp_cols,← cPart_dy h.short0]
  have hi : (1 : M F₃) ∈ (byCols (F₃ ∙ z)) ⊔ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by rw [h.all_long];exact mem_top
  obtain ⟨B,hb,C,hc,heq⟩ := Submodule.mem_sup.mp hi
  rw [← Matrix.mul_one Y,← heq,mul_add,perp_cols_mul he hb,
    perp_cols_mul (perp_anti h.true_space hY) hc,zero_add]

theorem mark_image : (perp (hull b (sᶜ))).map (LinearMap.mulRight F₃ (dy z r)) ≤ (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) := by
  rintro _ ⟨Y,hY,rfl⟩
  have hm := h.piece Y
  rw [part_vanish (fun i hi hb => (hb (mem_perp_hull.mp hY i hi)).elim),sub_zero] at hm
  exact hm

theorem mark_eq (hh : (width b (sᶜ) = 7)) : (perp (hull b (sᶜ))).map (LinearMap.mulRight F₃ (dy z r)) = (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) := by
  have hz : (perp (hull b (sᶜ))) ⊓ (LinearMap.mulRight F₃ (dy z r)).ker = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ht => h.killed ht.1 ht.2
  have hd := dim_map (LinearMap.mulRight F₃ (dy z r)) (perp (hull b (sᶜ)))
  rw [hz,finrank_bot,add_zero] at hd
  refine Submodule.eq_of_le_of_finrank_le h.mark_image ?_
  rw [hd];have := h.mark_dim;have := dim_perp_hull b (sᶜ);omega

theorem supported_short (hh : (width b (sᶜ) = 7)) (Y : M F₃) : (partSum a b c (sᶜ) Y (dy z r)) ∈ (byRows (F₃ ∙ r)) := by
  have ht := h.piece Y
  rw [← h.mark_eq hh] at ht
  obtain ⟨B,_,he⟩ := ht
  change B * (dy z r) = _ at he
  rw [show (partSum a b c (sᶜ) Y (dy z r)) = Y * (dy z r) - B * (dy z r) by rw [he,sub_sub_cancel],dy_product,dy_product]
  exact sub_mem (dy_rows (mem_span_singleton_self _) _) (dy_rows (mem_span_singleton_self _) _)

theorem supplied (hh : (width b (sᶜ) = 7)) (hY : ∀ i ∈ (sᶜ), i ∈ (seen c (dy z r)) → i ∉ seen b Y) :
    ∃ B ∈ (perp (hull b (sᶜ))), B *ᵥ z = Y *ᵥ z := by
  have ht := h.piece Y
  rw [← h.mark_eq hh,part_vanish (fun i hi hb hc => hY i hi hc hb),sub_zero] at ht
  obtain ⟨B,hb,he⟩ := ht
  change B * (dy z r) = _ at he
  rw [dy_product,dy_product] at he
  refine ⟨B,hb,?_⟩
  by_contra hn
  exact dy_ne (sub_ne_zero.mpr hn) h.short0 (by rw [dy,sub_vecMulVec,sub_eq_zero];exact he)

end Full

/-- The contribution on D to a dyadic test stays in its short ruling. -/
def Short (a b c : I → M F₃) (D : Set I) (z r : V F₃) : Prop :=
  ∀ Y, partSum a b c D Y (dy z r) ∈ (byRows (F₃ ∙ r))

namespace Short

variable (h : Short a b c D z r)
include h

theorem free (hi : i ∈ D) (hn : i ∉ circuit b D) (hc : i ∈ (seen c (dy z r))) : a i ∈ (byRows (F₃ ∙ r)) := by
  obtain ⟨Y,hy,hY⟩ := alone_input hi hn
  exact part_extract hi hy hc (h Y) fun j hj hji ht => (hY j hj hji ht).elim

theorem depends (hi : i ∈ D) (hc : i ∈ (seen c (dy z r))) (ha : a i ∉ (byRows (F₃ ∙ r))) :
    i ∈ circuit b D := by_contra fun hn => ha (h.free hi hn hc)

theorem propagate (hh : D.ncard ≤ width b D + 1) (hi : i ∈ D) (hc : i ∈ (seen c (dy z r)))
    (ha : a i ∉ (byRows (F₃ ∙ r))) (hj : j ∈ circuit b D) : j ∈ (seen c (dy z r)) ∧ a j ∉ (byRows (F₃ ∙ r)) := by
  by_cases he : i = j
  · subst j;exact ⟨hc,ha⟩
  obtain ⟨Y,hy,hY⟩ := one_circuit hh hj hi he
  by_contra! hno
  refine ha (part_extract hi hy hc (h Y) ?_)
  intro k hk hki ht hck
  have he' : k = j := by_contra fun hkj => hY k hk hki hkj ht
  subst k;exact hno hck

theorem line (hh : D.ncard ≤ width b D + 1) (hi : i ∈ D) (hc : i ∈ (seen c (dy z r)))
    (hj : j ∈ circuit b D) : a i ∈ (byRows (F₃ ∙ r)) ⊔ F₃ ∙ a j := by
  by_cases he : i = j
  · subst j;exact mem_sup_right (mem_span_singleton_self _)
  obtain ⟨Y,hy,hY⟩ := one_circuit hh hj hi he
  refine part_extract hi hy hc (mem_sup_left (h Y)) ?_
  intro k hk hki ht _
  have he' : k = j := by_contra fun hkj => hY k hk hki hkj ht
  rw [he'];exact mem_sup_right (mem_span_singleton_self _)

end Short

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem initial_short : Short a b c (sᶜ) x p := by
  intro Y
  have he := parts h.formula (sᶜ) Y (dy x p)
  rw [compl_compl,part_vanish (fun i hi _ hc => h.left_sub hc hi),add_zero] at he
  rw [← he,dy_product];exact dy_rows (mem_span_singleton_self _) _

theorem one (hh : (width b (sᶜ) = 7)) : (sᶜ).ncard ≤ width b (sᶜ) + 1 := by rw [h.spare,hh]

end Axes

omit [Fintype I] in
theorem away_lines (hm : Apart F₃ p q) (ht : x ∈ (F₃ ∙ p)) (ht' : x ∈ (F₃ ∙ q)) : x = 0 := by
  by_contra hn
  exact hm.2 ((span_singleton_le_iff_mem _ _).mpr ht
    (Twin.line_of_mem (finrank_span_singleton hm.ne).le ht' hn (mem_span_singleton_self q)))

omit [Fintype I] in
theorem away_rows (hm : Apart F₃ p q) (ht : A ∈ (byRows (F₃ ∙ p))) (ht' : A ∈ (byRows (F₃ ∙ q))) : A = 0 := by
  exact funext fun i => away_lines hm (mem_rows.mp ht i) (mem_rows.mp ht' i)

omit [Fintype I] in
theorem away_cols (hm : Apart F₃ x y) (ht : A ∈ (byCols (F₃ ∙ x))) (ht' : A ∈ (byCols (F₃ ∙ y))) : A = 0 := by
  exact transpose_eq_zero.mp (funext fun i => away_lines hm (mem_cols.mp ht i) (mem_cols.mp ht' i))

theorem free_pair (hh : width a D = D.ncard) (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j) :
    Apart F₃ (a i) (a j) :=
  ⟨Cp.free_nonzero hh hi,fun hz => no_circuit hh j ⟨hj,
    (span_singleton_le_iff_mem _ _).mpr (mem_hull _ (show i ∈ D \ {j} from ⟨hi,hne⟩)) hz⟩⟩

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem atomic_a (hw : (wt c (dy x p) = 3)) : (hull a (seen c (dy x p))) = (byRows (F₃ ∙ p)) :=
  (Submodule.eq_of_le_of_finrank_le h.true_right (by
    rw [rows_dim,finrank_span_singleton h.short.1];exact (width_le a _).trans hw.le)).symm

theorem atomic_b (hw : (wt c (dy x p) = 3)) : (hull b (seen c (dy x p))) = (byCols (F₃ ∙ x)) :=
  (Submodule.eq_of_le_of_finrank_le h.true_left (by
    rw [cols_dim,finrank_span_singleton h.long.1];exact (width_le b _).trans hw.le)).symm

theorem a_free (hw : (wt c (dy x p) = 3)) : width a (seen c (dy x p)) = (seen c (dy x p)).ncard := by
  rw [width,h.atomic_a hw,rows_dim,finrank_span_singleton h.short.1,← wt,hw]

theorem a_at (hw : (wt c (dy x p) = 3)) (hi : i ∈ (seen c (dy x p))) : a i ∈ (byRows (F₃ ∙ p)) := h.atomic_a hw ▸ mem_hull _ hi
theorem b_at (hw : (wt c (dy x p) = 3)) (hi : i ∈ (seen c (dy x p))) : b i ∈ (byCols (F₃ ∙ x)) := h.atomic_b hw ▸ mem_hull _ hi

theorem a_in (hw : (wt c (dy x p) = 3)) (hi : a i ∈ (byRows (F₃ ∙ p))) : i ∈ (seen c (dy x p)) := by
  by_contra hn
  have he := Residual.row_cap h.formula h.count
    (finrank_span_singleton h.short.1) (s := insert i (seen c (dy x p)))
    (hull_le.mpr fun _ hj => hj.elim (fun h => h.symm ▸ hi) (h.a_at hw))
  rw [Set.ncard_insert_of_notMem hn,← wt,hw] at he;omega

theorem a_ne (hw : (wt c (dy x p) = 3)) (i : I) : a i ≠ 0 := fun hz =>
  Cp.free_nonzero (h.a_free hw) (h.a_in hw (i := i) (by rw [hz];exact zero_mem _)) hz

theorem separate (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : Disjoint (seen c (dy x p)) (seen c (dy y q)) :=
  Set.disjoint_left.mpr fun i hi hj => h.a_ne hw i
    (away_rows h.short (h.a_at hw hi) (h.flip.a_at hv hj))

theorem spare_two (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard = 2 := by
  rw [Set.ncard_sdiff h.supported,h.spare,Set.ncard_union_eq (h.separate hw hv),← wt,← wt,hw,hv]

theorem six_free (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : width b ((seen c (dy x p)) ∪ (seen c (dy y q))) = ((seen c (dy x p)) ∪ (seen c (dy y q))).ncard := by
  rw [width,hull_union_eq,h.atomic_b hw,h.flip.atomic_b hv,← cols_sup,cols_dim,h.long.dim,
    Set.ncard_union_eq (h.separate hw hv),← wt,← wt,hw,hv]

theorem actual (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) = (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by
  rw [hull_union_eq,h.atomic_b hw,h.flip.atomic_b hv,cols_sup]

end Axes

namespace Bud

variable (h : (Bud a b c s P γ Q z r))
include h

abbrev patch (_h : (Bud a b c s P γ Q z r)) := (sᶜ) ∩ (seen c (dy z r))

theorem on_patch : (seen c (dy z r)) = (h.patch) ∪ (h.ringlet) := by
  apply Set.Subset.antisymm
  · intro i hi
    exact (h.cost hi).elim (fun ht => .inl ⟨ht,hi⟩) Or.inr
  exact Set.union_subset Set.inter_subset_right h.lit

theorem patch_size : wt c (dy z r) = (h.patch).ncard + 3 := by
  rw [wt,h.on_patch,Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hi hj => hi.1 hj.1)]
  rw [show (h.ringlet).ncard = 3 from h.three]

theorem minimum : 2 ≤ (h.patch).ncard := by
  have he := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c (dy z r)))).left_space
  have hh := finrank_mono he
  rw [cols_dim,cPart_dim,h.rank_one,← width,h.on_patch] at hh
  have := width_union b (h.patch) (h.ringlet)
  have := h.width_b;have := width_le b (h.patch)
  have := h.patch_size
  rcases Oc.dyad h.caps h.formula.cycle.cycle h.count h.rank_one with ht|ht|ht <;> omega

theorem gap : (h.patch).ncard = 2 ∨ 4 ≤ (h.patch).ncard := by
  have := h.minimum
  have := h.patch_size
  rcases Oc.dyad h.caps h.formula.cycle.cycle h.count h.rank_one with ht|ht|ht <;> omega

theorem exact_two (ht : (h.patch).ncard ≤ 3) : (h.patch).ncard = 2 ∧ width a (seen c (dy z r)) = 4 ∧ width b (seen c (dy z r)) = 4 := by
  have hv := h.gap.resolve_right (by omega)
  have := h.patch_size
  exact ⟨hv,((Oc.dyad h.caps h.formula.cycle.cycle h.count h.rank_one).resolve_left
    (by omega) |>.resolve_right (by omega)).2⟩

theorem free_two (ht : (h.patch).ncard ≤ 3) : width b (h.patch) = (h.patch).ncard := by
  have hh := h.exact_two ht
  have hv := width_union b (h.patch) (h.ringlet)
  rw [← h.on_patch,hh.2.2,h.width_b] at hv
  exact le_antisymm (width_le _ _) (by omega)

theorem each (H : (Axes a b c s P γ x y p q)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ⊆ (h.patch) := fun _ hi => ⟨hi.1,h.extras H hi⟩

theorem fresh (k' : (Bud a b c s P γ R z' r')) (hne : Q ≠ R) :
    Apart F₃ (dy z r) (dy z' r') :=
  ⟨dy_ne h.long0 h.short0,fun he =>
    k'.different h hne.symm ((span_singleton_le_iff_mem _ _).mpr h.edge he)⟩

theorem two (k' : (Bud a b c s P γ R z' r')) (hne : Q ≠ R) (he : r' ∈ (F₃ ∙ r)) :
    4 ≤ ((h.patch) ∪ k'.patch).ncard := by
  let T : Family F₃ := F₃ ∙ (dy z r) ⊔ F₃ ∙ (dy z' r')
  have hl : T ≤ (byRows (F₃ ∙ r)) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self r) _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows he _))
  have hd : finrank F₃ T = 2 := (h.fresh k' hne).dim
  have hu := (h.strong.pencil10 h.formula.cycle.cycle.flip (finrank_span_singleton h.short0)
    (flip_subset hl) (by rw [turn_dim,hd]) rfl).1
  have hv : active c T ⊆ ((h.patch) ∪ k'.patch) ∪ ((h.ringlet) ∪ k'.ringlet) := by
    refine (active_join c _ _).trans ?_
    rw [active_line,active_line,h.on_patch,k'.on_patch]
    exact (Set.union_union_union_comm _ _ _ _).le
  rw [flip_active] at hu
  have := (Set.ncard_mono hv).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (h.ringlet) k'.ringlet
  have : (h.ringlet).ncard = 3 := h.three
  have : k'.ringlet.ncard = 3 := k'.three;omega

theorem trio (k' : (Bud a b c s P γ R z' r')) (l' : (Bud a b c s P γ L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L)
    (he : r' ∈ (F₃ ∙ r)) (he' : v' ∈ (F₃ ∙ r)) :
    5 ≤ ((h.patch) ∪ k'.patch ∪ l'.patch).ncard := by
  let T : Family F₃ := F₃ ∙ (dy z r) ⊔ F₃ ∙ (dy z' r')
  have hl : T ≤ (byRows (F₃ ∙ r)) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self r) _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows he _))
  have hd : finrank F₃ T = 2 := (h.fresh k' h1).dim
  have hn : (dy u' v') ∉ T := by
    intro ht
    obtain ⟨i,hi⟩ := l'.grid.point_nonempty l'.live
    have hu := active_join c (F₃ ∙ (dy z r)) (F₃ ∙ (dy z' r')) (seen_active c ht (l'.lit hi))
    rw [active_line,active_line] at hu
    exact hu.elim (fun hc => Set.disjoint_left.mp (h.away l'.toPort h2) (h.trace_s.le ⟨hc,hi.1⟩) hi)
      (fun hc => Set.disjoint_left.mp (k'.away l'.toPort h3) (k'.trace_s.le ⟨hc,hi.1⟩) hi)
  have heq : T ⊔ F₃ ∙ (dy u' v') = (byRows (F₃ ∙ r)) := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le hl ((span_singleton_le_iff_mem _ _).mpr (dy_rows he' _))) ?_
    have := Submodule.finrank_lt_finrank_of_lt (show T < T ⊔ F₃ ∙ (dy u' v') from
      ⟨le_sup_left,fun hh => hn (hh (mem_sup_right (mem_span_singleton_self _)))⟩)
    rw [rows_dim,finrank_span_singleton h.short0];omega
  let G := active c (byRows (F₃ ∙ r))
  have hm : hull c Gᶜ ≤ byCols (normal (F₃ ∙ r)) := by
    rw [← perp_rows];exact hull_le.mpr fun _ hi => inactive.mp hi
  have := (triangles h.strong).physical_col h.formula.cycle.cycle
    (plane_normal (finrank_span_singleton h.short0)) hm
  have := ncard_parts G
  have := Near.twenty_two h.formula
  have hv : G ⊆ ((h.patch) ∪ k'.patch ∪ l'.patch) ∪ ((h.ringlet) ∪ k'.ringlet ∪ l'.ringlet) := by
    unfold G;rw [← heq]
    refine (active_join c _ _).trans ((Set.union_subset_union_left _ (active_join c _ _)).trans ?_)
    rw [active_line,active_line,active_line,h.on_patch,k'.on_patch,l'.on_patch,
      Set.union_union_union_comm (h.patch) (h.ringlet) k'.patch k'.ringlet,Set.union_union_union_comm]
  have := (Set.ncard_mono hv).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le ((h.ringlet) ∪ k'.ringlet) l'.ringlet
  have := Set.ncard_union_le (h.ringlet) k'.ringlet
  have : (h.ringlet).ncard = 3 := h.three
  have : k'.ringlet.ncard = 3 := k'.three
  have : l'.ringlet.ncard = 3 := l'.three;omega

end Bud

omit [Fintype I] in
theorem rows_get (hA : A ∈ byRows L) (u : V F₃) : u ᵥ* A ∈ L :=
  rPart_le.mpr hA ⟨u,rfl⟩

omit [Fintype I] in
theorem cols_get (hA : A ∈ byCols L) (u : V F₃) : A *ᵥ u ∈ L :=
  cPart_le.mpr hA ⟨u,rfl⟩

omit [Fintype I] in
theorem cols_killed (hA : A ∈ byCols L) (hu : x ∈ normal L) : x ᵥ* A = 0 :=
  funext fun i => normal_mem.mp hu _ (mem_cols.mp hA i)

omit [Fintype I] in
theorem rows_killed (hA : A ∈ byRows L) (hu : x ∈ normal L) : A *ᵥ x = 0 :=
  funext fun i => (dotProduct_comm _ _).trans (normal_mem.mp hu _ (mem_rows.mp hA i))

omit [Fintype I] in
theorem test_cols (hA : ∀ x ∈ normal L, x ᵥ* A = 0) : A ∈ byCols L := by
  refine mem_cols.mpr fun i => ?_
  rw [← normal_normal L]
  exact normal_mem.mpr fun x hx => (dotProduct_comm _ _).trans (congrFun (hA x hx) i)

omit [Fintype I] in
theorem pick_col (hr : Apart F₃ p r) (ha : A ∈ (byRows (F₃ ∙ p)))
    (he : A ∈ (byRows (F₃ ∙ r)) ⊔ byCols L) : A ∈ byCols L := by
  apply test_cols
  intro u hu
  refine away_lines hr (rows_get ha u) ?_
  obtain ⟨B,hb,C,hc,he⟩ := Submodule.mem_sup.mp he
  rw [← he,vecMul_add,cols_killed hc hu,add_zero];exact rows_get hb _

omit [Fintype I] in
theorem strip_inter (hr : Apart F₃ p r) (ha : A ∈ (byRows (F₃ ∙ p)))
    (he : A ∈ (byRows (F₃ ∙ r)) ⊔ F₃ ∙ B) (hb : B ∈ (byRows (F₃ ∙ p))) : A ∈ F₃ ∙ B := by
  obtain ⟨C,hc,D,hD,he⟩ := Submodule.mem_sup.mp he
  have ht := sub_mem ha ((span_singleton_le_iff_mem _ _).mpr hb hD)
  rw [← he,add_sub_cancel_right] at ht
  rw [← he,away_rows hr ht hc,zero_add];exact hD

omit [Fintype I] in
theorem strip_bound (hr : Apart F₃ p r) (h1 : finrank F₃ S ≤ 4) (h2 : finrank F₃ T ≤ 4)
    (hl : (byRows (F₃ ∙ p)) ≤ S) (hm : (byRows (F₃ ∙ r)) ≤ T) (hp : W ≤ S) (hq : W ≤ T) : finrank F₃ W ≤ 2 := by
  have := finrank_mono (le_inf hp hq)
  have := finrank_sup_add_finrank_inf_eq S T
  have hh := finrank_mono (sup_le_sup hl hm)
  rw [← rows_sup,rows_dim,hr.dim] at hh
  omega

omit [Fintype I] in
theorem strip_dim (hr : r ≠ 0) (hA : A ≠ 0) :
    finrank F₃ ((byRows (F₃ ∙ r)) ⊔ F₃ ∙ A : Family F₃) ≤ 4 := by
  have := finrank_sup_add_finrank_inf_eq (byRows (F₃ ∙ r)) (F₃ ∙ A)
  rw [rows_dim,finrank_span_singleton hr,finrank_span_singleton hA] at this;omega

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem strip (hh : (width b (sᶜ) = 7)) : (Short a b c (sᶜ) z r) := h.supported_short hh

theorem on_atom (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) :
    (h.patch) ∩ (seen c (dy x p)) ⊆ (circuit b (sᶜ)) := fun i hi => (h.strip hh).depends hi.1.1 hi.1.2
      (fun he => h.a_ne hw i (away_rows h.rp he (h.a_at hw hi.2)))

theorem one_atom (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) :
    ((h.patch) ∩ (seen c (dy x p))).ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hi hj => ?_
  by_contra hn
  have he := (h.strip hh).line (h.one hh) hj.1.1 hj.1.2 (h.on_atom hh hw hi)
  exact (free_pair (h.a_free hw) hi.2 hj.2 hn).2
    (strip_inter h.rp.symm (h.a_at hw hj.2) he (h.a_at hw hi.2))

theorem transit (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hi : i ∈ (h.patch) ∩ (seen c (dy x p))) :
    (circuit b (sᶜ)) ⊆ (h.patch) := fun _ hj => ⟨hj.1,((h.strip hh).propagate (h.one hh) hi.1.1 hi.1.2
      (fun he => h.a_ne hw i (away_rows h.rp he (h.a_at hw hi.2))) hj).1⟩

end Full

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem right_five (hv : (wt c (dy y q) = 5)) : width a (seen c (dy y q)) = 4 ∧ width b (seen c (dy y q)) = 4 :=
  ((Oc.dyad h.caps h.formula.cycle.cycle h.count h.right_rank).resolve_left
    (by omega) |>.resolve_right (by omega)).2

theorem red_five (hh : (width b (sᶜ) = 7)) (hv : (wt c (dy y q) = 5)) :
    ∀ j ∈ (circuit b (sᶜ)), j ∈ (seen c (dy y q)) ∧ a j ∉ (byRows (F₃ ∙ q)) := by
  obtain ⟨i,hi,hn⟩ : ∃ i ∈ (seen c (dy y q)), a i ∉ (byRows (F₃ ∙ q)) := by
    by_contra! hno
    have := Residual.row_cap h.formula h.count
      (finrank_span_singleton h.short.ne) (hull_le.mpr hno)
    unfold wt at hv;omega
  exact fun _ hj => h.flip.initial_short.propagate (h.one hh) (h.flip.left_sub hi) hi hn hj

theorem joint_heavy (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) :
    ((seen c (dy x p)) ∩ (seen c (dy y q))).ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {i j} hi hj => ?_
  by_contra hn
  have hc := h.flip.initial_short.depends (h.left_sub hi.1) hi.2 (fun he =>
    h.a_ne hw i (away_rows h.short (h.a_at hw hi.1) he))
  have he := h.flip.initial_short.line (h.one hh) (h.left_sub hj.1) hj.2 hc
  exact (free_pair (h.a_free hw) hi.1 hj.1 hn).2
    (strip_inter h.short (h.a_at hw hj.1) he (h.a_at hw hi.1))

theorem spare_one (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard ≤ 1 := by
  have he := Set.ncard_union_add_ncard_inter (seen c (dy x p)) (seen c (dy y q))
  have := h.joint_heavy hh hw
  rw [Set.ncard_sdiff h.supported,h.spare]
  unfold wt at *;omega

theorem red_card (hh : (width b (sᶜ) = 7)) (hv : (wt c (dy y q) = 5)) (he : (circuit b (sᶜ)).Nonempty) : 3 ≤ (circuit b (sᶜ)).ncard := by
  obtain ⟨i,hi⟩ := he
  have hB : (circuit b (sᶜ)) ⊆ (seen c (dy y q)) := fun _ hj => (h.red_five hh hv _ hj).1
  exact h.formula.cycle.cycle.three_of_circuit h.count h.right_rank hv
    ((width_le _ _).lt_of_ne fun e => no_circuit e _ hi) hB

end Axes

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem covered (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) :
    (h.patch) ⊆ (circuit b (sᶜ)) ∪ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) := by
  intro i hi
  refine or_iff_not_imp_left.mpr fun hn => ⟨hi.1,fun ht => ?_⟩
  rcases ht with ha|hb
  · exact hn (h.on_atom hh hw ⟨hi,ha⟩)
  exact h.a_ne hw i (away_rows h.rq ((h.strip hh).free hi.1 hn hi.2)
    (h.flip.initial_short.free hi.1 hn hb))

theorem pure_light (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) (he : ∀ i ∈ (h.patch), a i ∈ (byRows (F₃ ∙ r))) :
    ((h.patch) ∩ (seen c (dy y q))).ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {i j} hi hj => ?_
  by_contra hn
  have ht := h.flip.initial_short.depends hi.1.1 hi.2 (fun hm => h.a_ne hw i
    (away_rows h.rq (he _ hi.1) hm))
  have hl := h.flip.initial_short.line (h.one hh) hj.1.1 hj.2 ht
  exact (h.formula.cycle.cycle.five_apart h.count h.right_rank hv hj.2 hi.2 (Ne.symm hn)).2
    (strip_inter h.rq (he _ hj.1) hl (he _ hi.1))

theorem heavy_bound (hh : (width b (sᶜ) = 7)) (hv : (wt c (dy y q) = 5)) (hi : i ∈ (h.patch)) (hn : a i ∉ (byRows (F₃ ∙ r))) :
    (circuit b (sᶜ)).ncard = 3 ∧ (circuit b (sᶜ)) ⊆ (h.patch) := by
  have ht := (h.strip hh).depends hi.1 hi.2 hn
  have hl : (circuit b (sᶜ)) ⊆ (h.patch) := fun _ hj => ⟨hj.1,((h.strip hh).propagate (h.one hh) hi.1 hi.2 hn hj).1⟩
  have hb : (circuit b (sᶜ)) ⊆ (seen c (dy y q)) := fun _ hj => (h.red_five hh hv _ hj).1
  have he : width a (circuit b (sᶜ)) ≤ 2 := strip_bound h.rq.symm (h.right_five hv).1.le
    (strip_dim h.short0 (h.formula.live22 h.count i)) h.flip.true_right le_sup_left
    (hull_mono _ hb) (hull_le.mpr fun _ hj =>
      (h.strip hh).line (h.one hh) hj.1 (hl hj).2 ht)
  have := width_drop a hb
  have := h.red_card hh hv ⟨i,ht⟩
  have := (h.right_five hv).1
  unfold wt at *;exact ⟨by omega,hl⟩

theorem heavy_extra (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).Nonempty := by
  by_contra hno
  have hl : (h.patch) ⊆ (circuit b (sᶜ)) := fun i hi => (h.covered hh hw hi).resolve_right fun he => hno ⟨i,he⟩
  by_cases he : ∀ i ∈ (h.patch), a i ∈ (byRows (F₃ ∙ r))
  · have hu : (h.patch) ⊆ (h.patch) ∩ (seen c (dy y q)) := fun i hi => ⟨hi,(h.red_five hh hv _ (hl hi)).1⟩
    exact (by have := (Set.ncard_mono hu).trans (h.pure_light hh hw hv he)
              have := h.minimum;omega)
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨ha,hb⟩ := h.heavy_bound hh hv hi hn
  rw [← Set.Subset.antisymm hl hb] at ha
  have := h.gap;omega

theorem right_extra (hh : (width b (sᶜ) = 7)) (hv : (wt c (dy y q) = 5)) (hi : i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : a i ∈ (byRows (F₃ ∙ r)) :=
  (h.strip hh).free hi.1 (fun hn => hi.2 (.inr (h.red_five hh hv i hn).1)) (h.extras h.toAxes hi)

theorem heavy_same (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) (k' : (Full a b c s P γ x y p q R z' r')) : r' ∈ (F₃ ∙ r) := by
  obtain ⟨i,hi⟩ := h.heavy_extra hh hw hv
  by_contra hn
  exact h.a_ne hw i (away_rows ⟨h.short0,hn⟩ (h.right_extra hh hv hi) (k'.right_extra hh hv hi))

theorem pure_in (hw : (wt c (dy x p) = 3)) (he : ∀ i ∈ (h.patch), a i ∈ (byRows (F₃ ∙ r))) : (h.patch) ⊆ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ ((h.patch) ∩ (seen c (dy y q))) := by
  intro i hi
  refine or_iff_not_imp_right.mpr fun hn => ⟨hi.1,fun ht => ?_⟩
  rcases ht with ha|hb
  · exact h.a_ne hw i (away_rows h.rp (he i hi) (h.a_at hw ha))
  exact hn ⟨hi,hb⟩

theorem heavy_pair (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) :
    (circuit b (sᶜ)).ncard = 3 ∧ (circuit b (sᶜ)) ⊆ (h.patch) ∪ k'.patch := by
  by_cases he : ∀ i ∈ (h.patch), a i ∈ (byRows (F₃ ∙ r))
  · by_cases he' : ∀ i ∈ k'.patch, a i ∈ byRows (F₃ ∙ r')
    · have hsub : (h.patch) ∪ k'.patch ⊆ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ ((h.patch) ∩ (seen c (dy y q))) ∪ (k'.patch ∩ (seen c (dy y q))) := by
        intro i hi
        rcases hi with hi|hi
        · exact .inl (h.pure_in hw he hi)
        exact (k'.pure_in hw he' hi).elim (.inl ∘ .inl) Or.inr
      have := (h.two k'.toBud hne (h.heavy_same hh hw hv k')).trans (Set.ncard_mono hsub)
      have := h.pure_light hh hw hv he
      have := k'.pure_light hh hw hv he'
      have := Set.ncard_union_le (((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ ((h.patch) ∩ (seen c (dy y q)))) (k'.patch ∩ (seen c (dy y q)))
      have := Set.ncard_union_le ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ((h.patch) ∩ (seen c (dy y q)))
      have := h.spare_one hh hw hv;omega
    push Not at he'
    obtain ⟨i,hi,hn⟩ := he'
    obtain ⟨hl,hu⟩ := k'.heavy_bound hh hv hi hn
    exact ⟨hl,hu.trans Set.subset_union_right⟩
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨hl,hu⟩ := h.heavy_bound hh hv hi hn
  exact ⟨hl,hu.trans Set.subset_union_left⟩

theorem heavy_three (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) (k' : (Full a b c s P γ x y p q R z' r'))
    (l' : Full a b c s P γ x y p q L u' v') (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  have ht := h.trio k'.toBud l'.toBud h1 h2 h3 (h.heavy_same hh hw hv k') (h.heavy_same hh hw hv l')
  have := ht.trans (Set.ncard_mono (Set.union_subset
    (Set.union_subset (h.covered hh hw) (k'.covered hh hw)) (l'.covered hh hw)))
  have := Set.ncard_union_le (circuit b (sᶜ)) ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))
  have := (h.heavy_pair hh hw hv k' h1).1
  have := h.spare_one hh hw hv;omega

theorem own : Short a b c (seen c (dy z r)) z r := by
  intro Y
  have he := parts h.formula (seen c (dy z r)) Y (dy z r)
  rw [part_vanish (D := (seen c (dy z r))ᶜ) (fun _ hi _ hc => hi hc),add_zero] at he
  rw [← he,dy_product];exact dy_rows (mem_span_singleton_self _) _

theorem chosen_not (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : a i ∉ (byRows (F₃ ∙ r)) :=
  fun he => h.a_ne hw i (hi.2.elim
    (fun hx => away_rows h.rp he (h.a_at hw hx)) (fun hy => away_rows h.rq he (h.flip.a_at hv hy)))

theorem chosen_dep (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : i ∈ circuit b (seen c (dy z r)) :=
  h.own.depends hi.1.2 hi.1.2 (h.chosen_not hw hv hi)

theorem chosen_disjoint : Disjoint ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) :=
  Set.disjoint_left.mpr fun _ hi he => he.2 hi.2

theorem partition : (h.patch) = ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) := by
  refine Set.Subset.antisymm (fun i hi => or_iff_not_imp_left.mpr fun hn => ?_)
    (Set.union_subset Set.inter_subset_left (h.each h.toAxes))
  exact ⟨hi.1,fun ht => hn ⟨hi,ht⟩⟩

theorem chosen_size (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) :
    (h.patch).ncard = ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard + 2 := by
  conv => lhs;rw [h.partition,Set.ncard_union_eq h.chosen_disjoint,h.spare_two hw hv]

theorem chosen_upper (hd : D ⊆ (seen c (dy z r))) : width b D ≤ (D ∩ (h.patch)).ncard + 2 := by
  have he : D ⊆ (D ∩ (h.patch)) ∪ (h.ringlet) := by
    intro i hi
    exact (h.on_patch.le (hd hi)).elim (fun ht => .inl ⟨hi,ht⟩) Or.inr
  have := (width_mono b he).trans (width_union b _ _)
  have := h.width_b;have := width_le b (D ∩ (h.patch));omega

theorem chosen_lower (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) :
    finrank F₃ ((byCols (F₃ ∙ z)) ⊔ (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : Family F₃) = 3 + ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard := by
  have hm := width_drop b (show ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ⊆ ((seen c (dy x p)) ∪ (seen c (dy y q))) from Set.inter_subset_right)
  rw [h.six_free hw hv] at hm
  have hl : (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := (hull_mono b Set.inter_subset_right).trans (h.actual hw hv).le
  have he : (byCols (F₃ ∙ z)) ⊓ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) = ⊥ := by
    have := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ z)) (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃))
    rw [h.all_long,finrank_top,dimM,cols_dim,cols_dim,h.long.dim,
      finrank_span_singleton h.long0] at this
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hd : (byCols (F₃ ∙ z)) ⊓ (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) = ⊥ := le_bot_iff.mp ((inf_le_inf_left _ hl).trans he.le)
  have ht := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ z)) (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))))
  rw [hd,finrank_bot,cols_dim,finrank_span_singleton h.long0,← width] at ht
  have := width_le b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))));omega

theorem chosen_le : (byCols (F₃ ∙ z)) ⊔ (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ (hull b (seen c (dy z r))) :=
  sup_le h.true_extra (hull_mono b fun _ hi => hi.1.2)

theorem chosen_min (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : (h.patch).ncard + 1 ≤ width b (seen c (dy z r)) := by
  have := finrank_mono h.chosen_le
  rw [h.chosen_lower hw hv,← width] at this
  have := h.chosen_size hw hv;omega

theorem tight (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : (hull b (seen c (dy z r))) = (byCols (F₃ ∙ z)) ⊔ (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) := by
  refine (Submodule.eq_of_le_of_finrank_le h.chosen_le ?_).symm
  have hu := h.chosen_upper (show (seen c (dy z r)) \ {i} ⊆ (seen c (dy z r)) from Set.sdiff_subset)
  have ht : ((seen c (dy z r)) \ {i}) ∩ (h.patch) ⊆ (h.patch) \ {i} := fun _ hz => ⟨hz.2,hz.1.2⟩
  have he := Set.ncard_mono ht
  rw [Set.ncard_sdiff_singleton_of_mem hi.1] at he
  rw [width,circuit_eq (h.chosen_dep hw hv hi)] at hu
  rw [h.chosen_lower hw hv]
  have := h.chosen_size hw hv;omega

theorem chosen_line (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) (hj : j ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) :
    a j ∈ (byRows (F₃ ∙ r)) ⊔ F₃ ∙ a i := by
  by_cases hn : j = i
  · rw [hn];exact mem_sup_right (mem_span_singleton_self _)
  have hm : j ∉ circuit b ((seen c (dy z r)) \ {i}) := by
    intro hh
    have hu := h.chosen_upper (show ((seen c (dy z r)) \ {i}) \ {j} ⊆ (seen c (dy z r)) from
      Set.sdiff_subset.trans Set.sdiff_subset)
    have ht : (((seen c (dy z r)) \ {i}) \ {j}) ∩ (h.patch) ⊆ ((h.patch) \ {i}) \ {j} :=
      fun _ hz => ⟨⟨hz.2,hz.1.1.2⟩,hz.1.2⟩
    have he := Set.ncard_mono ht
    rw [Set.ncard_sdiff_singleton_of_mem (show j ∈ (h.patch) \ {i} from ⟨hj.1,hn⟩),
      Set.ncard_sdiff_singleton_of_mem hi.1] at he
    rw [width,circuit_eq hh,circuit_eq (h.chosen_dep hw hv hi),← width] at hu
    have := h.chosen_min hw hv;have := h.minimum;omega
  obtain ⟨Y,hy,hY⟩ := alone_input (show j ∈ (seen c (dy z r)) \ {i} from ⟨hj.1.2,hn⟩) hm
  refine part_extract hj.1.2 hy hj.1.2 (mem_sup_left (h.own Y)) ?_
  intro k hk hkj ht _
  by_cases he : k = i
  · rw [he];exact mem_sup_right (mem_span_singleton_self _)
  exact (hY k ⟨hk,he⟩ hkj ht).elim

end Full

omit [Fintype I] in
theorem rows_repr (hA : A ∈ (byRows (F₃ ∙ p))) (h0 : A ≠ 0) : ∃ u ≠ 0, A = dy u p := by
  have hp : p ≠ 0 := by
    intro he
    rw [he,span_singleton_eq_bot.mpr rfl] at hA
    exact h0 (funext fun i => mem_rows.mp hA i)
  obtain ⟨u,v,_,_,he⟩ := as_dy (pure_rows (finrank_span_singleton hp) le_rfl _ hA h0)
  rw [he] at hA
  have hu : u ≠ 0 := by
    intro he';rw [he',dy,zero_vecMulVec] at he;exact h0 he
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp ((dy_rows_iff hu).mp hA)
  have he' : A = dy (α • u) p := by rw [he,dy,dy,vecMulVec_smul,smul_vecMulVec]
  exact ⟨_,fun hz => h0 (by rw [he',hz,dy,zero_vecMulVec]),he'⟩

omit [Fintype I] in
theorem cols_repr (hA : A ∈ (byCols (F₃ ∙ x))) (h0 : A ≠ 0) : ∃ u ≠ 0, A = dy x u := by
  obtain ⟨u,hu,he⟩ := rows_repr
    (show Aᵀ ∈ byRows (F₃ ∙ x) by rw [← turn_cols,turn_mem,transpose_transpose];exact hA)
    (fun hz => h0 (transpose_eq_zero.mp hz))
  exact ⟨u,hu,by rw [← transpose_transpose A,he,dy,transpose_vecMulVec]⟩

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem at_most_one (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ (h.patch) ∩ (seen c (dy x p))) (hj : j ∈ (h.patch) ∩ (seen c (dy x p))) : i = j := by
  by_contra hn
  have ht := h.chosen_line hw hv (show i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) from ⟨hi.1,.inl hi.2⟩) ⟨hj.1,.inl hj.2⟩
  exact (free_pair (h.a_free hw) hi.2 hj.2 hn).2
    (strip_inter h.rp.symm (h.a_at hw hj.2) ht (h.a_at hw hi.2))

theorem choices (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) : (h.patch) = ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∨
    ∃ i ∈ (seen c (dy x p)), ∃ j ∈ (seen c (dy y q)), ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j} := by
  have ha : ((h.patch) ∩ (seen c (dy x p))).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hi hj => h.at_most_one hw hv hi hj
  have hb : ((h.patch) ∩ (seen c (dy y q))).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hi hj => h.swap.at_most_one hv hw hi hj
  have he := h.chosen_size hw hv
  have hh := h.partition
  by_cases hn : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard = 0
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).mp hn,Set.empty_union] at hh
    exact .inl hh
  have ht := Set.ncard_union_le ((h.patch) ∩ (seen c (dy x p))) ((h.patch) ∩ (seen c (dy y q)))
  rw [← Set.inter_union_distrib_left] at ht
  have := h.gap
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := (h.patch) ∩ (seen c (dy x p)))).mp (by omega)
  obtain ⟨j,hj⟩ := (Set.ncard_pos (s := (h.patch) ∩ (seen c (dy y q)))).mp (by omega)
  refine .inr ⟨i,hi.2,j,hj.2,Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_)⟩
  · exact Set.insert_subset ⟨hi.1,.inl hi.2⟩ (Set.singleton_subset_iff.mpr ⟨hj.1,.inr hj.2⟩)
  have hne : i ≠ j := fun he => Set.disjoint_left.mp (h.separate hw hv) hi.2 (he.symm ▸ hj.2)
  rw [Set.ncard_pair hne];omega

theorem repeated (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (_hi : i ∈ (seen c (dy x p))) (hj : j ∈ (seen c (dy y q)))
    (ht : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j}) (ha : a i ∈ byCols U) : a j ∈ byCols U := by
  have hm := h.chosen_line hw hv
    (show i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) by rw [ht];simp) (show j ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) by rw [ht];simp)
  exact pick_col h.rq.symm (h.flip.a_at hv hj)
    ((sup_le_sup_left ((span_singleton_le_iff_mem _ _).mpr ha) _) hm)

theorem marked (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (hi : i ∈ (seen c (dy x p))) (hj : j ∈ (seen c (dy y q)))
    (ht : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j}) : ∃ u ≠ 0, a i = dy u p ∧ a j ∈ byCols (F₃ ∙ u) := by
  obtain ⟨u,hu,he⟩ := rows_repr (h.a_at hw hi) (h.a_ne hw i)
  exact ⟨u,hu,he,h.repeated hw hv hi hj ht (by rw [he];exact dy_cols (mem_span_singleton_self _) _)⟩

theorem matching (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (ht : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j}) :
    (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ (byCols (F₃ ∙ z)) ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j : Family F₃) := by
  have hi : i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) := ht.symm ▸ Set.mem_insert _ _
  have hu := hull_mono b (h.extras h.toAxes)
  rw [h.tight hw hv hi,ht] at hu
  refine hu.trans (sup_le_sup_left (hull_le.mpr ?_) _)
  rintro k (rfl|hk)
  · exact mem_sup_left (mem_span_singleton_self _)
  rw [Set.mem_singleton_iff.mp hk];exact mem_sup_right (mem_span_singleton_self _)

theorem matched_seven (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3))
    (hi : i ∈ (seen c (dy x p))) (hj : j ∈ (seen c (dy y q))) (ht : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j}) :
    i ∈ (circuit b (sᶜ)) ∧ j ∈ (circuit b (sᶜ)) ∧ (circuit b (sᶜ)) ⊆ (h.patch) := by
  have he : i ∈ (h.patch) ∩ (seen c (dy x p)) := ⟨(show i ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) by rw [ht];simp).1,hi⟩
  have he' : j ∈ (h.patch) ∩ (seen c (dy y q)) := ⟨(show j ∈ ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) by rw [ht];simp).1,hj⟩
  exact ⟨h.on_atom hh hw he,h.swap.on_atom hh hv he',h.transit hh hw he⟩

theorem strips_seven (hh : (width b (sᶜ) = 7)) (hi : i ∈ (circuit b (sᶜ))) (hm : a i ∈ byCols U)
    (hl : l ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : a l ∈ (byRows (F₃ ∙ r)) ⊔ byCols U :=
  (sup_le_sup_left ((span_singleton_le_iff_mem _ _).mpr hm) _)
    ((h.strip hh).line (h.one hh) hl.1 (h.extras h.toAxes hl) hi)

theorem same_matched (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (k' : (Full a b c s P γ x y p q R z' r'))
    (hi : i ∈ (seen c (dy x p))) (hj : j ∈ (seen c (dy y q))) (ht : ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) = {i,j}) : r' ∈ (F₃ ∙ r) := by
  obtain ⟨u,hu,he,hj'⟩ := h.marked hw hv hi hj ht
  have hi' : a i ∈ byCols (F₃ ∙ u) := by rw [he];exact dy_cols (mem_span_singleton_self _) _
  have hr := (h.matched_seven hh hw hv hi hj ht).1
  by_contra hn
  have hl : hull a ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ≤ byCols (F₃ ∙ u) := by
    refine hull_le.mpr fun l hl => test_cols fun w hw' => away_lines ⟨h.short0,hn⟩ ?_ ?_
    · obtain ⟨B,hb,C,hc,he⟩ := Submodule.mem_sup.mp (h.strips_seven hh hr hi' hl)
      rw [← he,vecMul_add,cols_killed hc hw',add_zero];exact rows_get hb _
    obtain ⟨B,hb,C,hc,he⟩ := Submodule.mem_sup.mp (k'.strips_seven hh hr hi' hl)
    rw [← he,vecMul_add,cols_killed hc hw',add_zero];exact rows_get hb _
  have ht' : hull a ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ≤ byCols (F₃ ∙ u) := by
    rw [ht];refine hull_le.mpr ?_
    rintro k (rfl|hk)
    · exact hi'
    rw [Set.mem_singleton_iff.mp hk];exact hj'
  have hu' := Residual.col_cap h.formula h.count
    (finrank_span_singleton hu) (show hull a (((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ _ by
      rw [hull_union_eq];exact sup_le ht' hl)
  have heq : i ≠ j := fun he => Set.disjoint_left.mp (h.separate hw hv) hi (he.symm ▸ hj)
  rw [Set.ncard_union_eq h.chosen_disjoint,h.spare_two hw hv,ht,Set.ncard_pair heq] at hu'
  omega

theorem pure_empty (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (ht : (h.patch) = ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) (hi : i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) :
    a i ∈ (byRows (F₃ ∙ r)) := by
  have hw' := h.free_two (by rw [ht,h.spare_two hw hv];decide)
  rw [ht] at hw'
  obtain ⟨Y,hy,hY⟩ := alone_input hi (no_circuit hw' i)
  exact part_extract hi.1 hy (h.extras h.toAxes hi) (h.strip hh Y)
    fun j hj hji hb hc => (hY j (ht.le ⟨hj,hc⟩) hji hb).elim

theorem same_short (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (k' : (Full a b c s P γ x y p q R z' r')) : r' ∈ (F₃ ∙ r) := by
  rcases h.choices hw hv with ht|⟨i,hi,j,hj,he⟩
  · rcases k'.choices hw hv with ht'|⟨i,hi,j,hj,he⟩
    · obtain ⟨i,hi⟩ := (Set.ncard_pos (s := ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))).mp (by rw [h.spare_two hw hv];decide)
      by_contra hn
      exact h.a_ne hw i (away_rows ⟨h.short0,hn⟩ (h.pure_empty hh hw hv ht hi)
        (k'.pure_empty hh hw hv ht' hi))
    exact Twin.line_of_mem (finrank_span_singleton k'.short0).le
      (k'.same_matched hh hw hv h hi hj he) h.short0 (mem_span_singleton_self r')
  exact h.same_matched hh hw hv k' hi hj he

theorem patches_bound (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (ht : (h.patch) ≠ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) :
    (circuit b (sᶜ)) ⊆ (h.patch) ∧ (h.patch).ncard = 4 := by
  obtain ⟨i,hi,j,hj,he⟩ := (h.choices hw hv).resolve_left ht
  have hn : i ≠ j := fun he => Set.disjoint_left.mp (h.separate hw hv) hi (he.symm ▸ hj)
  exact ⟨(h.matched_seven hh hw hv hi hj he).2.2,by rw [h.chosen_size hw hv,he,Set.ncard_pair hn]⟩

theorem pair_patch (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) :
    ((circuit b (sᶜ)) ∪ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))).ncard = 4 ∧ (circuit b (sᶜ)) ⊆ (h.patch) ∪ k'.patch := by
  have ht := h.two k'.toBud hne (h.same_short hh hw hv k')
  have hp := Set.union_subset (h.covered hh hw) (k'.covered hh hw)
  have hu := ht.trans (Set.ncard_mono hp)
  by_cases he : (h.patch) = ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))
  · have hn : k'.patch ≠ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) := by
      intro hk
      rw [he,hk,Set.union_self,h.spare_two hw hv] at ht;omega
    obtain ⟨ha,hb⟩ := k'.patches_bound hh hw hv hn
    have := Set.ncard_mono (Set.union_subset ha (k'.each k'.toAxes))
    exact ⟨by omega,ha.trans Set.subset_union_right⟩
  obtain ⟨ha,hb⟩ := h.patches_bound hh hw hv he
  have := Set.ncard_mono (Set.union_subset ha (h.each h.toAxes))
  exact ⟨by omega,ha.trans Set.subset_union_left⟩

theorem atomic_three (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 3)) (k' : (Full a b c s P γ x y p q R z' r')) (l' : (Full a b c s P γ x y p q L u' v'))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  have ht := h.trio k'.toBud l'.toBud h1 h2 h3 (h.same_short hh hw hv k') (h.same_short hh hw hv l')
  have := ht.trans (Set.ncard_mono (Set.union_subset
    (Set.union_subset (h.covered hh hw) (k'.covered hh hw)) (l'.covered hh hw)))
  have := (h.pair_patch hh hw hv k' h1).1;omega

theorem right_kind (hh : (width b (sᶜ) = 7)) : (wt c (dy y q) = 3) ∨ (wt c (dy y q) = 5) :=
  (h.toFrame.upper h.next hh.ge h.right_rank).imp_right And.left

theorem seven_heavy (hh : (width b (sᶜ) = 7)) (h5 : wt c (dy x p) = 5) : (wt c (dy y q) = 3) :=
  (h.weight_atom hh.ge).resolve_left (by omega)

theorem seven_short (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) : r' ∈ (F₃ ∙ r) := by
  rcases h.weight_atom hh.ge with hw|hw
  · rcases h.right_kind hh with hv|hv
    · exact h.same_short hh hw hv k'
    exact h.heavy_same hh hw hv k'
  rcases h.swap.right_kind hh with hv|hv
  · exact h.swap.same_short hh hw hv k'.swap
  exact h.swap.heavy_same hh hw hv k'.swap

theorem seven_cover (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) : (circuit b (sᶜ)) ⊆ ((h.patch) ∪ k'.patch) := by
  rcases h.weight_atom hh.ge with hw|hw
  · rcases h.right_kind hh with hv|hv
    · exact (h.pair_patch hh hw hv k' hne).2
    exact (h.heavy_pair hh hw hv k' hne).2
  rcases h.swap.right_kind hh with hv|hv
  · exact (h.swap.pair_patch hh hw hv k'.swap hne).2
  exact (h.swap.heavy_pair hh hw hv k'.swap hne).2

theorem seven_three (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (l' : (Full a b c s P γ x y p q L u' v'))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  rcases h.weight_atom hh.ge with hw|hw
  · rcases h.right_kind hh with hv|hv
    · exact h.atomic_three hh hw hv k' l' h1 h2 h3
    exact h.heavy_three hh hw hv k' l' h1 h2 h3
  rcases h.swap.right_kind hh with hv|hv
  · exact h.swap.atomic_three hh hw hv k'.swap l'.swap h1 h2 h3
  exact h.swap.heavy_three hh hw hv k'.swap l'.swap h1 h2 h3

theorem seven_extras (hh : (width b (sᶜ) = 7)) : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard ≤ 2 := by
  rcases h.weight_atom hh.ge with hw|hw
  · rcases h.right_kind hh with hv|hv
    · exact (h.spare_two hw hv).le
    exact (h.spare_one hh hw hv).trans (by decide)
  rw [Set.union_comm (seen c (dy x p))]
  rcases h.swap.right_kind hh with hv|hv
  · exact (h.swap.spare_two hw hv).le
  exact (h.swap.spare_one hh hw hv).trans (by decide)

theorem left_red (hh : (width b (sᶜ) = 7)) (hi : i ∈ (h.patch)) (ha : i ∈ (seen c (dy x p))) : i ∈ (circuit b (sᶜ)) := by
  by_contra hn
  exact h.formula.live22 h.count i (away_rows h.rp
    ((h.strip hh).free hi.1 hn hi.2) (h.initial_short.free hi.1 hn ha))

theorem shared_one (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (k' : (Full a b c s P γ x y p q R z' r')) :
    ((seen c (dy x p)) ∩ ((h.patch) ∪ k'.patch)).ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {i j} hi hj => ?_
  rcases hi.2 with he|he
  · have hm := h.transit hh hw (show i ∈ (h.patch) ∩ (seen c (dy x p)) from ⟨he,hi.1⟩)
    have ht : j ∈ (h.patch) := hj.2.elim id fun hu => hm (k'.left_red hh hu hj.1)
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (h.one_atom hh hw) ⟨he,hi.1⟩ ⟨ht,hj.1⟩
  have hm := k'.transit hh hw (show i ∈ k'.patch ∩ (seen c (dy x p)) from ⟨he,hi.1⟩)
  have ht : j ∈ k'.patch := hj.2.elim (fun hu => hm (h.left_red hh hu hj.1)) id
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (k'.one_atom hh hw) ⟨he,hi.1⟩ ⟨ht,hj.1⟩

theorem missed_two (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) : 2 ≤ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch)).ncard := by
  have he : (seen c (dy x p)) \ ((h.patch) ∪ k'.patch) = (seen c (dy x p)) \ ((seen c (dy x p)) ∩ ((h.patch) ∪ k'.patch)) := by grind
  rw [he,Set.ncard_sdiff Set.inter_subset_left,← wt]
  rcases h.swap.right_kind hh with hw|hw
  · have := h.shared_one hh hw k';omega
  have ht : (seen c (dy x p)) ∩ ((h.patch) ∪ k'.patch) ⊆ (circuit b (sᶜ)) := fun _ hi => hi.2.elim
    (fun hu => h.left_red hh hu hi.1) (fun hu => k'.left_red hh hu hi.1)
  have hu := (h.swap.heavy_pair hh (h.seven_heavy hh hw) hw k'.swap hne).1
  have := Set.ncard_mono ht;omega

theorem missed_pair (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hi : i ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch))) (hj : j ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch)))
    (hn : i ≠ j) : Apart F₃ (a i) (a j) := by
  rcases h.swap.right_kind hh with hw|hw
  · exact free_pair (h.a_free hw) hi.1 hj.1 hn
  exact h.formula.cycle.cycle.five_apart h.count h.left_rank hw hj.1 hi.1 (Ne.symm hn)

theorem missed_out (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hi : i ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch))) :
    i ∉ (circuit b (sᶜ)) ∧ i ∉ (seen c (dy y q)) := by
  have hn : i ∉ (circuit b (sᶜ)) := fun ht => hi.2 (h.seven_cover hh k' hne ht)
  exact ⟨hn,fun hb => h.formula.live22 h.count i (away_rows h.short
    (h.initial_short.free (h.left_sub hi.1) hn hi.1) (h.flip.initial_short.free (h.left_sub hi.1) hn hb))⟩

end Full

omit [Fintype I] in
theorem plane_full (hl : finrank F₃ L = 2) (hm : L ≤ U) (hz : z ∉ L) (hu : z ∈ U) :
    U = ⊤ := by
  have he := Submodule.finrank_lt_finrank_of_lt (show L < U from ⟨hm,fun he => hz (he hu)⟩)
  have := U.finrank_le
  exact Submodule.eq_top_of_finrank_eq (by rw [dimV] at this ⊢;omega)

omit [Fintype I] in
theorem pair_in {E : Type} [AddCommGroup E] [Module F₃ E] {U : Submodule F₃ E} {x y : E} (hx : x ∈ U) (hy : y ∈ U) : F₃ ∙ x ⊔ F₃ ∙ y ≤ U :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)

omit [Fintype I] in
theorem dup_dy (hx : x ∈ (F₃ ∙ z)) (hp : p ∈ (F₃ ∙ r)) :
    (dy x p) ∈ F₃ ∙ (dy z r) := by
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hp
  exact mem_span_singleton.mpr ⟨α*β,by rw [dy,dy,smul_vecMulVec,vecMulVec_smul,mul_smul]⟩

namespace Bud

variable (h : (Bud a b c s P γ Q z r))
include h

theorem distinct_long (H : (Axes a b c s P γ x y p q)) : Apart F₃ x z := by
  refine ⟨H.long.1,fun hz => ?_⟩
  have hxz := Twin.line_of_mem (finrank_span_singleton H.long.1).le hz h.long0
    (mem_span_singleton_self x)
  have hx : dy x r ∈ (h.testsOn) := (span_singleton_le_iff_mem _ _).mpr h.edge
    (dup_dy hxz (mem_span_singleton_self _))
  have hl : (normal P) ≤ (h.testsOn).comap (fan x) := by
    rw [← (h.distinct H).basis h.plane H.on_left h.lies]
    exact pair_in (h.inner_le H.start) hx
  have hy : dy x q ∈ (h.testsOn) := hl H.on_right
  have he : Apart F₃ (dy y q) (dy x q) :=
    ⟨H.independent.ne,fun hn => H.long.symm.2 ((dy_cols_iff H.short.ne).mp
      ((span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self y) q) hn))⟩
  exact no_pencil h.strong h.count h.formula.cycle.cycle.flip h.plane
    (flip_subset h.test_plane) (by rw [turn_dim,h.test_dim])
    (by rw [flip_active];exact h.scope_test.le) h.eleven.le
    (flip_subset (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.inner_le H.next))
      ((span_singleton_le_iff_mem _ _).mpr hy)))
    (flip_subset (sup_le ((span_singleton_le_iff_mem _ _).mpr
          (dy_rows (mem_span_singleton_self q) y))
          ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self q) x))))
    (by rw [turn_dim,he.dim]) (finrank_span_singleton H.short.ne)

end Bud

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem coord_meet : ((F₃ ∙ x) ⊔ (F₃ ∙ z) : Lines F₃) ⊓ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃) = (F₃ ∙ z) := by
  have he : ((F₃ ∙ x) ⊔ (F₃ ∙ z) : Lines F₃) ⊔ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃) = ⊤ := top_unique (h.outside.ge.trans
    (sup_le (le_sup_right.trans le_sup_left)
      (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))))
  have ht := finrank_sup_add_finrank_inf_eq ((F₃ ∙ x) ⊔ (F₃ ∙ z) : Lines F₃) ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃)
  rw [h.xz.dim,h.yz.dim,he,finrank_top,dimV] at ht
  exact (Submodule.eq_of_le_of_finrank_le (le_inf le_sup_right le_sup_right)
    (by rw [finrank_span_singleton h.long0];omega)).symm

theorem orient (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) :
    z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃) ∨ z' ∉ ((F₃ ∙ x) ⊔ (F₃ ∙ z) : Lines F₃) := by
  by_contra! hno
  exact (h.fresh k'.toBud hne).2 (dup_dy
    (h.coord_meet.le ⟨hno.2,hno.1⟩) (h.seven_short hh k'))

theorem ann_plane (hh : (width b (sᶜ) = 7)) : ∃ U : Lines F₃, finrank F₃ U = 2 ∧ (perp (hull b (sᶜ))) ≤ (byCols U) := by
  have hd : finrank F₃ (turn (perp (hull b (sᶜ)))) = 2 := by
    rw [turn_dim];have := dim_perp_hull b (sᶜ);omega
  have ht := flip_subset (perp_hull_le_rows h.true_space)
  rw [turn_rows] at ht
  obtain ⟨hu,_⟩ := ruling_plane (normal_line h.long.dim) ht hd
  refine ⟨_,hu,?_⟩
  have hm := flip_subset (show turn (perp (hull b (sᶜ))) ≤ byRows (rightDirs (turn (perp (hull b (sᶜ))))) from right_min.mp le_rfl)
  rwa [turn_twice,turn_rows] at hm

end Full

namespace Axes

variable (h : (Axes a b c s P γ x y p q))
include h

theorem isolate_x (hi : i ∈ (seen c (dy x p))) (hb : i ∈ seen b Y)
    (ht : ∀ j ∈ (sᶜ), j ≠ i → j ∉ seen b Y) :
    Y *ᵥ x ≠ 0 ∧ a i ∈ (byCols (F₃ ∙ (Y *ᵥ x))) ∧ a i ∈ (byRows (F₃ ∙ p)) := by
  have he := Formula.single_test h.formula.cycle (show seen b Y ∩ (seen c (dy x p)) ⊆ {i} from
    fun j hj => by_contra fun hn => ht j (h.left_sub hj.2) hn hj.1)
  have hc : trace (b i * Y) * trace (c i * (dy x p)) ≠ 0 :=
    mul_ne_zero (show trace (b i * Y) ≠ 0 from hb) hi
  rw [dy_product] at he
  refine ⟨?_,((byCols (F₃ ∙ (Y *ᵥ x))).smul_mem_iff hc).mp ?_,((byRows (F₃ ∙ p)).smul_mem_iff hc).mp ?_⟩
  · intro hn
    rw [hn,dy,zero_vecMulVec] at he
    exact smul_ne_zero hc (h.formula.live22 h.count i) he.symm
  · rw [← he];exact dy_cols (mem_span_singleton_self _) _
  rw [← he];exact dy_rows (mem_span_singleton_self _) _

theorem isolate_off (hi : i ∉ (seen c (dy y q))) (ht : ∀ j ∈ (sᶜ), j ≠ i → j ∉ seen b Y) : Y *ᵥ y = 0 := by
  have he := Formula.single_test h.formula.cycle (show seen b Y ∩ (seen c (dy y q)) ⊆ {i} from
    fun j hj => by_contra fun hn => ht j (h.flip.left_sub hj.2) hn hj.1)
  rw [dy_product,show trace (c i * (dy y q)) = 0 from not_ne_iff.mp hi,mul_zero,zero_smul] at he
  exact by_contra fun hn => dy_ne hn h.short.ne he

end Axes

namespace Flat

variable (h : (Flat a b c s P γ x y p q Q))
include h

theorem both (l' : (Bud a b c s P γ Q z r)) (hy : Y *ᵥ y = 0) (hx : Y *ᵥ x ≠ 0) :
    Y *ᵥ z ≠ 0 ∧ Y *ᵥ z ∈ (F₃ ∙ (Y *ᵥ x)) := by
  have hz := (dy_cols_iff l'.short0).mp (h.square l'.edge)
  have he := (l'.distinct_long h.toAxes.flip).basis h.long.dim
    (mem_sup_right (mem_span_singleton_self _)) hz
  have hh : ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) ≤ (F₃ ∙ (Y *ᵥ x)).comap Y.mulVecLin :=
    pair_in (mem_span_singleton_self _) (show Y *ᵥ y ∈ (F₃ ∙ (Y *ᵥ x)) by rw [hy];exact zero_mem _)
  refine ⟨fun hn => hx ?_,hh hz⟩
  have hk : ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃) ≤ Y.mulVecLin.ker := by
    rw [← he];exact pair_in hy hn
  exact hk (mem_sup_left (mem_span_singleton_self x))

theorem sample (l' : (Bud a b c s P γ Q z r)) (hi : i ∈ (seen c (dy x p))) (ha : i ∉ (seen c (dy y q))) (hb : i ∈ seen b Y)
    (ht : ∀ j ∈ (sᶜ), j ≠ i → j ∉ seen b Y) :
    ∃ B ∈ (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃), B ≠ 0 ∧ B ∈ (byCols (F₃ ∙ (Y *ᵥ x))) := by
  obtain ⟨hx,hc,hp⟩ := h.isolate_x hi hb ht
  obtain ⟨hz,hz'⟩ := h.both l' (h.isolate_off ha ht) hx
  have he : (sᶜ) ∩ seen b Y ∩ (seen c (dy z r)) ⊆ {i} :=
    fun j hj => by_contra fun hn => ht j hj.1.1 hn hj.1.2
  refine ⟨_,l'.piece Y,?_,?_⟩
  · intro hn
    rw [dy_product,part_single (h.left_sub hi) he,sub_eq_zero] at hn
    have hu : dy (Y *ᵥ z) r ∈ (byRows (F₃ ∙ p)) := hn.symm ▸ (byRows (F₃ ∙ p)).smul_mem _ hp
    exact (l'.distinct h.toAxes).2 ((dy_rows_iff hz).mp hu)
  rw [dy_product,part_single (h.left_sub hi) he]
  exact sub_mem (dy_cols hz' _) ((byCols (F₃ ∙ (Y *ᵥ x))).smul_mem _ hc)

end Flat

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem misses (hh : (width b (sᶜ) = 7)) (hU : (perp (hull b (sᶜ))) ≤ (byCols U)) (ht : ∀ i ∈ (h.patch), i ∉ seen b Y) :
    Y *ᵥ z ∈ U := by
  obtain ⟨B,hb,he⟩ := h.supplied hh (fun i hi hc => ht i ⟨hi,hc⟩)
  rw [← he];exact cols_get (hU hb) _

theorem unseen (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hz : z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃))
    (hU : (perp (hull b (sᶜ))) ≤ (byCols U)) (hi : i ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch))) :
    ∃ Y, i ∈ seen b Y ∧ (∀ j ∈ (sᶜ), j ≠ i → j ∉ seen b Y) ∧ (Y *ᵥ x) ∈ U := by
  obtain ⟨hn,ha⟩ := h.missed_out hh k' hne hi
  obtain ⟨Y,hy,hY⟩ := alone_input (h.left_sub hi.1) hn
  have hy' := h.isolate_off ha hY
  have ht : Y *ᵥ z ∈ U := h.misses hh hU fun j hj =>
    hY j hj.1 (fun he => hi.2 (.inl (he ▸ hj)))
  have ht' : Y *ᵥ z' ∈ U := k'.misses hh hU fun j hj =>
    hY j hj.1 (fun he => hi.2 (.inr (he ▸ hj)))
  have he := plane_full h.yz.dim (U := U.comap Y.mulVecLin)
    (pair_in (show Y *ᵥ y ∈ U by rw [hy'];exact zero_mem _) ht) hz ht'
  exact ⟨Y,hy,hY,show x ∈ U.comap Y.mulVecLin from he.ge mem_top⟩

theorem projected (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hz : z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃))
    (hU : (perp (hull b (sᶜ))) ≤ (byCols U)) (hi : i ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch))) : a i ∈ (byCols U) := by
  obtain ⟨Y,hy,hY,hx⟩ := h.unseen hh k' hne hz hU hi
  exact cols_sub ((span_singleton_le_iff_mem _ _).mpr hx) (h.isolate_x hi.1 hy hY).2.1

theorem in_square (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hz : z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃))
    (hU : (perp (hull b (sᶜ))) ≤ (byCols U)) (l' : (Flat a b c s P γ x y p q L)) (g' : (Bud a b c s P γ L u' v')) (hi : i ∈ ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch))) :
    ∃ B ∈ (hull a l'.ringlet ⊓ (byRows (normal P)) : Family F₃), B ≠ 0 ∧ B ∈ (byCols U) ∧ B ∈ byCols (cPart (a i)) := by
  obtain ⟨Y,hy,hY,hx⟩ := h.unseen hh k' hne hz hU hi
  obtain ⟨B,hb,hb',hc⟩ := l'.sample g' hi.1 (h.missed_out hh k' hne hi).2 hy hY
  obtain ⟨hx',ha,_⟩ := h.isolate_x hi.1 hy hY
  have he := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr ha)
    (by rw [cPart_dim,finrank_span_singleton hx',
      pure_cols (finrank_span_singleton hx') le_rfl _ ha (h.formula.live22 h.count i)])
  exact ⟨B,hb,hb',cols_sub ((span_singleton_le_iff_mem _ _).mpr hx) hc,by rw [he];exact hc⟩

theorem square_image (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hz : z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃))
    (hU : (perp (hull b (sᶜ))) ≤ (byCols U)) (l' : (Flat a b c s P γ x y p q L)) : (hull a l'.ringlet ⊓ (byRows (normal P)) : Family F₃) ≤ (byCols U) := by
  obtain ⟨u,v,g'⟩ := l'.bud
  obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (s := ((seen c (dy x p)) \ ((h.patch) ∪ k'.patch)))).mp (h.missed_two hh k' hne)
  obtain ⟨B,hb,hb',hc,hd⟩ := h.in_square hh k' hne hz hU l' g' hi
  obtain ⟨C,he,he',hf,hg⟩ := h.in_square hh k' hne hz hU l' g' hj
  have hp : a i ∈ (byRows (F₃ ∙ p)) := h.initial_short.free (h.left_sub hi.1) (h.missed_out hh k' hne hi).1 hi.1
  have hq : a j ∈ (byRows (F₃ ∙ p)) := h.initial_short.free (h.left_sub hj.1) (h.missed_out hh k' hne hj).1 hj.1
  obtain ⟨u₁,hu₁,h₁⟩ := rows_repr hp (h.formula.live22 h.count i)
  obtain ⟨u₂,_,h₂⟩ := rows_repr hq (h.formula.live22 h.count j)
  have hu : Apart F₃ u₁ u₂ := by
    refine ⟨hu₁,fun hn => (h.missed_pair hh k' hi hj hij).2 ?_⟩
    rw [h₁,h₂];exact dup_dy hn (mem_span_singleton_self _)
  rw [h₁,cPart_dy h.short.1] at hd
  rw [h₂,cPart_dy h.short.1] at hg
  have ht : Apart F₃ B C := ⟨hb',fun hn => he'
    (away_cols hu ((span_singleton_le_iff_mem _ _).mpr hd hn) hg)⟩
  have hlt : F₃ ∙ B ⊔ F₃ ∙ C = (hull a l'.ringlet ⊓ (byRows (normal P)) : Family F₃) :=
    Submodule.eq_of_le_of_finrank_le (pair_in hb he) (by rw [ht.dim];exact g'.mark_dim)
  rw [← hlt];exact pair_in hc hf

end Full

omit [Fintype I] in
theorem exchange (hu : S ≤ T) (hb : B ∈ T) (hn : B ∉ S) (he : B ∈ S ⊔ F₃ ∙ A) :
    A ∈ T := by
  obtain ⟨C,hc,D,hD,he⟩ := Submodule.mem_sup.mp he
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hD
  have ha : α ≠ 0 := by
    intro hz;rw [hz,zero_smul,add_zero] at he;exact hn (he ▸ hc)
  rw [← he] at hb;exact (T.smul_mem_iff ha).mp ((T.add_mem_iff_right (hu hc)).mp hb)

namespace Flat

variable (h : (Flat a b c s P γ x y p q Q))
include h

theorem zero_part (l' : (Bud a b c s P γ Q z r)) (hm : (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) ≤ S) (hy : Y ∈ perp (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃))) :
    (partSum a b c (sᶜ) Y (dy z r)) ∈ S := by
  have he := hm (l'.piece Y)
  rw [perp_cols_mul hy (h.square l'.edge),zero_sub] at he
  exact neg_mem_iff.mp he

theorem catches (l' : (Bud a b c s P γ Q z r)) (hm : (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) ≤ S) (hi : i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))
    (hn : a i ∉ S) : i ∈ (circuit b (sᶜ)) := by
  by_contra ht
  obtain ⟨Y,hy,hY⟩ := alone_input hi.1 ht
  have hu : Y ∈ perp (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by
    have hh : Y ∈ perp (hull b ((seen c (dy x p)) ∪ (seen c (dy y q)))) :=
      mem_perp_hull.mpr fun j hj => not_ne_iff.mp
        (hY j (h.supported hj) (fun he => hi.2 (he ▸ hj)))
    rw [hull_union_eq] at hh
    exact perp_anti (show (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) ≤ (hull b (seen c (dy x p))) ⊔ (hull b (seen c (dy y q))) by rw [cols_sup];exact sup_le_sup h.true_left h.flip.true_left) hh
  exact hn (part_extract hi.1 hy (l'.extras h.toAxes hi) (h.zero_part l' hm hu)
    fun j hj hji hb => (hY j hj hji hb).elim)

theorem binds (l' : (Bud a b c s P γ Q z r)) (hm : (hull a (h.ringlet) ⊓ (byRows (normal P)) : Family F₃) ≤ S) (hy : Y ∈ perp (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)))
    (ht : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard ≤ 2) (hh : hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃))) (hi : i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))
    (hj : j ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) (hb' : j ∈ seen b Y) : a j ∈ S ⊔ F₃ ∙ a i := by
  by_cases hn : j = i
  · rw [hn];exact mem_sup_right (mem_span_singleton_self _)
  have he : Y ∈ perp (hull b ((seen c (dy x p)) ∪ (seen c (dy y q)))) := perp_anti hh hy
  refine part_extract hj.1 hb' (l'.extras h.toAxes hj) (mem_sup_left (h.zero_part l' hm hy)) ?_
  intro k hk hkj hb'' _
  have hx : k ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) := ⟨hk,fun hz => hb'' (mem_perp_hull.mp he k hz)⟩
  have hki : k = i := by_contra fun hki =>
    ht.not_gt ((Set.two_lt_ncard_iff (s := ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))).mpr ⟨k,j,i,hx,hj,hi,hkj,hki,hn⟩)
  rw [hki];exact mem_sup_right (mem_span_singleton_self _)

end Flat

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem heavy_inside (hh : (width b (sᶜ) = 7)) (hw : (wt c (dy x p) = 3)) (hv : (wt c (dy y q) = 5)) : hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by
  obtain ⟨i,hi⟩ := h.heavy_extra hh hw hv
  have he : (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) ≤ hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) := by
    rw [cols_sup,hull_union_eq];exact sup_le_sup h.true_left h.flip.true_left
  have ht : hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) < (hull b (sᶜ)) :=
    ⟨hull_mono b h.supported,fun hu => hi.2 (.inr (h.red_five hh hv i
      ⟨hi.1,hull_mono b (show ((seen c (dy x p)) ∪ (seen c (dy y q))) ⊆ (sᶜ) \ {i} from fun _ hj =>
        ⟨h.supported hj,fun he => hi.2 (he ▸ hj)⟩) (hu (mem_hull b hi.1))⟩).1)⟩
  have := Submodule.finrank_lt_finrank_of_lt ht
  exact (Submodule.eq_of_le_of_finrank_le he (by
    rw [cols_dim,h.long.dim];unfold width at hh;omega)).ge

theorem seven_inside (hh : (width b (sᶜ) = 7)) : hull b ((seen c (dy x p)) ∪ (seen c (dy y q))) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) := by
  rcases h.weight_atom hh.ge with hw|hw
  · rcases h.right_kind hh with hv|hv
    · exact (h.actual hw hv).le
    exact h.heavy_inside hh hw hv
  rw [Set.union_comm (seen c (dy x p)),sup_comm (F₃ ∙ x)]
  rcases h.swap.right_kind hh with hv|hv
  · exact (h.swap.actual hw hv).le
  exact h.swap.heavy_inside hh hw hv

theorem extra_source (hu : finrank F₃ U = 2) : ∃ Y ∈ perp (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)), Y * (dy z r) ∉ (byCols U) := by
  obtain ⟨u,_,hout⟩ := Lemmata.MatmulRank23.Ternary.outside (A := (⊤ : Lines F₃)) (B := U)
    (by rw [finrank_top,dimV,hu];decide)
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ (normal ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)), d ⬝ᵥ z ≠ 0 := by
    by_contra! hno
    apply h.beyond
    rw [← normal_normal ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)]
    exact normal_mem.mpr fun w hw => (dotProduct_comm _ _).trans (hno w hw)
  refine ⟨dy u d,by rw [perp_cols];exact dy_rows hd _,?_⟩
  rw [dy_product,dy_cols_iff h.short0,dy,vecMulVec_mulVec]
  rw [op_smul_eq_smul,U.smul_mem_iff hd']
  exact hout

theorem extra_line (hh : (width b (sᶜ) = 7)) (hu : finrank F₃ U = 2) (hU : (perp (hull b (sᶜ))) ≤ (byCols U))
    (l' : (Flat a b c s P γ x y p q L)) (hm : (hull a l'.ringlet ⊓ (byRows (normal P)) : Family F₃) ≤ (byCols U)) :
    ∃ i ∈ (circuit b (sᶜ)), a i ∈ (byRows (F₃ ∙ r) ⊔ byCols U : Family F₃) := by
  obtain ⟨Y,hy,hy'⟩ := h.extra_source hu
  obtain ⟨u,v,g'⟩ := l'.bud
  have ht : Y * (dy z r) - (partSum a b c (sᶜ) Y (dy z r)) ∈ (byCols U) := by
    have := h.piece Y
    rw [← h.mark_eq hh] at this
    obtain ⟨B,hb,he⟩ := this
    rw [← he];exact cols_sends le_rfl (hU hb) _
  have he : ∀ i ∈ (sᶜ), i ∈ seen b Y → i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) :=
    fun i hi hb => ⟨hi,fun hg => hb (mem_perp_hull.mp (perp_anti (h.seven_inside hh) hy) i hg)⟩
  obtain ⟨i,hi,hb,ha⟩ : ∃ i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))), i ∈ seen b Y ∧ a i ∉ (byCols U) := by
    by_contra! hno
    have hp : (partSum a b c (sᶜ) Y (dy z r)) ∈ (byCols U) := part_mem fun j hj hb _ => hno j (he j hj hb) hb
    exact hy' (((byCols U).sub_mem_iff_left hp).mp ht)
  refine ⟨i,l'.catches g' hm hi ha,exchange le_sup_right ?_ hy' ?_⟩
  · rw [dy_product];exact mem_sup_left (dy_rows (mem_span_singleton_self _) _)
  have hp : (partSum a b c (sᶜ) Y (dy z r)) ∈ (byCols U) ⊔ F₃ ∙ a i :=
    part_mem fun j hj hb' _ => l'.binds g' hm hy (h.seven_extras hh) (h.seven_inside hh)
      hi (he j hj hb') hb'
  exact (((byCols U) ⊔ F₃ ∙ a i : Family F₃).sub_mem_iff_left hp).mp (mem_sup_left ht)

theorem projected_patch (hh : (width b (sᶜ) = 7)) (hi : i ∈ (circuit b (sᶜ))) (hm : a i ∈ S)
    (ht : (byRows (F₃ ∙ r)) ≤ S) (hj : j ∈ (h.patch)) : a j ∈ S :=
  (sup_le ht ((span_singleton_le_iff_mem _ _).mpr hm))
    ((h.strip hh).line (h.one hh) hj.1 hj.2 hi)

theorem no_flat_side (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (hz : z' ∉ ((F₃ ∙ y) ⊔ (F₃ ∙ z) : Lines F₃))
    (l' : (Flat a b c s P γ x y p q L)) : False := by
  obtain ⟨U,hu,hU⟩ := h.ann_plane hh
  have he := h.square_image hh k' hne hz hU l'
  obtain ⟨i,hi,ha⟩ := h.extra_line hh hu hU l' he
  have hm : (hull a (seen c (dy x p))) ≤ (byRows (F₃ ∙ r) ⊔ byCols U : Family F₃) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hn : j ∈ ((h.patch) ∪ k'.patch)
    · rcases hn with ht|ht
      · exact h.projected_patch hh hi ha le_sup_left ht
      exact k'.projected_patch hh hi ha ((rows_sub ((span_singleton_le_iff_mem _ _).mpr
        (h.seven_short hh k'))).trans le_sup_left) ht
    exact mem_sup_right (h.projected hh k' hne hz hU ⟨hj,hn⟩)
  obtain ⟨u,_,hout⟩ := Lemmata.MatmulRank23.Ternary.outside (A := (⊤ : Lines F₃)) (B := U)
    (by rw [finrank_top,dimV,hu];decide)
  have ht := dy_rows (mem_span_singleton_self (R := F₃) p) u
  exact hout ((dy_cols_iff h.short.1).mp (pick_col h.rp.symm ht (hm (h.true_right ht))))

theorem no_flat (hh : (width b (sᶜ) = 7)) (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (l' : (Flat a b c s P γ x y p q L)) : False := by
  rcases h.orient hh k' hne with hz|hz
  · exact h.no_flat_side hh k' hne hz l'
  exact h.swap.no_flat_side hh k'.swap hne hz
    ⟨l'.toAxes.flip,l'.live,l'.three,l'.priv,by rw [sup_comm (F₃ ∙ y)];exact l'.square⟩

theorem square_free (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (l' : (Flat a b c s P γ x y p q L)) : False :=
  h.no_flat (le_antisymm l'.upper h.lower) k' hne l'

theorem all_eight (k' : (Full a b c s P γ x y p q R z' r')) (l' : (Full a b c s P γ x y p q L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) :
    (width b (sᶜ) = 8) ∧ (wt c (dy x p) = 3) ∧ (wt c (dy y q) = 3) := by
  have he := h.bound.resolve_left fun hh => h.seven_three hh k' l' h1 h2 h3
  exact ⟨he,h.upper_eight he,h.swap.upper_eight he⟩

end Full

end

end Lemmata.MatmulRank23.Ternary.Rt
