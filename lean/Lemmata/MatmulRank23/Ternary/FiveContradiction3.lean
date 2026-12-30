module

public import Lemmata.MatmulRank23.Ternary.FiveContradiction2

/-!
# The quotient by a direction of rank two (3 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

section

open Hyper High FiveOuter

section

variable {g : Set I} {J : Family F₃}

structure FyTrip (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) : Prop
    extends FiveSlice a b c s P S T u g w where
  private_eq : J = omitOn a S (s \ w)
  three : finrank F₃ J = 3

theorem FyWide.impossible (h : FyWide a b c s P S T u g w) : False := by
  obtain ⟨L,d,C,ht⟩ := h.tiles
  have hk : finrank F₃ (relations a c S T s) = 6 := by
    have := h.numbers
    have h₇ : finrank F₃ (relations a c S T s) ≠ 7 := ht.no_seven
    have h₈ : finrank F₃ (relations a c S T s) ≠ 8 := ht.no_eight
    omega
  obtain ⟨t,hs,hr,hn⟩ := ht.demand hk
  exact FyDemand.impossible ⟨ht,hk,hs,hr,hn⟩

theorem FyZone.triple (h : FyZone a b c s P S T u) :
    ∃ g w J, FyTrip a b c s P S T u g w J := by
  by_cases hk : finrank F₃ (relations a c S T s) ≤ 5
  · obtain ⟨g,w,hl,hp⟩ := h.at_five hk
    exact ⟨_,_,_,hl,rfl,hp⟩
  obtain ⟨g,w,hl,hp,hn⟩ := h.large_pencil
  by_cases hp' : finrank F₃ (omitOn a S (s \ w)) = 3
  · exact ⟨_,_,_,hl,rfl,hp'⟩
  have := hl.sizes
  exact False.elim (FyWide.impossible ⟨hl,by omega,hn,by omega⟩)

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem twelve : w.ncard = 12 :=
  h.sizes.2.2.2.2 (by rw [← h.private_eq,h.three])

theorem sub_J : J ≤ S := h.private_eq.le.trans inf_le_left

theorem block_J : J ≤ byCols P := h.sub_J.trans h.block

theorem exact : active a J = w := by
  refine Set.eq_of_subset_of_ncard_le (by rw [h.private_eq];exact h.private_support) ?_
  rw [h.twelve]
  exact h.caps.any_twelve h.formula h.min h.count h.three.ge (.refl _)

theorem outer_rank : readWidth a S (s \ w) = 2 := by
  have he := h.private_sum;rw [← h.private_eq,h.three] at he;omega

theorem outer_size : (s \ w).ncard = 5 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub_w;have := h.size;have := h.twelve;omega

theorem outer_width : width b (s \ w) = 3 := by
  have := h.outside;have := h.outer_size;have := h.outer_rank;omega

theorem reads : readWidth a J g = 3 := by
  have hn : (J ⊓ perp (hull a g) : Family F₃) = ⊥ := by
    refine eq_bot_iff.mpr fun X hx => ?_
    change X = 0
    by_contra he
    obtain ⟨i,hi,hi'⟩ := h.hits (h.private_eq.le hx.1) he
    exact hi (mem_perp_hull.mp hx.2 _ hi')
  have hh := read_sum a J g;rw [hn,finrank_bot,h.three] at hh;omega

theorem minimum : LeastSupport a J := by
  intro a' b' c' h'
  rw [h.exact,h.twelve]
  exact h.caps.any_twelve h' h.min h.count h.three.ge (.refl _)

theorem long_left : leftDirs J = P := by
  have hl := left_min.mpr h.block_J
  apply Submodule.eq_of_le_of_finrank_le hl
  have hu := finrank_mono (left_min.mp (le_refl (leftDirs J)))
  rw [cols_dim,h.three] at hu
  by_contra! hsmall
  rw [h.plane] at hsmall
  have hh : finrank F₃ (leftDirs J : Lines F₃) = 1 := by
    change 3 ≤ 3 * finrank F₃ (leftDirs J : Lines F₃) at hu
    omega
  have hv : J = byCols (leftDirs J) := Submodule.eq_of_le_of_finrank_le
    (left_min.mp le_rfl) (by rw [cols_dim,hh,h.three])
  have := h.caps.ruling16 h.min h.formula h.count hh
    (by rw [← hv,h.exact] : active a (byCols (leftDirs J)) ⊆ w)
  have := h.twelve;omega

theorem width_c : width c w = 7 := by
  have hh := (h.formula.computes h.exact.le).left_dirs
  rw [h.long_left] at hh
  have hn : 1 ≤ g.ncard := by have := h.length;have := h.twelve;have := h.zone.six;omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := g)).mp hn
  have he := finrank_lt_finrank_of_lt (lt_of_le_not_ge hh (fun h' =>
    h.zone.exterior (h.sub_g hi) (h' (mem_hull c (h.decompose.ge (Or.inl hi))))))
  rw [cols_dim,h.plane,← width] at he
  have := h.width_upper;omega

theorem ten : (sᶜ ∪ s \ w).ncard = 10 := by
  rw [Set.ncard_union_eq (s := sᶜ) (t := s \ w) (Set.disjoint_left.mpr fun _ hi hj => hi hj.1),h.inside,h.outer_size]

theorem width_b : 8 ≤ width b w := by
  by_contra! hsmall
  have he : 2 ≤ fyPay b s (s \ w) := by
    unfold fyPay focus
    rw [Set.sdiff_sdiff_cancel_left h.sub_w]
    have := dim_perp_hull b w;omega
  obtain ⟨Q,hq,hl,hc⟩ := h.axis h.outer_rank.le ((by decide : 1 ≤ 2).trans he)
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair he
  let V := F₃ ∙ X ⊔ F₃ ∙ Y
  have hv : V ≤ focus b s (s \ w) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have ht := (active_mono b hv).trans (focus_scope _ _ _)
  have ha : active b V = sᶜ ∪ s \ w :=
    Set.eq_of_subset_of_ncard_le ht (h.ten.le.trans
      (h.caps.pencil h.formula.cycle hq (hv.trans hc) hxy.dim.ge rfl).1)
  obtain ⟨U,hu,hd,h₀,Z,hz,hz',hh⟩ := h.outer_pencil
  exact h.caps.no_shared_five' h.min h.formula.cycle h.count hq (normal_line h.plane)
    (hv.trans hc) hu hxy.dim hd ha h₀ h.ten hz (by rw [wt,hh,h.inside])

theorem square_rank (hq : finrank F₃ Q = 2) (hr : J ≤ byRows Q) : width b w = 8 := by
  have hc := square_hyperplane_lb I h.plane hq (le_inf h.block_J hr) h.three
  have he := hc.joint (h.formula.computes h.exact.le) h.exact.ge h.block_J hr
  rw [h.width_c,h.twelve,h.plane,hq] at he
  have := h.width_b;omega

end FyTrip

end

structure FySq (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (Q : Lines F₃) : Prop
    extends FyTrip a b c s P S T u g w J where
  right : J ≤ byRows Q
  plane_q : finrank F₃ Q = 2

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FySq

variable (h : FySq a b c s P S T u g w J Q)
include h

theorem square : J ≤ rectangle P Q := le_inf h.block_J h.right

theorem eight_b : width b w = 8 := h.square_rank h.plane_q h.right

theorem empty_cell (ha : U ≤ J) (hd : finrank F₃ U = 2)
    (ht : active a U ⊆ t) (hi : i ∈ w \ t) : w \ t ⊆ cell a J i := by
  have hh : U ≤ cut a J i := le_inf ha fun X hx => by_contra fun hn =>
    hi.2 (ht ⟨_,hx,hn⟩)
  have he : U = cut a J i := Submodule.eq_of_le_of_finrank_le hh (by
    have := dim_cut a J (h.exact.ge hi.1);have := h.three;unfold cut;omega)
  rw [cell,← he,h.exact]
  exact Set.sdiff_subset_sdiff_right ht

theorem retain_b (ha : U ≤ J) (hd : finrank F₃ U = 2)
    (ht : active a U ⊆ t) (hm : t ⊆ w) (hn : 10 ≤ t.ncard)
    (hc : byRows Q ≤ hull b t) : width b t = 8 := by
  rw [← h.eight_b]
  suffices hh : hull b w ≤ hull b t from congrArg (fun U : Family F₃ => finrank F₃ U)
    (le_antisymm (hull_mono b hm) hh)
  refine hull_le.mpr fun i hi => by_contra fun hbi => ?_
  obtain ⟨Y,hy,hY⟩ := separator hbi
  obtain ⟨X,hx,hX⟩ := h.exact.ge hi
  have hh : seen a X ∩ seen b Y ⊆ w \ t := fun _ hj => ⟨h.exact.le ⟨_,hx,hj.1⟩,
    fun hs => hj.2 (mem_perp_hull.mp hy _ hs)⟩
  have hm' := perp_anti hc hy;rw [perp_rows] at hm'
  have he : X * Y = 0 := normal_product hm' (by rw [normal_normal];exact h.right hx)
  have := (FyTen.several h.formula he rfl (FiveSwap.third h.minimum h.formula
    (hh.trans (h.empty_cell ha hd ht (hh ⟨hX,hY⟩)))) ⟨hX,hY⟩ h.count).1
  have := Set.ncard_mono hh;have := Set.ncard_sdiff_add_ncard_of_subset hm;have := h.twelve;omega

theorem retain_c (ha : U ≤ J) (hd : finrank F₃ U = 2)
    (ht : active a U ⊆ t) (hm : t ⊆ w) (hn : 10 ≤ t.ncard)
    (hc : byCols P ≤ hull c t) : width c t = 7 := by
  rw [← h.width_c]
  suffices hh : hull c w ≤ hull c t from congrArg (fun U : Family F₃ => finrank F₃ U)
    (le_antisymm (hull_mono c hm) hh)
  refine hull_le.mpr fun i hi => by_contra fun hci => ?_
  obtain ⟨Z,hz,hZ⟩ := separator hci
  obtain ⟨X,hx,hX⟩ := h.exact.ge hi
  have hh : seen c Z ∩ seen a X ⊆ w \ t := fun _ hj => ⟨h.exact.le ⟨_,hx,hj.2⟩,
    fun hs => hj.1 (mem_perp_hull.mp hz _ hs)⟩
  have he := perp_cols_mul (perp_anti hc hz) (h.block_J hx)
  have := (FyTen.several h.formula.cycle.cycle he rfl (FiveSwap.second h.minimum h.formula
    (hh.trans (h.empty_cell ha hd ht (hh ⟨hZ,hX⟩)))) ⟨hZ,hX⟩ h.count).1
  have := Set.ncard_mono hh;have := Set.ncard_sdiff_add_ncard_of_subset hm;have := h.twelve;omega

end FySq

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FySq

variable (h : FySq a b c s P S T u g w J Q)
include h

theorem true_two (hx : X ∈ J) (hr : X.rank = 2) (ht : seen a X ⊆ t) :
    byRows Q ≤ hull b t ∧ byCols P ≤ hull c t := by
  have hh := h.formula.gives ht
  have he := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (h.right hx))
    ((rPart_dim _).trans (hr.trans h.plane_q.symm))
  have he' := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.block_J hx))
    ((cPart_dim _).trans (hr.trans h.plane.symm))
  rw [← he,← he']
  exact ⟨hh.right_space,hh.left_space⟩

theorem no_cost (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (ht : active a U ⊆ t) (_hm : t ⊆ w) (hn : t.ncard ≤ 11)
    (hx : X ∈ U) (hr : X.rank = 2) (hc : Cost I U 9) : False := by
  have hs := (active_mono a hu).trans h.exact.le
  have h₀ := h.caps.triangles.square_cost h.formula h.plane h.plane_q (hu.trans h.square)
    hc hx hr (Set.Subset.refl _)
  have he := hc.joint (h.formula.computes (Set.Subset.refl _)) (.refl _)
    (hu.trans h.block_J) (hu.trans h.right)
  obtain ⟨hb,hc⟩ := h.true_two (hu hx) hr (seen_active a hx)
  rw [h.retain_b hu hd (.refl _) hs (by omega) hb,
    h.retain_c hu hd (.refl _) hs (by omega) hc,h.plane,h.plane_q] at he
  have := Set.ncard_mono ht;omega

theorem secant (hi : i ∈ w) :
    ∃ X ∈ cut a J i, ∃ Y ∈ cut a J i, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  let U := cut a J i
  have hu : U ≤ J := cut_le
  have hd : finrank F₃ U = 2 := by
    have := dim_cut a J (h.exact.ge hi);have := h.three;unfold U cut;omega
  have ht : active a U ⊆ w \ {i} := by
    rintro j ⟨X,hx,hX⟩
    exact ⟨h.exact.le ⟨_,hx.1,hX⟩,fun he => hX (by rw [show j = i from he];exact hx.2)⟩
  by_contra! hn
  have hc := nonsecant_cost I h.plane h.plane_q (hu.trans h.square) hd (by
    intro X hx hr Y hy hr'
    by_contra hn'
    exact hn X hx Y hy hr hr' ⟨by rintro rfl;simp at hr,hn'⟩)
  have h₀ (X) (hx : X ∈ U) (hx' : X ≠ 0) : X.rank = 1 := by
    have := rank_nonzero hx';have := rank_le_cols (h.block_J (hu hx));have := h.plane
    by_contra he
    exact h.no_cost hu hd ht Set.sdiff_subset (by have := delete_size hi;have := h.twelve;omega)
      hx (by omega) hc
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  exact hn X hx Y hy (h₀ _ hx hxy.1) (h₀ _ hy hxy.ne) hxy

theorem blind (hv : FourVertices J X Y Z W) (hi : i ∈ w) :
    twoVanish (trace (a i * X)) (trace (a i * Y)) (trace (a i * Z)) (trace (a i * W)) := by
  obtain ⟨U,hu,V,hv',hr,hr',huv⟩ := h.secant hi
  have h₁ := hv.choices hu.1 hr (show trace (a i * U) = 0 from hu.2)
  have h₂ := hv.choices hv'.1 hr' (show trace (a i * V) = 0 from hv'.2)
  have hd (D) (hd : D.rank = 1) : D ∈ F₃ ∙ U → D ∈ F₃ ∙ V → False := by
    intro h₁ h₂
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp h₂
    have hr : r ≠ 0 := by rintro rfl;simp at hd
    exact huv.2 ((smul_mem_iff _ hr).mp h₁)
  obtain ⟨hX,hY,hZ,hW⟩ := hv.ranks
  have := hd X hX;have := hd Y hY;have := hd Z hZ;have := hd W hW
  unfold twoVanish;grind

theorem three_cover (hv : FourVertices J X Y Z W) :
    w ⊆ (w \ seen a (X + Y)) ∪ (w \ seen a (X + Z)) ∪ (w \ seen a (X + W)) := by
  intro i hi
  have hh := edge_numbers (h.blind hv hi) (hv.total_read (a i))
  by_contra hn
  have h₁ : i ∈ seen a (X + Y) := by_contra fun he => hn (.inl (.inl ⟨hi,he⟩))
  have h₂ : i ∈ seen a (X + Z) := by_contra fun he => hn (.inl (.inr ⟨hi,he⟩))
  have h₃ : i ∈ seen a (X + W) := by_contra fun he => hn (.inr ⟨hi,he⟩)
  simp only [seen,Set.mem_ofPred,Matrix.mul_add,trace_add] at h₁ h₂ h₃
  have he := hh.2.1.le.trans hh.1
  simp [edgeBit,h₁,h₂,h₃] at he

theorem merge (ht : X ∈ J) (hv : Y ∈ J) (hz : Z ∈ J)
    (hx : X.rank = 2) (hy : Y.rank = 2) (hr : Z.rank = 2)
    (hc : w ⊆ (w \ seen a X) ∪ (w \ seen a Y) ∪ (w \ seen a Z)) :
    w ⊆ seen a X ∪ seen a Y ∧ hull b (seen a X) ⊓ hull b (seen a Y) ≤ byRows Q := by
  have hsub {A} (ha : A ∈ J) : seen a A ⊆ w := (seen_active a ha).trans h.exact.le
  have hcard {A} (ha : A ∈ J) : (w \ seen a A).ncard + wt a A = 12 :=
    (Set.ncard_sdiff_add_ncard_of_subset (hsub ha)).trans h.twelve
  obtain ⟨_,h₁,hx'⟩ := h.zone.rank_two (h.sub_J ht) hx
  obtain ⟨_,h₂,hy'⟩ := h.zone.rank_two (h.sub_J hv) hy
  have := (h.zone.rank_two (h.sub_J hz) hr).2.2
  have := Set.ncard_mono hc;have := h.twelve
  have := Set.ncard_union_le ((w \ seen a X) ∪ (w \ seen a Y)) (w \ seen a Z)
  have := Set.ncard_union_le (w \ seen a X) (w \ seen a Y)
  have := hcard ht;have := hcard hv;have := hcard hz
  have hd := (Set.ncard_union_eq_iff (s := w \ seen a X) (t := w \ seen a Y)).mp (by omega)
  have hu : seen a X ∪ seen a Y = w :=
    Set.Subset.antisymm (Set.union_subset (hsub ht) (hsub hv))
      (fun i hi => or_iff_not_imp_left.mpr fun hn => by_contra fun hn' =>
        Set.disjoint_left.mp hd ⟨hi,hn⟩ ⟨hi,hn'⟩)
  refine ⟨hu.ge,(Submodule.eq_of_le_of_finrank_le
    (le_inf (h.true_two ht hx (.refl _)).1 (h.true_two hv hy (.refl _)).1) ?_).ge⟩
  have hm := finrank_sup_add_finrank_inf_eq (hull b (seen a X)) (hull b (seen a Y))
  rw [← hull_union_eq,hu,← width,h.eight_b,← width,← width] at hm
  have := h.formula.factor_rank X;have := h.formula.factor_rank Y
  rw [rows_dim,h.plane_q];omega

theorem no_conic (hv : FourVertices J X Y Z W) : False := by
  obtain ⟨hx,hy,hz,hw⟩ := hv.inside
  obtain ⟨h₁,h₂,h₃⟩ := hv.pairs
  have hc := h.three_cover hv
  obtain ⟨hxy,hyz⟩ := h.merge (add_mem hx hy) (add_mem hx hz) (add_mem hx hw) h₁ h₂ h₃ hc
  obtain ⟨hxz,hyw⟩ := h.merge (add_mem hx hy) (add_mem hx hw) (add_mem hx hz) h₁ h₃ h₂
    (by rw [Set.union_assoc,Set.union_comm (w \ seen a (X + W)),← Set.union_assoc];exact hc)
  obtain ⟨hxw,hzw⟩ := h.merge (add_mem hx hz) (add_mem hx hw) (add_mem hx hy) h₂ h₃ h₁
    (by rw [Set.union_comm _ (w \ seen a (X + Y)),← Set.union_assoc];exact hc)
  have he : hull b w ≤ byRows Q := by
    refine hull_le.mpr fun i hi => ?_
    rcases hxy hi with hj|hj
    · rcases hxw hi with hk|hk
      · exact hyz ⟨mem_hull _ hj,mem_hull _ hk⟩
      exact hyw ⟨mem_hull _ hj,mem_hull _ hk⟩
    rcases hxz hi with hk|hk
    · exact hyz ⟨mem_hull _ hk,mem_hull _ hj⟩
    exact hzw ⟨mem_hull _ hj,mem_hull _ hk⟩
  have hh := finrank_mono he;rw [← width,h.eight_b,rows_dim,h.plane_q] at hh
  omega

theorem corner (H : TriangleData a b c X Y Z) (hx : X ∈ J) (hy : Y ∈ J) (hz : Z ∈ J) :
    triPure a X Y Z := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  let d := -(trace (a i * Y)) / trace (a i * Z)
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hi.1) hi'.1
  let A := Y + d • Z
  let N := cut a J i
  have hx' : X ∈ N := ⟨hx,not_not.mp hi.2⟩
  have ha : A ∈ N := by
    refine ⟨add_mem hy (smul_mem _ _ hz),?_⟩
    change trace (a i * A) = 0
    rw [show A = _ from rfl,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,
      smul_eq_mul,show d = _ from rfl,div_mul_cancel₀ _ hi'.1,add_neg_cancel]
  have hr : A.rank = 2 := by
    obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := H.frame
    have hh := pair_dyads_rank hp.symm (hq.rescale hd)
    rwa [show dy p (d • y) = d • dy p y from vecMulVec_smul _ _ _] at hh
  have hc : Cost I N 9 := by
    intro a' b' c' s' h'
    obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := H.frame
    obtain ⟨u,hyu,hqu⟩ := hq.symm.dual_first
    obtain ⟨v,hqv,_⟩ := hq.dual_first
    have hm : A *ᵥ u = d • p := by
      unfold A;rw [add_mulVec];simp [dy,vecMulVec_mulVec,hqu,hyu,smul_mulVec]
    have hw : dy p q *ᵥ u = 0 := by simp [dy,vecMulVec_mulVec,hqu]
    have hv : dy p q *ᵥ (d • v) = d • p := by simp [dy,vecMulVec_mulVec,hqv,mulVec_smul]
    have := corner_relations (h' ha) (h' hx') hm hw hv (smul_ne_zero hd hp.1)
    have := synth_dim c' s';have := (h' ha).c_width;omega
  have him : i ∈ w := h.exact.le ⟨_,hy,hi.1⟩
  have hh : finrank F₃ N = 2 := by
    have := dim_cut a J (h.exact.ge him);have := h.three;unfold N cut;omega
  have ht : active a N ⊆ w \ {i} := by
    rintro j ⟨X,hx,hX⟩
    exact ⟨h.exact.le ⟨_,hx.1,hX⟩,fun he => hX (by rw [show j = i from he];exact hx.2)⟩
  exact h.no_cost cut_le hh ht Set.sdiff_subset (by have := delete_size him;have := h.twelve;omega)
    ha hr hc

end FySq

end

structure FyCorner (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (Q : Lines F₃)
    (X Y Z : M F₃) : Prop extends FySq a b c s P S T u g w J Q where
  data : TriangleData a b c X Y Z
  hx : X ∈ J
  hy : Y ∈ J
  hz : Z ∈ J

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyCorner

variable (h : FyCorner a b c s P S T u g w J Q X Y Z)
include h

theorem cplane : cPart X ⊔ cPart Y = P := by
  refine Submodule.eq_of_le_of_finrank_eq (sup_le (cPart_le.mpr (h.block_J h.hx))
    (cPart_le.mpr (h.block_J h.hy))) ?_
  rw [h.plane]
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.data.frame
  rw [cPart_dy hq.1,cPart_dy hq.1,hp.dim]

theorem rplane : rPart X ⊔ rPart Z = Q := by
  refine Submodule.eq_of_le_of_finrank_eq (sup_le (rPart_le.mpr (h.right h.hx))
    (rPart_le.mpr (h.right h.hz))) ?_
  rw [h.plane_q]
  obtain ⟨p,x,q,y,hp,hq,rfl,rfl,rfl⟩ := h.data.frame
  rw [rPart_dy hp.1,rPart_dy hp.1,hq.dim]

theorem on_w (hW : W ∈ J) : seen a W ⊆ w := (seen_active a hW).trans h.exact.le

theorem vary_b : width b (triPair a X Z) = 8 := by
  have hc := (h.formula.gives (show seen a X ⊆ triPair a X Z from Set.subset_union_left)).right_space
  have hb := (h.formula.gives (show seen a Z ⊆ triPair a X Z from Set.subset_union_right)).right_space
  exact h.retain_b (sup_le ((span_singleton_le_iff_mem _ _).mpr h.hx)
    ((span_singleton_le_iff_mem _ _).mpr h.hz)) h.data.side.1.dim h.data.pair_scope.le
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hz)) (h.caps.triangles.tri_arm h.data).1
    (by rw [← h.rplane,rows_sup];exact sup_le hc hb)

theorem vary_c : width c (triPair a X Y) = 7 := by
  have hc := (h.formula.gives (show seen a X ⊆ triPair a X Y from Set.subset_union_left)).left_space
  have hb := (h.formula.gives (show seen a Y ⊆ triPair a X Y from Set.subset_union_right)).left_space
  have hn := (h.caps.triangles.tri_arm h.data.flip).1;rw [triPair_flip] at hn
  have he : Apart F₃ X Y := by
    refine ⟨h.data.side.1.1,fun hh => h.data.flip.side.1.2 ?_⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
    rw [transpose_smul];exact smul_mem _ _ (mem_span_singleton_self _)
  have ht := he.seen_union he.dim (mem_sup_left (mem_span_singleton_self X))
    (mem_sup_right (mem_span_singleton_self Y)) a
  exact h.retain_c (sup_le ((span_singleton_le_iff_mem _ _).mpr h.hx)
    ((span_singleton_le_iff_mem _ _).mpr h.hy)) he.dim ht.ge
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hy)) hn
    (by rw [← h.cplane,cols_sup];exact sup_le hc hb)

theorem tight : ExactTriangle a b c X Y Z := by
  refine h.data.exact_of_size (h.corner h.data h.hx h.hy h.hz) ?_
  have hh : triSupport a X Y Z ⊆ w := Set.union_subset
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hy))
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hz))
  rw [h.vary_b,h.vary_c];have := h.twelve;have := Set.ncard_mono hh;omega

end FyCorner

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyCorner

variable (h : FyCorner a b c s P S T u g w J Q X Y Z)
include h

theorem counts : (seen a X).ncard = 9 ∧ (triExtra a X Y).ncard = 1 ∧
    (triExtra a X Z).ncard = 2 ∧ triSupport a X Y Z = w := by
  have hh : triSupport a X Y Z ⊆ w := Set.union_subset
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hy))
    (Set.union_subset (h.on_w h.hx) (h.on_w h.hz))
  have hz : 11 ≤ (triPair a X Z).ncard := by
    have hu := h.caps.pencil h.formula ((cPart_dim _).trans h.data.center)
      h.data.side.2 h.data.side.1.dim.ge h.data.pair_scope
    have := h.vary_b;omega
  have hy := (h.caps.triangles.tri_arm h.data.flip).1;rw [triPair_flip] at hy
  rw [triPair_size] at hy hz
  have := h.tight.branches;have := h.tight.pure.card
  have := Set.ncard_mono hh;have := h.twelve
  exact ⟨by omega,by omega,by omega,Set.eq_of_subset_of_ncard_le hh (by omega)⟩

theorem center_width : width b (seen a X) = 6 ∧ width c (seen a X) = 6 := by
  have := h.tight.gain_z;have := h.tight.gain_y
  have := h.vary_b;have := h.vary_c;have := h.counts;omega

theorem product_dim (ht : seen a X = t) :
    finrank F₃ (triProducts a c t X Y) = 5 := by
  let D := triProducts (flipList a) (flipList b) t Xᵀ Zᵀ
  have hh := code_orth (A := triProducts a c t X Y)
    (B := D.map (scale (words a t X))) (by
      rintro w hw _ ⟨v,hv,rfl⟩
      exact h.tight.tri_orth ht hw hv)
  rw [dim_inj _ _ (scale_inj (v := words a t X) (fun i => ht.ge i.property)),
    Set.fintypeCard_eq_ncard] at hh
  have ha := h.tight.products_lower ht
  have hb := h.tight.dual.products_lower ((seen_transpose _ _).trans ht)
  rw [triExtra_flip] at hb
  have he := synth_dim b t
  have he' := synth_dim (flipList c) t
  rw [flip_width] at he'
  have hu := h.counts;rw [ht] at hu
  have hv := h.center_width;rw [ht] at hv
  unfold D at hh;omega

theorem direct (ht : seen a X = t) :
    Disjoint ((triProducts a c t X Y).map (synth b t)) (hull b (triExtra a X Y)) := by
  have he := finrank_mono (h.tight.reach_arm ht)
  rw [rows_dim,rPart_dim,h.data.center] at he
  have hk : (synth b t).ker ≤ triProducts a c t X Y := by
    rw [← h.tight.central_kernel ht];exact le_sup_left
  have hd := dim_map (synth b t) (triProducts a c t X Y)
  rw [inf_eq_right.mpr hk,h.product_dim ht] at hd
  have hj := finrank_sup_add_finrank_inf_eq ((triProducts a c t X Y).map (synth b t))
    (hull b (triExtra a X Y))
  have hb := synth_dim b t
  have hw : finrank F₃ (hull b (triExtra a X Y)) ≤ 1 :=
    (width_le _ _).trans h.counts.2.1.le
  have hm := h.center_width;rw [ht] at hm
  have hn := h.counts;rw [ht] at hn
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

end FyCorner

end

abbrev fySideKer (a b c : I → M F₃) (t : Set I) (X Y : M F₃) : Space F₃ t :=
  triProjection c t X ⊓ ((synth b t).comp (scale (words a t Y))).ker

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyCorner

variable (h : FyCorner a b c s P S T u g w J Q X Y Z)
include h

theorem side_cost (ht : seen a X = t) :
    finrank F₃ (fySideKer a b c t X Y) ≤ 1 := by
  let L := (synth b t).comp (scale (words a t Y))
  have hl : (triProducts a c t X Y).map (synth b t) ≤ (triProjection c t X).map L := by
    rintro _ ⟨_,hw,rfl⟩
    obtain ⟨v,hv,_,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    rw [h.tight.central_kernel ht] at hv
    rw [map_add,LinearMap.mem_ker.mp hv,zero_add]
    exact ⟨_,hu,rfl⟩
  have he := finrank_mono (h.tight.reach_arm ht)
  rw [rows_dim,rPart_dim,h.data.center] at he
  have hm := he.trans (dim_join _ _)
  have := finrank_mono hl
  have hw : finrank F₃ (hull b (triExtra a X Y)) ≤ 1 :=
    (width_le _ _).trans h.counts.2.1.le
  have hd := dim_map L (triProjection c t X)
  have hh := congrArg (fun U : Space F₃ t => finrank F₃ U) (h.tight.central_kernel ht)
  rw [dim_inj _ _ (scale_inj (v := words a t X) (fun i => ht.ge i.property))] at hh
  have hv := h.center_width;have hn := h.counts
  rw [ht] at hv hn
  have := synth_dim b t
  change finrank F₃ (triProjection c t X ⊓ L.ker : Space F₃ t) ≤ 1
  omega

theorem ratio (ht : seen a X = t) {q : t → F₃} (hq : q ∈ fySideKer a b c t X Y)
    (hq0 : q ≠ 0) : ∃ α : F₃, words a t Z * q = α • (words a t X * q) := by
  obtain ⟨v,hv,he⟩ := h.tight.quotient_product ht hq.1
  have hm : words a t Y * q ∈ (synth b t).ker := hq.2
  rw [← h.tight.central_kernel ht] at hm
  obtain ⟨u,hu,(hu' : words a t X * u = words a t Y * q)⟩ := hm
  have hv' : words a t Y * v = words a t Z * u := by
    apply scale_inj (v := words a t X) (fun i => ht.ge i.property)
    change words a t X * _ = words a t X * _
    rw [mul_left_comm,he,mul_left_comm (words a t X),hu',mul_left_comm]
  have hw : v ∈ fySideKer a b c t X Y := ⟨hv,show words a t Y * v ∈ (synth b t).ker by
    rw [hv'];exact h.tight.arm_kernel ht hu⟩
  have hh := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hq)
    ((h.side_cost ht).trans (finrank_span_singleton hq0).ge)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp (hh.ge hw)
  exact ⟨α,by rw [← he,mul_smul_comm]⟩

end FyCorner

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyCorner

variable (h : FyCorner a b c s P S T u g w J Q X Y Z)
include h

theorem side_q (ht : seen a X = t) (hW : W ∈ perp (byCols P)) :
    words c t W ∈ fySideKer a b c t X Y := by
  have hw : words c t W ∈ triProjection c t X :=
    ⟨_,perp_anti (cols_sub (cPart_le.mpr (h.block_J h.hx))) hW,rfl⟩
  refine ⟨hw,?_⟩
  change synth b t (words a t Y * words c t W) = 0
  refine Submodule.disjoint_def.mp (h.direct ht) _
    ⟨_,mem_sup_right ⟨_,hw,rfl⟩,rfl⟩ ?_
  have he := h.formula.tri_split t Y W
  rw [perp_cols_mul hW (h.block_J h.hy)] at he
  rw [eq_neg_of_add_eq_zero_left he.symm]
  refine neg_mem (sum_mem fun i hi => smul_mem _ _ (mem_hull b ?_))
  rw [triExtra,ht];exact Set.mem_toFinset.mp hi

theorem impossible : False := by
  obtain ⟨U,hu,hg⟩ := h.covers
  have hx0 : X ≠ 0 := h.data.side.1.1
  obtain ⟨i,hi,hi'⟩ := h.hits (h.private_eq.le h.hx) hx0
  have hn : words c (seen a X) U ≠ 0 := fun he => hg hi' (congrFun he ⟨i,hi⟩)
  obtain ⟨α,hα⟩ := h.ratio rfl (h.side_q rfl hu) hn
  have hz : Z - α • X ≠ 0 := fun he =>
    h.data.side.1.2 (mem_span_singleton.mpr ⟨α,(sub_eq_zero.mp he).symm⟩)
  obtain ⟨j,hj,hj'⟩ := h.hits (h.private_eq.le (sub_mem h.hz (smul_mem _ _ h.hx))) hz
  by_cases hh : j ∈ seen a X
  · have he := congrFun hα ⟨j,hh⟩
    change trace (a j * Z) * trace (c j * U) = α * (trace (a j * X) * trace (c j * U)) at he
    rw [← mul_assoc] at he
    exact hj (by rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
      mul_right_cancel₀ (hg hj') he,sub_self])
  have he : j ∈ seen a Z := by
    intro hn
    exact hj (by rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,hn,not_not.mp hh,
      smul_zero,sub_zero])
  exact h.zone.exterior (h.sub_g hj')
    (cols_sub (cPart_le.mpr (h.block_J h.hx)) (h.tight.pure_b ⟨he,hh⟩))

end FyCorner

theorem FySq.impossible (h : FySq a b c s P S T u g w J Q) : False := by
  rcases rectangle_section h.plane h.plane_q h.square h.three with
    ⟨p,x,q,y,hf⟩|⟨X,Y,Z,W,hv⟩
  · have hd : TriangleData a b c (dy p q) (dy x q) (dy p y) :=
      ⟨h.formula,h.count,p,x,q,y,hf.px,hf.qy,rfl,rfl,rfl⟩
    exact FyCorner.impossible ⟨h,hd,hf.center,hf.hor,hf.ver⟩
  exact h.no_conic hv

theorem FyTrip.long (h : FyTrip a b c s P S T u g w J) :
    rightDirs J = ⊤ ∧ width b w = 9 := by
  have he : rightDirs J = ⊤ := by
    by_contra hn
    obtain ⟨Q,hq,hl⟩ := fy_extend_plane hn
    exact FySq.impossible ⟨h,right_min.mp hl,hq⟩
  have hh := (h.formula.computes h.exact.le).right_dim
  rw [he,finrank_top,dimV] at hh
  exact ⟨he,(width_le_dim b w).antisymm hh⟩

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem confined_w (hx : X ∈ J) : seen a X ⊆ w := (seen_active a hx).trans h.exact.le

theorem balance (hu : U ≤ J) (ht : active a U ⊆ t) :
    width b t + finrank F₃ U ≤ t.ncard := by
  obtain ⟨Z,hz,he⟩ := h.covers
  have hh : t ∩ seen c Z ⊆ (t ∩ seen c Z) ∪ (∅ : Set I) := Set.subset_union_left
  have ha := h.formula.projected_relations (cols_sends (hu.trans h.block_J)) ht hz
    Set.inter_subset_right hh Set.inter_subset_left
  have hb : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [hb,read_top] at ha
  have hs : (U ⊓ perp (hull a (t ∩ seen c Z)) : Family F₃) = ⊥ := by
    refine eq_bot_iff.mpr fun X hx => ?_
    change X = 0
    by_contra hn
    obtain ⟨i,hi,hg⟩ := h.hits (h.private_eq.le (hu hx.1)) hn
    exact hi (mem_perp_hull.mp hx.2 _ ⟨ht ⟨_,hx.1,hi⟩,he hg⟩)
  have he' := read_sum a U (t ∩ seen c Z);rw [hs,finrank_bot] at he'
  have := width_drop b (Set.inter_subset_left : t ∩ seen c Z ⊆ t)
  omega

theorem q_width : width b g + 3 = g.ncard := by
  obtain ⟨Z,hz,he⟩ := h.covers
  have ht : w ∩ seen c Z = g := by
    refine Set.Subset.antisymm (fun i hi => (h.decompose.le hi.1).resolve_right (fun hs =>
      hi.2 (mem_perp'.mp hz _ (h.zone.silent (mem_hull c hs))))) ?_
    exact fun i hi => ⟨h.decompose.ge (.inl hi),he hi⟩
  have hh := h.formula.projected_relations (cols_sends h.block_J) h.exact.le hz
    (ht.ge.trans Set.inter_subset_right) (ht.le.trans (Set.subset_union_left (t := ∅)))
    (ht.ge.trans Set.inter_subset_left)
  have he' : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [he',read_top,h.reads] at hh
  have := width_drop b (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge)
  have := h.twelve;have := h.long;omega

theorem full_pencil (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (hf : rightDirs U = ⊤) : 11 ≤ (active a U).ncard := by
  have he := (h.formula.computes (Set.Subset.refl (active a U))).right_dim
  rw [hf,finrank_top,dimV] at he
  have := h.balance hu (.refl _);omega

theorem split_plane (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (hf : rightDirs U ≠ ⊤) :
    ∃ X ∈ U, ∃ Y ∈ U, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  obtain ⟨Q,hq,hl⟩ := fy_extend_plane hf
  by_contra! hn
  have hc := nonsecant_cost I h.plane hq (le_inf (hu.trans h.block_J) (right_min.mp hl))
    hd (by
      intro X hx hr Y hy hr'
      by_contra hn'
      exact hn X hx Y hy hr hr' ⟨by rintro rfl;simp at hr,hn'⟩)
  have he := hc.joint (h.formula.computes (Set.Subset.refl _)) (.refl _)
    (hu.trans h.block_J) (right_min.mp hl)
  rw [h.plane,hq] at he
  have := width_drop b ((active_mono a hu).trans h.exact.le)
  have := h.twelve;have := h.long
  have hh (X) (hx : X ∈ U) (hx0 : X ≠ 0) : X.rank = 1 := by
    have := rank_nonzero hx0;have := rank_le_cols (h.block_J (hu hx));have := h.plane
    by_contra hne
    have := (h.zone.rank_two (h.sub_J (hu hx)) (by omega : X.rank = 2)).2.1.trans
      (width_mono c (seen_active a hx))
    omega
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  exact hn X hx Y hy (hh _ hx hxy.1) (hh _ hy hxy.ne) hxy

theorem bad_eight (hx : X ∈ J) (hr : X.rank = 2) (hw : wt a X = 8) :
    ∃ U ≤ J, finrank F₃ U = 2 ∧ X ∈ U ∧ rightDirs U ≠ ⊤ := by
  let Q : Lines F₃ := rPart X
  have hq : finrank F₃ Q = 2 := (rPart_dim _).trans hr
  have hh : X ∈ (J ⊓ rectangle P Q : Family F₃) := ⟨hx,h.block_J hx,row_space X⟩
  have hm : finrank F₃ (J ⊓ rectangle P Q : Family F₃) ≤ 2 := by
    have hv : (J ⊓ rectangle P Q : Family F₃) < J := lt_of_le_not_ge inf_le_left (fun hn => by
      have := finrank_mono (right_min.mpr (hn.trans (inf_le_right.trans inf_le_right)))
      rw [h.long.1,finrank_top,dimV,hq] at this;omega)
    have := finrank_lt_finrank_of_lt hv;have := h.three;omega
  have h₂ : J ⊔ rectangle P Q ≠ byCols P := by
    intro he
    let V := perp (hull b (seen a X))
    have hv : 2 ≤ finrank F₃ V := by
      have := h.formula.factor_rank X;have := (h.zone.rank_two (h.sub_J hx) hr).2.1
      have := dim_perp_hull b (seen a X);unfold V;omega
    have hl : V ≤ byCols (normal Q) := fun Y hy => fy_zero_cols
      (X := X) (Y := Y) (by
        have h₀ := Panel.supported_output h.formula (X := X) (Y := Y) (t := ∅)
          (fun i hi => False.elim (hi.2 (mem_perp_hull.mp hy i hi.1)))
        simpa [hull] using h₀)
    have ht := h.confined_w hx
    have he' : rectangle P (rightDirs V) ≤ hull c (w \ seen a X) := by
      refine rect_le h.plane fun p hp q hq' => ?_
      have hs : V ≤ byRows ((hull c (w \ seen a X)).comap (fan p)) := by
        intro Y hy
        refine mem_rows.mpr fun i => ?_
        have hA := dy_cols hp (Pi.single i (1 : F₃))
        obtain ⟨A,hA,B,hB,hAB⟩ := mem_sup.mp (he.ge hA)
        have hz : dy p (Pi.single i 1) * Y ∈ hull c (w \ seen a X) := by
          rw [← hAB,Matrix.add_mul,normal_product (Z := B) (hl hy)
            (by rw [normal_normal];exact hB.2),add_zero]
          exact Panel.supported_output h.formula fun j hj =>
            ⟨h.confined_w hA hj.1,fun hs => hj.2 (mem_perp_hull.mp hy _ hs)⟩
        simpa [dy,vecMulVec_mul,Matrix.row,fan_apply,Submodule.mem_comap] using hz
      exact right_min.mpr hs hq'
    have h₁ := Set.ncard_sdiff_add_ncard_of_subset ht
    have hn := h.twelve
    have hj : 2 ≤ finrank F₃ (rightDirs V : Lines F₃) :=
      hv.trans (column_ruling_dim (normal_line hq) hl)
    have hR : hull c (w \ seen a X) = rectangle P (rightDirs V) := by
      refine (Submodule.eq_of_le_of_finrank_le he' ((width_le _ _).trans ?_)).symm
      rw [rect_dim h.plane];exact le_trans (show (w \ seen a X).ncard ≤ 2 * 2 by unfold wt at hw;omega) (Nat.mul_le_mul_left 2 hj)
    have hg : g ⊆ seen a X := fun i hi => by_contra fun hn =>
      h.zone.exterior (h.sub_g hi) (hR.le (mem_hull c ⟨h.decompose.ge (.inl hi),hn⟩)).1
    have := width_drop b hg;have := h.q_width
    have := (h.formula.gives (Set.Subset.refl (seen a X))).b_width
    unfold wt at hw;omega
  have ht := finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (sup_le h.block_J (show rectangle P Q ≤ byCols P from inf_le_left)) h₂)
  rw [cols_dim,h.plane] at ht
  have he := finrank_sup_add_finrank_inf_eq J (rectangle P Q)
  rw [rect_dim h.plane,hq,h.three] at he
  refine ⟨_,inf_le_left,by omega,hh,fun hn => ?_⟩
  have := finrank_mono (right_min.mpr (show J ⊓ rectangle P Q ≤ byRows Q from
    inf_le_right.trans inf_le_right))
  rw [hn,finrank_top,dimV,hq] at this;omega

end FyTrip

end

theorem fy_trip_average (a : I → M F₃) (hu : H ≤ J) (hd : finrank F₃ H = 2)
    (hj : finrank F₃ J = 3) (ht : (active a J).ncard = 12)
    (hl : ∀ X ∈ J, X ∉ H → 9 ≤ wt a X) : (active a H).ncard ≤ 9 := by
  let U := Finset.univ.image (Submodule.inclusion hu)
  have he : Fintype.card F₃ = 3 := by decide
  have hh : U.card = 9 := by
    rw [show U = _ from rfl,Finset.card_image_of_injective _ (Submodule.inclusion_injective hu),
      card_univ,Module.card_eq_pow_finrank (K := F₃),he,hd];decide
  have hw := total_weight he a J
  have hv := total_weight he a H
  rw [hj,ht] at hw;rw [hd] at hv
  have ha := Finset.sum_sdiff (f := fun X : J => wt a X.val) (Finset.subset_univ U)
  have hb : (∑ X ∈ U, wt a X.val) = ∑ Y : H, wt a Y.val :=
    Finset.sum_image (f := fun X : J => wt a X.val) (Submodule.inclusion_injective hu).injOn
  rw [hb] at ha
  have hc : (∑ _X ∈ Finset.univ \ U, 9) ≤ ∑ X ∈ Finset.univ \ U, wt a X.val := by
    apply Finset.sum_le_sum
    intro X hx
    refine hl _ X.property fun he => (mem_sdiff.mp hx).2 ?_
    exact mem_image.mpr ⟨⟨_,he⟩,mem_univ _,rfl⟩
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ U),card_univ,
    Module.card_eq_pow_finrank (K := F₃),he,hj,hh,smul_eq_mul] at hc
  omega

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem escapes (_hu : U ≤ J) (_hd : finrank F₃ U = 2)
    (hh : ∀ X ∈ J, X.rank = 1 → X ∈ U) (hv : V' ≤ J)
    (he : finrank F₃ V' = 2) (hn : ¬ V' ≤ U) : 11 ≤ (active a V').ncard := by
  apply h.full_pencil hv he
  by_contra ht
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := h.split_plane hv he ht
  exact hn ((ha.basis he hx hy).ge.trans
    (sup_le ((span_singleton_le_iff_mem _ _).mpr (hh X (hv hx) hr))
      ((span_singleton_le_iff_mem _ _).mpr (hh Y (hv hy) hr'))))

theorem all_short (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (hh : ∀ X ∈ J, X.rank = 1 → X ∈ U) : (active a U).ncard = 9 := by
  have ht := h.caps.heavy_nine h.formula h.count hd (Set.Subset.refl _)
    (fun _ _ h0 => (h.min.any_five h.formula h0).1)
  refine le_antisymm (fy_trip_average a hu hd h.three (by rw [h.exact,h.twelve]) ?_) ht
  intro X hx hn
  have hx0 : X ≠ 0 := fun he => hn (he ▸ zero_mem _)
  have hr : X.rank = 2 := by
    have := rank_nonzero hx0;have := rank_le_cols (h.block_J hx);have := h.plane
    have hne : X.rank ≠ 1 := fun ht => hn (hh X hx ht);omega
  have := (h.zone.rank_two (h.sub_J hx) hr).2.2
  by_contra! hsmall
  obtain ⟨V,hv,he,hX,hf⟩ := h.bad_eight hx hr (by omega)
  obtain ⟨A,hA,B,hB,hA',hB',ha⟩ := h.split_plane hv he hf
  exact hn ((ha.basis he hA hB).ge.trans
    (sup_le ((span_singleton_le_iff_mem _ _).mpr (hh A (hv hA) hA'))
      ((span_singleton_le_iff_mem _ _).mpr (hh B (hv hB) hB'))) hX)

end FyTrip

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem basis_step (hu : U ≤ J) (hd : finrank F₃ U = 2) :
    ∃ Z ∈ J, Z.rank = 1 ∧ Z ∉ U := by
  by_contra! hh
  have hn := h.all_short hu hd hh
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ :=
    h.caps.split_nine h.formula h.plane (hu.trans h.block_J) hd rfl hn
  obtain ⟨hw,hv⟩ := High.split_ranks
    (h.caps.no_pure h.formula hd hn.le ha hx hy) hx hy hd ha hr hr'
  have he : wt a X = 5 := by
    have hh := four_weights a X Y;rw [ha.seen_union hd hx hy,hn] at hh
    have := (h.zone.rank_two (h.sub_J (hu (add_mem hx hy))) hw).2.2
    have := (h.zone.rank_two (h.sub_J (hu (sub_mem hx hy))) hv).2.2
    have := h.caps.dyad h.formula h.count hr
    have := (h.min.any_five h.formula ha.1).1
    have := (h.min.any_five h.formula ha.ne).1;omega
  obtain ⟨Z,hz,hz'⟩ := outside (A := J) (B := U) (by rw [h.three,hd];decide)
  let d := active a U \ seen a X
  have hd' : d.ncard = 4 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx)
    unfold d;unfold wt at he;omega
  let f (i : I) := trace (a i * Z) / trace (a i * Y)
  obtain ⟨i,hi,j,hj,hij,hf⟩ : ∃ i ∈ d, ∃ j ∈ d, i ≠ j ∧ f i = f j := by
    by_contra! hsmall
    have hh' : Set.InjOn f d := fun i hi j hj he => by_contra fun hn => hsmall i hi j hj hn he
    have h₀ := Set.ncard_le_ncard_of_injOn (t := Set.univ) f (fun _ _ => Set.mem_univ _) hh'
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,show Fintype.card F₃ = 3 by decide] at h₀
    omega
  let V := Z - f i • Y
  have hv : V ∉ U := fun hv => hz' (by simpa [V] using add_mem hv (smul_mem _ (f i) hy))
  have hv' : V ∈ J := sub_mem hz (smul_mem _ _ (hu hy))
  have hvX : Apart F₃ X V :=
    ⟨ha.1,fun hm => hv ((span_singleton_le_iff_mem _ _).mpr hx hm)⟩
  let A := F₃ ∙ X ⊔ F₃ ∙ V
  have hA : A ≤ J := sup_le ((span_singleton_le_iff_mem _ _).mpr (hu hx))
    ((span_singleton_le_iff_mem _ _).mpr hv')
  have hnot : ¬ A ≤ U := fun hA => hv (hA (mem_sup_right (mem_span_singleton_self V)))
  have hb := h.escapes hu hd hh hA hvX.dim hnot
  have hcut (l) (hl : l ∈ d) (he : f i = f l) : l ∈ w \ active a A := by
    have hy' : l ∈ seen a Y := ((ha.seen_union hd hx hy a).ge hl.1).resolve_left hl.2
    refine ⟨h.confined_w (hu hy) hy',?_⟩
    rw [← hvX.seen_union hvX.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _))]
    intro hh'
    apply hh'.resolve_left hl.2
    rw [show V = Z - f i • Y from rfl,he,Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
      show f l = _ from rfl,div_mul_cancel₀ _ hy',sub_self]
  have := Set.ncard_sdiff_add_ncard_of_subset ((active_mono a hA).trans h.exact.le)
  have := h.twelve
  exact hij ((Set.ncard_le_one (s := w \ active a A)).mp (by omega)
    _ (hcut i hi rfl) _ (hcut j hj hf))

end FyTrip

end

structure FyAxes (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (X Y Z : M F₃) : Prop
    extends FyTrip a b c s P S T u g w J where
  basis : F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z = J
  rx : X.rank = 1
  ry : Y.rank = 1
  rz : Z.rank = 1

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem basis_three : ∃ X Y Z, FyAxes a b c s P S T u g w J X Y Z := by
  obtain ⟨A,hA,hA0⟩ := nonzero_of_dim (A := J) (by rw [h.three];decide)
  obtain ⟨H,hH,hh,_⟩ := plane_through h.three hA hA0
  obtain ⟨X,hx,hr,hx'⟩ := h.basis_step hH hh
  have hx0 : X ≠ 0 := fun he => hx' (he ▸ zero_mem _)
  obtain ⟨V,hV,hv,hv'⟩ := plane_through h.three hx hx0
  obtain ⟨Y,hy,hr',hy'⟩ := h.basis_step hV hv
  have ha : Apart F₃ X Y := ⟨hx0,fun he => hy' ((span_singleton_le_iff_mem _ _).mpr hv' he)⟩
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  obtain ⟨Z,hz,hr'',hz'⟩ := h.basis_step hl ha.dim
  exact ⟨_,_,_,h,Submodule.eq_of_le_of_finrank_eq
    (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hz))
    (by rw [Submodule.finrank_sup_span_singleton hz',ha.dim,h.three]),hr,hr',hr''⟩

end FyTrip

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem rotate : FyAxes a b c s P S T u g w J Y Z X :=
  ⟨h.toFyTrip,by rw [sup_comm _ (F₃ ∙ X),← sup_assoc,h.basis],h.ry,h.rz,h.rx⟩

theorem swap : FyAxes a b c s P S T u g w J Y X Z :=
  ⟨h.toFyTrip,by rw [sup_comm (F₃ ∙ Y),h.basis],h.ry,h.rx,h.rz⟩

theorem xy : F₃ ∙ X ⊔ F₃ ∙ Y ≤ J := h.basis.le.trans' le_sup_left

theorem hx : X ∈ J := h.xy in_triPencil

theorem hy : Y ∈ J := h.rotate.hx

theorem hz : Z ∈ J := h.rotate.rotate.hx

theorem x0 : X ≠ 0 := fun he => by have := h.rx;rw [he,rank_zero] at this;omega

theorem z_out : Z ∉ F₃ ∙ X ⊔ F₃ ∙ Y := by
  intro hn
  have hh : J ≤ F₃ ∙ X ⊔ F₃ ∙ Y := h.basis.ge.trans
    (sup_le le_rfl ((span_singleton_le_iff_mem _ _).mpr hn))
  have he := (finrank_mono hh).trans (dim_join _ _)
  rw [h.three,finrank_span_singleton h.x0,finrank_span_singleton h.rotate.x0] at he;omega

theorem apart : Apart F₃ X Y :=
  ⟨h.x0,fun hm => h.rotate.rotate.z_out (mem_sup_right hm)⟩

theorem cover : (seen a X ∪ seen a Y) ∪ seen a Z = w := by
  rw [h.apart.seen_union h.apart.dim in_triPencil in_triPencil']
  rw [← active_line,← h.exact,← h.basis]
  exact Set.Subset.antisymm (Set.union_subset (active_mono _ le_sup_left)
    (active_mono _ le_sup_right)) (active_join _ _ _)

end FyAxes

end

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem pivot : ∃ p, X *ᵥ p ≠ 0 ∧ Y *ᵥ p = 0 ∧ Z *ᵥ p = 0 := by
  let R := rPart Y ⊔ rPart Z
  have hn : X ∉ byRows R := by
    intro he
    have hu : J ≤ byRows R := by
      rw [← h.basis]
      exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr he)
        ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_left)))
        ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_right))
    have hr := right_min.mpr hu
    rw [h.long.1] at hr
    have hd := (finrank_mono hr).trans (dim_join _ _)
    rw [finrank_top,dimV,rPart_dim,rPart_dim,h.ry,h.rz] at hd
    omega
  have hp : ∃ p ∈ normal R, X *ᵥ p ≠ 0 := by
    by_contra! hbad
    refine hn (mem_rows.mpr fun i => ?_)
    rw [← normal_normal R]
    exact fun p hp => congrFun (hbad p hp) i
  obtain ⟨p,hp,hx⟩ := hp
  refine ⟨p,hx,funext fun i => ?_,funext fun i => ?_⟩
  · exact (dotProduct_comm _ _).trans (hp _ (mem_sup_left (mem_rows.mp (row_space Y) i)))
  exact (dotProduct_comm _ _).trans (hp _ (mem_sup_right (mem_rows.mp (row_space Z) i)))

theorem pivot_eq {d e f : F₃} (hr : W.rank = 1) (he : d • X + e • Y + f • Z = W)
    (hd : d ≠ 0) : cPart X = cPart W := by
  obtain ⟨p,hx,hy,hz⟩ := h.pivot
  have hw : X *ᵥ p ∈ cPart W := by
    apply (Submodule.smul_mem_iff _ hd).mp
    refine ⟨p,?_⟩
    rw [mulVecLin_apply,← he,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,hy,hz,
      smul_zero,smul_zero,add_zero,add_zero]
  have hs : F₃ ∙ (X *ᵥ p) = cPart X :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr ⟨p,rfl⟩)
      (by rw [finrank_span_singleton hx,cPart_dim,h.rx])
  exact hs.symm.trans (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hw) (by rw [finrank_span_singleton hx,cPart_dim,hr]))

theorem expand (hw : W ∈ J) : ∃ d e f : F₃, d • X + e • Y + f • Z = W := by
  obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp (h.basis.ge hw)
  obtain ⟨d,e,rfl⟩ := h.apart.expand h.apart.dim in_triPencil in_triPencil' hA
  obtain ⟨f,rfl⟩ := mem_span_singleton.mp hB
  exact ⟨d,e,f,rfl⟩

theorem third_diff (he : cPart X = cPart Y) : cPart X ≠ cPart Z := by
  intro he'
  have hu : J ≤ byCols (cPart X) := by
    rw [← h.basis]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl))
      ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp he.ge)))
      ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp he'.ge))
  have hr := left_min.mpr hu
  rw [h.long_left] at hr
  have hd := finrank_mono hr
  rw [h.plane,cPart_dim,h.rx] at hd
  omega

theorem z_dyad (hx : cPart X ≠ cPart Z) (hy : cPart Y ≠ cPart Z)
    (hw : W ∈ J) (hr : W.rank = 1) : W ∈ triPencil X Y ∨ W ∈ F₃ ∙ Z := by
  obtain ⟨d,e,f,he⟩ := h.expand hw
  by_cases hf : f = 0
  · rw [hf,zero_smul,add_zero] at he
    exact .inl (he ▸ add_mem (smul_mem _ _ in_triPencil) (smul_mem _ _ in_triPencil'))
  have hz := h.rotate.rotate.pivot_eq hr
    (by rw [add_assoc,add_comm,he] : f • Z + d • X + e • Y = W) hf
  have hd : d = 0 := by_contra fun hn => hx ((h.pivot_eq hr he hn).trans hz.symm)
  have he' : e = 0 := by_contra fun hn => hy ((h.swap.pivot_eq hr
    (by rw [add_comm (e • Y),he] : e • Y + d • X + f • Z = W) hn).trans hz.symm)
  rw [hd,he',zero_smul,zero_smul,add_zero,zero_add] at he
  exact .inr (mem_span_singleton.mpr ⟨f,he⟩)

theorem split_z (hx : cPart X ≠ cPart Z) (hy : cPart Y ≠ cPart Z)
    (hu : U ≤ J) (hd : finrank F₃ U = 2) (hf : rightDirs U ≠ ⊤)
    (hz : Z ∉ U) : U ≤ triPencil X Y := by
  have hh (A : M F₃) (ha : A ∈ U) (hr : A.rank = 1) : A ∈ triPencil X Y := by
    refine (h.z_dyad hx hy (hu ha) hr).resolve_right fun hn => ?_
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hn
    have hd' : d ≠ 0 := by
      intro he;rw [he,zero_smul,rank_zero] at hr;omega
    exact hz ((Submodule.smul_mem_iff _ hd').mp ha)
  obtain ⟨A,ha,B,hb,hr,hr',he⟩ := h.split_plane hu hd hf
  rw [← he.basis hd ha hb]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hh _ ha hr))
    ((span_singleton_le_iff_mem _ _).mpr (hh _ hb hr'))

theorem mixed_half (hx : cPart X ≠ cPart Z) (hy : cPart Y ≠ cPart Z)
    (hi : i ∈ active a (triPencil X Y)) (hw : W ∈ J) (ho : W ∉ triPencil X Y) :
    ((seen a Z ∩ cell a (triPencil X Y) i) \ seen a W).ncard ≤ 1 := by
  let V := cut a (triPencil X Y) i ⊔ F₃ ∙ W
  have hu : V ≤ J := sup_le (cut_le.trans h.xy) ((span_singleton_le_iff_mem _ _).mpr hw)
  have he : finrank F₃ V = 2 := by
    unfold V
    rw [Submodule.finrank_sup_span_singleton (fun hn => ho (cut_le hn)),cut,dim_cut _ _ hi]
    exact h.apart.dim
  have hm : (seen a Z ∩ cell a (triPencil X Y) i) \ seen a W ⊆ w \ active a V := by
    intro j hj
    refine ⟨h.confined_w h.hz hj.1.1,fun hv => ?_⟩
    have hh := (active_join _ _ _ hv).resolve_left hj.1.2.2
    rw [active_line] at hh
    exact hj.2 hh
  by_cases hn : Z ∈ V
  · have hh : (seen a Z ∩ cell a (triPencil X Y) i) \ seen a W = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun j hj => (hm hj).2 (seen_active a hn hj.1.1)
    rw [hh];simp
  have hf : rightDirs V = ⊤ := by_contra fun hn' =>
    ho (h.split_z hx hy hu he hn' hn (mem_sup_right (mem_span_singleton_self _)))
  have := h.full_pencil hu he hf
  have := Set.ncard_sdiff_add_ncard_of_subset ((active_mono a hu).trans h.exact.le)
  have := h.twelve
  exact (Set.ncard_mono hm).trans (by omega)

theorem mixed_two (hx : cPart X ≠ cPart Z) (hy : cPart Y ≠ cPart Z)
    (hi : i ∈ active a (triPencil X Y)) :
    (seen a Z ∩ cell a (triPencil X Y) i).ncard ≤ 2 := by
  let G := seen a Z ∩ cell a (triPencil X Y) i
  obtain ⟨A,hA,hA'⟩ := hi
  have hp := h.mixed_half hx hy ⟨A,hA,hA'⟩ (add_mem h.hz (h.xy hA))
    (fun hn => h.z_out (by simpa using sub_mem hn hA))
  have hm := h.mixed_half hx hy ⟨A,hA,hA'⟩ (sub_mem h.hz (h.xy hA))
    (fun hn => h.z_out (by simpa using add_mem hn hA))
  have hh : G ⊆ (G \ seen a (Z+A)) ∪ (G \ seen a (Z-A)) := by
    intro j hj
    have hz : trace (a j * Z) ≠ 0 := hj.1
    have ha : trace (a j * A) ≠ 0 := cell_seen hA hA' hj.2
    have h₀ := (by decide : ∀ u v : F₃, u ≠ 0 → v ≠ 0 → u+v = 0 ∨ u-v = 0) _ _ hz ha
    rcases h₀ with he|he
    · exact .inl ⟨hj,fun hn => hn (by rw [Matrix.mul_add,trace_add,he])⟩
    exact .inr ⟨hj,fun hn => hn (by rw [Matrix.mul_sub,trace_sub,he])⟩
  exact (Set.ncard_mono hh).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add hp hm))

theorem ten_support (he : cPart X = cPart Y)
    (ht : active a (triPencil X Y) = t) :
    t.ncard = 10 ∧ width b t = 7 ∧ LeastSupport a (triPencil X Y) ∧
    ∀ i ∈ t, width b t = width b (cell a (triPencil X Y) i) + width b (t \ cell a (triPencil X Y) i) := by
  have hp := (cPart_dim _).trans h.rx
  have hl : triPencil X Y ≤ byCols (cPart X) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _))
      ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp he.ge))
  have hs := (h.caps.pencil h.formula hp hl h.apart.dim.ge ht).1
  have hw : t ⊆ w := ht.ge.trans ((active_mono _ h.xy).trans h.exact.le)
  have hc := (h.formula.gives ((seen_active _ (X := X) in_triPencil).trans ht.le)).left_space
  have hh : readWidth c (perp (byCols (cPart X))) t + 3 = width c t := by
    have H := exteriorTests_dim hc
    rw [hp] at H;exact H
  have hb := h.formula.active_read (cols_sends hl)
  rw [ht] at hb
  have hd := width_drop b hw
  rw [h.long.2,h.twelve] at hd
  have hu := (h.caps.third h.formula.cycle.cycle h.count hp hc).2.1 (by omega)
  have hn := h.caps.third_cap h.formula.cycle.cycle h.min h.count hp hc
  refine ⟨by omega,by omega,?_,?_⟩
  · intro a' b' c' h'
    rw [ht]
    exact le_trans (by omega : t.ncard ≤ 10) (h.caps.pencil h' hp hl h.apart.dim.ge rfl).1
  intro i hi
  obtain ⟨A,hA,hA'⟩ := ht.ge hi
  have hg : cell a (triPencil X Y) i ⊆ t := cell_sub_active.trans ht.le
  have ht' : active a (cut a (triPencil X Y) i) = t \ cell a (triPencil X Y) i := by
    rw [← ht,cell,Set.sdiff_sdiff_cancel_left (active_mono a cut_le)]
  have he' : width b t + readWidth c (perp (byCols (cPart X))) t = t.ncard := by omega
  have ha := (h.formula.split_count (cols_sends hl) ht ht' cut_le he' hA
    (by rw [Set.sdiff_sdiff_cancel_left hg];exact cell_seen hA hA')).2.2.1
  rwa [Set.sdiff_sdiff_cancel_left hg] at ha

theorem q_relation (hw : W ∈ J) (hi : i ∈ seen a W ∩ g) :
    b i ∈ hull b ((seen a W ∩ g) \ {i}) := by
  obtain ⟨A,hA,hA'⟩ := h.covers
  have hh := h.intersection (h.private_eq.le hw) hA hA'
  refine fy_last h.formula.cycle.cycle (hh.ge hi) ?_ ?_
  · intro j hj
    by_cases hj' : j = i
    · exact .inl hj'
    exact .inr ⟨hh.le hj,hj'⟩
  rw [perp_cols_mul hA (h.block_J hw)]
  exact zero_mem _

theorem q_members (hw : W ∈ J) (ht : t ⊆ w) (hd : width b t + 3 = t.ncard) :
    seen a W ∩ g ⊆ t := by
  intro i hi
  by_contra hn
  have hu : t ⊆ w \ {i} := by
    intro j hj
    exact ⟨ht hj,fun he => hn ((show j = i from he) ▸ hj)⟩
  have he : hull b w ≤ hull b (w \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases he : j = i
    · subst j
      refine hull_mono b ?_ (h.q_relation hw hi)
      exact fun _ hk => ⟨h.confined_w hw hk.1.1,hk.2⟩
    exact mem_hull _ ⟨hj,he⟩
  have hh := width_drop b hu
  rw [Set.ncard_sdiff_singleton_of_mem (h.confined_w hw hi.1),h.twelve] at hh
  have hl : width b w ≤ width b (w \ {i}) := finrank_mono he
  rw [h.long.2] at hl
  omega

omit h [Fintype I] in
theorem split_circuit (hu : E ⊆ t) (hv : F ⊆ t) (hi : i ∈ E ∩ F)
    (hs : width b t = width b F + width b (t \ F)) (hb : b i ∈ hull b (E \ {i})) :
    b i ∈ hull b ((E ∩ F) \ {i}) := by
  let G := (E ∩ F) \ {i}
  have hh : E \ {i} ⊆ G ∪ (t \ F) := by
    intro j hj
    by_cases hj' : j ∈ F
    · exact .inl ⟨⟨hj.1,hj'⟩,hj.2⟩
    exact .inr ⟨hu hj.1,hj'⟩
  have he := hull_mono b hh hb
  rw [hull_union_eq] at he
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_sup.mp he
  have hC' : C ∈ hull b F := by
    have hh : G ⊆ F := fun _ h' => h'.1.2
    simpa [← hBC] using sub_mem (mem_hull b hi.2) (hull_mono b hh hB)
  have hn : (hull b F ⊓ hull b (t \ F) : Family F₃) = ⊥ := by
    have hl := finrank_sup_add_finrank_inf_eq (hull b F) (hull b (t \ F))
    rw [← hull_union_eq,Set.union_sdiff_cancel hv] at hl
    unfold width at hs
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hc : C = 0 := hn.le ⟨hC',hC⟩
  rw [hc,add_zero] at hBC
  exact hBC ▸ hB

omit h in
theorem circuit_three (hi : i ∈ E) (hd : FiveSwap.Distinct b E)
    (hb : b i ∈ hull b (E \ {i})) (hl : b i ≠ 0) : 3 ≤ E.ncard := by
  by_contra! hsmall
  have hn := Set.ncard_sdiff_singleton_of_mem hi
  by_cases he : (E \ {i}).ncard = 0
  · rw [(Set.ncard_eq_zero (by toFinite_tac)).mp he] at hb
    exact hl (by simpa [hull] using hb)
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show (E \ {i}).ncard = 1 by omega)
  have hm : j ∈ E \ {i} := hj.ge rfl
  exact (hd hm.1 hi hm.2).2 ((hull_le.mpr (fun k hk =>
    (show k = j from hj.le hk) ▸ mem_span_singleton_self _)) hb)

theorem separate : cPart X ≠ cPart Y := by
  intro he
  let U := triPencil X Y
  let t := active a U
  have hh := h.ten_support he (rfl : active a U = t)
  have hs : t ⊆ w := (active_mono _ h.xy).trans h.exact.le
  have ht := h.q_members h.hz hs (by rw [hh.2.1,hh.1])
  obtain ⟨i,hi⟩ := h.hits (h.private_eq.le h.hz) h.rotate.rotate.x0
  have hit := ht hi
  have hb := split_circuit ht cell_sub_active ⟨hi,in_cell hit⟩ (hh.2.2.2 i hit)
    (h.q_relation h.hz hi)
  have hd := FiveSwap.second hh.2.2.1 h.formula (Set.inter_subset_right
    (s := seen a Z ∩ g) (t := cell a U i))
  have hl := circuit_three (i := i) (E := (seen a Z ∩ g) ∩ cell a U i) ⟨hi,in_cell hit⟩ hd hb (h.formula.cycle.live22 h.count i)
  have hu : (seen a Z ∩ g) ∩ cell a U i ⊆ seen a Z ∩ cell a U i :=
    fun _ hj => ⟨hj.1.1,hj.2⟩
  have hz := h.third_diff he
  have := hl.trans ((Set.ncard_mono hu).trans (h.mixed_two hz (he ▸ hz) hit))
  omega

end FyAxes

end

def fyPure (a : I → M F₃) (X Y Z : M F₃) : Set I :=
  seen a X \ (seen a Y ∪ seen a Z)

def fyMix (a : I → M F₃) (X Y Z : M F₃) : Set I :=
  (seen a X ∩ seen a Y) \ seen a Z

def fyNode (a : I → M F₃) (X Y Z : M F₃) : Set I :=
  seen a X ∩ seen a Y ∩ seen a Z

open Hyper High FiveOuter

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem mixed_full (hi : i ∈ seen a X) (hj : i ∈ seen a Y) :
    rightDirs (cut a J i) = ⊤ := by
  have hd : finrank F₃ (cut a J i) = 2 := by
    have := dim_cut a J (seen_active a h.hx hi)
    rw [h.three] at this
    unfold cut;omega
  by_contra hn
  have hu := h.rotate.split_z h.swap.separate h.rotate.rotate.separate cut_le hd hn
    (fun hx => hi hx.2)
  have he := Submodule.eq_of_le_of_finrank_eq hu (hd.trans h.rotate.apart.dim.symm)
  exact hj (he.ge in_triPencil).2

theorem mixed_cell (hi : i ∈ seen a X) (hj : i ∈ seen a Y) :
    (cell a J i).ncard ≤ 1 := by
  have hd : finrank F₃ (cut a J i) = 2 := by
    have := dim_cut a J (seen_active a h.hx hi)
    rw [h.three] at this
    unfold cut;omega
  have hh := h.full_pencil cut_le hd (h.mixed_full hi hj)
  have hn := Set.ncard_sdiff_add_ncard_of_subset
    (active_mono a (cut_le : cut a J i ≤ J))
  rw [h.exact,h.twelve] at hn
  rw [cell,h.exact];omega

theorem mixed_sub : seen a X ∩ seen a Y ⊆ g := by
  intro i hi
  by_contra hn
  have he := (h.formula.computes (Set.Subset.refl (active a (cut a J i)))).right_dim
  rw [h.mixed_full hi.1 hi.2,finrank_top,dimV] at he
  have hs : active a (cut a J i) ⊆ w \ {i} := by
    rintro j ⟨A,hA,hj⟩
    refine ⟨h.confined_w (cut_le hA) hj,?_⟩
    rintro rfl;exact hj hA.2
  have hu : g ⊆ w \ {i} := fun j hj =>
    ⟨h.decompose.ge (.inl hj),fun h' => hn ((show j = i from h') ▸ hj)⟩
  have hh := width_drop b hu
  rw [Set.ncard_sdiff_singleton_of_mem (h.confined_w h.hx hi.1),h.twelve] at hh
  have := he.trans (width_mono b hs)
  have := h.q_width;omega

theorem pair_scope : active a (triPencil X Y) = seen a X ∪ seen a Y :=
  (h.apart.seen_union h.apart.dim in_triPencil in_triPencil' a).symm

theorem pure_eq : fyPure a X Y Z = w \ active a (triPencil Y Z) := by
  rw [h.rotate.pair_scope,← h.cover]
  unfold fyPure;grind

theorem pure_three : (fyPure a X Y Z).ncard ≤ 3 := by
  have hh := (h.zone.support (Set.Subset.refl (active a (triPencil Y Z)))
    (h.rotate.xy.trans h.sub_J)).2.1 h.rotate.apart.dim.ge
  rw [h.pure_eq]
  have := Set.ncard_sdiff_add_ncard_of_subset ((active_mono a (h.rotate.xy : triPencil Y Z ≤ J)).trans h.exact.le)
  have := h.twelve;unfold triPencil at *;omega

theorem pure_focus : focus b w (fyPure a X Y Z) ≤ byCols (normal (rPart Y ⊔ rPart Z)) := by
  intro B hB
  have hs : seen b B ⊆ (seen a Y ∪ seen a Z)ᶜ := by
    intro i hi hj
    have hh := focus_scope b _ _ (seen_active b hB hi)
    rcases hh with hh|hh
    · exact hh ((Set.union_subset (h.confined_w h.hy) (h.confined_w h.hz)) hj)
    exact hh.2 hj
  have hy := fy_zero_cols (h.formula.product_disjoint Set.subset_union_left hs)
  have hz := fy_zero_cols (h.formula.product_disjoint Set.subset_union_right hs)
  refine mem_cols.mpr fun i => normal_mem.mpr fun p hp => ?_
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_sup.mp hp
  rw [dotProduct_add,normal_mem.mp (mem_cols.mp hy i) _ hq,
    normal_mem.mp (mem_cols.mp hz i) _ hr,add_zero]

theorem pair_long : finrank F₃ (rPart X ⊔ rPart Y : Lines F₃) = 2 := by
  have hh : J ≤ byRows (rPart X ⊔ rPart Y ⊔ rPart Z) := by
    rw [← h.basis]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr
        (rPart_le.mp (le_sup_left.trans le_sup_left))) ((span_singleton_le_iff_mem _ _).mpr
        (rPart_le.mp (le_sup_right.trans le_sup_left))))
      ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_right))
  have hr := right_min.mpr hh
  rw [h.long.1] at hr
  have hd := (finrank_mono hr).trans (dim_join _ _)
  rw [finrank_top,dimV,rPart_dim,h.rz] at hd
  have he := dim_join (rPart X) (rPart Y)
  rw [rPart_dim,rPart_dim,h.rx,h.ry] at he
  exact Nat.le_antisymm he (Nat.le_of_succ_le_succ hd)

theorem pure_sub : fyPure a X Y Z ⊆ w := Set.sdiff_subset.trans (h.confined_w h.hx)

theorem pure_dim : finrank F₃ (focus b w (fyPure a X Y Z)) ≤ 2 := by
  by_contra! hsmall
  have he := Submodule.eq_of_le_of_finrank_le h.pure_focus
    (by rw [cols_dim,normal_line h.rotate.pair_long];exact hsmall)
  have := h.caps.ruling16 h.min h.formula.cycle h.count (normal_line h.rotate.pair_long)
    (show active b (byCols (normal (rPart Y ⊔ rPart Z))) ⊆ wᶜ ∪ fyPure a X Y Z from
      by rw [← he];exact focus_scope _ _ _)
  have := Set.ncard_union_le wᶜ (fyPure a X Y Z)
  have := ncard_parts w
  have := h.twelve;have := h.count;have := h.pure_three;omega

theorem pure_hits (hn : (fyPure a X Y Z).ncard = 3) : (fyPure a X Y Z ∩ g).Nonempty := by
  by_contra he
  have hg : g ⊆ w \ fyPure a X Y Z := fun j hj =>
    ⟨h.decompose.ge (.inl hj),fun hu => he ⟨j,hu,hj⟩⟩
  have := width_drop b hg
  have := Set.ncard_sdiff_add_ncard_of_subset h.pure_sub
  have := h.twelve
  have := h.q_width
  have := dim_perp_hull b (w \ fyPure a X Y Z)
  have hd := h.pure_dim;unfold focus at hd
  omega

theorem silent_two : (seen a X ∩ (s \ u)).ncard ≤ 2 := by
  have hh : seen a X ∩ (s \ u) ⊆ fyPure a X Y Z := by
    intro i hi
    refine ⟨hi.1,fun hj => hi.2.2 (h.sub_g ?_)⟩
    rcases hj with hj|hj
    · exact h.mixed_sub ⟨hi.1,hj⟩
    exact h.rotate.rotate.mixed_sub ⟨hj,hi.1⟩
  by_contra! hsmall
  have := Set.ncard_mono hh;have := h.pure_three
  obtain ⟨i,hi,hg⟩ := h.pure_hits (by omega)
  exact ((Set.eq_of_subset_of_ncard_le hh (by omega)).ge hi).2.2 (h.sub_g hg)

end FyAxes

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem cost_eq :
    finrank F₃ (relations a c S T s) = readWidth a S g + 2 ∧
    finrank F₃ (relations a c S T s) ≤ 7 := by
  have hh := h.full_charge
  unfold focus at hh
  have he := h.d_bound
  rw [← h.private_eq,h.three] at he
  have := h.outer_width; have := dim_perp_hull b (s \ w)
  have := h.twelve;have := read_sum a S g;have := h.dim
  omega

theorem slack (hg : g ⊆ t) (ht : t ⊆ w) : width b t + 3 = t.ncard := by
  have := width_drop b hg;have := width_drop b ht
  have := h.q_width;have := h.long;have := h.twelve;omega

theorem widths (ht : t ⊆ w) :
    width b t + 3 = t.ncard + readWidth a J (g \ t) := by
  let f := s \ u
  let E := t ∪ f
  have hd : w = g ∪ f := h.decompose
  have he : E ⊆ w := Set.union_subset ht (Set.subset_union_right.trans hd.ge)
  have hw : w \ E = g \ t := by
    have := h.sub_g;unfold E f at *;grind
  have hv : width b E + t.ncard = width b t + E.ncard := by
    have hh := read_submod b ⊤ E (g ∪ t)
    simp only [read_top] at hh
    have hl := Set.ncard_union_add_ncard_inter E (g ∪ t)
    have hu : E ∪ (g ∪ t) = w := by unfold E;grind
    have hi : E ∩ (g ∪ t) = t := by have := h.sub_g;unfold E f;grind
    rw [hu,hi] at hh hl
    have := h.slack (t := g ∪ t) Set.subset_union_left
      (Set.union_subset (Set.subset_union_left.trans hd.ge) ht)
    have := width_drop b (show t ⊆ E from Set.subset_union_left)
    have := h.twelve;have := h.long;omega
  have hu : active a (omitOn a J (g \ t)) ⊆ E := by
    rintro i ⟨A,hA,hj⟩
    exact by_contra fun hn => hj (mem_perp_hull.mp hA.2 _
      (hw.le ⟨h.confined_w hA.1 hj,hn⟩))
  have hb := h.balance inf_le_left hu
  have hr := read_sum a J (g \ t)
  rw [h.three] at hr
  obtain ⟨Z,hz,hz'⟩ := h.covers
  have hl : w ∩ seen c Z ⊆ g \ t ∪ E := by
    intro i hi
    have hg : i ∈ g := (h.decompose.le hi.1).resolve_right (fun hs =>
      hi.2 (mem_perp'.mp hz _ (h.zone.silent (mem_hull c hs))))
    by_cases hit : i ∈ t
    · exact .inr (.inl hit)
    exact .inl ⟨hg,hit⟩
  have hm := h.formula.projected_relations (cols_sends h.block_J) h.exact.le hz
    (Set.sdiff_subset.trans hz') hl (hw.ge.trans Set.sdiff_subset)
  have hh := read_drop b ⊤ w E
  rw [read_top,read_top,top_inf_eq,hw,h.long.2] at hh
  have ha := Set.ncard_sdiff_add_ncard_of_subset he
  rw [hw,h.twelve] at ha
  omega

end FyTrip

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem size_options : wt a X = 5 ∨ wt a X = 7 ∨ 9 ≤ wt a X := by
  have := (h.min.any_five h.formula h.x0).1
  have := h.caps.dyad h.formula h.count h.rx;omega

theorem weight_miss :
    (1 ≤ readWidth a J (g \ seen a X) → wt a X ≤ 7) ∧
    (2 ≤ readWidth a J (g \ seen a X) → wt a X = 5) := by
  have hh := h.widths (h.confined_w h.hx)
  have he := h.formula.factor_rank X;rw [h.rx] at he
  have hc := h.caps.third h.formula.cycle.cycle h.count ((cPart_dim _).trans h.rx)
    (h.formula.gives (Set.Subset.refl (seen a X))).left_space
  have := h.size_options;unfold wt at *;omega

theorem pair_size : (seen a Y ∪ seen a Z).ncard + (fyPure a X Y Z).ncard = 12 := by
  rw [h.pure_eq,← h.rotate.pair_scope,add_comm]
  exact (Set.ncard_sdiff_add_ncard_of_subset
    ((active_mono a h.rotate.xy).trans h.exact.le)).trans h.twelve

theorem pair_nine (hn : (fyPure a X Y Z).ncard = 3) : wt a Y = 5 ∧ wt a Z = 5 := by
  have hd : (active a (triPencil Y Z)).ncard = 9 := by
    rw [h.rotate.pair_scope]
    have := h.pair_size;omega
  have hm := High.split_ranks
    (h.caps.no_pure h.formula h.rotate.apart.dim hd.le h.rotate.apart in_triPencil in_triPencil')
    in_triPencil in_triPencil' h.rotate.apart.dim h.rotate.apart h.ry h.rz
  have := (h.zone.rank_two (h.sub_J (add_mem h.hy h.hz)) hm.1).2.2
  have := (h.zone.rank_two (h.sub_J (sub_mem h.hy h.hz)) hm.2).2.2
  have := h.rotate.size_options;have := h.rotate.rotate.size_options
  have := four_weights a Y Z;have := h.pair_size;omega

theorem fives_pure (hx : wt a X = 5) (hy : wt a Y = 5) :
    2 ≤ (fyPure a Z X Y).ncard ∧ (seen a X ∩ seen a Y).ncard ≤ 1 := by
  have := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  have := h.rotate.rotate.pair_size;have := h.rotate.rotate.pure_three
  unfold wt at *;omega

theorem one_ratio (hw : W ∈ triPencil X Y) (hw0 : W ≠ 0)
    (ht : t ⊆ seen a X ∩ seen a Z) (hv : Disjoint t (seen a W)) : t.ncard ≤ 2 := by
  rcases t.eq_empty_or_nonempty with h₀|⟨i,hi⟩
  · rw [h₀];simp
  have ha : i ∈ active a (triPencil X Y) := seen_active a in_triPencil (ht hi).1
  have he : F₃ ∙ W = cut a (triPencil X Y) i := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr ⟨hw,not_not.mp (Set.disjoint_left.mp hv hi)⟩) ?_
    have hh := dim_cut a _ ha;rw [show finrank F₃ (triPencil X Y) = 2 from h.apart.dim] at hh
    rw [finrank_span_singleton hw0];unfold cut;omega
  refine (Set.ncard_mono ?_).trans
    (h.mixed_two h.rotate.rotate.separate.symm h.rotate.separate ha)
  intro j hj
  refine ⟨(ht hj).2,seen_active _ in_triPencil (ht hj).1,?_⟩
  rw [← he,active_line];exact Set.disjoint_left.mp hv hj

theorem mix_two : (fyMix a X Y Z).ncard ≤ 2 :=
  h.rotate.rotate.swap.one_ratio in_triPencil' h.rotate.rotate.x0
    (fun _ hi => hi.1) (Set.disjoint_left.mpr fun _ hi => hi.2)

theorem node_four : (fyNode a X Y Z).ncard ≤ 4 := by
  let G := fyNode a X Y Z
  have hh : G ⊆ (G \ seen a (X+Y)) ∪ (G \ seen a (X-Y)) := by
    intro j hj
    have hz : trace (a j * X) ≠ 0 := hj.1.1
    have ha : trace (a j * Y) ≠ 0 := hj.1.2
    have h₀ := (by decide : ∀ u v : F₃, u ≠ 0 → v ≠ 0 → u+v = 0 ∨ u-v = 0) _ _ hz ha
    rcases h₀ with he|he
    · exact .inl ⟨hj,fun hn => hn (by rw [Matrix.mul_add,trace_add,he])⟩
    exact .inr ⟨hj,fun hn => hn (by rw [Matrix.mul_sub,trace_sub,he])⟩
  have ht : G ⊆ seen a X ∩ seen a Z := fun _ hi => ⟨hi.1.1,hi.2⟩
  refine (Set.ncard_mono hh).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add (show _ ≤ 2 from ?_) (show _ ≤ 2 from ?_)))
  · exact h.one_ratio (add_mem in_triPencil in_triPencil') h.apart.add_nonzero
      (Set.sdiff_subset.trans ht) (Set.disjoint_left.mpr fun _ hi => hi.2)
  exact h.one_ratio (sub_mem in_triPencil in_triPencil') h.apart.sub_nonzero
    (Set.sdiff_subset.trans ht) (Set.disjoint_left.mpr fun _ hi => hi.2)

theorem miss_one (hx : wt a X ≠ 5) (ht : t ⊆ g \ seen a X) (hi : i ∈ t) :
    t ⊆ cell a J i := by
  have hs := ht.trans (Set.sdiff_subset.trans
    ((Set.subset_union_left.trans h.decompose.ge).trans h.exact.ge))
  have hr := read_mono a J ht
  have hd : readWidth a J t ≤ 1 := by have := h.weight_miss;omega
  intro j hj
  refine ⟨hs hj,?_⟩
  rintro ⟨A,hA,hj'⟩
  exact all_if_one hs hd hj hA.1 hj' hi hA.2

theorem miss_size (hx : wt a X ≠ 5) : (fyMix a Y Z X).ncard ≤ 1 := by
  rcases (fyMix a Y Z X).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he];simp
  exact (Set.ncard_mono (h.miss_one hx (fun _ h' => ⟨h.rotate.mixed_sub h'.1,h'.2⟩) hi)).trans
    (h.rotate.mixed_cell hi.1.1 hi.1.2)

theorem missed : wt a X + (fyPure a Y Z X).ncard + (fyPure a Z X Y).ncard +
    (fyMix a Y Z X).ncard = 12 := by
  have hc := h.cover
  have he : w = seen a X ∪ fyPure a Y Z X ∪ fyPure a Z X Y ∪ fyMix a Y Z X := by
    unfold fyPure fyMix;grind
  have hh := h.twelve
  rw [he,Set.ncard_union_eq,Set.ncard_union_eq,Set.ncard_union_eq] at hh
  · exact hh
  all_goals exact Set.disjoint_left.mpr (by simp only [fyPure,fyMix];grind)

theorem silent_count : (seen a X ∩ (s \ u)).ncard + (seen a Y ∩ (s \ u)).ncard +
    (seen a Z ∩ (s \ u)).ncard = (s \ u).ncard := by
  let f := s \ u
  have hc := h.cover;have hd := h.decompose
  have hsub : f ⊆ seen a X ∪ seen a Y ∪ seen a Z := Set.subset_union_right.trans (hd.ge.trans hc.ge)
  have he : (seen a X ∩ f) ∪ (seen a Y ∩ f) ∪ (seen a Z ∩ f) = f := by grind
  have hf : Disjoint g f := Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.sub_g hi)
  have hxy := h.mixed_sub;have hyz := h.rotate.mixed_sub;have hzx := h.rotate.rotate.mixed_sub
  have hd := Set.disjoint_left.mp hf
  have hl := congrArg Set.ncard he
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr (by grind)),
    Set.ncard_union_eq (Set.disjoint_left.mpr (by grind))] at hl
  exact hl

theorem no_pure (hn : ¬ (fyPure a X Y Z ∩ g).Nonempty) :
    (fyPure a X Y Z).ncard ≤ (seen a X ∩ (s \ u)).ncard :=
  Set.ncard_mono fun i hi => ⟨hi.1,(h.decompose.le (h.pure_sub hi)).resolve_left
    (fun hg => hn ⟨i,hi,hg⟩)⟩

theorem hits_seven (hi : (g \ seen a X).Nonempty) : wt a X ≤ 7 := by
  refine h.weight_miss.1 (Nat.pos_of_ne_zero fun hn => ?_)
  obtain ⟨i,hi⟩ := hi
  exact (read_zero _ _ _).mp hn hi (h.exact.ge (h.decompose.ge (.inl hi.1)))

theorem pure_gives (hi : (fyPure a Y Z X ∩ g).Nonempty) : wt a X = 5 := by
  by_contra hn
  obtain ⟨i,hi,hg⟩ := hi
  have hh : i ∈ g \ seen a X := ⟨hg,fun hx => hi.2 (.inr hx)⟩
  have hs := h.hits_seven ⟨_,hh⟩
  have hz : ∀ j ∈ g \ seen a X, j ∉ seen a Z :=
    fun j hj hj' => hi.2 (.inl (all_if_one
      (show g \ seen a X ⊆ active a J from Set.sdiff_subset.trans
        ((Set.subset_union_left.trans h.decompose.ge).trans h.exact.ge))
      (by have := h.weight_miss;omega) hj h.hz hj' hh))
  have he : fyMix a Y Z X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj =>
    hz _ ⟨h.rotate.mixed_sub hj.1,hj.2⟩ hj.1.2
  have hl := h.rotate.rotate.no_pure (by
    rintro ⟨j,hj,hj'⟩
    exact hz _ ⟨hj',fun hu => hj.2 (.inl hu)⟩ hj.1)
  have hh := h.missed;rw [he,Set.ncard_empty] at hh
  have := h.rotate.rotate.silent_two;have := h.rotate.pure_three
  exact hn (h.rotate.pair_nine (by omega)).2

theorem all_sparse (hy : ¬ (fyPure a Y Z X ∩ g).Nonempty)
    (hz : ¬ (fyPure a Z X Y ∩ g).Nonempty) : wt a X ≠ 5 := by
  have := h.rotate.no_pure hy;have := h.rotate.rotate.no_pure hz
  have := h.rotate.silent_two;have := h.rotate.rotate.silent_two
  have := h.missed;have := h.rotate.mix_two;omega

theorem node_bound (hx : ¬ (fyPure a X Y Z ∩ g).Nonempty)
    (hy : ¬ (fyPure a Y Z X ∩ g).Nonempty)
    (hz : ¬ (fyPure a Z X Y ∩ g).Nonempty) :
    g.ncard ≤ (fyMix a Y Z X).ncard + (fyMix a Z X Y).ncard + (fyMix a X Y Z).ncard + 4 := by
  have hh : g ⊆ fyMix a Y Z X ∪ fyMix a Z X Y ∪ fyMix a X Y Z ∪ fyNode a X Y Z := by
    intro i hi
    have := h.cover.ge (h.decompose.ge (.inl hi))
    have hx' : i ∉ fyPure a X Y Z := fun he => hx ⟨i,he,hi⟩
    have hy' : i ∉ fyPure a Y Z X := fun he => hy ⟨i,he,hi⟩
    have hz' : i ∉ fyPure a Z X Y := fun he => hz ⟨i,he,hi⟩
    unfold fyPure at hx' hy' hz';unfold fyMix fyNode;grind
  exact (Set.ncard_mono hh).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) h.node_four))

theorem silent_cap : (s \ u).ncard ≤ 5 := by
  have := h.zone.silent_cost;have := h.zone.product;omega

theorem sure_hit : (fyPure a X Y Z ∩ g).Nonempty ∨ (fyPure a Y Z X ∩ g).Nonempty ∨
    (fyPure a Z X Y ∩ g).Nonempty := by
  by_contra hh;rw [not_or,not_or] at hh
  obtain ⟨hx,hy,hz⟩ := hh
  have h₁ := h.miss_size (h.all_sparse hy hz)
  have h₂ := h.rotate.miss_size (h.rotate.all_sparse hz hx)
  have h₃ := h.rotate.rotate.miss_size (h.rotate.rotate.all_sparse hx hy)
  have h₄ := h.node_bound hx hy hz
  have := h.length;have := h.twelve;have := h.silent_cap
  have hl (A B C : M F₃) (hp : FyAxes a b c s P S T u g w J A B C)
      (hm : 1 ≤ (fyMix a B C A).ncard) : wt a A ≤ 7 := by
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := fyMix a B C A)).mp hm
    exact hp.hits_seven ⟨i,hp.rotate.mixed_sub hi.1,hi.2⟩
  have hw := hl _ _ _ h (by omega)
  have hw' := hl _ _ _ h.rotate (by omega)
  have hw'' := hl _ _ _ h.rotate.rotate (by omega)
  have := h.missed;have := h.rotate.missed;have := h.rotate.rotate.missed
  have := h.no_pure hx;have := h.rotate.no_pure hy;have := h.rotate.rotate.no_pure hz
  have := h.silent_count;omega

theorem others_five (hh : (fyPure a X Y Z ∩ g).Nonempty) : wt a Y = 5 ∧ wt a Z = 5 := by
  have hh' : (fyPure a X Z Y ∩ g).Nonempty := by
    rw [fyPure,Set.union_comm];exact hh
  exact ⟨h.swap.pure_gives hh',h.rotate.rotate.pure_gives hh⟩

theorem if_long (hn : wt a X ≠ 5) : 4 ≤ (s \ u).ncard := by
  have hy : ¬ (fyPure a Y Z X ∩ g).Nonempty := fun hh => hn (h.rotate.others_five hh).2
  have hz : ¬ (fyPure a Z X Y ∩ g).Nonempty := fun hh => hn (h.rotate.rotate.others_five hh).1
  have hh := h.others_five ((h.sure_hit.resolve_right (not_or.mpr ⟨hy,hz⟩)))
  have hm := h.missed
  have hv := h.miss_size hn
  have := h.rotate.no_pure hy;have := h.rotate.rotate.no_pure hz
  have := h.silent_count
  by_cases hi : (g \ seen a X).Nonempty
  · have := h.hits_seven hi;omega
  have he : fyMix a Y Z X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hj =>
    hi ⟨i,h.rotate.mixed_sub hj.1,hj.2⟩
  have := h.rotate.missed;have := h.rotate.rotate.missed
  have := h.rotate.mix_two;have := h.rotate.rotate.mix_two;have := h.mix_two
  have := h.pure_three
  omega

end FyAxes

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem out_sub : s \ w ⊆ u := by
  obtain ⟨_,_,_,_,hh⟩ := h.outer
  exact hh.le.trans Set.sdiff_subset

theorem outer_disjoint : Disjoint g (s \ w) :=
  Set.disjoint_left.mpr fun _ hg hr => hr.2 (h.decompose.ge (.inl hg))

theorem outer_lane (hi : i ∈ s \ w) :
    ∃ d v, FiveSlice a b c s P S T u d v ∧ i ∈ d ∧ d ⊆ s \ w ∧ d ≠ g := by
  obtain ⟨d,v,hl,hv⟩ := h.zone.same_q (Set.singleton_subset_iff.mpr (h.out_sub hi))
    ((read_le _ _ _).trans (Set.ncard_singleton _).le)
  have he := hv (Set.mem_singleton i)
  have hn : d ≠ g := fun hh => hi.2 (h.decompose.ge (.inl (hh.le he)))
  refine ⟨d,v,hl,he,fun j hj => ⟨h.sub (hl.sub_g hj),?_⟩,hn⟩
  intro hj'
  exact (h.decompose.le hj').elim
    (fun hh => Set.disjoint_left.mp (h.disjoint hl hn) hh hj) (fun hh => hh.2 (hl.sub_g hj))

theorem low_other (hk : finrank F₃ (relations a c S T s) = 5)
    (hl : FiveSlice a b c s P S T u d v) (hi : i ∈ d) (hd : d ⊆ s \ w) :
    finrank F₃ (omitOn a S (s \ v)) = 2 ∧ 4 ≤ d.ncard := by
  have he := h.joins hk.le hl.sub_g (h.outer_disjoint.symm.mono_left hd)
  have hm := read_mono a S (Set.union_subset hl.sub_g h.sub_g)
  have hh := hl.private_high hk.le
  have hp := (h.zone.limits (hl.sub_g.trans h.sub)).1 ((Set.ncard_pos (s := d)).mpr ⟨i,hi⟩)
  have := h.zone.high;have := h.cost_eq
  have := h.zone.silent_cost
  have := hl.sizes;have := hl.length
  omega

theorem low_lane (hk : finrank F₃ (relations a c S T s) = 5) :
    FiveSlice a b c s P S T u (s \ w) ((s \ w) ∪ (s \ u)) ∧
    finrank F₃ (omitOn a S g) = 2 ∧ 4 ≤ (s \ u).ncard := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ w).ncard ≠ 0 by rw [h.outer_size];decide)
  obtain ⟨d,v,hl,hid,hd,_⟩ := h.outer_lane hi
  obtain ⟨hp,hn⟩ := h.low_other hk hl hid hd
  have hd' : d = s \ w := by
    refine Set.Subset.antisymm hd fun j hj => ?_
    obtain ⟨d',v',hl',hjd,hd₀,_⟩ := h.outer_lane hj
    by_contra he
    have hh := hl.disjoint hl' (fun h' => he (h'.le hjd))
    have hu := Set.ncard_mono (Set.union_subset hd hd₀)
    rw [Set.ncard_union_eq hh,h.outer_size] at hu
    have := (h.low_other hk hl' hjd hd₀).2;omega
  subst d
  have hv : s \ v = g := by
    have hw := h.decompose;have hs := h.sub;have hg := h.sub_g
    rw [hl.decompose];grind
  have := hl.length;have := h.outer_size;have := hl.sizes
  rw [← hl.decompose,← hv]
  exact ⟨hl,hp,by omega⟩

end FyTrip

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem forbid_low (hl : FiveSlice a b c s P S T u (s \ w) v)
    (hp : finrank F₃ (omitOn a S (s \ v)) = 2) (hn : v.ncard = 9)
    (hx : wt a X = 5) : (seen a X ∩ (s \ u)).ncard = 0 := by
  obtain ⟨A,B,h9⟩ := hl.pair hp hn
  by_contra he
  obtain ⟨i,hi,hf⟩ := Set.nonempty_of_ncard_ne_zero he
  obtain ⟨W,hw,hr,h5,he'⟩ := h9.same_axis hf
  have hc := h.zone.line_of_label (h.sub_J h.hx) h.rx hx hi hf
  have ha : Apart F₃ X W := by
    refine ⟨h.x0,fun h' => ?_⟩
    obtain ⟨j,hj,hj'⟩ := hl.hits hw (fun hn => by rw [hn,rank_zero] at hr;omega)
    exact hj'.2 (h.confined_w h.hx ((active_line a X).le (seen_active a h' hj)))
  exact h.caps.no_match h.formula h.count h.rx hr hx h5 ha (hc.symm.trans he')

theorem low_zeros (hk : finrank F₃ (relations a c S T s) = 5) :
    (s \ u).ncard = 5 := by
  obtain ⟨hl,hp,hz⟩ := h.low_lane hk
  by_contra hn
  have he : (s \ u).ncard = 4 := by have := h.silent_cap;omega
  have hv : ((s \ w) ∪ (s \ u)).ncard = 9 := by
    have := hl.length;rw [h.outer_size,he] at this;exact this
  have hp' : finrank F₃ (omitOn a S (s \ (s \ w ∪ s \ u))) = 2 := by
    have hg := h.sub_g;have hs := h.sub;have hw := h.decompose
    rw [show s \ (s \ w ∪ s \ u) = g by grind,hp]
  have hx := h.forbid_low hl hp' hv
  have hy := h.rotate.forbid_low hl hp' hv
  have hz' := h.rotate.rotate.forbid_low hl hp' hv
  have := h.silent_two;have := h.rotate.silent_two;have := h.rotate.rotate.silent_two
  have := h.silent_count
  rcases h.sure_hit with hh|hh|hh
  · have := h.others_five hh;omega
  · have := h.rotate.others_five hh;omega
  have := h.rotate.rotate.others_five hh;omega

end FyAxes

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem out_word : ∃ Z ∈ T, s ∩ seen c Z = s \ w := by
  obtain ⟨Z,hz,_,he,_⟩ := h.outer
  rw [mask_seen] at he
  exact ⟨Z,hz,he⟩

theorem split_outer (ht : t ⊆ s \ w) :
    width b t + 2 = t.ncard + readWidth a S ((s \ w) \ t) := by
  obtain ⟨Z,hz,he⟩ := h.out_word
  let R := s \ w
  have hh := h.formula.projected_relations (cols_sends h.block)
    (h.shape_full h.shape).le (h.pencil hz) (show R \ t ⊆ seen c Z from
      Set.sdiff_subset.trans (he.ge.trans Set.inter_subset_right))
      (show s ∩ seen c Z ⊆ (R \ t) ∪ t from he.le.trans (Set.sdiff_union_of_subset ht).ge)
      (Set.sdiff_subset.trans Set.sdiff_subset)
  have hd := read_drop b ⊤ R t
  rw [read_top,top_inf_eq,read_top,h.outer_width] at hd
  let U := S ⊓ perp (hull a (R \ t))
  have hs : active a U ⊆ s \ (R \ t) := by
    rintro i ⟨A,hA,hj⟩
    exact ⟨(h.shape_full h.shape).le ⟨A,hA.1,hj⟩,fun hi => hj (mem_perp_hull.mp hA.2 _ hi)⟩
  have hm := h.formula.projected_relations (cols_sends (show U ≤ byCols P from
      inf_le_left.trans h.block)) hs (h.pencil hz) (ht.trans (he.ge.trans Set.inter_subset_right))
      (show s \ (R \ t) ∩ seen c Z ⊆ t ∪ ∅ from fun i hi => Or.inl (by_contra fun hn =>
        hi.1.2 ⟨he.le ⟨hi.1.1,hi.2⟩,hn⟩))
      (fun i hi => ⟨(ht hi).1,fun hn => hn.2 hi⟩)
  have hb : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [hb,read_top] at hm
  have hr := read_drop a S R (R \ t)
  rw [Set.sdiff_sdiff_cancel_left ht,h.outer_rank] at hr
  have hn := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [h.outer_size] at hn
  unfold U R at *;omega

theorem on_outside (ht : t ⊆ s \ w) (hh : width b t < t.ncard) :
    readWidth a S ((s \ w) \ t) ≤ 1 := by have := h.split_outer ht;omega

end FyTrip

end

structure FySix (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (X Y Z W : M F₃) : Prop
    extends FyAxes a b c s P S T u g w J X Y Z where
  cost : finrank F₃ (relations a c S T s) = 6
  elem : W ∈ omitOn a S g
  live : W ≠ 0

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FySix

variable (h : FySix a b c s P S T u g w J X Y Z W)
include h

theorem rank_g : readWidth a S g = 4 := by have := h.cost_eq;have := h.cost;omega

theorem on_u : u ∩ seen a W ⊆ s \ w := by
  intro i hi
  refine ⟨h.sub hi.1,fun hw => ?_⟩
  exact hi.2 (mem_perp_hull.mp h.elem.2 _ ((h.decompose.le hw).resolve_right (fun hs => hs.2 hi.1)))

theorem no_one (hl : FiveSlice a b c s P S T u d v)
    (hd : u ∩ seen a W ⊆ d) : False := by
  have he : W ∈ omitOn a S (s \ v) := by
    refine ⟨h.elem.1,mem_perp_hull.mpr fun i hi => by_contra fun hn => hi.2 (hl.decompose.ge ?_)⟩
    exact or_iff_not_imp_right.mpr fun hs => hd ⟨by_contra (fun he => hs ⟨hi.1,he⟩),hn⟩
  have hh : d ≠ g := by
    obtain ⟨i,hi,hu⟩ := h.zone.hits_u h.elem.1 h.live
    exact fun hn => hi (mem_perp_hull.mp h.elem.2 _ (hn.le (hd ⟨hu,hi⟩)))
  have ht : d ⊆ s \ w := by
    intro i hi
    refine ⟨h.sub (hl.sub_g hi),fun hw => ?_⟩
    exact Set.disjoint_left.mp (h.disjoint hl hh)
      ((h.decompose.le hw).resolve_right (fun hs => hs.2 (hl.sub_g hi))) hi
  have hp : finrank F₃ (omitOn a S (s \ v)) = 1 := by
    have hu : g ⊆ s \ v := by
      intro i hi
      refine ⟨h.sub (h.sub_g hi),fun hv => ?_⟩
      exact Set.disjoint_left.mp (h.disjoint hl hh) hi
        ((hl.decompose.le hv).resolve_right (fun hs => hs.2 (h.sub_g hi)))
    have := read_mono a S hu;have := h.rank_g;have := hl.private_sum
    have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr he)
    rw [finrank_span_singleton h.live] at hh
    omega
  have he := (hl.singleton_six hp h.cost).2.1
  have hv : s \ v = g := by
    have hs := h.sub;have hg := h.sub_g;have hw := h.decompose
    rw [hl.decompose,Set.eq_of_subset_of_ncard_le ht (h.outer_size.le.trans he)];grind
  obtain ⟨U,hu,_,he,_⟩ := hl.outer
  rw [mask_seen,hv] at he
  have := hl.on_word (hl.pencil hu) he
  have := h.q_width;have := h.rank_g;omega

theorem projected : 2 ≤ readWidth c T (u ∩ seen a W) := by
  by_contra! hsmall
  obtain ⟨d,v,hl,hd⟩ := h.zone.same_q Set.inter_subset_left (by omega : readWidth c T (u ∩ seen a W) ≤ 1)
  exact h.no_one hl hd

theorem one_group (hl : FiveSlice a b c s P S T u d v) :
    readWidth a S ((s \ w) \ ((u ∩ seen a W) \ d)) ≤ 1 := by
  obtain ⟨A,hA,hA',he,hf⟩ := hl.outer
  rw [mask_seen] at he
  have hh : seen c A ∩ seen a W = (u ∩ seen a W) \ d := by
    have hw := (seen_active a h.elem.1).trans (h.shape_full h.shape).le
    rw [hf] at he
    exact Set.Subset.antisymm (fun i hi =>
      ⟨⟨(he.le ⟨hw hi.2,hi.1⟩).1,hi.2⟩,(he.le ⟨hw hi.2,hi.1⟩).2⟩)
        (fun i hi => ⟨(he.ge ⟨hi.1.1,hi.2⟩).2,hi.1.2⟩)
  have hn : ((u ∩ seen a W) \ d).Nonempty := by
    by_contra hbad
    exact h.no_one hl fun i hi => by_contra fun hj => hbad ⟨i,hi,hj⟩
  obtain ⟨i,hi⟩ := hn
  exact h.on_outside (Set.sdiff_subset.trans h.on_u) (h.formula.cycle.cycle.inter_relation hh.le
    (hh.ge hi) (perp_cols_mul (h.pencil hA) (h.block h.elem.1)))

end FySix

end

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FySix

variable (h : FySix a b c s P S T u g w J X Y Z W)
include h

theorem all_outer : s \ w ⊆ seen a W := by
  intro i hi
  by_contra hn
  have hh : cut a S i ≤ omitOn a S (s \ w) := by
    refine fun A hA => ⟨hA.1,mem_perp_hull.mpr fun j hj => by_contra fun hj' => ?_⟩
    obtain ⟨d,v,hl,hjd,_,_⟩ := h.outer_lane hj
    have hu := h.one_group hl
    have hs : (s \ w) \ ((u ∩ seen a W) \ d) ⊆ active a S :=
      Set.sdiff_subset.trans (Set.sdiff_subset.trans (h.shape_full h.shape).ge)
    exact all_if_one hs hu ⟨hj,fun hx => hx.2 hjd⟩ hA.1 hj'
      ⟨hi,fun hh => hn hh.1.2⟩ hA.2
  have := finrank_mono hh;have := dim_cut a S ((h.shape_full h.shape).ge hi.1)
  have := h.private_sum;have := h.outer_rank;have := h.dim
  unfold cut at *;omega

theorem group_size (hl : FiveSlice a b c s P S T u d v) (hd : Disjoint g d) :
    d ⊆ s \ w ∧ readWidth a S d ≤ 1 ∧ d.ncard ≤ 2 := by
  have ht : d ⊆ s \ w := fun i hi => ⟨h.sub (hl.sub_g hi),fun hw =>
    Set.disjoint_left.mp hd ((h.decompose.le hw).resolve_right (fun hs => hs.2 (hl.sub_g hi))) hi⟩
  have hm := h.one_group hl
  have hh := (read_mono a S (show d ⊆ (s \ w) \ ((u ∩ seen a W) \ d) from
    fun _ hi => ⟨ht hi,fun hn => hn.2 hi⟩)).trans hm
  exact ⟨ht,hh,by have := h.zone.limits (ht.trans Set.sdiff_subset);omega⟩

theorem groups :
    ∃ d v f t, FiveSlice a b c s P S T u d v ∧ FiveSlice a b c s P S T u f t ∧
      Disjoint g d ∧ Disjoint g f ∧ Disjoint d f ∧ d.ncard = 2 ∧ f.ncard = 2 := by
  obtain ⟨d,e,f,hq,hd,he,hf⟩ := h.toFiveSlice.others
  have := h.group_size hd hq.st;have := h.group_size he hq.sv;have := h.group_size hf hq.sw
  have := hq.size;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.length;have := h.twelve;have := h.size
  by_cases hn : d.ncard = 2
  · by_cases hm : e.ncard = 2
    · exact ⟨_,_,_,_,hd,he,hq.st,hq.sv,hq.tv,hn,hm⟩
    exact ⟨_,_,_,_,hd,hf,hq.st,hq.sw,hq.tw,hn,by omega⟩
  exact ⟨_,_,_,_,he,hf,hq.sv,hq.sw,hq.vw,by omega,by omega⟩

end FySix

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem ruling_z (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (hh : U ≤ byRows L) (hl : finrank F₃ L = 1) : Z ∈ U := by
  by_contra hn
  have he := finrank_mono (right_min.mpr hh)
  have hf : rightDirs U ≠ ⊤ := by
    intro ht
    rw [ht,finrank_top,dimV,hl] at he;omega
  have hxy := Submodule.eq_of_le_of_finrank_eq
    (h.split_z h.rotate.rotate.separate.symm h.rotate.separate hu hd hf hn)
    (hd.trans h.apart.dim.symm)
  rw [hxy] at hh
  have hr := finrank_mono (sup_le (rPart_le.mpr (hh in_triPencil))
    (rPart_le.mpr (hh in_triPencil')))
  rw [h.pair_long,hl] at hr;omega

theorem no_ruling (hu : U ≤ J) (hd : finrank F₃ U = 2)
    (hh : U ≤ byRows L) (hl : finrank F₃ L = 1) : False := by
  have hj : J ≤ U := by
    rw [← h.basis]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.rotate.ruling_z hu hd hh hl))
      ((span_singleton_le_iff_mem _ _).mpr (h.rotate.rotate.ruling_z hu hd hh hl)))
      ((span_singleton_le_iff_mem _ _).mpr (h.ruling_z hu hd hh hl))
  have := finrank_mono hj;have := h.three;omega

end FyAxes

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FySix

variable (h : FySix a b c s P S T u g w J X Y Z W)
include h

theorem silent_three : (s \ u).ncard ≤ 3 := by
  by_contra! hsmall
  obtain ⟨L,hv⟩ := h.zone.at_four h.cost.ge hsmall
  obtain ⟨d,v,f,t,hd,hf,hgd,hgf,hdf,hd₂,hf₂⟩ := h.groups
  obtain ⟨hd',hr,_⟩ := h.group_size hd hgd
  obtain ⟨hf',hr',_⟩ := h.group_size hf hgf
  have hh : readWidth a S (d ∪ f) = 2 := by
    have hu := Set.ncard_union_eq hdf
    have := h.zone.limits ((Set.union_subset hd' hf').trans Set.sdiff_subset)
    have := read_mono a S (Set.union_subset hd' hf');have := h.outer_rank;omega
  have hm : omitOn a S (s \ w) = omitOn a S (d ∪ f) :=
    Submodule.eq_of_le_of_finrank_eq (inf_le_inf_left _ (perp_anti (hull_mono _
      (Set.union_subset hd' hf')))) (by
        have := read_sum a S (d ∪ f);have := h.private_sum;have := h.outer_rank;have := h.dim
        unfold omitOn at *;omega)
  apply h.no_ruling _ hv.planeJ hv.ruling hv.line
  rw [h.private_eq,hm]
  refine fun A hA => ⟨hv.small hA,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
  rcases hi with hi|hi
  · have := hv.one hd (.refl _) ⟨i,hi,_,hA,hn⟩ hr;omega
  have := hv.one hf (.refl _) ⟨i,hi,_,hA,hn⟩ hr';omega

end FySix

end

namespace FySix

variable (h : FySix a b c s P S T u g w J X Y Z W)
include h

theorem observed :
    seen a W ⊆ s ∧ seen a W ⊆ (s \ w) ∪ (s \ u) ∧ wt a W ≤ 8 := by
  have hh := (seen_active a h.elem.1).trans (h.shape_full h.shape).le
  have hu : seen a W ⊆ (s \ w) ∪ (s \ u) := fun i hi =>
    or_iff_not_imp_right.mpr fun hn => h.on_u ⟨by_contra (fun he => hn ⟨hh hi,he⟩),hi⟩
  exact ⟨hh,hu,(Set.ncard_mono hu).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add h.outer_size.le h.silent_three))⟩

theorem price_w (hu : U ≤ byCols P) (hv : U ≤ hull c (seen a W)) :
    finrank F₃ U + 2 ≤ width c (seen a W) := by
  have he := read_sum c (perp U) (seen a W)
  rw [inf_eq_right.mpr (perp_anti hv)] at he
  have := read_mono c T (Set.inter_subset_right : u ∩ seen a W ⊆ seen a W)
  have := read_subspace c (seen a W) (h.pencil.trans (perp_anti hu))
  have := h.projected;have := perp_dim U;have := dim_perp_hull c (seen a W)
  omega

theorem rank_w : W.rank = 1 := by
  have hd := h.block h.elem.1
  by_contra hn
  have hr : W.rank = 2 := by
    have := rank_nonzero h.live;have := rank_le_cols hd;have := h.plane;omega
  obtain ⟨hp,_,hw⟩ := h.zone.rank_two h.elem.1 hr
  have hh := h.price_w le_rfl hp;rw [cols_dim,h.plane] at hh
  have he := h.formula.factor_rank W
  have hb : finrank F₃ (rPart W) = 2 := (rPart_dim _).trans hr
  have hu := (h.formula.gives (Set.Subset.refl (seen a W))).right_space
  have hf := h.observed.2.2
  have hv : hull b (seen a W) ≤ byRows (rPart W) :=
    (Submodule.eq_of_le_of_finrank_le hu (by rw [rows_dim,hb,← width];omega)).ge
  have := h.caps.six_rows h.min h.formula.cycle h.count hb hv
  unfold wt at *;omega

theorem weight_w : wt a W = 7 ∧ width c (seen a W) = 5 := by
  have hh := h.price_w (cols_sub (cPart_le.mpr (h.block h.elem.1)))
    (h.formula.gives (Set.Subset.refl (seen a W))).left_space
  rw [cols_dim,cPart_dim,h.rank_w] at hh
  have hw : wt a W ≠ 5 := fun hn => by
    have := h.formula.five_width h.count h.rank_w hn;omega
  have := (h.min.any_five h.formula h.live).1
  have := h.caps.dyad h.formula h.count h.rank_w
  have := h.observed.2.2
  have hb := (h.caps.exterior_side h.min h.formula h.count h.rank_w).2.1 (by omega)
  have hr := h.formula.factor_rank W;rw [h.rank_w] at hr;omega

theorem true_w : hull c (seen a W) ⊓ byCols P = byCols (cPart W) := by
  have he := h.price_w (inf_le_right (a := hull c (seen a W))) inf_le_left
  refine (Submodule.eq_of_le_of_finrank_le
    (le_inf (h.formula.gives (Set.Subset.refl _)).left_space
      (cols_sub (cPart_le.mpr (h.block h.elem.1)))) ?_).symm
  rw [cols_dim,cPart_dim,h.rank_w];have := h.weight_w;omega

theorem split_s (hd : d ⊆ s \ w) (hm : readWidth a S d ≤ 1) (hn : d.ncard = 2) :
    S = omitOn a S d ⊔ F₃ ∙ W := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  have he : W ∉ omitOn a S d := fun hw => h.all_outer (hd hi) (mem_perp_hull.mp hw.2 _ hi)
  refine (Submodule.eq_of_le_of_finrank_le
    (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr h.elem.1)) ?_).symm
  rw [dim_extend he]
  have := read_sum a S d;unfold omitOn;omega

theorem small_word (hl : FiveSlice a b c s P S T u d v)
    (hd : Disjoint g d) (hn : d.ncard = 2) :
    ∃ B ∈ focus b s (d ∪ (seen a W ∩ (s \ u))), B ≠ 0 := by
  have hh := hl.full_charge
  have hc := h.cost
  have he := (h.group_size hl hd).2.1
  let E := seen a W ∩ (s \ u)
  have hu : d ∪ E ⊆ v :=
    (Set.union_subset_union (.refl _) (Set.inter_subset_right : E ⊆ s \ u)).trans hl.decompose.ge
  have hr := fy_focus_read (b := b) (s := s) hu
  have := read_le b (focus b s v) (v \ (d ∪ E))
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have ht : 2 ≤ E.ncard := by
    have hh : seen a W ⊆ (s \ w) ∪ E := fun i hi => (h.observed.2.1 hi).elim
      Or.inl (fun hs => Or.inr ⟨hi,hs⟩)
    have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
    have := h.outer_size;have := h.weight_w.1;unfold wt at *;omega
  have he' : (d ∪ E).ncard = d.ncard + E.ncard :=
    Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hi hj => hj.2.2 (hl.sub_g hi))
  exact nonzero_of_dim (A := focus b s (d ∪ E)) (by omega)

theorem impossible : False := by
  obtain ⟨d,v,_,_,hl,_,hd,_,_,hn,_⟩ := h.groups
  obtain ⟨B,hB,hB0⟩ := h.small_word hl hd hn
  obtain ⟨ht,hm,_⟩ := h.group_size hl hd
  have hh := h.split_s ht hm hn
  have hu : P ≤ cPart W := by
    refine output_span h.shape hB0 fun A hA => ?_
    obtain ⟨C,hC,D,hD,rfl⟩ := mem_sup.mp (hh.le hA)
    rw [Matrix.add_mul]
    refine add_mem (h.true_w.le ⟨Panel.supported_output h.formula ?_,
      cols_sends h.block hC.1 B⟩) (cols_sends (show F₃ ∙ W ≤ byCols (cPart W) from
        (span_singleton_le_iff_mem _ _).mpr (columns _)) hD B)
    intro i hi
    have hs := (h.shape_full h.shape).le (seen_active a hC.1 hi.1)
    have hv := (focus_scope _ _ _ (seen_active b hB hi.2)).resolve_left (fun hn => hn hs)
    exact (hv.resolve_left (fun he => hi.1 (mem_perp_hull.mp hC.2 _ he))).1
  have he := finrank_mono hu;rw [h.plane,cPart_dim,h.rank_w] at he;omega

end FySix

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem not_six : finrank F₃ (relations a c S T s) ≠ 6 := by
  intro hk
  have := h.cost_eq;have := read_sum a S g;have := h.dim
  obtain ⟨W,hw,hw0⟩ := nonzero_of_dim (A := omitOn a S g) (by unfold omitOn;omega)
  exact FySix.impossible ⟨h,hk,hw,hw0⟩

end FyAxes

end

end Lemmata.MatmulRank23.Ternary
