module

public import Lemmata.MatmulRank23.Ternary.PencilTen1

/-!
# Ten positions for a ruling pencil (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

namespace Oc.Small

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (hc : Small I) (hn : Fintype.card I ≤ 22)
include hc hn

theorem physical_ray (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a t ≤ byRows P) (hs : t.ncard = 8) :
    Ray a b c tᶜ (normal P) := by
  have he : active a (byCols (normal P)) = tᶜ := by
    have hu : hull a (active a (byCols (normal P)))ᶜ ≤ byRows P := by
      conv_rhs => rw [← normal_normal P,← perp_cols]
      exact hull_le.mpr fun _ hi => inactive.mp hi
    have hv := hc.physical hn hf hp hu
    have hi : t ⊆ (active a (byCols (normal P)))ᶜ := by
      intro i hi
      apply inactive.mpr;rw [perp_cols,normal_normal]
      exact ht (mem_hull a hi)
    have hh := Set.eq_of_subset_of_ncard_le hi (hv.trans hs.ge)
    rw [hh,compl_compl]
  have hw : tᶜ.ncard = 14 := by
    have := ncard_parts t;have := Near.twenty_two hf;omega
  have hl := hc.least hn hf (normal_line hp) he hw
  refine ⟨⟨hf,normal_line hp,he⟩,hc.toCqMiddle,hn,hw,fun i hi => ?_,fun i _ j hj k hk hjk =>
    (hl.apart hf (he.ge ((cell_sub_active.trans he.le) hj))
      ((cell_eq hj).le hk) hjk).symm⟩
  have hd : finrank F₃ (cut a (byCols (normal P)) i) = 2 := by
    have := dim_cut a (byCols (normal P)) (he.ge hi)
    rw [cols_dim,normal_line hp] at this;unfold cut;omega
  have hv : active a (cut a (byCols (normal P)) i) = tᶜ \ group a (normal P) i := by
    rw [← he,group,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)]
  have := hc.pencil_cols hn hf (normal_line hp) cut_le hd.ge hv.le
  have := Set.ncard_sdiff_add_ncard_of_subset (show group a (normal P) i ⊆ tᶜ from
    cell_sub_active.trans he.le)
  omega

theorem short_split (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (hl : S ≤ byRows P) (hd : finrank F₃ S = 2)
    (ha : active c S ⊆ t) (ht : t.ncard = 8) :
    ∃ X Y : M F₃, X.rank = 1 ∧ Y.rank = 1 ∧ (X + Y).rank = 2 ∧ S = F₃ ∙ X ⊔ F₃ ∙ Y := by
  have hh := hf.cycle.cycle.computes ha
  have hu : finrank F₃ (leftDirs S) ≤ 2 := by
    have := hh.left_dim;have := width_le b t;omega
  have hQ : leftDirs S ≤ leftDirs S := le_rfl
  have hq : finrank F₃ (leftDirs S) = 2 := by
    obtain ⟨X,hX,hX0⟩ := nonzero_of_dim (A := S) (by omega)
    by_contra he
    have hv := Nat.lt_of_le_of_ne hu he
    have hv' : finrank F₃ (leftDirs S) = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hv)
      ((rank_nonzero hX0).trans_le (rank_le_cols (left_min.mp hQ hX)))
    have := hc.pencil_cols hn hf.cycle.cycle hv'
      (left_min.mp hQ) hd.ge ha;omega
  have he := Cq.nonsecant11 (s := t) hc.toCpCaps hf.cycle.cycle hn hq hp (le_inf (left_min.mp hQ) hl) hd
  have hv : ¬ (∀ X ∈ S, X.rank = 1 → ∀ Y ∈ S, Y.rank = 1 → Y ∈ F₃ ∙ X) :=
    fun hu => by have := he hu ha;omega
  push Not at hv
  obtain ⟨X,hX,hx,Y,hY,hy,hxy⟩ := hv
  have hA : Apart F₃ X Y := ⟨fun he => by rw [he,rank_zero] at hx;omega,hxy⟩
  have he' : F₃ ∙ X ⊔ F₃ ∙ Y = S := Submodule.eq_of_le_of_finrank_eq
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hX) ((span_singleton_le_iff_mem _ _).mpr hY))
    (hA.dim.trans hd.symm)
  refine ⟨X,Y,hx,hy,?_,he'.symm⟩
  have hh' := rank_le_rows (hl (add_mem hX hY))
  have := rank_nonzero hA.add_nonzero
  by_contra hn'
  rcases dyad_sum hx hy (show (X+Y).rank = 1 by omega) with
    ⟨L,hL,h₁,h₂⟩|⟨L,hL,h₁,h₂⟩
  · have hs : S ≤ byCols L := he'.ge.trans
      (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁) ((span_singleton_le_iff_mem _ _).mpr h₂))
    have := hc.pencil_cols hn hf.cycle.cycle hL hs hd.ge ha;omega
  have hs : S ≤ byRows L := he'.ge.trans
    (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁) ((span_singleton_le_iff_mem _ _).mpr h₂))
  have := hc.pencil_rows hn hf.cycle.cycle hL hs hd.ge ha;omega

theorem eight (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a t ≤ byRows P) (hs : t.ncard = 8) :
    hull a t = byRows P ∧ ∃ X Y : M F₃, X.rank = 1 ∧ Y.rank = 1 ∧ (X + Y).rank = 2 ∧
      perp (hull c tᶜ) = F₃ ∙ X ⊔ F₃ ∙ Y := by
  have hr := hc.physical_ray hn hf hp ht hs
  have hd : finrank F₃ (perp (hull c tᶜ)) = 2 := by
    have := dim_perp_hull c tᶜ;have := hr.seven;omega
  have hl := hr.block;rw [normal_normal] at hl
  have ha : active c (perp (hull c tᶜ)) ⊆ t := by
    have hu := perp_scope c tᶜ; rwa [compl_compl] at hu
  obtain ⟨X,Y,hx,hy,hxy,he⟩ := hc.short_split hn hf hp hl hd ha hs
  refine ⟨?_,X,Y,hx,hy,hxy,he⟩
  have hh : X + Y ∈ perp (hull c tᶜ) := he.ge
    (add_mem (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)))
  have hb := (hf.cycle.cycle.computes ha hh).right_space
  rw [Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (hl hh))
    ((rPart_dim _).trans (hxy.trans hp.symm))] at hb
  exact le_antisymm ht hb

end Oc.Small

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem out_cap (hc : CqMiddle I) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hq : finrank F₃ Q = 1) (hs : readWidth a (perp (byCols Q)) s ≤ 1) :
    s.ncard ≤ 5 := by
  let S := (perp (byCols Q) ⊓ perp (hull a s) : Family F₃)
  have he := read_sum a (perp (byCols Q)) s
  change _ + finrank F₃ S = _ at he
  have hp := plane_normal hq
  have hu := perp_cols Q
  have hS : turn S ≤ byCols (normal Q) := by
    exact flip_subset (show S ≤ byRows (normal Q) from inf_le_left.trans hu.le)
  rw [show finrank F₃ (perp (byCols Q)) = 6 by rw [hu,rows_dim,hp]] at he
  have := hc.five17 h.flip hp hS (by rw [turn_dim];omega) (s := sᶜ)
    (by rw [flip_active];exact (active_mono _ inf_le_right).trans (perp_scope _ _))
  have := ncard_parts s;omega

omit [Fintype I] in
theorem read_near (ha : i ∈ seen a X) (hx : X ∈ S)
    (hs : i ∈ s) (ht : t ⊆ s) (hu : Disjoint t (seen a X)) :
    readWidth a S t < readWidth a S s := by
  have hh : S ⊓ perp (hull a s) < S ⊓ perp (hull a t) :=
    lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ ht))) (fun he =>
      ha (mem_perp_hull.mp (he ⟨hx,mem_perp_hull.mpr (fun _ hj =>
        not_not.mp (Set.disjoint_left.mp hu hj))⟩).2 i hs))
  have := finrank_lt_finrank_of_lt hh; have := read_sum a S s;have := read_sum a S t;omega

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem in_single (hi : i ∈ t) : b i ∈ byCols Q ↔ packet c P Q i = {i} := by
  refine ⟨fun hb => ?_,fun hh => ?_⟩
  · have hh := h.alternatives hi
    have hu := (h.split hi).2.2
    have hm : out b Q {i} = 0 := (read_zero _ _ _).mpr
      (Set.singleton_subset_iff.mpr (inactive.mpr (by rw [perp_perp];exact hb)))
    let U := (t \ packet c P Q i) ∪ {i}
    have hl := read_union b (perp (byCols Q)) (t \ packet c P Q i) {i}
    change out b Q U ≤ out b Q (t \ packet c P Q i) + out b Q {i} at hl
    have he : U.ncard = (t \ packet c P Q i).ncard + 1 := by
      rw [show U = insert i (t \ packet c P Q i) from by ext; simp [U],
        Set.ncard_insert_of_notMem (fun hj => hj.2 (in_cell (h.scope.ge hi)))]
    have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i);have := h.size
    rcases hh with hh|hh|hh
    · exact (h.single_read hi hh.2.2).1
    · have := out_cap h.caps h.formula.cycle h.count h.line (s := U) (by change out b Q U ≤ 1;omega)
      omega
    have he' : out b Q U = 0 := by omega
    have := Residual.col_cap h.formula.cycle h.count h.line (s := U)
      (hull_le.mpr fun _ hj => by
        have := inactive.mp ((read_zero _ _ _).mp he' hj);rwa [perp_perp] at this)
    omega
  have ha := h.alternatives hi
  rw [hh,Set.ncard_singleton] at ha
  exact (h.single_read hi (by rw [hh];omega)).2

theorem redundant (hi : i ∈ t) (hb : b i ∉ byCols Q) : width a (t \ {i}) = 6 := by
  suffices hh : a i ∈ hull a (t \ {i}) by
    have hu : hull a t ≤ hull a (t \ {i}) := hull_le.mpr fun j hj => by
      by_cases hj' : j = i
      · rwa [hj']
      exact mem_hull _ ⟨hj,hj'⟩
    exact le_antisymm ((width_mono _ Set.sdiff_subset).trans h.six.le)
      (h.six.ge.trans (finrank_mono hu))
  by_contra hn
  obtain ⟨X,hx,hx'⟩ := h.scope.ge hi
  obtain ⟨Y,hY,hy⟩ := separator hn
  have he := (h.interior hx).out Y
  rw [Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)] at he
  · have hm : X * Y ∈ byCols Q := cols_sends (le_refl _) hx.1 Y
    rw [he] at hm
    exact hb ((smul_mem_iff _ (mul_ne_zero hx' hy)).mp hm)
  intro j hj hji
  rw [mem_perp_hull.mp hY j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem line_join (hl : finrank F₃ L = 1) (hp : finrank F₃ P = 2)
    (hq : finrank F₃ Q = 2) (he : P ≠ Q) :
    rectangle L P ⊔ rectangle L Q = byCols L := by
  have hh : ¬ rectangle L Q ≤ rectangle L P := by
    intro hm
    obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := L) hl.ge
    have hu : Q ≤ P := fun y hy => by
      have hv := rPart_le.mpr (hm (dy_rect hx hy)).2
      rw [rPart_dy hx0] at hv
      exact hv (mem_span_singleton_self _)
    exact he (Submodule.eq_of_le_of_finrank_eq hu (hq.trans hp.symm)).symm
  have := finrank_lt_finrank_of_lt
    (show rectangle L P < rectangle L P ⊔ rectangle L Q from
      lt_of_le_not_ge le_sup_left (fun hm => hh (le_sup_right.trans hm)))
  rw [line_rect hl,hp] at this
  exact Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
    (by rw [cols_dim,hl];exact this)

/-- The first and third pencils in a consecutive run. -/
structure Gap (a b c : I → M F₃) (t v : Set I) (P Q R L : Lines F₃) : Prop where
  left : Pencil a b c t P Q
  right : Pencil c a b v R L
  fit : t ⊆ active b (byCols L)
  touch : 2 ≤ (t ∩ v).ncard

end Oc

namespace Oc.Gap

open Pencil

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Gap a b c t v P Q R L)
include h

theorem proper : R ≠ normal Q := by
  obtain ⟨i,hi,hi'⟩ : (t ∩ v).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 2) h.touch)
  intro he
  have hh := h.right.widths.2.le (mem_hull c hi')
  rw [he,← perp_cols] at hh
  exact inactive.mpr hh (active_mono _ inf_le_left (h.left.scope.ge hi))

theorem join : rectangle L R ⊔ rectangle L (normal Q) = byCols L :=
  line_join h.right.line h.right.plane (plane_normal h.left.line) h.proper

theorem single (hi : i ∈ t) (hb : b i ∈ byCols Q) : i ∈ v := by
  have hh := h.fit hi
  rw [← h.join] at hh
  rcases active_join _ _ _ hh with hv|hv
  · exact h.right.scope.le hv
  have hq : b i ∈ perp (byRows (normal Q)) := by rwa [← perp_cols,perp_perp]
  exact (inactive.mpr hq (active_mono _ inf_le_right hv)).elim

theorem cut : ∃ X ∈ rectangle L R, X ∈ perp (byCols Q) ∧ X ≠ 0 := by
  have he := dim_inter R (normal Q)
  rw [h.right.plane,plane_normal h.left.line,dimV] at he
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := R ⊓ normal Q) (by omega)
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := L) h.right.line.ge
  refine ⟨_,dy_rect hp hx.1,by rw [perp_cols];exact (dy_rect hp hx.2).2,?_⟩
  intro hn
  have := dy_rank hp0 hx0
  simp [hn] at this

theorem slice (hi : i ∈ t) (hb : b i ∈ byCols Q)
    (hx : X ∈ rectangle L R) (hx' : X ∈ perp (byCols Q)) (hx0 : X ≠ 0) :
    seen b X = v \ Pencil.packet b R L i := by
  have hv := h.single hi hb
  have hs : X ∈ Lemmata.MatmulRank23.Ternary.cut b (rectangle L R) i :=
    ⟨hx,by change trace (b i * X) = 0;rw [trace_mul_comm];exact mem_perp.mp hx' _ hb⟩
  have hd := dim_cut b _ (h.right.scope.ge hv)
  rw [h.right.dim] at hd
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hs)
    ((finrank_span_singleton hx0).trans (by unfold Lemmata.MatmulRank23.Ternary.cut;omega))
  rw [← h.right.scope,Pencil.packet,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)]
  rw [← active_line]
  exact congrArg (active b) he

theorem packet_of (hi : i ∈ t) (hb : b i ∈ byCols Q) (hj : j ∈ t) (hb' : b j ∈ byCols Q) :
    j ∈ Pencil.packet b R L i := by
  obtain ⟨X,hx,hx',hx0⟩ := h.cut
  by_contra hm
  have he := (h.slice hi hb hx hx' hx0).ge ⟨h.single hj hb',hm⟩
  exact he (by rw [trace_mul_comm];exact mem_perp.mp hx' _ hb')

end Oc.Gap

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

/-- A test in the physical block representing a class modulo the pencil. -/
structure Seed (a b c : I → M F₃) (t G : Set I) (P Q : Lines F₃) (X : M F₃) : Prop
    extends Pencil a b c t P Q where
  test : X ∈ byRows P
  support' : seen c X \ t = G
  length : 3 ≤ G.ncard
  price : width b G ≤ 3

theorem col_meet (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (he : P ≠ Q)
    (hx : X ∈ byCols P) (hy : X ∈ byCols Q) : X = 0 := by
  by_contra hn
  have hs := rank_nonzero hn
  have hm := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hx)
    (by rw [hp,cPart_dim];exact hs)
  have hm' := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hy)
    (by rw [hq,cPart_dim];exact hs)
  exact he (hm.symm.trans hm')

theorem divide (hq : finrank F₃ Q = 1) (hp : finrank F₃ P = 2)
    (hy : y ∉ Q) : rectangle (Q ⊔ F₃ ∙ y) P = rectangle Q P ⊔ rectangle (F₃ ∙ y) P := by
  have hy0 : y ≠ 0 := fun he => hy (he ▸ zero_mem _)
  have hl := finrank_span_singleton (K := F₃) hy0
  have he : Q ≠ F₃ ∙ y := fun he => hy (he.ge (mem_span_singleton_self _))
  have hb : (rectangle Q P ⊓ rectangle (F₃ ∙ y) P : Family F₃) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hx => col_meet hq hl he hx.1.1 hx.2.1
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (rectangle Q P) (rectangle (F₃ ∙ y) P)
  rw [hb,finrank_bot,line_rect hq,line_rect hl,hp] at hd
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · unfold rectangle;rw [cols_sup]
    exact sup_le (fun _ hx => ⟨mem_sup_left hx.1,hx.2⟩) (fun _ hx => ⟨mem_sup_right hx.1,hx.2⟩)
  rw [rect_dim (show finrank F₃ (Q ⊔ F₃ ∙ y : Lines F₃) = 2 by rw [finrank_sup_span_singleton hy,hq]),hp]
  omega

end Oc

namespace Oc.Seed

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Seed a b c t G P Q X)
include h

theorem beyond : ¬ cPart X ≤ Q := by
  intro hn
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite G)).mp (lt_of_lt_of_le (by decide : 0 < 3) h.length)
  obtain ⟨hX,hi'⟩ := h.support'.ge hi
  exact hi' (h.scope.le ⟨X,⟨cPart_le.mp hn,h.test⟩,hX⟩)

theorem disjoint : Disjoint t G := Set.disjoint_left.mpr fun _ hi hg => (h.support'.ge hg).2 hi

theorem crossing : byCols (Q ⊔ cPart X) ≤ hull b (t ∪ G) := by
  rw [cols_sup,hull_union_eq]
  have hl : seen c X ⊆ t ∪ G := by rw [← h.support'];grind
  exact sup_le (h.inside_left.trans le_sup_left)
    (by rw [← hull_union_eq];exact (h.formula.cycle.cycle.gives hl).left_space)

theorem plane' : finrank F₃ (Q ⊔ cPart X : Lines F₃) = 2 ∧ 7 ≤ width b (t ∪ G) := by
  have hs := finrank_lt_finrank_of_lt (show Q < Q ⊔ cPart X from
    lt_of_le_not_ge le_sup_left (fun hm => h.beyond (le_sup_right.trans hm)))
  have ht := finrank_mono h.crossing
  rw [cols_dim,← width] at ht
  have hu := width_union b t G;rw [h.widths.1] at hu
  have := h.price;have := h.line
  have hd : finrank F₃ (Q ⊔ cPart X : Lines F₃) = 2 := by omega
  refine ⟨hd,?_⟩
  by_contra! hh
  have he := (Submodule.eq_of_le_of_finrank_le h.crossing
    (by rw [cols_dim,hd];exact Nat.le_of_lt_succ hh)).ge
  have hm := h.caps.physical9 h.formula.cycle.flip hd (s := t ∪ G)
    (by rw [turn_hull];exact flip_subset he)
  rw [Set.ncard_union_eq h.disjoint,h.size] at hm
  have := h.length;omega

theorem direct (hu : width b G ≤ 2) :
    width b G = 2 ∧ (hull b t ⊓ hull b G : Family F₃) = ⊥ := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (hull b t) (hull b G)
  rw [← hull_union_eq,← width,← width,← width,h.widths.1] at hh
  have := h.plane'.2
  exact ⟨by omega,Submodule.finrank_eq_zero.mp (by omega)⟩

end Oc.Seed

namespace Oc.Gap

open Pencil

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Gap a b c t v P Q R L)
include h

theorem width_four : width a (t ∩ v) ≤ 4 := by
  by_contra! hh
  have he := Submodule.eq_of_le_of_finrank_le (hull_mono a (Set.inter_subset_right (s := t) (t := v)))
    (h.right.widths.1.le.trans hh)
  have hl : byCols L ≤ byRows P :=
    h.right.inside_left.trans (he.ge.trans ((hull_mono _ Set.inter_subset_left).trans h.left.widths.2.le))
  have hs : byCols L ≤ rectangle L P := le_inf le_rfl hl
  have := finrank_mono hs
  rw [cols_dim,h.right.line,line_rect h.right.line,h.left.plane] at this
  omega

theorem missed : 3 ≤ (t \ v).ncard := by
  have hu : ∃ i ∈ t, i ∉ v := by
    by_contra! hm
    have := h.width_four
    rw [Set.inter_eq_self_of_subset_left hm,h.left.six] at this
    omega
  obtain ⟨i,hi,hv⟩ := hu
  have he := h.left.redundant hi (fun hb => hv (h.single hi hb))
  have hs : t \ {i} ⊆ t ∩ v ∪ ((t \ v) \ {i}) := by grind
  have hh := (width_mono a hs).trans (width_union _ _ _)
  rw [he] at hh
  have hl := width_le a ((t \ v) \ {i})
  rw [Set.ncard_sdiff_singleton_of_mem (show i ∈ t \ v from ⟨hi,hv⟩)] at hl
  have := h.width_four
  omega

theorem at_most : (t ∩ v).ncard ≤ 5 := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show t ∩ v ⊆ t from Set.inter_subset_left)
  rw [show t \ (t ∩ v) = t \ v by grind,h.left.size] at this
  have := h.missed;omega

end Oc.Gap

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem last_five (hi : i ∈ t) (hd : (packet c P Q i).ncard = 5) :
    (t \ packet c P Q i).ncard = 3 ∧ ∃ O : Lines F₃, finrank F₃ O = 1 ∧
      hull a (t \ packet c P Q i) = byRows O := by
  have hh : (t \ packet c P Q i).ncard = 3 := by
    have := h.size;have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i);omega
  obtain ⟨X,hx,hr,he⟩ := h.read hi
  have he' := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c X))).right_space
  rw [he] at he'
  have hu := width_le a (t \ packet c P Q i)
  refine ⟨hh,rPart X,(rPart_dim _).trans hr,(Submodule.eq_of_le_of_finrank_le he' ?_).symm⟩
  rw [rows_dim,rPart_dim,hr]
  exact hu.trans hh.le

end Oc.Pencil

namespace Oc.Gap

open Pencil

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Gap a b c t v P Q R L)
include h

theorem large_pass (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) :
    ∃ j ∈ v, (Pencil.packet b R L j).ncard = 5 := by
  obtain ⟨hu,O,hO,he⟩ := h.left.last_five hi hd
  obtain ⟨j,hj⟩ : (t \ Pencil.packet c P Q i).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [hu];decide)
  have hv := h.single hj.1 (h.left.left_five hi hd hj).2
  have hl : t \ Pencil.packet c P Q i ⊆ Pencil.packet b R L j := fun k hk =>
    h.packet_of hj.1 (h.left.left_five hi hd hj).2 hk.1 (h.left.left_five hi hd hk).2
  have hh := read_ext a (byCols L) (t \ Pencil.packet c P Q i)
  rw [width,he,rows_dim,hO,
    show finrank F₃ ((byCols L ⊓ byRows O) : Family F₃) = 1 from
      (line_rect h.right.line O).trans hO] at hh
  have hm := read_mono a (perp (byCols L)) hl
  have ha := h.right.alternatives hv
  unfold Pencil.out at ha
  exact ⟨j,hv,by omega⟩

theorem hits (hi : i ∈ t) (ha : b i ∈ byRows O) (ho : byRows O ≤ hull b t)
    (hx : X ∈ rectangle L R) (hx0 : X ≠ 0) : ∃ j ∈ t, j ∈ seen b X := by
  by_contra! hh
  have hX : X ∈ perp (hull b t) := mem_perp_hull.mpr (fun j hj => not_not.mp (hh j hj))
  have hv := perp_anti ho hX
  rw [perp_rows] at hv
  have hl := cPart_le.mpr hx.1
  have he := Submodule.eq_of_le_of_finrank_le hl (by
    rw [h.right.line,cPart_dim];exact rank_nonzero hx0)
  have hm : byCols L ≤ perp (byRows O) := by
    rw [perp_rows]
    have hu := he.ge.trans (cPart_le.mpr hv)
    exact fun Y hy => cPart_le.mp ((cPart_le.mpr hy).trans hu)
  have hb : b i ∈ perp (byCols L) := perp_anti hm (by rw [perp_perp];exact ha)
  exact inactive.mpr hb (h.fit hi)

theorem few (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5)
    (hx : X ∈ rectangle L R) (hx' : X ∈ perp (byCols Q)) (hu : ∃ j ∈ t, j ∈ seen b X) :
    False := by
  obtain ⟨hh,_⟩ := h.left.last_five hi hd
  obtain ⟨j,hj,hX⟩ := hu
  let G := t \ Pencil.packet c P Q i
  have hg : G ⊆ v := fun _ hk => h.single hk.1 (h.left.left_five hi hd hk).2
  have hs : (t \ v) ∪ G ⊆ t := Set.union_subset Set.sdiff_subset Set.sdiff_subset
  have hr : Disjoint ((t \ v) ∪ G) (seen b X) := by
    refine Set.disjoint_left.mpr fun k hk hX' => ?_
    rcases hk with hk|hk
    · exact hk.2 (h.right.scope.le ⟨_,hx,hX'⟩)
    exact hX' (by rw [trace_mul_comm]; exact mem_perp.mp hx' _ (h.left.left_five hi hd hk).2)
  have hred := read_near hX hx' hj hs hr
  rw [h.left.two] at hred
  have := out_cap h.left.caps h.left.formula.cycle h.left.count h.left.line
    (Nat.le_of_lt_succ hred)
  rw [Set.ncard_union_eq (show Disjoint (t \ v) G from
    Set.disjoint_left.mpr (fun _ hk hl => hk.2 (hg hl))),show G.ncard = 3 from hh] at this
  have := h.missed;omega

theorem no_large (H : Gap c a b v w R L O L') (hi : i ∈ t) :
    (Pencil.packet c P Q i).ncard ≠ 5 := by
  intro hd
  obtain ⟨j,hj,h5⟩ := h.large_pass hi hd
  obtain ⟨hh,H',_,he⟩ := h.left.last_five hi hd
  have hu : t \ Pencil.packet c P Q i ⊆ v := fun _ hk =>
    h.single hk.1 (h.left.left_five hi hd hk).2
  obtain ⟨k,hk⟩ : (t \ Pencil.packet c P Q i).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [hh];decide)
  obtain ⟨X,hx,hx',hx0⟩ := H.cut
  have hv := H.hits (hu hk) (he.le (mem_hull a hk)) (he.ge.trans (hull_mono _ hu)) hx hx0
  exact H.few hj h5 hx hx' hv

end Oc.Gap

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem singles : ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ b i ∈ byCols Q ∧ b j ∈ byCols Q := by
  have hs {u : Set I} (hu : 1 < u.ncard) (ht : u ⊆ t) (ha : ∀ i ∈ u, b i ∈ byCols Q) :
      ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ b i ∈ byCols Q ∧ b j ∈ byCols Q := by
    obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (s := u)).mp hu
    exact ⟨i,ht hi,j,ht hj,hij,ha _ hi,ha _ hj⟩
  rcases h.pattern with ⟨i,hi,hd⟩|⟨i,hi,j,hj,hd,he,hij⟩
  · exact hs (u := t \ packet c P Q i) (by rw [(h.last_five hi hd).1];decide)
      Set.sdiff_subset (fun _ hk => (h.left_five hi hd hk).2)
  apply hs (u := t \ (packet c P Q i ∪ packet c P Q j)) _ Set.sdiff_subset
    (fun _ hk => (h.left_three hi hj hd he hij hk).2)
  rw [Set.ncard_sdiff (Set.union_subset (h.sub i) (h.sub j)),Set.ncard_union_eq hij,h.size,hd,he]
  decide

theorem single_join (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    (hi' : b i ∈ byCols Q) (hj' : b j ∈ byCols Q) :
    Apart F₃ (c i) (c j) ∧
      ∀ k, c k ∈ F₃ ∙ c i ⊔ F₃ ∙ c j → k ∈ t := by
  obtain ⟨X,hx,_,he⟩ := h.read hi
  obtain ⟨Y,hy,_,he'⟩ := h.read hj
  rw [(h.in_single hi).mp hi'] at he
  rw [(h.in_single hj).mp hj'] at he'
  have hx' : trace (c i * X) = 0 := by
    by_contra hn
    exact (he.le hn).2 rfl
  have hy' : trace (c j * Y) = 0 := by
    by_contra hn
    exact (he'.le hn).2 rfl
  have hjx := he.ge ⟨hj,hne.symm⟩
  have hiy := he'.ge ⟨hi,hne⟩
  refine ⟨⟨h.formula.cycle.cycle.live22 h.count _,fun hm => ?_⟩,fun k hk => ?_⟩
  · obtain ⟨d,hd⟩ := mem_span_singleton.mp hm
    exact hjx (by rw [← hd,Matrix.smul_mul,trace_smul,hx',smul_zero])
  obtain ⟨A,hA,B,hB,hk⟩ := mem_sup.mp hk
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hA
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hB
  apply h.scope.le
  by_cases hd : d = 0
  · have he : e ≠ 0 := by
      intro he
      simp [hd,he] at hk
      exact h.formula.cycle.cycle.live22 h.count k hk.symm
    refine ⟨_,hx,?_⟩
    change trace (c k * X) ≠ 0
    rw [← hk,hd,zero_smul,zero_add,Matrix.smul_mul,trace_smul,smul_eq_mul]
    exact mul_ne_zero he hjx
  refine ⟨_,hy,?_⟩
  change trace (c k * Y) ≠ 0
  rw [← hk,Matrix.add_mul,trace_add,Matrix.smul_mul,Matrix.smul_mul,trace_smul,
    trace_smul,hy',smul_zero,add_zero,smul_eq_mul]
  exact mul_ne_zero hd hiy

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

structure Cross (a b c : I → M F₃) (t G : Set I) (P Q : Lines F₃) (q y p : V F₃) : Prop
    extends Seed a b c t G P Q (dy y p) where
  point : q ∈ Q
  point0 : q ≠ 0
  fresh : y ∉ Q
  along : p ∈ P
  along0 : p ≠ 0
  splits : (hull b t ⊓ hull b G : Family F₃) = ⊥

theorem Seed.dyad (h : Seed a b c t G P Q X) (hq : q ∈ Q) (h0 : q ≠ 0)
    (hu : (hull b t ⊓ hull b G : Family F₃) = ⊥) :
    ∃ y p, Cross a b c t G P Q q y p := by
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp h.beyond
  have hy0 : y ≠ 0 := fun he => hy' (he ▸ zero_mem _)
  have he : Q ⊔ F₃ ∙ y = Q ⊔ cPart X := Submodule.eq_of_le_of_finrank_eq
    (sup_le_sup_left ((span_singleton_le_iff_mem _ _).mpr hy) _)
    (by rw [finrank_sup_span_singleton hy',h.line,h.plane'.1])
  have hx : X ∈ rectangle (Q ⊔ F₃ ∙ y) P := by
    rw [he];exact ⟨cPart_le.mp le_sup_right,h.test⟩
  rw [divide h.line h.plane hy',ray_rectangle _ hy0] at hx
  obtain ⟨W,hw,Z,hz,hX⟩ := mem_sup.mp hx
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hz
  change W + dy y p = X at hX
  have hp0 : p ≠ 0 := by
    intro hn
    simp [hn,dy] at hX
    exact h.beyond (cPart_le.mpr (hX ▸ hw.1))
  refine ⟨y,p,⟨⟨h.toPencil,dy_rows hp _,?_,h.length,h.price⟩,hq,h0,hy',hp,hp0,hu⟩⟩
  rw [← h.support',← hX]
  ext i
  by_cases hi : i ∈ t
  · simp [hi]
  have hh : trace (c i * W) = 0 := not_not.mp fun hm => hi (h.scope.le ⟨_,hw,hm⟩)
  simp [seen,Matrix.mul_add,trace_add,hh]

end Oc

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

theorem basis : F₃ ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
  ((span_singleton_le_iff_mem _ _).mpr h.point) ((finrank_span_singleton h.point0).trans h.line.symm)

theorem fresh0 : y ≠ 0 := fun he => h.fresh (he ▸ zero_mem _)

theorem basic : dy q p ∈ rectangle Q P := dy_rect h.point h.along

theorem hit : seen c (dy q p) ⊆ t := (seen_active _ h.basic).trans h.scope.le

theorem short : wt c (dy q p) ≤ 7 := by
  by_contra! hh
  have hs : seen c (dy q p) = t := Set.eq_of_subset_of_ncard_le h.hit (h.size.le.trans hh)
  obtain ⟨i,hi,j,hj,hij,hbi,hbj⟩ := h.singles
  obtain ⟨X,hx,_,he⟩ := h.read hi
  obtain ⟨Y,hy,_,he'⟩ := h.read hj
  rw [(h.in_single hi).mp hbi] at he
  rw [(h.in_single hj).mp hbj] at he'
  have hiX : trace (c i * X) = 0 := by
    by_contra hn
    exact (he.le hn).2 rfl
  have hiY := he'.ge ⟨hi,hij⟩
  have hjY : trace (c j * Y) = 0 := by
    by_contra hn
    exact (he'.le hn).2 rfl
  have hjX := he.ge ⟨hj,hij.symm⟩
  have ha : Apart F₃ X Y :=
    ⟨fun hm => hjX (by rw [hm,Matrix.mul_zero,trace_zero]),
    fun hm => by
      obtain ⟨α,rfl⟩ := mem_span_singleton.mp hm
      exact hiY (by rw [Matrix.mul_smul,trace_smul,hiX,smul_zero])⟩
  have hd := Submodule.eq_of_le_of_finrank_eq
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy))
    (ha.dim.trans h.dim.symm)
  obtain ⟨A,hA,B,hB,hT⟩ := mem_sup.mp (hd.ge h.basic)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hA
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hB
  have hh (k) (hk : k ∈ t) : α * trace (c k * X) + β * trace (c k * Y) ≠ 0 := by
    have := hs.ge hk
    change trace (c k * dy q p) ≠ 0 at this
    rwa [← hT,Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,
      trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at this
  have hj' := hh j hj;rw [hjY,mul_zero,add_zero] at hj'
  have hi' := hh i hi;rw [hiX,mul_zero,zero_add] at hi'
  let W := α • X - β • Y
  have hw : W ∈ rectangle Q P := sub_mem (smul_mem _ _ hx) (smul_mem _ _ hy)
  have hew (k) : trace (c k * W) = α * trace (c k * X) - β * trace (c k * Y) := by
    rw [show W = α • X - β • Y from rfl,Matrix.mul_sub,trace_sub,Matrix.mul_smul,Matrix.mul_smul,
      trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  have hw0 : W ≠ 0 := by
    intro hn
    have hu := hew j
    rw [hn,Matrix.mul_zero,trace_zero,hjY,mul_zero,sub_zero] at hu
    exact hj' hu.symm
  have hv : seen c W ⊆ {i,j} := by
    intro k hk
    have ht := h.scope.le ⟨_,hw,hk⟩
    by_contra hn
    have h₁ := mul_ne_zero (left_ne_zero_of_mul hj') (he.ge ⟨ht,fun hm => hn (.inl hm)⟩)
    have h₂ := mul_ne_zero (left_ne_zero_of_mul hi') (he'.ge ⟨ht,fun hm => hn (.inr hm)⟩)
    have heq : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a = b := by decide
    exact hk (by rw [hew,heq _ _ h₁ h₂ (hh _ ht),sub_self])
  have := (h.formula.cycle.cycle.initial W (pure_cols h.line inf_le_left _ hw hw0)).trans
    (Set.ncard_mono hv)
  rw [Set.ncard_pair hij] at this
  omega

theorem cost : wt c (dy q p) = 3 ∨ wt c (dy q p) = 5 ∨ wt c (dy q p) = 7 := by
  have := dyad h.caps h.formula.cycle.cycle h.count (dy_rank h.point0 h.along0)
  have := h.short
  omega

end Oc.Cross

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

abbrev isol (a : I → M F₃) (t E : Set I) := perp (hull a (t \ E))
abbrev port (b : I → M F₃) (Q : Lines F₃) (E : Set I) : Family F₃ :=
  byCols Q ⊓ hull b E

omit [Fintype I] in
theorem on_isol (h : X ∈ isol a t E) (hi : i ∈ t) (hx : i ∈ seen a X) : i ∈ E :=
  by_contra fun hh => hx (mem_perp_hull.mp h _ ⟨hi,hh⟩)

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem confined (hx : X ∈ rectangle Q P) (hA : A ∈ isol a t E) : X * A ∈ port b Q E := by
  refine ⟨cols_sends (le_refl _) hx.1 _,?_⟩
  have hh := h.formula.cycle.cycle.inter_product
    ((seen_active _ hx).trans h.scope.le) (Set.Subset.refl (seen a A))
  exact hull_mono _ (fun _ hi => on_isol hA hi.1 hi.2) hh

theorem zero_on (hi : i ∈ t) (hx : X ∈ rectangle Q P) (hm : i ∉ seen c X)
    (hA : A ∈ isol a t (packet c P Q i)) : X * A = 0 := by
  apply h.formula.cycle.cycle.product_disjoint (Set.Subset.refl (seen c X))
  intro j hj hk
  have hh := on_isol hA (h.scope.le ⟨_,hx,hk⟩) hj
  have hi' : i ∈ packet c P Q j := (cell_eq hh).le (in_cell (h.scope.ge hi))
  exact hm (cell_seen hx hk hi')

theorem invisible (hA : ∀ X ∈ rectangle Q P, X * A = 0) : A ∈ perp (hull a t) := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) h.line.ge
  have hh : byRows P ≤ (LinearMap.mulRight F₃ A).ker := by
    refine rows_le_iff.mpr fun r hr p => ?_
    have he := hA _ (dy_rect hq hr)
    rw [dy,vecMulVec_mul,vecMulVec_eq_zero] at he
    change dy p r * A = 0
    rw [dy,vecMulVec_mul,he.resolve_left hq0];simp
  rw [h.widths.2]
  exact mem_perp.mpr fun X hx => by
    rw [trace_mul_comm,show X * A = 0 from hh hx,trace_zero]

theorem detect (hx : X ∈ rectangle Q P) (hi : i ∈ seen c X)
    (hA : A ∈ isol a t (packet c P Q i)) (hh : X * A = 0) : A ∈ perp (hull a t) := by
  have ht := h.scope.le ⟨_,hx,hi⟩
  obtain ⟨Y,hy,hr,he⟩ := h.read ht
  have hi' : i ∉ seen c Y := fun hm => (he.le hm).2 (in_cell (h.scope.ge ht))
  have hz := h.zero_on ht hy hi' hA
  have ha : Apart F₃ Y X := by
    refine ⟨by rintro rfl;simp at hr,?_⟩
    rintro hm
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hm
    exact hi (by rw [Matrix.mul_smul,trace_smul,not_not.mp hi',smul_zero])
  have hd := Submodule.eq_of_le_of_finrank_eq
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hy) ((span_singleton_le_iff_mem _ _).mpr hx))
    (ha.dim.trans h.dim.symm)
  have hl : rectangle Q P ≤ (LinearMap.mulRight F₃ A).ker := by
    rw [← hd]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr hz) ((span_singleton_le_iff_mem _ _).mpr hh)
  exact h.invisible fun _ hu => hl hu

theorem range_iso (hx : X ∈ rectangle Q P) (hi : i ∈ seen c X) :
    width b (packet c P Q i) = (packet c P Q i).ncard ∧
    finrank F₃ (port b Q (packet c P Q i)) = width a (packet c P Q i) ∧
    (isol a t (packet c P Q i)).map (LinearMap.mulLeft F₃ X) = port b Q (packet c P Q i) := by
  let E := packet c P Q i
  let F' := LinearMap.mulLeft F₃ X
  have hr : (isol a t E).map F' ≤ port b Q E := by
    rintro _ ⟨A,hA,rfl⟩
    exact h.confined hx hA
  have hk : isol a t E ⊓ F'.ker ≤ perp (hull a t) := fun _ hA => h.detect hx hi hA.1 hA.2
  have hd := dim_map F' (isol a t E)
  have hh := dim_perp_hull a (t \ E)
  have hh' := dim_perp_hull a t;rw [h.six] at hh'
  have hu := finrank_mono hk
  have hv := finrank_mono hr
  have he := read_ext b (byCols Q) E
  obtain ⟨h₁,h₂,_⟩ := h.split (h.scope.le ⟨_,hx,hi⟩)
  have := width_le b E
  refine ⟨?_,?_,Submodule.eq_of_le_of_finrank_eq hr ?_⟩ <;>
    unfold E F' isol port out at * <;> omega

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem isolated_label (hf : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y)
    (hu : X * Y ∈ hull c G) (ht : seen a X ∩ seen b Y ⊆ E ∪ G)
    (he : i ∈ E) (hd : (hull c E ⊓ hull c G : Family F₃) = ⊥) : width c E < E.ncard := by
  let w := (E \ {i}) ∪ G
  have hh : c i ∈ hull c w := by
    by_contra hn
    obtain ⟨Z,hZ,hz'⟩ := separator hn
    have hm : X * Y ∈ hull c w := hull_mono _ Set.subset_union_right hu
    have hz : trace (X * Y * Z) = 0 := by
      rw [trace_mul_comm];exact mem_perp.mp hZ _ hm
    have he := hf X Y Z
    rw [hz,Finset.sum_eq_single_of_mem i (mem_univ i)] at he
    · exact mul_ne_zero (mul_ne_zero hi.1 hi.2) hz' he.symm
    intro j _ hj
    by_cases hh : trace (a j * X) * trace (b j * Y) = 0
    · rw [hh,zero_mul]
    have hv : j ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr hh)
    have hj' : j ∈ w := (ht hv).imp_left fun hu => ⟨hu,hj⟩
    rw [mem_perp_hull.mp hZ j hj',mul_zero]
  rw [show w = (E \ {i}) ∪ G from rfl,hull_union_eq] at hh
  obtain ⟨A,hA,B,hB,heq⟩ := mem_sup.mp hh
  have hz : B = 0 := by
    have hm : B ∈ hull c E := by
      rw [← show c i - A = B by rw [← heq,add_sub_cancel_left]]
      exact sub_mem (mem_hull c he) (hull_mono c Set.sdiff_subset hA)
    exact (Submodule.mem_bot _).mp (hd.le (show B ∈ hull c E ⊓ hull c G from ⟨hm,hB⟩))
  rw [hz,add_zero] at heq
  have hu : hull c E ≤ hull c (E \ {i}) := hull_le.mpr fun j hj => by
    by_cases hj' : j = i
    · rwa [hj',← heq]
    exact mem_hull _ ⟨hj,hj'⟩
  have := (finrank_mono hu).trans (width_le _ _)
  rw [Set.ncard_sdiff_singleton_of_mem he,← width] at this
  have := (Set.ncard_pos (Set.toFinite E)).mpr ⟨_,he⟩;omega

end Oc

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

omit h [Fintype I] in
theorem ext_input (hZ : seen c Z \ t ⊆ G) (hA : A ∈ isol a t E) :
    seen c Z ∩ seen a A ⊆ E ∪ G := by
  intro i hi
  by_cases ht : i ∈ t
  · exact .inl (on_isol hA ht hi.2)
  exact .inr (hZ ⟨hi.1,ht⟩)

theorem ext_product (hZ : seen c Z \ t ⊆ G) (hA : A ∈ isol a t E) :
    Z * A ∈ hull b E ⊔ hull b G := by
  rw [← hull_union_eq]
  exact hull_mono _ (ext_input hZ hA)
    (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (.refl _))

theorem ext_hide (hZ : seen c Z \ t ⊆ G) (hA : A ∈ isol a t E)
    (he : E ⊆ t) (hd : width b E = E.ncard) (hu : Z * A ∈ hull b G)
    (hi : i ∈ t) (ha : i ∈ seen a A) : i ∉ seen c Z := by
  intro hh
  have hD : (hull b E ⊓ hull b G : Family F₃) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf (hull_mono b he) (le_refl (hull b G))).trans h.splits.le)
  exact hd.not_lt (isolated_label h.formula.cycle.cycle ⟨hh,ha⟩ hu
    (ext_input hZ hA) (on_isol hA hi ha) hD)

end Oc.Cross

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem isolated (hi : i ∈ t) : ∃ A ∈ isol a t (packet c P Q i), i ∈ seen a A := by
  apply separator
  intro hn
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (hull a (t \ packet c P Q i))
    (hull a (packet c P Q i))
  rw [← hull_union_eq,Set.sdiff_union_of_subset (h.sub i),← width,h.six,← width,← width] at hm
  have := (h.split hi).2.1
  have he : (hull a (t \ packet c P Q i) ⊓ hull a (packet c P Q i) : Family F₃) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact h.formula.live22 h.count i ((Submodule.mem_bot _).mp
    (he.le (show a i ∈ hull a (t \ packet c P Q i) ⊓ hull a (packet c P Q i) from
        ⟨hn,mem_hull _ (in_cell (h.scope.ge hi))⟩)))

end Oc.Pencil

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

theorem same_zero (hA : dy q p * A = 0) : dy y p * A = 0 := by
  rw [dy,vecMulVec_mul,vecMulVec_eq_zero] at *
  exact .inr (hA.resolve_left h.point0)

theorem sub_seen : seen c (dy y p) ⊆ seen c (dy q p) ∪ G := by
  intro i hi
  by_cases ht : i ∈ t
  · refine .inl ?_
    by_contra hn
    obtain ⟨A,hA,hA'⟩ := h.isolated ht
    obtain ⟨X,hx,hx'⟩ := h.scope.ge ht
    have hz := h.same_zero (h.zero_on ht h.basic hn hA)
    exact h.ext_hide h.support'.le hA (h.sub i) (h.range_iso hx hx').1
      (hz ▸ zero_mem _) ht hA' hi
  exact .inr (h.support'.le ⟨hi,ht⟩)

theorem shift (α : F₃) : seen c (dy (y - α • q) p) \ t = G := by
  rw [← h.support']
  ext i
  by_cases hi : i ∈ t
  · simp [hi]
  have hz : trace (c i * dy q p) = 0 := not_not.mp fun hm => hi (h.hit hm)
  simp [seen,dy,sub_vecMulVec,smul_vecMulVec,Matrix.mul_sub,trace_sub,trace_smul,
    show trace (c i * vecMulVec q p) = 0 from hz]

theorem sub_shift (α : F₃) : seen c (dy (y - α • q) p) ⊆ seen c (dy q p) ∪ G := by
  intro i hi
  by_contra hn
  have h₁ : trace (c i * dy q p) = 0 := by_contra fun hm => hn (.inl hm)
  have h₂ : trace (c i * dy y p) = 0 := by_contra fun hm => hn (h.sub_seen hm)
  exact hi (by rw [dy,sub_vecMulVec,smul_vecMulVec,Matrix.mul_sub,trace_sub,Matrix.mul_smul,
    trace_smul,h₁,h₂,smul_zero,sub_zero])

theorem bound :
    8 ≤ wt c (dy q p) + G.ncard := by
  have hl := finrank_span_singleton (K := F₃) h.along0
  have hp : (F₃ ∙ dy q p ⊔ F₃ ∙ dy y p) ≤ byRows (F₃ ∙ p) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))
      ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))
  have ha : Apart F₃ (dy q p) (dy y p) := by
    refine ⟨fun hm => ?_,fun hm => ?_⟩
    · have := dy_rank h.point0 h.along0;rw [hm,rank_zero] at this;omega
    obtain ⟨d,hde⟩ := mem_span_singleton.mp hm
    have hq : dy y p ∈ byCols Q := hde ▸ smul_mem _ d h.basic.1
    have hu := cPart_le.mpr hq;rw [cPart_dy h.along0] at hu
    exact h.fresh (hu (mem_span_singleton_self _))
  have hs : active c (F₃ ∙ dy q p ⊔ F₃ ∙ dy y p) ⊆ seen c (dy q p) ∪ G :=
    (active_join _ _ _).trans (by rw [active_line,active_line];exact Set.union_subset Set.subset_union_left h.sub_seen)
  have hh := h.formula.cycle.cycle.flip.panel_pencil_cols h.count hl (flip_subset hp)
    (by rw [turn_dim,ha.dim]) (s := seen c (dy q p) ∪ G) (by rwa [flip_active])
  exact hh.trans (Set.ncard_union_le _ _)

end Oc.Cross

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

abbrev fiber (b : I → M F₃) (q : V F₃) (E : Set I) := (hull b E).comap (fan q)
abbrev sink (b : I → M F₃) (y : V F₃) (Q : Lines F₃) (G : Set I) :=
  (byCols Q ⊔ hull b G : Family F₃).comap (fan y)
abbrev ratio (c : I → M F₃) (q y p : V F₃) (i : I) :=
  trace (c i * dy y p) / trace (c i * dy q p)
abbrev level (c : I → M F₃) (q y p : V F₃) (α : F₃) :=
  seen c (dy q p) \ seen c (dy (y - α • q) p)

theorem fan_eq (q : V F₃) : (fan q).range = byCols (F₃ ∙ q) :=
  le_antisymm (by rintro _ ⟨r,rfl⟩;exact dy_cols (mem_span_singleton_self _) _)
    (cols_ray.mpr fun r => ⟨_,rfl⟩)

omit [Fintype I] in
theorem level_iff {α : F₃} (hi : i ∈ seen c (dy q p)) :
    i ∈ level c q y p α ↔ ratio c q y p i = α := by
  change _ ∧ ¬ trace _ ≠ 0 ↔ _
  rw [and_iff_right hi,not_not,ratio,div_eq_iff hi,dy,sub_vecMulVec,smul_vecMulVec,
    Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,sub_eq_zero]

end Oc

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

theorem fiber_dim (E : Set I) : finrank F₃ (fiber b q E) = finrank F₃ (port b Q E) := by
  rw [← dim_inj (fiber b q E) (fan q) (dy_inj h.point0),fiber,Submodule.map_comap_eq,fan_eq,h.basis]

theorem fiber_rank (hi : i ∈ seen c (dy q p)) :
    finrank F₃ (fiber b q (Pencil.packet c P Q i)) = width a (Pencil.packet c P Q i) :=
  (h.fiber_dim _).trans (h.range_iso h.basic hi).2.1

theorem recover (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i)) :
    ∃ A ∈ isol a t (Pencil.packet c P Q i), p ᵥ* A = r := by
  have hh := (h.range_iso h.basic hi).2.2.ge (show dy q r ∈ port b Q (Pencil.packet c P Q i)
    from ⟨dy_cols h.point _,hr⟩)
  obtain ⟨A,hA,hA'⟩ := Submodule.mem_map.mp hh
  change dy q p * A = dy q r at hA'
  rw [dy,vecMulVec_mul] at hA'
  exact ⟨_,hA,dy_inj h.point0 hA'⟩

theorem lift (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i)) :
    dy y r ∈ hull b (Pencil.packet c P Q i) ⊔ hull b G := by
  obtain ⟨A,hA,rfl⟩ := h.recover hi hr
  have hh := h.ext_product h.support'.le hA
  rwa [dy,vecMulVec_mul] at hh

theorem take (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i))
    (hα : dy (y - α • q) r ∈ hull b G) :
    r ∈ fiber b q (Pencil.packet c P Q i ∩ level c q y p α) := by
  obtain ⟨A,hA,rfl⟩ := h.recover hi hr
  have hU : dy (y - α • q) p * A ∈ hull b G := by rwa [dy,vecMulVec_mul]
  have hs : seen c (dy q p) ∩ seen a A ⊆ Pencil.packet c P Q i ∩ level c q y p α :=
    fun _ hj => ⟨on_isol hA (h.hit hj.1) hj.2,hj.1,h.ext_hide (h.shift α).le hA (h.sub i)
      (h.range_iso h.basic hi).1 hU (h.hit hj.1) hj.2⟩
  have hh := hull_mono b hs (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (.refl _))
  rw [dy,vecMulVec_mul] at hh
  exact hh

theorem lift_minus (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i)) (α : F₃) :
    dy (y - α • q) r ∈ hull b (Pencil.packet c P Q i \ level c q y p α) ⊔ hull b G := by
  obtain ⟨A,hA,rfl⟩ := h.recover hi hr
  have hs := ext_input (h.shift α).le hA
  have hm : seen c (dy (y - α • q) p) ∩ seen a A ⊆
      (Pencil.packet c P Q i \ level c q y p α) ∪ G :=
    fun _ hj => (hs hj).imp_left fun hu => ⟨hu,fun hn => hn.2 hj.1⟩
  have hh := hull_mono b hm (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (.refl _))
  rwa [dy,vecMulVec_mul,hull_union_eq] at hh

end Oc.Cross

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

omit [Fintype I] in
theorem one_hull (a : I → M F₃) (i : I) : hull a {i} = F₃ ∙ a i :=
  le_antisymm (hull_le.mpr (by rintro _ rfl;exact mem_span_singleton_self _))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ rfl))

omit [Fintype I] in
theorem single_inter (hi : b i ∉ byCols Q) :
    (byCols Q ⊓ hull b {i} : Family F₃) = ⊥ := by
  rw [one_hull]
  refine (Submodule.eq_bot_iff _).mpr fun X hx => ?_
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx.2
  by_cases hd : d = 0
  · rw [hd,zero_smul]
  exact (hi ((smul_mem_iff _ hd).mp hx.1)).elim

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem pair_local (hi : i ∈ t) (hj : j ∈ packet c P Q i)
    (hk : k ∈ packet c P Q i) (hne : j ≠ k) :
    ∃ A ∈ isol a t (packet c P Q i), j ∈ seen a A ∧ k ∉ seen a A := by
  let U := hull a (t \ packet c P Q i)
  let V' := hull a (packet c P Q i)
  have he : (U ⊓ V' : Family F₃) = ⊥ := by
    have hm := Submodule.finrank_sup_add_finrank_inf_eq U V'
    unfold U V' at *
    rw [← hull_union_eq,Set.sdiff_union_of_subset (h.sub i),← width,h.six,← width,← width] at hm
    have := (h.split hi).2.1
    exact Submodule.finrank_eq_zero.mp (by omega)
  have ha : a j ∉ U ⊔ hull a {k} := by
    rw [one_hull]
    intro hn
    obtain ⟨A,hA,B,hB,hj'⟩ := mem_sup.mp hn
    have hB' : B ∈ V' := (span_singleton_le_iff_mem _ _).mpr (mem_hull _ hk) hB
    have hA' : A ∈ V' := by
      rw [← show a j - B = A by rw [← hj',add_sub_cancel_right]]
      exact sub_mem (mem_hull _ hj) hB'
    have hz := (Submodule.mem_bot _).mp (he.le (show A ∈ U ⊓ V' from ⟨hA,hA'⟩))
    rw [hz,zero_add] at hj'
    exact (FiveSwap.second h.least h.formula.cycle.cycle (Set.Subset.refl _)
      hk hj hne.symm).2 (hj' ▸ hB)
  obtain ⟨A,hA,hA'⟩ := separator ha
  have hh := perp_anti (show hull a {k} ≤ U ⊔ hull a {k} from le_sup_right) hA
  exact ⟨A,perp_anti (show U ≤ U ⊔ hull a {k} from le_sup_left) hA,hA',
    fun hk => hk (mem_perp_hull.mp hh _ rfl)⟩

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

abbrev side (b : I → M F₃) (Q : Lines F₃) (E : Set I) := byCols Q ⊔ hull b E
omit [Fintype I] in
theorem side_dim (hq : finrank F₃ Q = 1) (E : Set I) :
    finrank F₃ (side b Q E) = 3 + Pencil.out b Q E := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (byCols Q) (hull b E)
  rw [cols_dim,hq,← width] at hh
  have := read_ext b (byCols Q) E
  unfold side Pencil.out;omega

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem side_cross (hi : i ∈ t) (hj : j ∈ t)
    (hd : (packet c P Q i).ncard = 3) (he : (packet c P Q j).ncard = 3)
    (hu : Disjoint (packet c P Q i) (packet c P Q j)) :
    Oc.side b Q (packet c P Q i) ⊓ Oc.side b Q (packet c P Q j) = byCols Q := by
  have hs : hull b t ≤ Oc.side b Q (packet c P Q i) ⊔ Oc.side b Q (packet c P Q j) := by
    refine hull_le.mpr fun k hk => ?_
    by_cases hm : k ∈ packet c P Q i ∪ packet c P Q j
    · rcases hm with hm|hm
      · exact mem_sup_left (mem_sup_right (mem_hull _ hm))
      exact mem_sup_right (mem_sup_right (mem_hull _ hm))
    exact mem_sup_left (mem_sup_left (h.left_three hi hj hd he hu ⟨hk,hm⟩).2)
  have hl := finrank_mono hs
  rw [← width,h.widths.1] at hl
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (Oc.side b Q (packet c P Q i))
    (Oc.side b Q (packet c P Q j))
  rw [side_dim h.line,side_dim h.line,(h.part_three hi hd).2.1,(h.part_three hj he).2.1] at hh
  exact (Submodule.eq_of_le_of_finrank_le (le_inf le_sup_left le_sup_left)
    (by rw [cols_dim,h.line];unfold Oc.side at *;omega)).symm

end Oc.Pencil

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

theorem span_inter (hU : U ≤ hull b t) (hV : J ≤ hull b t)
    (hx : X ∈ U ⊔ hull b G) (hy : X ∈ J ⊔ hull b G) : X ∈ (U ⊓ J) ⊔ hull b G := by
  obtain ⟨A,hA,B,hB,hx⟩ := mem_sup.mp hx
  obtain ⟨C,hC,W,hW,hy⟩ := mem_sup.mp hy
  have he : A - C = W - B := by rw [sub_eq_sub_iff_add_eq_add,add_comm W C,hx,hy]
  have hm : A - C ∈ hull b t ⊓ hull b G :=
    ⟨sub_mem (hU hA) (hV hC),by rw [he];exact sub_mem hW hB⟩
  have he' := sub_eq_zero.mp ((Submodule.mem_bot _).mp (h.splits.le hm))
  exact mem_sup.mpr ⟨A,⟨hA,he'.symm ▸ hC⟩,B,hB,hx⟩

theorem side_le (i : I) : side b Q (Pencil.packet c P Q i) ≤ hull b t :=
  sup_le h.inside_left (hull_mono b (h.sub i))

theorem common (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hd : (Pencil.packet c P Q i).ncard = 3) (he : (Pencil.packet c P Q j).ncard = 3)
    (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j)) :
    fiber b q (Pencil.packet c P Q i) ⊓ fiber b q (Pencil.packet c P Q j) ≤ sink b y Q G := by
  intro r hr
  have hh := h.span_inter (X := dy y r) (h.side_le i) (h.side_le j)
    ((sup_le_sup (show hull b (Pencil.packet c P Q i) ≤ side b Q _ from le_sup_right)
      (le_refl (hull b G))) (h.lift hi hr.1))
    ((sup_le_sup (show hull b (Pencil.packet c P Q j) ≤ side b Q _ from le_sup_right)
      (le_refl (hull b G))) (h.lift hj hr.2))
  rw [h.side_cross (h.hit hi) (h.hit hj) hd he hu] at hh
  exact hh

theorem out_cell (_hi : i ∈ t) (hd : 1 < (Pencil.packet c P Q i).ncard)
    (hj : j ∈ Pencil.packet c P Q i) : b j ∉ byCols Q := by
  intro hn
  have he := (cell_eq hj).trans ((h.in_single (h.sub i hj)).mp hn)
  change 1 < (cell c (rectangle Q P) i).ncard at hd
  rw [he,Set.ncard_singleton] at hd
  omega

theorem same_level (hi : i ∈ seen c (dy q p)) (hd : (Pencil.packet c P Q i).ncard = 3)
    (hs : fiber b q (Pencil.packet c P Q i) ≤ sink b y Q G) :
    Pencil.packet c P Q i ⊆ level c q y p (ratio c q y p i) := by
  let α := ratio c q y p i
  have he : i ∈ level c q y p α := (level_iff hi).mpr rfl
  have hit := h.hit hi
  intro j hj
  by_cases hn : i = j
  · exact hn ▸ he
  let E := Pencil.packet c P Q i
  have hiE : i ∈ E := in_cell (h.scope.ge hit)
  have he' : (E \ {i,j}).ncard = 1 := by
    rw [Set.ncard_sdiff (show {i,j} ⊆ E by grind),Set.ncard_pair hn,
      show E.ncard = 3 from hd]
  obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp he'
  have hkE : k ∈ E \ {i,j} := hk.ge rfl
  obtain ⟨A,hA,hj',hk'⟩ := h.pair_local hit hj hkE.1 (fun hm => hkE.2 (.inr hm.symm))
  let Z := dy (y - α • q) p
  have hl : Z * A ∈ hull b {j} ⊔ hull b G := by
    rw [← hull_union_eq]
    refine hull_mono _ ?_ (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (.refl _))
    intro l hl
    have hu := ext_input (h.shift α).le hA hl
    refine hu.imp_left fun hn => ?_
    by_contra hm
    have hi' : l ≠ i := fun hh => he.2 (hh ▸ hl.1)
    have hkl := hk.le (show l ∈ E \ {i,j} from ⟨hn,fun hu => hu.elim hi' hm⟩)
    exact hk' ((show l = k from hkl) ▸ hl.2)
  have hm : Z * A ∈ byCols Q ⊔ hull b G := by
    have hF := (h.confined h.basic hA).2
    rw [dy,vecMulVec_mul] at hF
    have hv : dy y (p ᵥ* A) ∈ byCols Q ⊔ hull b G := hs hF
    rw [show Z = dy (y - α • q) p from rfl,dy,vecMulVec_mul,sub_vecMulVec,smul_vecMulVec]
    exact sub_mem hv (smul_mem _ _ (mem_sup_left (dy_cols h.point _)))
  have ht := h.span_inter h.inside_left (hull_mono b (Set.singleton_subset_iff.mpr (h.sub i hj))) hm hl
  rw [single_inter (h.out_cell hit (by rw [hd];decide) hj),bot_sup_eq] at ht
  exact ⟨cell_seen h.basic hi hj,h.ext_hide (h.shift α).le hA (h.sub i)
    (h.range_iso h.basic hi).1 ht (h.sub i hj) hj'⟩

theorem equal_lift (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i))
    (he : Pencil.packet c P Q i ⊆ level c q y p α) :
    dy (y - α • q) r ∈ hull b G := by
  have hh := h.lift_minus hi hr α
  rw [Set.sdiff_eq_empty.mpr he,
    show hull b ∅ = ⊥ from le_bot_iff.mp (hull_le.mpr (by simp)),bot_sup_eq] at hh
  exact hh

theorem level_nonempty (hi : i ∈ seen c (dy q p)) (hr : r ∈ fiber b q (Pencil.packet c P Q i))
    (hr0 : r ≠ 0) (hm : dy (y - α • q) r ∈ hull b G) :
    (Pencil.packet c P Q i ∩ level c q y p α).Nonempty := by
  have hh : dy q r ∈ hull b (Pencil.packet c P Q i ∩ level c q y p α) := h.take hi hr hm
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,show hull b ∅ = ⊥ from le_bot_iff.mp
    (hull_le.mpr (by simp)),Submodule.mem_bot] at hh
  have := dy_rank h.point0 hr0
  rw [hh,rank_zero] at this;omega

theorem level_single (hi : i ∈ seen c (dy q p)) (hb : b i ∈ byCols Q) (he : b i = dy q r)
    (hr0 : r ≠ 0) (hm : dy (y - α • q) r ∈ hull b G) : i ∈ level c q y p α := by
  have hh := (h.in_single (h.hit hi)).mp hb
  have hr : r ∈ fiber b q (Pencil.packet c P Q i) := by
    change dy q r ∈ hull b _
    rw [← he,hh];exact mem_hull _ rfl
  obtain ⟨j,hj,hj'⟩ := h.level_nonempty hi hr hr0 hm
  exact (show j = i from hh.le hj) ▸ hj'

theorem level_pair (hi : i ∈ seen c (dy q p)) (hd : 1 < (Pencil.packet c P Q i).ncard)
    (hr : r ∈ fiber b q (Pencil.packet c P Q i))
    (hr0 : r ≠ 0) (hm : dy (y - α • q) r ∈ hull b G) :
    2 ≤ (Pencil.packet c P Q i ∩ level c q y p α).ncard := by
  have hh : dy q r ∈ hull b (Pencil.packet c P Q i ∩ level c q y p α) := h.take hi hr hm
  have := (Set.ncard_pos (Set.toFinite _)).mpr (h.level_nonempty hi hr hr0 hm)
  by_contra! hbad
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp
    (show (Pencil.packet c P Q i ∩ level c q y p α).ncard = 1 by omega)
  rw [hj] at hh
  have he := single_inter (h.out_cell (h.hit hi) hd (j := j) (hj.ge rfl).1)
  have hz := (Submodule.mem_bot _).mp (he.le (show dy q r ∈ byCols Q ⊓ hull b {j} from
    ⟨dy_cols h.point _,hh⟩))
  have := dy_rank h.point0 hr0
  rw [hz,rank_zero] at this;omega

theorem solo (hi : i ∈ seen c (dy q p)) (hb : b i ∈ byCols Q) :
    ∃ r : V F₃, b i = dy q r ∧ r ≠ 0 ∧ dy (y - ratio c q y p i • q) r ∈ hull b G ∧
      r ∈ sink b y Q G := by
  have he := (h.in_single (h.hit hi)).mp hb
  have hh : b i ∈ (fan q).range := by rw [fan_eq,h.basis];exact hb
  obtain ⟨r,hr⟩ := hh
  change dy q r = b i at hr
  have hr' : r ∈ fiber b q (Pencil.packet c P Q i) := by
    change dy q r ∈ hull b _
    rw [hr,he];exact mem_hull _ rfl
  have hv := h.lift_minus hi hr' (ratio c q y p i)
  have he' : Pencil.packet c P Q i \ level c q y p (ratio c q y p i) = ∅ :=
    Set.sdiff_eq_empty.mpr (he.le.trans (Set.singleton_subset_iff.mpr ((level_iff hi).mpr rfl)))
  rw [he',show hull b ∅ = ⊥ from le_bot_iff.mp (hull_le.mpr (by simp)),bot_sup_eq] at hv
  refine ⟨r,hr.symm,?_,hv,?_⟩
  · intro hn
    exact h.formula.cycle.live22 h.count i (by rw [← hr,dy,hn];simp)
  change dy y r ∈ byCols Q ⊔ hull b G
  have hm := h.lift hi hr';rw [he] at hm
  have hw : hull b {i} ≤ byCols Q := hull_le.mpr (by rintro _ rfl;exact hb)
  exact sup_le_sup hw (le_refl (hull b G)) hm

theorem shift_price (α : F₃) :
    wt c (dy (y - α • q) p) + (level c q y p α).ncard = wt c (dy q p) + G.ncard := by
  let T := seen c (dy q p)
  let U := seen c (dy (y - α • q) p)
  have he : T ∪ U = T ∪ G := by
    have := h.hit;have := h.sub_shift α;have := h.shift α
    unfold T U;grind
  have hh := Set.ncard_sdiff_add_ncard T U
  rw [he,Set.ncard_union_eq (h.disjoint.mono_left h.hit),add_comm] at hh
  exact hh

theorem shift_rank (α : F₃) : (dy (y - α • q) p).rank = 1 := by
  apply dy_rank _ h.along0
  intro hn
  exact h.fresh ((sub_eq_zero.mp hn).symm ▸ smul_mem _ α h.point)

end Oc.Cross

structure Oc.Triplet (a b c : I → M F₃) (t G : Set I) (P Q : Lines F₃) (q y p : V F₃) : Prop
    extends Oc.Cross a b c t G P Q q y p where
  three : G.ncard = 3
  two' : width b G = 2

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem low : wt c (dy q p) = 5 ∨ wt c (dy q p) = 7 := by
  have := h.bound;have := h.three;have := h.cost
  omega

theorem at_level (α : F₃) :
    (level c q y p α).ncard + 5 = wt c (dy q p) + 3 ∨
    (level c q y p α).ncard + 7 ≤ wt c (dy q p) + 3 := by
  have hh := dyad h.caps h.formula.cycle.cycle h.count (h.shift_rank α)
  have hw := h.shift_price α;rw [h.three] at hw
  have hm : wt c (dy (y - α • q) p) ≠ 3 := by
    intro he
    have hs : G = seen c (dy (y - α • q) p) :=
      Set.eq_of_subset_of_ncard_le ((h.shift α).ge.trans Set.sdiff_subset) (he.le.trans h.three.ge)
    have hu := (h.formula.cycle.cycle.gives (s := G) hs.ge).c_width
    rw [h.two',h.shift_rank] at hu;omega
  omega

theorem sink_small : finrank F₃ (sink b y Q G) ≤ 2 := by
  by_contra! hh
  have he : sink b y Q G = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,dimV];exact hh)
  have hs : byCols (Q ⊔ F₃ ∙ y) ≤ byCols Q ⊔ hull b G := by
    rw [cols_sup]
    exact sup_le le_sup_left (cols_ray.mpr fun r => he.ge Submodule.mem_top)
  have hm := (finrank_mono hs).trans (dim_join _ _)
  rw [cols_dim,finrank_sup_span_singleton h.fresh,h.line,cols_dim,h.line,← width,h.two'] at hm
  omega

end Oc.Triplet

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem pen_scalar (hx : X ∈ rectangle Q P) (hi : i ∈ seen c X)
    (hy : Y ∈ rectangle Q P) (ha : A ∈ isol a t (packet c P Q i)) :
    Y * A = (trace (c i * Y) / trace (c i * X)) • (X * A) := by
  let d := trace (c i * Y) / trace (c i * X)
  have he : Y - d • X ∈ rectangle Q P := sub_mem hy (smul_mem _ _ hx)
  have hm : i ∉ seen c (Y - d • X) := by
    intro hn
    exact hn (by rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
      show d * _ = _ from div_mul_cancel₀ _ hi,sub_self])
  have hh := h.zero_on (h.scope.le ⟨_,hx,hi⟩) he hm ha
  rw [Matrix.sub_mul,Matrix.smul_mul] at hh
  exact sub_eq_zero.mp hh

theorem pair_invisible (hx : X ∈ rectangle Q P) (hy : Y ∈ rectangle Q P)
    (hi : i ∈ seen c X) (hi' : i ∉ seen c Y) (hj : j ∈ seen c Y)
    (h₁ : X * A = 0) (h₂ : Y * A = 0) : A ∈ perp (hull a t) := by
  have ha : Apart F₃ Y X := by
    refine ⟨fun hm => hj (by rw [hm,Matrix.mul_zero,trace_zero]),?_⟩
    rintro hm
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hm
    exact hi (by rw [Matrix.mul_smul,trace_smul,not_not.mp hi',smul_zero])
  have hd := Submodule.eq_of_le_of_finrank_eq
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hy) ((span_singleton_le_iff_mem _ _).mpr hx))
    (ha.dim.trans h.dim.symm)
  have hl : rectangle Q P ≤ (LinearMap.mulRight F₃ A).ker := by
    rw [← hd]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₂) ((span_singleton_le_iff_mem _ _).mpr h₁)
  exact h.invisible fun _ hu => hl hu

end Oc.Pencil

namespace Oc.Cross

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Cross a b c t G P Q q y p)
include h

theorem not_shared (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hk : k ∈ seen c (dy q p)) (hij : j ∉ Pencil.packet c P Q i)
    (hki : k ∉ Pencil.packet c P Q i) (hkj : k ∉ Pencil.packet c P Q j)
    (hbk : b k ∈ byCols Q) (hr : b k = dy q r)
    (h₁ : r ∈ fiber b q (Pencil.packet c P Q i))
    (h₂ : r ∈ fiber b q (Pencil.packet c P Q j)) : False := by
  have he := (h.in_single (h.hit hk)).mp hbk
  have h₃ : r ∈ fiber b q (Pencil.packet c P Q k) := by
    change dy q r ∈ hull b _
    rw [← hr,he];exact mem_hull _ rfl
  obtain ⟨A,hA,hA'⟩ := h.recover hi h₁
  obtain ⟨B,hB,hB'⟩ := h.recover hj h₂
  obtain ⟨C,hC,hC'⟩ := h.recover hk h₃
  let X := dy q p
  obtain ⟨Y,hy,_,he'⟩ := h.read (h.hit hi)
  have hi' : i ∉ seen c Y := fun hm => (he'.le hm).2 (in_cell (h.scope.ge (h.hit hi)))
  have hj' := he'.ge ⟨h.hit hj,hij⟩
  let d := trace (c j * Y) / trace (c j * X)
  let e := trace (c k * Y) / trace (c k * X)
  have hd : d ≠ 0 := div_ne_zero hj' hj
  let W := (d-e) • A + e • B - d • C
  have hX : X * W = 0 := by
    unfold X W
    rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      dy,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,hA',hB',hC',← add_smul,sub_add_cancel,sub_self]
  have hY : Y * W = 0 := by
    rw [show W = (d-e) • A + e • B - d • C from rfl,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      h.zero_on (h.hit hi) hy hi' hA,h.pen_scalar h.basic hj hy hB,h.pen_scalar h.basic hk hy hC,
      smul_zero,zero_add,dy,vecMulVec_mul,vecMulVec_mul,hB',hC']
    change e • d • _ - d • e • _ = 0
    rw [smul_comm e d,sub_self]
  have hz := mem_perp_hull.mp (h.pair_invisible h.basic hy hi hi' hj' hX hY) _ (h.hit hk)
  unfold W at hz
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    trace_sub,trace_add,trace_smul,trace_smul,trace_smul,
    mem_perp_hull.mp hA _ ⟨h.hit hk,hki⟩,mem_perp_hull.mp hB _ ⟨h.hit hk,hkj⟩,
    smul_zero,smul_zero,zero_add,zero_sub,neg_eq_zero,smul_eq_mul] at hz
  have hn : C ∈ perp (hull a t) := mem_perp_hull.mpr fun l hl => by
    by_cases hm : l = k
    · rw [hm];exact (mul_eq_zero.mp hz).resolve_left hd
    exact mem_perp_hull.mp hC _ ⟨hl,by rwa [he]⟩
  have hw := h.formula.cycle.cycle.product_disjoint h.hit
    (show seen a C ⊆ tᶜ from fun _ hh hm => hh (mem_perp_hull.mp hn _ hm))
  rw [dy,vecMulVec_mul,hC'] at hw
  exact h.formula.cycle.live22 h.count _ (hr.trans hw)

end Oc.Cross

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem sink_plane (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hk : k ∈ seen c (dy q p))
    (hd : (Pencil.packet c P Q i).ncard = 3) (he : (Pencil.packet c P Q j).ncard = 3)
    (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j))
    (hki : k ∉ Pencil.packet c P Q i) (hkj : k ∉ Pencil.packet c P Q j) :
    finrank F₃ (sink b y Q G) = 2 := by
  have hb := (h.left_three (h.hit hi) (h.hit hj) hd he hu (k := k)
    ⟨h.hit hk,fun hm => hm.elim hki hkj⟩).2
  obtain ⟨r,hr,_,_,hs⟩ := h.solo hk hb
  have hij := Set.disjoint_right.mp hu (in_cell (h.scope.ge (h.hit hj)))
  have ht := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (h.common hi hj hd he hu) (fun hh =>
      h.not_shared hi hj hk hij hki hkj hb hr (hh hs).1 (hh hs).2))
  have hm := dim_inter (fiber b q (Pencil.packet c P Q i)) (fiber b q (Pencil.packet c P Q j))
  rw [h.fiber_rank hi,h.fiber_rank hj,(h.part_three (h.hit hi) hd).1,
    (h.part_three (h.hit hj) he).1,dimV] at hm
  have := h.sink_small;omega

theorem one_in (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hd : (Pencil.packet c P Q i).ncard = 3) (he : (Pencil.packet c P Q j).ncard = 3)
    (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j))
    (hs : finrank F₃ (sink b y Q G) = 2) :
    fiber b q (Pencil.packet c P Q i) ≤ sink b y Q G ∨
    fiber b q (Pencil.packet c P Q j) ≤ sink b y Q G := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  let W := (side b Q (Pencil.packet c P Q i) ⊔ hull b G : Family F₃).comap (fan y)
  have hl : sink b y Q G ≤ W := by
    intro r hr
    exact (sup_le_sup (show byCols Q ≤ side b Q (Pencil.packet c P Q i) from le_sup_left)
      (le_refl (hull b G))) hr
  have hm : x ∈ W := (sup_le_sup
    (show hull b (Pencil.packet c P Q i) ≤ side b Q _ from le_sup_right)
    (le_refl (hull b G))) (h.lift hi hx)
  have hv := finrank_lt_finrank_of_lt (lt_of_le_not_ge hl (fun he => hx' (he hm)))
  have hw : W = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV];omega)
  intro r hr
  have hh := h.span_inter (X := dy y r) (h.side_le i) (h.side_le j)
    (hw.ge Submodule.mem_top)
    ((sup_le_sup (show hull b (Pencil.packet c P Q j) ≤ side b Q _ from le_sup_right)
      (le_refl (hull b G))) (h.lift hj hr))
  rw [h.side_cross (h.hit hi) (h.hit hj) hd he hu] at hh
  exact hh

theorem excludes_pair (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hk : k ∈ seen c (dy q p))
    (hd : (Pencil.packet c P Q i).ncard = 3) (he : (Pencil.packet c P Q j).ncard = 3)
    (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j))
    (hki : k ∉ Pencil.packet c P Q i) (hkj : k ∉ Pencil.packet c P Q j)
    (hs : fiber b q (Pencil.packet c P Q i) ≤ sink b y Q G) : False := by
  let α := ratio c q y p i
  have ha := h.same_level hi hd hs
  have hb := (h.left_three (h.hit hi) (h.hit hj) hd he hu (k := k)
    ⟨h.hit hk,fun hm => hm.elim hki hkj⟩).2
  obtain ⟨r,hr,hr0,_,hr'⟩ := h.solo hk hb
  have hd' := (h.fiber_rank hi).trans (h.part_three (h.hit hi) hd).1
  have he' := (h.fiber_rank hj).trans (h.part_three (h.hit hj) he).1
  have hl := Submodule.eq_of_le_of_finrank_le hs (h.sink_small.trans hd'.ge)
  have hk' := h.level_single hk hb hr hr0 (h.equal_lift hi (hl.ge hr') ha)
  have hD := dim_inter (fiber b q (Pencil.packet c P Q i)) (fiber b q (Pencil.packet c P Q j))
  rw [hd',he',dimV] at hD
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := fiber b q (Pencil.packet c P Q i) ⊓
    fiber b q (Pencil.packet c P Q j)) (by omega)
  have hh := h.level_pair hj (by rw [he];decide) hx.2 hx0 (h.equal_lift hi hx.1 ha)
  let U := Pencil.packet c P Q j ∩ level c q y p α
  have hm := Set.ncard_mono (Set.union_subset
    (Set.union_subset ha (Set.singleton_subset_iff.mpr hk')) (show U ⊆ level c q y p α from
      Set.inter_subset_right))
  have hz : Disjoint (Pencil.packet c P Q i ∪ {k}) U := Set.disjoint_left.mpr
    (fun _ hm hv => hm.elim (fun h => Set.disjoint_left.mp hu h hv.1)
      (fun he => hkj ((show _ = k from he) ▸ hv.1)))
  rw [Set.ncard_union_eq hz,Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hki),
    hd,Set.ncard_singleton] at hm
  have := h.at_level α;have := h.short
  unfold U α at *;omega

theorem single_non (hi : i ∈ t) (hn : i ∉ seen c (dy q p)) :
    Pencil.packet c P Q i ⊆ t \ seen c (dy q p) := by
  intro j hj
  have hh := (cell_eq hj).le (in_cell (h.scope.ge hi))
  exact ⟨h.sub _ hj,fun hm => hn (cell_seen h.basic hm hh)⟩

theorem type_two (hi : i ∈ t) (hj : j ∈ t) (hd : (Pencil.packet c P Q i).ncard = 3)
    (he : (Pencil.packet c P Q j).ncard = 3)
    (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j)) :
    wt c (dy q p) = 5 := by
  refine h.low.resolve_right fun hz => ?_
  unfold wt at hz
  have hN : (t \ seen c (dy q p)).ncard = 1 := by rw [Set.ncard_sdiff h.hit,h.size,hz]
  have hi' : i ∈ seen c (dy q p) := by
    by_contra hm
    have := Set.ncard_mono (h.single_non hi hm);omega
  have hj' : j ∈ seen c (dy q p) := by
    by_contra hm
    have := Set.ncard_mono (h.single_non hj hm);omega
  have hl : Pencil.packet c P Q i ∪ Pencil.packet c P Q j ⊆ seen c (dy q p) :=
    Set.union_subset (cell_seen h.basic hi') (cell_seen h.basic hj')
  obtain ⟨k,hk,hk'⟩ := (Set.ncard_pos (Set.toFinite (seen c (dy q p) \
    (Pencil.packet c P Q i ∪ Pencil.packet c P Q j)))).mp
    (by rw [Set.ncard_sdiff hl,Set.ncard_union_eq hu,hd,he,hz];decide)
  have hki := fun hi => hk' (.inl hi);have hkj := fun hj => hk' (.inr hj)
  have hs := h.sink_plane hi' hj' hk hd he hu hki hkj
  exact (h.one_in hi' hj' hd he hu hs).elim
    (h.excludes_pair hi' hj' hk hd he hu hki hkj) (h.excludes_pair hj' hi' hk he hd hu.symm hkj hki)

end Oc.Triplet

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem missed_cell (hi : i ∈ t) (hx : X ∈ rectangle Q P) (hx0 : X ≠ 0)
    (hi' : i ∉ seen c X) : seen c X = t \ packet c P Q i := by
  let D := cut c (rectangle Q P) i
  have hd : finrank F₃ D = 1 := by
    have := dim_cut c _ (h.scope.ge hi);have := h.dim
    unfold D cut;omega
  have hh : X ∈ D := ⟨hx,not_not.mp hi'⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hh)
    ((finrank_span_singleton hx0).trans hd.symm)
  rw [← h.scope,packet,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)]
  rw [← active_line]
  exact congrArg (active c) he

end Oc.Pencil

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem cut : ∃ i ∈ t, seen c (dy q p) = t \ Pencil.packet c P Q i := by
  have hs : (t \ seen c (dy q p)).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _),Set.ncard_sdiff h.hit,h.size]
    have := h.short;unfold wt at this;omega
  obtain ⟨i,hi,hi'⟩ := hs
  have hn : dy q p ≠ 0 := by
    intro hm
    have := dy_rank h.point0 h.along0;rw [hm,rank_zero] at this;omega
  exact ⟨i,hi,h.missed_cell hi h.basic hn hi'⟩

theorem five_sees (hw : wt c (dy q p) = 5) (hi : i ∈ t) (hb : b i ∈ byCols Q) :
    i ∈ seen c (dy q p) := by
  by_contra hn
  have he := h.missed_cell hi h.basic (by
    intro hm
    have := dy_rank h.point0 h.along0;rw [hm,rank_zero] at this;omega) hn
  rw [wt,he,(h.in_single hi).mp hb,Set.ncard_sdiff_singleton_of_mem hi,h.size] at hw
  omega

theorem large_sees (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) :
    wt c (dy q p) = 7 ∧ Pencil.packet c P Q i ⊆ seen c (dy q p) := by
  obtain ⟨j,hj,he⟩ := h.cut
  have hn : j ∉ Pencil.packet c P Q i := by
    intro hm
    rw [show Pencil.packet c P Q j = Pencil.packet c P Q i from (cell_eq hm).symm] at he
    have := h.low
    rw [wt,he,(h.last_five hi hd).1] at this;omega
  rw [(h.left_five hi hd ⟨hj,hn⟩).1] at he
  exact ⟨by rw [wt,he,Set.ncard_sdiff_singleton_of_mem hj,h.size],
    fun _ hk => he.ge ⟨h.sub _ hk,fun hm => hn ((show _ = j from hm) ▸ hk)⟩⟩

theorem seen_singles : ∃ i ∈ seen c (dy q p), ∃ j ∈ seen c (dy q p),
    i ≠ j ∧ b i ∈ byCols Q ∧ b j ∈ byCols Q := by
  rcases h.pattern with ⟨k,hk,hd⟩|⟨k,hk,l,hl,hd,he,hu⟩
  · have hh := h.large_sees hk hd
    have he : (seen c (dy q p) \ Pencil.packet c P Q k).ncard = 2 := by
      rw [Set.ncard_sdiff hh.2,← wt,hh.1,hd]
    obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (s := seen c (dy q p) \
      Pencil.packet c P Q k)).mp (by rw [he];decide)
    exact ⟨i,hi.1,j,hj.1,hij,(h.left_five hk hd ⟨h.hit hi.1,hi.2⟩).2,
      (h.left_five hk hd ⟨h.hit hj.1,hj.2⟩).2⟩
  have hw := h.type_two hk hl hd he hu
  obtain ⟨i,hi,j,hj,hij,hbi,hbj⟩ := h.singles
  exact ⟨i,h.five_sees hw hi hbi,j,h.five_sees hw hj hbj,hij,hbi,hbj⟩

end Oc.Triplet

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem isolated_value (hi : i ∈ t) (ha : A ∈ isol a t {i})
    (hx : X ∈ rectangle Q P) :
    X * A = (trace (c i * X) * trace (a i * A)) • b i := by
  rw [(h.interior hx).out A,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  intro j hj hji
  rw [mem_perp_hull.mp ha j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

theorem singleton_eval (hi : i ∈ t) (hq : q ∈ Q) (hq0 : q ≠ 0) (he : b i = dy q r)
    (hp : p ∈ P) (ha : A ∈ isol a t {i}) :
    p ᵥ* A = (trace (c i * dy q p) * trace (a i * A)) • r := by
  apply dy_inj hq0
  have hh := h.isolated_value hi ha (dy_rect hq hp)
  rw [he,dy,vecMulVec_mul,dy,← vecMulVec_smul] at hh
  exact hh

theorem single_cut (hi : i ∈ t) (hq : q ∈ Q) (hq0 : q ≠ 0) (he : b i = dy q r)
    (hY : dy z n ∈ FiveOuter.focus b tᶜ G) (hn : n ⬝ᵥ q = 0) (hz : z ⬝ᵥ r ≠ 0)
    (hZ : Z ∈ byRows P) (hv : Z ∈ perp (hull c G)) :
    i ∉ seen c (dy q (n ᵥ* Z)) := by
  obtain ⟨A,hA,hA'⟩ := h.isolated hi
  rw [(h.in_single hi).mp (by rw [he];exact dy_cols hq _)] at hA
  have hh : trace (dy z n * Z * A) = 0 := by
    rw [h.formula.cycle]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ t
    · by_cases hm : j = i
      · subst j
        have h₀ : trace (b i * dy z n) = 0 := by
          rw [he,dy,dy,trace_mul_comm,vecMulVec_mul,trace_vecMulVec]
          simp [vecMul_vecMulVec,hn]
        rw [h₀,zero_mul,zero_mul]
      rw [mem_perp_hull.mp hA j ⟨hj,hm⟩,mul_zero]
    by_cases hg : j ∈ G
    · rw [mem_perp_hull.mp hv j hg,mul_zero,zero_mul]
    rw [mem_perp_hull.mp hY j ⟨hj,hg⟩,zero_mul,zero_mul]
  have hp : n ᵥ* Z ∈ P := rPart_le.mpr hZ ⟨_,rfl⟩
  rw [dy,vecMulVec_mul,vecMulVec_mul,trace_vecMulVec,
    h.singleton_eval hi hq hq0 he hp hA,dotProduct_smul,smul_eq_mul] at hh
  exact fun hm => mul_ne_zero (mul_ne_zero hm hA') hz hh

theorem double_cut (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j) (hq : q ∈ Q) (hq0 : q ≠ 0)
    (he : b i = dy q r) (hf : b j = dy q x) (hY : dy z n ∈ FiveOuter.focus b tᶜ G)
    (hn : n ⬝ᵥ q = 0) (hz : z ⬝ᵥ r ≠ 0) (hz' : z ⬝ᵥ x ≠ 0)
    (hZ : Z ∈ byRows P) (hv : Z ∈ perp (hull c G)) : n ᵥ* Z = 0 := by
  by_contra hm
  have hu : dy q (n ᵥ* Z) ≠ 0 := by
    intro ht
    have := dy_rank hq0 hm;rw [ht,rank_zero] at this;omega
  have hp : n ᵥ* Z ∈ P := rPart_le.mpr hZ ⟨_,rfl⟩
  have hh := h.missed_cell hi (dy_rect hq hp) hu (h.single_cut hi hq hq0 he hY hn hz hZ hv)
  rw [(h.in_single hi).mp (by rw [he];exact dy_cols hq _)] at hh
  exact h.single_cut hj hq hq0 hf hY hn hz' hZ hv (hh.ge ⟨hj,hne.symm⟩)

end Oc.Pencil

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem transverse (hw : wt c (dy q p) = 5) :
    Pencil (flipList b) (flipList a) (flipList c) (seen c (dy q p) ∪ G)
      (Q ⊔ F₃ ∙ y) (F₃ ∙ p) := by
  let D := seen c (dy q p) ∪ G
  let R := Q ⊔ F₃ ∙ y
  let L := F₃ ∙ p
  have hd : finrank F₃ R = 2 := by rw [show R = Q ⊔ F₃ ∙ y from rfl,finrank_sup_span_singleton h.fresh,h.line]
  have hl := finrank_span_singleton (K := F₃) h.along0
  have hh : F₃ ∙ dy q p ⊔ F₃ ∙ dy y p ≤ rectangle R L :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (dy_rect (mem_sup_left h.point)
      (mem_span_singleton_self _))) ((span_singleton_le_iff_mem _ _).mpr
      (dy_rect (mem_sup_right (mem_span_singleton_self _)) (mem_span_singleton_self _)))
  have ha : Apart F₃ (dy q p) (dy y p) := by
    refine ⟨fun hm => ?_,fun hm => ?_⟩
    · have := dy_rank h.point0 h.along0;rw [hm,rank_zero] at this;omega
    obtain ⟨d,hde⟩ := mem_span_singleton.mp hm
    have hq : dy y p ∈ byCols Q := hde ▸ smul_mem _ d h.basic.1
    have hu := cPart_le.mpr hq;rw [cPart_dy h.along0] at hu
    exact h.fresh (hu (mem_span_singleton_self _))
  have he := Submodule.eq_of_le_of_finrank_eq hh
    (by rw [ha.dim,rect_dim hd,show finrank F₃ L = 1 from hl])
  have ht : D.ncard = 8 := by
    rw [show D = seen c (dy q p) ∪ G from rfl,Set.ncard_union_eq (h.disjoint.mono_left h.hit),← wt,hw,h.three]
  refine ⟨h.formula.cycle.flip,h.caps,h.count,hl,hd,ht,?_⟩
  have hu : rectangle L R = turn (rectangle R L) := by
    apply le_antisymm
    · exact fun _ hx => turn_mem.mpr ⟨flip_cols.mpr hx.2,flip_rows.mpr hx.1⟩
    exact fun _ hx => ⟨flip_rows.mp (turn_mem.mp hx).2,flip_cols.mp (turn_mem.mp hx).1⟩
  change active (flipList c) (rectangle L R) = D
  rw [hu,flip_active,← he]
  refine Set.Subset.antisymm ((active_join _ _ _).trans ?_) ?_
  · rw [active_line,active_line];exact Set.union_subset Set.subset_union_left h.sub_seen
  refine Set.union_subset ?_ (h.support'.ge.trans (Set.sdiff_subset.trans ?_))
  · rw [← active_line];exact active_mono _ le_sup_left
  rw [← active_line];exact active_mono _ le_sup_right

theorem transverse_level (hw : wt c (dy q p) = 5)
    (hi : i ∈ level c q y p α) :
    level c q y p α = Pencil.packet (flipList c) (Q ⊔ F₃ ∙ y) (F₃ ∙ p) i := by
  let U := dy (y - α • q) p
  have hU : Uᵀ ∈ rectangle (F₃ ∙ p) (Q ⊔ F₃ ∙ y) :=
    ⟨flip_cols.mpr (dy_rows (mem_span_singleton_self _) _),
      flip_rows.mpr (dy_cols (sub_mem (mem_sup_right (mem_span_singleton_self _))
        (smul_mem _ _ (mem_sup_left h.point))) _)⟩
  have hn : Uᵀ ≠ 0 := by
    intro hm
    have hh : Uᵀ.rank = 1 := (Matrix.rank_transpose _).trans (h.shift_rank α)
    rw [hm,rank_zero] at hh
    omega
  have hh := h.transverse hw
  have he := hh.missed_cell (i := i) (.inl hi.1) hU hn (by rw [seen_transpose];exact hi.2)
  rw [seen_transpose] at he
  have hl := hh.sub i
  have hv := h.shift α
  apply Set.ext
  intro j
  change (j ∈ seen c (dy q p) ∧ j ∉ seen c U) ↔ _
  change seen c U \ t = G at hv
  grind

theorem level_rank (hw : wt c (dy q p) = 5)
    (hd : 2 ≤ (level c q y p α).ncard) :
    (level c q y p α).ncard = 3 ∧ width b (level c q y p α) = 2 := by
  have he : (level c q y p α).ncard = 3 := by have := h.at_level α;omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite (level c q y p α))).mp (by omega)
  have ht := h.transverse_level hw hi
  rw [ht] at he
  have hh := ((h.transverse hw).part_three (.inl hi.1) he).1
  rw [flip_width,← ht] at hh
  exact ⟨by rwa [ht],hh⟩

end Oc.Triplet

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem big_cap (hi : i ∈ t) (hd : (packet c P Q i).ncard = 5)
    (hu : E ⊆ packet c P Q i) (hm : out b Q E ≤ 1) : E.ncard ≤ 2 := by
  let D := t \ packet c P Q i
  have he : out b Q D = 0 := by
    have := (h.split hi).2.2
    rw [(h.part_five hi hd).2.1] at this
    unfold D;omega
  have hv := (read_union b (perp (byCols Q)) D E).trans (show out b Q D + out b Q E ≤ 1 by omega)
  have hh := out_cap h.caps h.formula.cycle h.count h.line hv
  rw [Set.ncard_union_eq (show Disjoint D E from
    Set.disjoint_left.mpr fun _ hj hk => hj.2 (hu hk)),
    show D.ncard = 3 from (h.last_five hi hd).1] at hh
  omega

end Oc.Pencil

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem big_all (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) (r : V F₃) :
    r ∈ fiber b q (Pencil.packet c P Q i) := by
  have he := (h.fiber_rank ((h.large_sees hi hd).2 (in_cell (h.scope.ge hi)))).trans
    (h.part_five hi hd).1
  have hh := Submodule.eq_of_le_of_finrank_eq (le_top (a := fiber b q (Pencil.packet c P Q i)))
    (by rw [finrank_top,dimV];exact he)
  exact hh.ge Submodule.mem_top

theorem big_inside (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5)
    (hj : j ∈ seen c (dy q p)) (hb : b j ∈ byCols Q) (hr : ratio c q y p j = α) :
    b j ∈ hull b (Pencil.packet c P Q i ∩ level c q y p α) ∧
    2 ≤ (Pencil.packet c P Q i ∩ level c q y p α).ncard ∧
      j ∉ Pencil.packet c P Q i := by
  obtain ⟨r,he,hr0,hm,_⟩ := h.solo hj hb
  rw [hr] at hm
  have hh := (h.large_sees hi hd).2 (in_cell (h.scope.ge hi))
  have hl := h.big_all hi hd r
  exact ⟨he.symm ▸ (show dy q r ∈ hull b _ from h.take hh hl hm),
    h.level_pair hh (by rw [hd];decide) hl hr0 hm,
    fun hn => h.out_cell hi (by rw [hd];decide) hn hb⟩

theorem big_diff (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5)
    (hj : j ∈ seen c (dy q p)) (hk : k ∈ seen c (dy q p)) (hne : j ≠ k)
    (hb : b j ∈ byCols Q) (hb' : b k ∈ byCols Q) :
    ratio c q y p j ≠ ratio c q y p k := by
  intro hn
  let α := ratio c q y p k
  let E := Pencil.packet c P Q i ∩ level c q y p α
  obtain ⟨hj',_,hj''⟩ := h.big_inside hi hd hj hb hn
  obtain ⟨hk',_,hk''⟩ := h.big_inside hi hd hk hb' rfl
  have he := h.single_pair (h.hit hj) (h.hit hk) hne
    ((h.in_single (h.hit hj)).mp hb) ((h.in_single (h.hit hk)).mp hb')
  have hh := finrank_mono (show F₃ ∙ b j ⊔ F₃ ∙ b k ≤ port b Q E from
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨hb,hj'⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨hb',hk'⟩))
  rw [he.dim,port] at hh
  have hu : E.ncard ≤ 3 := by
    have hv := Set.ncard_mono (Set.union_subset (show E ⊆ level c q y p α from Set.inter_subset_right)
      (show {j,k} ⊆ level c q y p α from by
        intro l hl
        rcases Set.mem_insert_iff.mp hl with rfl|rfl
        · exact (level_iff hj).mpr hn
        exact (level_iff hk).mpr rfl))
    rw [Set.ncard_union_eq (show Disjoint E {j,k} from
      Set.disjoint_left.mpr fun _ hm ht => ht.elim
        (fun he => hj'' ((show _ = j from he) ▸ hm.1)) (fun he => hk'' ((show _ = k from he) ▸ hm.1))),
      Set.ncard_pair hne] at hv
    have := h.at_level α;have := h.short;omega
  have hs := read_ext b (byCols Q) E
  have := width_le b E
  have hv := h.big_cap hi hd (E := E) Set.inter_subset_left (by unfold Pencil.out;omega)
  have hz : readWidth b (perp (byCols Q)) E = 0 := by omega
  have hl : E.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨l,hl⟩ := hl
  have hm := inactive.mp ((read_zero _ _ _).mp hz hl)
  rw [perp_perp] at hm
  exact h.out_cell hi (by rw [hd];decide) hl.1 hm

theorem solo_cap (hw : wt c (dy q p) = 5) (hs : E ⊆ t) (hl : hull b E ≤ byCols Q) :
    E.ncard ≤ 2 := by
  rcases h.pattern with ⟨i,hi,hd⟩|⟨i,hi,j,hj,hd,he,hu⟩
  · have := (h.large_sees hi hd).1;omega
  have hh : E ⊆ t \ (Pencil.packet c P Q i ∪ Pencil.packet c P Q j) :=
    fun k hk => ⟨hs hk,fun hm => hm.elim
      (fun hh => h.out_cell hi (by rw [hd];decide) hh (hl (mem_hull _ hk)))
      (fun hh => h.out_cell hj (by rw [he];decide) hh (hl (mem_hull _ hk)))⟩
  apply (Set.ncard_mono hh).trans
  rw [Set.ncard_sdiff (Set.union_subset (h.sub i) (h.sub j)),Set.ncard_union_eq hu,h.size,hd,he]

theorem different (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hne : i ≠ j) (hb : b i ∈ byCols Q) (hb' : b j ∈ byCols Q) :
    ratio c q y p i ≠ ratio c q y p j := by
  rcases h.pattern with ⟨k,hk,hd⟩|⟨k,hk,l,hl,hd,he,hu⟩
  · exact h.big_diff hk hd hi hj hne hb hb'
  have hw := h.type_two hk hl hd he hu
  intro hn
  let α := ratio c q y p j
  let E := level c q y p α
  have hi' : i ∈ E := (level_iff hi).mpr hn
  have hj' : j ∈ E := (level_iff hj).mpr rfl
  have hm := h.level_rank hw ((Set.one_lt_ncard_iff (s := E)).mpr ⟨i,j,hi',hj',hne⟩)
  have he := h.single_pair (h.hit hi) (h.hit hj) hne
    ((h.in_single (h.hit hi)).mp hb) ((h.in_single (h.hit hj)).mp hb')
  have hh : F₃ ∙ b i ⊔ F₃ ∙ b j = hull b E :=
    Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi'))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj'))) (he.dim.trans hm.2.symm)
  have ht := h.solo_cap hw (E := E) (fun _ hl => h.hit hl.1)
    (hh.ge.trans (sup_le ((span_singleton_le_iff_mem _ _).mpr hb) ((span_singleton_le_iff_mem _ _).mpr hb')))
  exact (by omega : ¬ 3 ≤ 2) (hm.1.ge.trans ht)

theorem direction (hi : i ∈ seen c (dy q p)) (hj : j ∈ seen c (dy q p))
    (hne : i ≠ j) (hb : b i ∈ byCols Q) (hb' : b j ∈ byCols Q)
    (hr : b i = dy q r) (hx : b j = dy q x) (hr0 : r ≠ 0) : Apart F₃ r x := by
  have he := h.single_pair (h.hit hi) (h.hit hj) hne
    ((h.in_single (h.hit hi)).mp hb) ((h.in_single (h.hit hj)).mp hb')
  refine ⟨hr0,fun hm => he.2 ?_⟩
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hm
  rw [hr,hx,dy,dy,vecMulVec_smul]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem firsts (hα : α ≠ β) : Apart F₃ (y - α • q) (y - β • q) := by
  refine ⟨fun hm => h.fresh ((sub_eq_zero.mp hm).symm ▸ smul_mem _ _ h.point),fun hm => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hm
  have hl : (d-1) • y = (d*α-β) • q := by
    rw [sub_smul,sub_smul,one_smul,mul_smul]
    rw [smul_sub] at hd
    rw [sub_eq_sub_iff_add_eq_add] at hd ⊢
    exact hd.trans (add_comm _ _)
  by_cases hn : d = 1
  · rw [hn,one_mul,sub_self,zero_smul] at hl
    exact (smul_ne_zero (sub_ne_zero.mpr hα) h.point0) hl.symm
  exact h.fresh ((smul_mem_iff _ (sub_ne_zero.mpr hn)).mp (hl.symm ▸ smul_mem _ _ h.point))

end Oc.Triplet

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem far (hi : i ∈ t) (hd : (packet c P Q i).ncard = 5)
    (hj : j ∈ t) (hk : k ∈ t) (hne : j ≠ k)
    (hb : b j ∈ byCols Q) (hb' : b k ∈ byCols Q)
    (hE : E ⊆ packet c P Q i) (hD : D ⊆ packet c P Q i)
    (he : E.ncard = 2) (hd' : D.ncard = 2) (hj' : b j ∈ hull b E) (hk' : b k ∈ hull b D) :
    Disjoint E D := by
  by_contra hn
  have hm := (Set.ncard_pos (Set.toFinite (E ∩ D))).mpr
    (Set.nonempty_iff_ne_empty.mpr (mt Set.disjoint_iff_inter_eq_empty.mpr hn))
  have := Set.ncard_union_add_ncard_inter E D
  have hh : (E ∪ D).ncard ≤ 3 := by omega
  have ha := h.single_pair hj hk hne ((h.in_single hj).mp hb) ((h.in_single hk).mp hb')
  have hl := finrank_mono (show F₃ ∙ b j ⊔ F₃ ∙ b k ≤ port b Q (E ∪ D) from
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨hb,hull_mono b Set.subset_union_left hj'⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨hb',hull_mono b Set.subset_union_right hk'⟩))
  rw [ha.dim,port] at hl
  have hs := read_ext b (byCols Q) (E ∪ D)
  have := width_le b (E ∪ D)
  have := h.big_cap hi hd (Set.union_subset hE hD) (by unfold out;omega)
  have hz : readWidth b (perp (byCols Q)) (E ∪ D) = 0 := by omega
  obtain ⟨l,hL⟩ := (Set.ncard_pos (Set.toFinite E)).mp (by omega)
  have hm := inactive.mp ((read_zero _ _ _).mp hz (Set.mem_union_left D hL))
  rw [perp_perp] at hm
  have ht := (cell_eq (hE hL)).trans ((h.in_single (h.sub i (hE hL))).mp hm)
  change (cell c (rectangle Q P) i).ncard = 5 at hd
  rw [ht,Set.ncard_singleton] at hd
  omega

end Oc.Pencil

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem big_pair (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5)
    (hj : j ∈ seen c (dy q p)) (hb : b j ∈ byCols Q) :
    ∃ E ⊆ Pencil.packet c P Q i, E.ncard = 2 ∧ b j ∈ hull b E := by
  obtain ⟨k,hk,l,hl,hkl,hbk,hbl⟩ := h.seen_singles
  obtain ⟨m,hm,hbm,hjm⟩ : ∃ m ∈ seen c (dy q p), b m ∈ byCols Q ∧ j ≠ m := by
    by_cases hn : j = k
    · exact ⟨l,hl,hbl,hn.symm ▸ hkl⟩
    exact ⟨k,hk,hbk,hn⟩
  let α := ratio c q y p j
  let β := ratio c q y p m
  have hid : α ≠ β := h.different hj hm hjm hb hbm
  have hh : Disjoint (level c q y p α) (level c q y p β) := Set.disjoint_left.mpr
    (fun _ hx hy => hid (((level_iff hx.1).mp hx).symm.trans ((level_iff hy.1).mp hy)))
  have hs := Set.ncard_mono (Set.union_subset
    (show level c q y p α ⊆ seen c (dy q p) from Set.sdiff_subset)
    (show level c q y p β ⊆ seen c (dy q p) from Set.sdiff_subset))
  rw [Set.ncard_union_eq hh,← wt,(h.large_sees hi hd).1] at hs
  have hL (x) (hx : x ∈ seen c (dy q p)) (hbx : b x ∈ byCols Q) :
      3 ≤ (level c q y p (ratio c q y p x)).ncard ∧
      (Pencil.packet c P Q i ∩ level c q y p (ratio c q y p x)).ncard + 1 ≤
        (level c q y p (ratio c q y p x)).ncard := by
    obtain ⟨_,hh,hx'⟩ := h.big_inside hi hd hx hbx rfl
    have hm := Set.ncard_lt_ncard (show
        Pencil.packet c P Q i ∩ level c q y p (ratio c q y p x) ⊂ level c q y p (ratio c q y p x)
      from ⟨Set.inter_subset_right,fun hl => hx' (hl ((level_iff hx).mpr rfl)).1⟩)
    omega
  obtain ⟨hbj,hj',_⟩ := h.big_inside hi hd hj hb rfl
  have := hL _ hj hb;have := hL _ hm hbm
  have := h.at_level α;have := (h.large_sees hi hd).1
  exact ⟨_,Set.inter_subset_left,by unfold α β at *;omega,hbj⟩

theorem singles_across {p' y' : V F₃} (H : Triplet a b c t D P Q q y' p')
    (hj : j ∈ seen c (dy q p)) (hb : b j ∈ byCols Q) : j ∈ seen c (dy q p') := by
  rcases h.pattern with ⟨i,hi,hd⟩|⟨k,hk,l,hl,hd,he,hu⟩
  · by_contra hn
    obtain ⟨k,hk,l,hl,hkl,hbk,hbl⟩ := H.seen_singles
    obtain ⟨E,hE,he,hj'⟩ := h.big_pair hi hd hj hb
    obtain ⟨F,hF,hf,hk'⟩ := H.big_pair hi hd hk hbk
    obtain ⟨W,hW,hw,hl'⟩ := H.big_pair hi hd hl hbl
    have ha := h.far hi hd (h.hit hj) (H.hit hk) (fun hm => hn (hm.symm ▸ hk)) hb hbk
      hE hF he hf hj' hk'
    have hb' := h.far hi hd (h.hit hj) (H.hit hl) (fun hm => hn (hm.symm ▸ hl)) hb hbl
      hE hW he hw hj' hl'
    have hc := h.far hi hd (H.hit hk) (H.hit hl) hkl hbk hbl hF hW hf hw hk' hl'
    have ht := Set.ncard_mono (Set.union_subset (Set.union_subset hE hF) hW)
    rw [Set.ncard_union_eq (Disjoint.union_left hb' hc),Set.ncard_union_eq ha,he,hf,hw,hd] at ht
    omega
  exact H.five_sees (H.type_two hk hl hd he hu) (h.hit hj) hb

theorem same_labels {p' y' : V F₃} (H : Triplet a b c t D P Q q y' p')
    (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) :
    seen c (dy q p) = seen c (dy q p') := by
  apply Set.ext
  intro j
  by_cases hj : j ∈ Pencil.packet c P Q i
  · exact iff_of_true ((h.large_sees hi hd).2 hj) ((H.large_sees hi hd).2 hj)
  exact ⟨fun hm => h.singles_across H hm (h.left_five hi hd ⟨h.hit hm,hj⟩).2,
    fun hm => H.singles_across h hm (h.left_five hi hd ⟨H.hit hm,hj⟩).2⟩

end Oc.Triplet

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

structure Link (a b c : I → M F₃) (t : Set I) (P Q : Lines F₃)
    (q : V F₃) (i j : I) (r x : V F₃) : Prop where
  left : i ∈ t
  right : j ∈ t
  ne : i ≠ j
  first : b i = dy q r
  second : b j = dy q x
  apart : Apart F₃ r x
  sees : ∀ {G : Set I} {y p : V F₃}, Triplet a b c t G P Q q y p →
    i ∈ seen c (dy q p) ∧ j ∈ seen c (dy q p)

theorem Triplet.link (h : Triplet a b c t G P Q q y p) :
    ∃ i j r x, Link a b c t P Q q i j r x := by
  obtain ⟨i,hi,j,hj,hij,hb,hb'⟩ := h.seen_singles
  obtain ⟨r,hr,hr0,_⟩ := h.solo hi hb
  obtain ⟨x,hx,_,_⟩ := h.solo hj hb'
  exact ⟨i,j,r,x,h.hit hi,h.hit hj,hij,hr,hx,h.direction hi hj hij hb hb' hr hx hr0,
    fun h' => ⟨h.singles_across h' hi hb,h.singles_across h' hj hb'⟩⟩

end Oc

namespace Oc.Link

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃} {p' y' : V F₃}
variable (link : Link a b c t P Q q i j r x)
include link

theorem frame (h : Triplet a b c t G P Q q y p) :
    ∃ u v : V F₃, Apart F₃ u v ∧
      (F₃ ∙ u ⊔ F₃ ∙ v = Q ⊔ F₃ ∙ y) ∧ hull b G = F₃ ∙ dy u r ⊔ F₃ ∙ dy v x := by
  obtain ⟨hi,hj⟩ := link.sees h
  have hb : b i ∈ byCols Q := by rw [link.first];exact dy_cols h.point _
  have hb' : b j ∈ byCols Q := by rw [link.second];exact dy_cols h.point _
  obtain ⟨r',hr,_,h₁,_⟩ := h.solo hi hb
  obtain ⟨x',hx,_,h₂,_⟩ := h.solo hj hb'
  obtain rfl : r' = r := dy_inj h.point0 (hr.symm.trans link.first)
  obtain rfl : x' = x := dy_inj h.point0 (hx.symm.trans link.second)
  have he := h.firsts (h.different hi hj link.ne hb hb')
  let u := y - ratio c q y p i • q
  let v := y - ratio c q y p j • q
  have ha : Apart F₃ (dy u r') (dy v x') := by
    refine ⟨fun hm => ?_,fun hm => ?_⟩
    · have := dy_rank he.1 link.apart.1;rw [hm,rank_zero] at this;omega
    have hu := (span_singleton_le_iff_mem _ _).mpr
      (dy_rows (mem_span_singleton_self r') u : dy u r' ∈ byRows (F₃ ∙ r')) hm
    have hv := rPart_le.mpr hu
    rw [rPart_dy he.symm.1] at hv
    exact link.apart.2 (hv (mem_span_singleton_self _))
  refine ⟨u,v,he,Submodule.eq_of_le_of_finrank_eq ?_ ?_,
    (Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
      ((span_singleton_le_iff_mem _ _).mpr h₂)) (ha.dim.trans h.two'.symm)).symm⟩
  · have hm (d : F₃) : y - d • q ∈ Q ⊔ F₃ ∙ y :=
      sub_mem (mem_sup_right (mem_span_singleton_self _)) (smul_mem _ _ (mem_sup_left h.point))
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hm _))
      ((span_singleton_le_iff_mem _ _).mpr (hm _))
  rw [finrank_sup_span_singleton h.fresh,h.line]
  exact he.dim

theorem rows (h : Triplet a b c t G P Q q y p) :
    hull b G ≤ byRows (F₃ ∙ r ⊔ F₃ ∙ x) := by
  obtain ⟨_,_,_,_,he⟩ := link.frame h
  rw [he]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr
    (dy_rows (mem_sup_left (mem_span_singleton_self _)) _)) ((span_singleton_le_iff_mem _ _).mpr
    (dy_rows (mem_sup_right (mem_span_singleton_self _)) _))

end Oc.Link

namespace Oc.Triplet

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
    {α β δ : F₃}
variable (h : Triplet a b c t G P Q q y p)
include h

theorem no_three {p' y' : V F₃} (H : Triplet a b c t D P Q q y' p')
    (J : Triplet a b c t E P Q q γ η)
    (hd : Disjoint G D) (he : Disjoint G E) (hd' : Disjoint D E) : False := by
  obtain ⟨i,j,r,x,link⟩ := h.link
  have hh : hull b {i,j} ≤ byRows (F₃ ∙ r ⊔ F₃ ∙ x) := by
    refine hull_le.mpr fun k hk => ?_
    rcases Set.mem_insert_iff.mp hk with rfl|rfl
    · rw [link.first];exact dy_rows (mem_sup_left (mem_span_singleton_self _)) _
    rw [link.second];exact dy_rows (mem_sup_right (mem_span_singleton_self _)) _
  have hs : hull b ({i,j} ∪ (G ∪ D ∪ E)) ≤ byRows (F₃ ∙ r ⊔ F₃ ∙ x) := by
    rw [hull_union_eq,hull_union_eq,hull_union_eq]
    exact sup_le hh (sup_le (sup_le (link.rows h) (link.rows H)) (link.rows J))
  have hm := h.caps.physical9 h.formula.cycle link.apart.dim hs
  have hD : Disjoint {i,j} (G ∪ D ∪ E) :=
    ((Disjoint.union_right (Disjoint.union_right h.disjoint H.disjoint) J.disjoint).mono_left
      (show {i,j} ⊆ t from by
        intro k hk;rcases Set.mem_insert_iff.mp hk with rfl|rfl
        · exact link.left
        exact link.right))
  rw [Set.ncard_union_eq hD,Set.ncard_pair link.ne,Set.ncard_union_eq (Disjoint.union_left he hd'),
    Set.ncard_union_eq hd,h.three,H.three,J.three] at hm
  omega

theorem col_plane : hull b G ≤ byCols (Q ⊔ F₃ ∙ y) := by
  obtain ⟨i,j,r,x,link⟩ := h.link
  obtain ⟨_,_,_,he,he'⟩ := link.frame h
  rw [he',← he]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr
    (dy_cols (mem_sup_left (mem_span_singleton_self _)) _)) ((span_singleton_le_iff_mem _ _).mpr
    (dy_cols (mem_sup_right (mem_span_singleton_self _)) _))

theorem five_plane (hw : wt c (dy q p) = 5) :
    hull b (seen c (dy q p) ∪ G) ≤ byCols (Q ⊔ F₃ ∙ y) := by
  have hh := (h.transverse hw).widths.2
  rw [turn_hull] at hh
  exact fun X hx => flip_rows.mp (hh.le (show Xᵀ ∈ turn _ from
    turn_mem.mpr (by rw [transpose_transpose];exact hx)))

theorem distinction {p' y' : V F₃} (H : Triplet a b c t D P Q q y' p') (hd : Disjoint G D) :
    y' ∉ Q ⊔ F₃ ∙ y := by
  intro hn
  by_cases hw : wt c (dy q p) = 5
  · have hl : Q ⊔ F₃ ∙ y' ≤ Q ⊔ F₃ ∙ y :=
      sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hn)
    have hm : hull b ((seen c (dy q p) ∪ G) ∪ D) ≤ byCols (Q ⊔ F₃ ∙ y) := by
      rw [hull_union_eq]
      exact sup_le (h.five_plane hw) (fun _ hx => cPart_le.mp ((cPart_le.mpr (H.col_plane hx)).trans hl))
    have hh := h.caps.physical9 h.formula.cycle.flip (P := Q ⊔ F₃ ∙ y)
      (by rw [finrank_sup_span_singleton h.fresh,h.line]) (s := (seen c (dy q p) ∪ G) ∪ D)
      (by rw [turn_hull];exact flip_subset hm)
    rw [Set.ncard_union_eq (Disjoint.union_left (H.disjoint.mono_left h.hit) hd),
      (h.transverse hw).size,H.three] at hh
    omega
  have hs : seen c (dy q p) = seen c (dy q p') := by
    rcases h.pattern with ⟨i,hi,he⟩|⟨i,hi,j,hj,he,he',hu⟩
    · exact h.same_labels H hi he
    exact (hw (h.type_two hi hj he he' hu)).elim
  obtain ⟨i,hi,he⟩ := h.cut
  have hu : i ∉ seen c (dy q p) := fun hm => (he.le hm).2 (in_cell (h.scope.ge hi))
  have ha : dy q p' ∈ F₃ ∙ dy q p := by
    let W := Lemmata.MatmulRank23.Ternary.cut c (rectangle Q P) i
    have hh := dim_cut c _ (h.scope.ge hi)
    have hv : dy q p ∈ W := ⟨h.basic,not_not.mp hu⟩
    have hn' : dy q p ≠ 0 := by
      intro hm;have := dy_rank h.point0 h.along0;rw [hm,rank_zero] at this;omega
    have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hv)
      (by rw [finrank_span_singleton hn'];have := h.dim;unfold W Lemmata.MatmulRank23.Ternary.cut;omega)
    rw [he];exact ⟨H.basic,not_not.mp (show i ∉ seen c (dy q p') by rw [← hs];exact hu)⟩
  have hl := rPart_le.mpr ((span_singleton_le_iff_mem _ _).mpr
    (dy_rows (mem_span_singleton_self p) q : dy q p ∈ byRows (F₃ ∙ p)) ha)
  rw [rPart_dy h.point0] at hl
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp (hl (mem_span_singleton_self p'))
  obtain ⟨z,hz,w,hw,hye⟩ := mem_sup.mp hn
  obtain ⟨δ,rfl⟩ := mem_span_singleton.mp hw
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite D)).mp (by rw [H.three];decide)
  obtain ⟨hm,hk'⟩ := H.support'.ge hk
  have hu : trace (c k * dy z p) = 0 := not_not.mp fun hm => hk' (h.scope.le ⟨_,dy_rect hz h.along,hm⟩)
  have hv : trace (c k * dy y p) = 0 := not_not.mp fun hm =>
    Set.disjoint_right.mp hd hk (h.support'.le ⟨hm,hk'⟩)
  exact hm (by rw [← hye,dy,vecMulVec_smul,add_vecMulVec,smul_vecMulVec,Matrix.mul_smul,trace_smul,
    Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,hu,hv,smul_zero,add_zero,smul_zero])

end Oc.Triplet

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

structure Scene (a b c : I → M F₃) (t : Set I) (P Q : Lines F₃) (q γ : V F₃) : Prop
    extends Pencil a b c t P Q where
  chart : Chart a b c tᶜ (normal P) γ
  base : q ∈ Q
  base0 : q ≠ 0

abbrev excess (c : I → M F₃) (P : Lines F₃) (E : Set I) :=
  byRows P ⊓ perp (hull c E)

omit [Fintype I] in
theorem left_null (hn : n ᵥ* Z = 0) : Z ∈ byCols (normal (F₃ ∙ n)) := by
  apply mem_cols.mpr
  intro i
  apply normal_mem.mpr
  intro x hx
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx
  rw [dotProduct_smul,dotProduct_comm]
  exact smul_eq_zero_of_right _ (congrFun hn i)

end Oc

namespace Oc.Scene

open FiveOuter FyArray

variable {γ η ξ m n f g u' p' y' : V F₃} {W A B C : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R R' Q' L' O : Lines F₃}
variable (h : Scene a b c t P Q q γ)

abbrev grid := h.chart.grid
abbrev depth (R : Lines F₃) := fyDim b tᶜ (h.grid.g R)
abbrev privatePart (R : Lines F₃) := focus b tᶜ (h.grid.g R)
abbrev small (R : Lines F₃) : Prop :=
  ∃ E ⊆ h.grid.g R, ∃ y p, Triplet a b c t E P Q q y p

theorem measure (E : Set I) : h.grid.b E = readWidth c (byRows P) E := by
  rw [grid,h.chart.Wrank,vRank,perp_cols,normal_normal]

theorem length (E : Set I) : h.grid.b E + finrank F₃ (excess c P E) = 6 := by
  have hh := read_sum c (byRows P) E
  rw [rows_dim,h.plane] at hh
  rw [h.measure];exact hh

theorem band (R : Lines F₃) : h.privatePart R ≤ byCols R :=
  h.chart.band_scope (fun _ hi => ⟨hi.1,h.grid.g_le hi⟩)

theorem direction (hR : R ∈ h.grid.points) (hz : z ∈ R) (hz0 : z ≠ 0)
    (hY : Y ∈ h.privatePart R) : ∃ n, Y = dy z n := by
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hz)
    ((finrank_span_singleton hz0).trans (h.grid.point_dim hR).symm)
  have hu : Y ∈ (fan z).range := by rw [fan_eq,he];exact h.band R hY
  obtain ⟨n,hn⟩ := hu
  exact ⟨_,hn.symm⟩

theorem square (hY : dy z n ∈ h.privatePart R) (hn : n ⬝ᵥ q = 0)
    (hr : z ⬝ᵥ r ≠ 0) (hx : z ⬝ᵥ x ≠ 0) (link : Link a b c t P Q q i j r x) :
    excess c P (h.grid.g R) ≤ rectangle (normal (F₃ ∙ n)) P :=
  fun _ hZ => ⟨left_null (h.double_cut link.left link.right link.ne h.base h.base0
    link.first link.second hY hn hr hx hZ.1 hZ.2),hZ.1⟩

theorem rate (hY : dy z n ∈ h.privatePart R) (hn : n ⬝ᵥ q = 0) (hn0 : n ≠ 0)
    (hr : z ⬝ᵥ r ≠ 0) (hx : z ⬝ᵥ x ≠ 0) (link : Link a b c t P Q q i j r x) :
    2 ≤ h.grid.a R := by
  have hh := finrank_mono (h.square hY hn hr hx link)
  rw [rect_dim (plane_normal (finrank_span_singleton hn0)),h.plane] at hh
  have := h.length (h.grid.g R)
  unfold FyArray.a;omega

theorem tilted (hR : R ∈ h.grid.points) (hz : z ∈ R) (hz0 : z ≠ 0) (hd : 2 ≤ h.depth R) :
    ∃ n : V F₃, n ≠ 0 ∧ dy z n ∈ h.privatePart R ∧ n ⬝ᵥ q = 0 := by
  let T := rectangle R (normal Q)
  have he := h.grid.point_dim hR
  have hh : h.privatePart R ⊔ T ≤ byCols R := sup_le (h.band _) inf_le_left
  have ht := finrank_mono hh;rw [cols_dim,he] at ht
  have hv := Submodule.finrank_sup_add_finrank_inf_eq (h.privatePart R) T
  have hu : finrank F₃ T = 2 := pencil_dim_rows he (plane_normal h.line)
  change 2 ≤ finrank F₃ (h.privatePart R) at hd
  obtain ⟨Y,hY,hY0⟩ := nonzero_of_dim (A := h.privatePart R ⊓ T) (by omega)
  obtain ⟨n,rfl⟩ := h.direction hR hz hz0 hY.1
  have hl := rPart_le.mpr hY.2.2
  rw [rPart_dy hz0] at hl
  exact ⟨n,fun hn => hY0 (by rw [dy,hn];simp),hY.1,
    normal_mem.mp (hl (mem_span_singleton_self _)) _ h.base⟩

theorem dependent (_hR : R ∈ h.grid.points) (hX : X ∈ byRows P)
    (hs : seen c X \ t = E) (he : E ⊆ h.grid.g R) (hn : E.Nonempty) :
    3 ≤ E.ncard ∧ width b E < E.ncard := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨A,hA,hA'⟩ := h.support.ge (he hi).1
  have ht : seen c X ∩ seen a A ⊆ E := fun _ hj =>
    hs.le ⟨hj.1,h.support.le ⟨_,hA,hj.2⟩⟩
  have hz : X * A = 0 := perp_cols_mul (by rw [perp_cols,normal_normal];exact hX) hA
  have hv := h.formula.cycle.cycle.inter_relation ht ⟨(hs.ge hi).1,hA'⟩ hz
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (h.formula.cycle.live22 h.count _),← width] at hu
  obtain ⟨j,k,hj,hk,hjk⟩ := (Set.one_lt_ncard_iff (s := E)).mp (hu.trans_lt hv)
  have hh : FiveSwap.Distinct b (h.grid.g R) := by
    rw [← (he hi).2]
    rw [grid,h.chart.g_eq (he hi).1]
    exact h.chart.apart i (he hi).1
  have hm := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk)))
  rw [(hh (he hj) (he hk) hjk).dim,← width] at hm
  exact ⟨hm.trans_lt hv,hv⟩

theorem representative (hR : R ∈ h.grid.points) (hp : 1 ≤ h.grid.p R) :
    ∃ E ⊆ h.grid.g R, ∃ X, Seed a b c t E P Q X ∧ width b E < E.ncard := by
  have ht := h.grid.p_eq R
  change _ + h.grid.b (tᶜ \ h.grid.g R) = h.grid.b tᶜ at ht
  have hh := h.length tᶜ
  have hm := h.length (tᶜ \ h.grid.g R)
  obtain ⟨X,hX,hX'⟩ := outside (A := excess c P (tᶜ \ h.grid.g R))
    (B := excess c P tᶜ) (by omega)
  let E := seen c X \ t
  have hs : E ⊆ h.grid.g R :=
    fun _ hi => by_contra fun hn => hi.1 (mem_perp_hull.mp hX.2 _ ⟨hi.2,hn⟩)
  have hn : E.Nonempty := by
    by_contra hh
    exact hX' ⟨hX.1,mem_perp_hull.mpr (fun j hj => by_contra fun hm => hh ⟨j,hm,hj⟩)⟩
  obtain ⟨he,hb⟩ := h.dependent hR hX.1 rfl hs hn
  have hh := (Set.ncard_mono hs).trans (h.chart.sub_bound hR).1
  exact ⟨E,hs,X,⟨h.toPencil,hX.1,rfl,he,by unfold E at *;omega⟩,hb⟩

theorem small_at_three (hR : R ∈ h.grid.points) (hp : 1 ≤ h.grid.p R) (hm : h.grid.m R = 3) :
    ∃ y p, Triplet a b c t (h.grid.g R) P Q q y p := by
  obtain ⟨E,he,X,hX,hb⟩ := h.representative hR hp
  have ht := hX.length
  have hu := Set.eq_of_subset_of_ncard_le he (hm.le.trans ht)
  subst E
  change (h.grid.g R).ncard = 3 at hm
  obtain ⟨hw,hd⟩ := hX.direct (by omega)
  obtain ⟨y,p,hp⟩ := hX.dyad h.base h.base0 hd
  exact ⟨y,p,hp,hm,hw⟩

theorem width_split (R : Lines F₃) :
    h.depth R + width b (tᶜ \ h.grid.g R) = 9 := by
  rw [add_comm]
  exact dim_perp_hull _ _

theorem separate (hd : h.depth R = width b (h.grid.g R)) :
    (hull b (h.grid.g R) ⊓ hull b (tᶜ \ h.grid.g R) : Family F₃) = ⊥ := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (hull b (h.grid.g R))
    (hull b (tᶜ \ h.grid.g R))
  rw [← hull_union_eq,Set.union_comm,Set.sdiff_union_of_subset (show h.grid.g R ⊆ tᶜ from h.grid.g_in _),
    ← width,h.chart.full,← width,← width,← hd,h.width_split] at hh
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem bright (hR : R ∈ h.grid.points) (hz : z ∈ R) (hz0 : z ≠ 0)
    (hd : h.depth R = width b (h.grid.g R)) (hu : dy u' r ∈ hull b (h.grid.g R))
    (hu0 : u' ≠ 0) (hr0 : r ≠ 0) : z ⬝ᵥ r ≠ 0 := by
  intro hn
  have hh : dy u' r ∈ hull b (tᶜ \ h.grid.g R) := by
    rw [← perp_perp (hull b (tᶜ \ h.grid.g R))]
    refine mem_perp.mpr fun Y hY => ?_
    obtain ⟨n,rfl⟩ := h.direction hR hz hz0 hY
    rw [dy,dy,vecMulVec_mul,trace_vecMulVec]
    simp [vecMul_vecMulVec,dotProduct_comm r z,hn]
  have he := (Submodule.mem_bot _).mp ((h.separate hd).le
    (show dy u' r ∈ hull b (h.grid.g R) ⊓ hull b (tᶜ \ h.grid.g R) from ⟨hu,hh⟩))
  have := dy_rank hu0 hr0
  rw [he,rank_zero] at this;omega

theorem low_depth (hR : R ∈ h.grid.points) (hp : 1 ≤ h.grid.p R) (hm : h.grid.m R = 3) :
    h.depth R ≤ 1 := by
  by_contra! hh
  obtain ⟨y,p,hg⟩ := h.small_at_three hR hp hm
  obtain ⟨i,j,r,x,link⟩ := hg.link
  obtain ⟨u,v,hu,_,he⟩ := link.frame hg
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim (A := R) (h.grid.point_dim hR).ge
  obtain ⟨n,hn0,hY,hn⟩ := h.tilted hR hz hz0 hh
  have hD : h.depth R = width b (h.grid.g R) := (le_antisymm (h.chart.sub_bound hR).2.2.1
    hh).trans hg.two'.symm
  have hr := h.bright hR hz hz0 hD (he.ge (mem_sup_left (mem_span_singleton_self _)))
    hu.1 link.apart.1
  have hx := h.bright hR hz hz0 hD (he.ge (mem_sup_right (mem_span_singleton_self _)))
    hu.symm.1 link.apart.symm.1
  have hl := h.rate hY hn hn0 hr hx link
  have : h.depth R + h.grid.a R ≤ h.grid.m R := (h.chart.g_costs hR).1
  omega

theorem at_five (hk : h.grid.k = 5) (hR : R ∈ h.grid.points) (hp : 1 ≤ h.grid.p R)
    (hm : h.grid.m R = 3) : h.grid.a R = 2 := by
  have ht := h.low_depth hR hp hm
  have hh : h.grid.m R + 9 + h.grid.k ≤ h.depth R + h.grid.a R + tᶜ.ncard := (h.chart.g_costs hR).2.1
  have := h.complement
  have : h.grid.a R ≤ 2 := (h.chart.sub_bound hR).2.1
  omega

end Oc.Scene

end

end Lemmata.MatmulRank23.Ternary
