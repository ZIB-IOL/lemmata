module

public import Lemmata.MatmulRank23.Ternary.SevenExterior4
public import Lemmata.MatmulRank23.Ternary.TriangleTen

/-!
# Nine positions and the two types of square hyperplanes (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem physical9' (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) :
    s.ncard ≤ 9 := by
  apply physical9 hn h.flip hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ha

theorem ruling13 (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) :
    13 ≤ s.ncard := by
  have hh : hull a sᶜ ≤ byRows (normal P) := by
    rw [← perp_cols]
    exact hull_le.mpr fun i hi => mem_perp.mpr (fun X hx =>
      not_ne_iff.mp (fun he => hi (ha ⟨_,hx,he⟩)))
  have := physical9 hn h (plane_normal hp) hh
  have := ncard_parts s
  have := Near.twenty_two h
  omega

theorem ruling13' (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 1) (ha : active a (byRows P) ⊆ s) :
    13 ≤ s.ncard := by
  apply ruling13 hn h.flip hp
  rwa [← turn_rows,flip_active]

theorem four13 (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 13 ≤ s.ncard := by
  by_cases hr : finrank F₃ (rightDirs S) = 3
  · have hc := h.computes ha
    have he := wide_four_lb I hp hl hd hr
    have hh := he.output hc (cols_sends hl)
    rw [cols_dim,hp] at hh
    by_contra! hsmall
    have hu := hc.has_plane hp hl hd
    have heq := Submodule.eq_of_le_of_finrank_le hu (by
      rw [cols_dim,hp];change width c s ≤ 6;omega)
    have := physical9' hn h.cycle.cycle hp heq.ge
    have := he hc
    omega
  have he := rect_bound hp hl
  have ht := (rightDirs S).finrank_le
  rw [dimV] at ht
  have hQ : finrank F₃ (rightDirs S) = 2 := by omega
  exact h.square_support hn hp hQ ((rect_full hp hl (by omega) hQ).symm ▸ ha)

theorem four13' (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (hl : S ≤ byRows P)
    (hd : 4 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 13 ≤ s.ncard := by
  apply four13 hn h.flip hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

/-- A ruling using thirteen positions whose complement carries three
independent tests in the preceding slot. -/
structure Rim (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends RulingFrame a b c s P where
  count : Fintype.card I ≤ 22
  size : s.ncard = 13
  lower : 3 ≤ finrank F₃ (perp (hull c s))

namespace Rim

variable (h : Rim a b c s P)
include h

theorem nine : sᶜ.ncard = 9 := by
  have := Near.twenty_two h.formula
  have := ncard_parts s
  have := h.size
  have := h.count
  omega

theorem width_b : width b s = 9 := h.full
theorem row_block : perp (hull c s) ≤ byRows (normal P) := h.block
theorem inside : hull a sᶜ ≤ byRows (normal P) := h.physical

theorem triple : finrank F₃ (perp (hull c s)) = 3 := by
  refine le_antisymm ?_ h.lower
  by_contra! hh
  have := four13' h.count h.formula.cycle.cycle h.plane h.row_block hh (perp_scope _ _)
  have := h.nine
  omega

theorem width_c : width c s = 6 := by
  have := dim_perp_hull c s
  have := h.triple
  omega

theorem excess : readWidth c (perp (byCols P)) s = 3 := by
  have hh : readWidth c (perp (byCols P)) s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim h.common
  rw [h.line,h.width_c] at hh
  omega

theorem least : LeastSupport a (byCols P) := by
  intro a' b' c' h'
  rw [h.scope,h.size]
  exact ruling13 h.count h' h.line (.refl _)

end Rim

theorem rim_of_short (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P)
    (hs : 9 ≤ s.ncard) (ht : 3 ≤ finrank F₃ (perp (hull c sᶜ))) :
    Rim a b c sᶜ (normal P) := by
  let t := active a (byCols (normal P))
  have hh : t ⊆ sᶜ := by
    unfold t
    rw [← perp_rows]
    exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)
  have he := ruling13 hn h (normal_line hp) (Set.Subset.refl t)
  have := Set.ncard_mono hh
  have := ncard_parts s
  exact ⟨⟨h,normal_line hp,Set.eq_of_subset_of_ncard_le hh (by change sᶜ.ncard ≤ t.ncard;omega)⟩,
    hn,by omega,ht⟩

theorem three_rows (hn : Fintype.card I ≤ 22)
    (h : Formula c a b) (hp : finrank F₃ P = 2) (hl : S ≤ byRows P)
    (hd : 3 ≤ finrank F₃ S) (ha : active c S ⊆ s) (hs : s.ncard ≤ 9) :
    hull a s = byRows P := by
  let L := rightDirs S
  have hv : S ≤ byRows L := right_min.mp le_rfl
  have hm := finrank_mono hv
  rw [rows_dim] at hm
  have hh : L ≤ P := right_min.mpr hl
  have he := finrank_mono hh
  have hL : L = P := by
    apply Submodule.eq_of_le_of_finrank_le hh
    change finrank F₃ P ≤ finrank F₃ L
    by_contra! hsmall
    rw [hp] at hsmall
    have hu : finrank F₃ L = 1 := le_antisymm (Nat.le_of_lt_succ hsmall)
      (Nat.le_of_mul_le_mul_left (show 3 * 1 ≤ 3 * finrank F₃ L from hd.trans hm) (by decide))
    have hv' := Submodule.eq_of_le_of_finrank_le hv (by rw [rows_dim,hu];exact hd)
    have := ruling13' hn h hu (hv' ▸ ha)
    omega
  have he' : byRows L ≤ hull a s := (h.computes ha).right_dirs
  rw [hL] at he'
  have hu := (three_lb I hp (flip_subset hl) (by rwa [turn_dim])).output
    (h.computes ha).flip (rows_sends hl)
  rw [cols_dim,hp,flip_width] at hu
  exact (Submodule.eq_of_le_of_finrank_le he' (by rw [rows_dim,hp];change width a s ≤ 6;omega)).symm

def NoRim (I : Type) [Fintype I] : Prop :=
  ∀ {a b c : I → M F₃} {s : Set I} {P : Lines F₃}, ¬ Rim a b c s P

theorem rim_of_three (hn : Fintype.card I ≤ 22)
    (h : Formula c a b) (hp : finrank F₃ P = 2) (hl : S ≤ byRows P)
    (hd : 3 ≤ finrank F₃ S) (ha : active c S ⊆ s) (hs : s.ncard ≤ 9) :
    Rim a b c sᶜ (normal P) := by
  have he := three_rows hn h hp hl hd ha hs
  have hv := three_lb I hp (flip_subset hl) (by rwa [turn_dim]) (h.computes ha).flip
  apply rim_of_short hn h.cycle hp he.le hv
  refine hd.trans (finrank_mono ?_)
  intro X hx
  exact mem_perp_hull.mpr fun i hi => not_ne_iff.mp (fun hh => hi (ha ⟨_,hx,hh⟩))

theorem triple10 (hr : NoRim I) (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : 3 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  by_contra! hh
  exact hr (rim_of_three hn h.flip hp (flip_subset hl) (by rwa [turn_dim])
    (s := s) (by rwa [flip_active]) (by omega))

namespace Rim

variable (h : Rim a b c s P)
include h

theorem inner_full : active c (perp (hull c s)) = sᶜ := by
  apply Set.eq_of_subset_of_ncard_le (perp_scope _ _)
  rw [h.nine]
  exact three_lb I h.plane (flip_subset h.row_block) (by rw [turn_dim,h.triple])
    (h.formula.cycle.cycle.computes (.refl _)).flip

theorem either : Wide a b c sᶜ (normal P) (perp (hull c s)) ∨
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ perp (hull c s) ≤ byCols Q := by
  by_cases hw : finrank F₃ (leftDirs (perp (hull c s))) = 3
  · exact Or.inl ⟨⟨h.formula,h.count,h.plane,h.inside,h.triple,hw,perp_scope _ _,
      by rw [h.nine];decide⟩⟩
  let Q := leftDirs (perp (hull c s))
  have hq : perp (hull c s) ≤ byCols Q := left_min.mp le_rfl
  have hd : 3 ≤ 2 * finrank F₃ Q := by
    have hu : turn (perp (hull c s)) ≤ rectangle (normal P) Q :=
      le_inf (flip_subset h.row_block) (by rw [← turn_cols];exact flip_subset hq)
    have hh := (finrank_mono hu).trans (rect_upper h.plane Q)
    rwa [turn_dim,h.triple] at hh
  have hQ : finrank F₃ Q = 2 := by
    have he := h.interior.left_dim
    have := width_le_dim b sᶜ
    unfold Q at *
    omega
  exact Or.inr ⟨Q,hQ,hq⟩

theorem reverse (hq : finrank F₃ Q = 2) (ht : perp (hull c s) ≤ byCols Q) :
    Rim (flipList b) (flipList a) (flipList c) s (normal Q) := by
  have hh := rim_of_three h.count h.formula.cycle.cycle.flip hq
    (flip_subset ht) (by rw [turn_dim,h.triple]) (s := sᶜ)
    (by rw [flip_active];exact perp_scope _ _) h.nine.le
  rwa [compl_compl] at hh

end Rim

section

open Hyper Five

theorem rect_bounds (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : active a (rectangle P Q) = s) :
    13 ≤ s.ncard ∧ 7 ≤ width b s ∧ 7 ≤ width c s ∧ width b s + width c s ≤ s.ncard + 1 := by
  have hc := h.computes ha.le
  have hh := (square_lb I hp hq).joint hc ha.ge inf_le_left inf_le_right
  rw [hp,hq] at hh
  have ht := h.square_support hn hp hq ha.le
  refine ⟨ht,?_,?_,by omega⟩
  · by_contra! hsmall
    have := physical9 hn h.cycle hq (Submodule.eq_of_le_of_finrank_le
      (hc.rect_rows hp) (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge
    omega
  by_contra! hsmall
  have := physical9' hn h.cycle.cycle hp (Submodule.eq_of_le_of_finrank_le
    (hc.has_plane hp inf_le_left (by rw [rect_dim hp,hq]))
    (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
  omega

theorem rect_tight (hr : NoRim I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : active a (rectangle P Q) = s) (hw : width b s + width c s = s.ncard + 1) :
    s.ncard - 9 ≤ (s.ncard - 10) * (width b s - 6) ∨
    s.ncard - 9 ≤ (s.ncard - 10) * (width c s - 6) := by
  have := h.square_count (m := 10) hp hq ha hw
    (fun _ hl hd => triple10 hr hn h hp hl hd (.refl _))
    (ruling13 hn h.cycle (normal_line hq) (.refl _))
    (ruling13' hn h.cycle.cycle (normal_line hp) (.refl _))
  omega

theorem square14 (hr : NoRim I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (ha : active a (rectangle P Q) ⊆ s) : 14 ≤ s.ncard := by
  let t := active a (rectangle P Q)
  have he : active a (rectangle P Q) = t := rfl
  by_contra! hsmall
  have ht := Set.ncard_mono ha
  change t.ncard ≤ s.ncard at ht
  obtain ⟨hl,hw,hv,hh⟩ := rect_bounds h hn hp hq he
  have hu' := rect_tight hr h hn hp hq he (by omega)
  rw [show t.ncard = 13 by omega,show width b t = 7 by omega,
    show width c t = 7 by omega] at hu'
  omega

end

theorem caps_of_noRim (hr : NoRim I) (hn : Fintype.card I ≤ 22) :
    CpCaps I where
  physical9 := physical9 hn
  triple10 := triple10 hr hn
  square14 h := square14 hr h hn
  four13 := four13 hn

structure CoordinateFrame (c : I → M F₃) (s : Set I) (P : Lines F₃)
    (J : Axis → I) (T : Axis → M F₃) : Prop where
  outer : ∀ i, J i ∈ s
  rows : ∀ i, T i ∈ byRows (normal P)
  dual : ∀ i j, trace (c (J i) * T j) = if i = j then 1 else 0
  ker : ∀ X ∈ byRows (normal P), (∀ i, trace (c (J i) * X) = 0) → X ∈ perp (hull c s)

theorem Rim.coordinates (h : Rim a b c s P) :
    ∃ J T, CoordinateFrame c s P J T := by
  obtain ⟨t,ht,ht',he⟩ := Panel.basis_pivots c (byRows (normal P)) s
  have hh : readWidth c (byRows (normal P)) t = readWidth c (byRows (normal P)) s := by
    rw [readWidth,he,finrank_top,finrank_pi,Set.fintypeCard_eq_ncard,ht']
  let g : Axis ≃ t := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard,ht',←perp_cols,h.excess])
  have hv (i : Axis) : ∃ X ∈ byRows (normal P), words c t X = Pi.single (g i) 1 :=
    he.ge Submodule.mem_top
  choose T hT hT' using hv
  refine ⟨fun i => (g i).val,T,fun i => ht (g i).property,hT,?_,?_⟩
  · intro i j
    have hu := congrFun (hT' j) (g i)
    simp only [Pi.single_apply,EmbeddingLike.apply_eq_iff_eq] at hu
    exact hu
  intro X hx hk
  apply mem_perp_hull.mpr
  intro i hi
  by_contra hn
  have hu := read_strict ht hx hi hn (fun j hj => by
    obtain ⟨m,hm⟩ := g.surjective ⟨j,hj⟩
    exact (show (g m).val = j from congrArg Subtype.val hm) ▸ hk m)
  exact (ne_of_lt hu) hh

structure Board (I : Type) [Fintype I] where
  a : I → M F₃
  b : I → M F₃
  c : I → M F₃
  s : Set I
  p : V F₃
  nz : p ≠ 0
  rim : Rim a b c s (F₃ ∙ p)
  J : Axis → I
  tests : Axis → M F₃
  frame : CoordinateFrame c s (F₃ ∙ p) J tests

theorem Rim.board (h : Rim a b c s P) : Nonempty (Board I) := by
  obtain ⟨p,hp,rfl⟩ := line_shape h.line
  obtain ⟨J,T,ht⟩ := h.coordinates
  exact ⟨⟨a,b,c,s,p,hp,h,J,T,ht⟩⟩

end

namespace Board

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z E : M F₃} {y z u v q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev P : Lines F₃ := F₃ ∙ h.p
abbrev block := byRows (normal h.P)
abbrev H := perp (hull h.c h.s)
abbrev x (i : I) := h.a i *ᵥ h.p
abbrev w (i : I) : V F₃ := fun m => trace (h.c i * h.tests m)
abbrev product (i : I) := dy (h.x i) (h.w i)
abbrev group (i : I) := Border.part h.a h.P i
abbrev outer (t : Set I) := h.s \ t
abbrev other (i : I) := h.outer (h.group i)
abbrev coords (X : M F₃) : V F₃ := fun m => trace (h.c (h.J m) * X)
abbrev sectionMap : V F₃ →ₗ[F₃] M F₃ := Fintype.linearCombination F₃ h.tests
abbrev B (t : Set I) := hull h.b t
abbrev U (t : Set I) := hull h.a t
abbrev D (t : Set I) := span F₃ (h.w '' t)
abbrev G (t : Set I) := hull h.product t
abbrev d (t : Set I) := finrank F₃ (h.D t)
abbrev dimG (t : Set I) := width h.product t
abbrev dimB (t : Set I) := width h.b t
abbrev dimU (t : Set I) := width h.a t

theorem section_in (v : V F₃) : h.sectionMap v ∈ h.block := by
  rw [sectionMap,Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (h.frame.rows i)

theorem section_eval (i : I) (v : V F₃) :
    trace (h.c i * h.sectionMap v) = h.w i ⬝ᵥ v := by
  rw [sectionMap,Fintype.linearCombination_apply,Finset.mul_sum,trace_sum,dotProduct_comm]
  exact sum_congr rfl fun j _ => by rw [Matrix.mul_smul,trace_smul];rfl

theorem axis_w (m : Axis) : h.w (h.J m) = Pi.single m 1 := by
  ext n
  simp only [w,h.frame.dual,Pi.single_apply,eq_comm]

theorem section_coords (v : V F₃) : h.coords (h.sectionMap v) = v := by
  ext m
  rw [coords,h.section_eval,h.axis_w,single_dotProduct,one_mul]

theorem coords_ker (hx : X ∈ h.block) : h.coords X = 0 ↔ X ∈ h.H :=
  ⟨fun he => h.frame.ker _ hx fun i => congrFun he i,
    fun he => funext fun i => mem_perp_hull.mp he _ (h.frame.outer i)⟩

theorem eval (hi : i ∈ h.s) (hx : X ∈ h.block) :
    trace (h.c i * X) = h.w i ⬝ᵥ h.coords X := by
  have he : X - h.sectionMap (h.coords X) ∈ h.H :=
    h.frame.ker _ (sub_mem hx (h.section_in _)) fun j => by
      rw [mul_sub,trace_sub,sub_eq_zero]
      exact (congrFun (h.section_coords (h.coords X)) j).symm
  have hh := mem_perp_hull.mp he _ hi
  rwa [mul_sub,trace_sub,h.section_eval,sub_eq_zero] at hh

end

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem group_sub (i : I) : h.group i ⊆ h.s := cell_sub_active.trans h.rim.scope.le

theorem point (hi : i ∈ h.s) : i ∈ h.group i := in_cell (h.rim.scope.ge hi)

theorem rest (i : I) :
    active h.a (cut h.a (byCols h.P) i) = h.other i := by
  have ht := active_mono h.a (cut_le (a := h.a) (S := byCols h.P) (i := i))
  rw [other,outer,← h.rim.scope,group,Border.part,cell,Set.sdiff_sdiff_cancel_left ht]

theorem cut_dim (hi : i ∈ h.s) : finrank F₃ (cut h.a (byCols h.P) i) = 2 := by
  have := dim_cut h.a (byCols h.P) (h.rim.scope.ge hi)
  rw [cols_dim,h.rim.line] at this
  unfold cut
  omega

theorem group_cap (hi : i ∈ h.s) : (h.group i).ncard ≤ 5 := by
  have ht := h.rim.formula.panel_pencil_cols h.rim.count h.rim.line cut_le
    (h.cut_dim hi).ge (h.rest i).le
  have := Set.ncard_sdiff_add_ncard_of_subset (h.group_sub i)
  have := h.rim.size
  unfold other outer at ht
  omega

theorem ray_read (i : I) (v : V F₃) : trace (h.a i * dy h.p v) = v ⬝ᵥ h.x i := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem x_ne (hi : i ∈ h.s) : h.x i ≠ 0 := by
  obtain ⟨X,hx,hxi⟩ := h.rim.scope.ge hi
  rw [←fan_image] at hx
  obtain ⟨v,rfl⟩ := hx
  intro hh
  exact hxi (by change trace (_ * dy _ _) = 0;rw [h.ray_read,hh,dotProduct_zero])

theorem group_at : j ∈ h.group i ↔ j ∈ h.s ∧ h.x j ∈ F₃ ∙ h.x i := by
  constructor
  · intro hj
    refine ⟨h.group_sub _ hj,?_⟩
    rw [←normal_normal (F₃ ∙ h.x i)]
    intro v hv
    have hu : dy h.p v ∈ cut h.a (byCols h.P) i :=
      ⟨dy_cols (mem_span_singleton_self _) _,show trace (h.a i * dy h.p v) = 0 by
        rw [h.ray_read];exact hv _ (mem_span_singleton_self _)⟩
    rw [dotProduct_comm,← h.ray_read]
    exact not_ne_iff.mp (fun he => hj.2 ⟨_,hu,he⟩)
  rintro ⟨hj,hx⟩
  refine ⟨h.rim.scope.ge hj,?_⟩
  rintro ⟨X,hX,hx'⟩
  have hh := hX.1
  rw [←fan_image] at hh
  obtain ⟨v,rfl⟩ := hh
  have hv : trace (h.a i * dy h.p v) = 0 := hX.2
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hx
  rw [h.ray_read] at hv
  exact hx' (show trace (h.a j * dy h.p v) = 0 by
    rw [h.ray_read,←ht,dotProduct_smul,hv,smul_zero])

theorem D_le : h.D t ≤ L ↔ ∀ i ∈ t, h.w i ∈ L := by
  rw [D,span_le]
  exact ⟨fun h i hi => h ⟨_,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩;exact h i hi⟩

theorem mem_D (hi : i ∈ t) : h.w i ∈ h.D t := h.D_le.mp le_rfl _ hi

theorem D_mono (ht : t ⊆ g) : h.D t ≤ h.D g := h.D_le.mpr fun _ hi => h.mem_D (ht hi)

def sample (t : Set I) : V F₃ →ₗ[F₃] (t → F₃) where
  toFun v i := h.w i ⬝ᵥ v
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => dotProduct_smul _ _ _

theorem sample_ker (t : Set I) : (h.sample t).ker = normal (h.D t) := by
  ext v
  constructor
  · intro hv
    have hh : h.D t ≤ normal (F₃ ∙ v) := by
      refine h.D_le.mpr fun i hi => ?_
      rw [dot_at_line,dotProduct_comm]
      exact congrFun (LinearMap.mem_ker.mp hv) ⟨i,hi⟩
    exact fun z hz => (dotProduct_comm _ _).trans (hh hz _ (mem_span_singleton_self _))
  intro hv
  exact LinearMap.mem_ker.mpr (funext fun i =>
    (dotProduct_comm _ _).trans (hv _ (h.mem_D i.property)))

theorem sample_range (ht : t ⊆ h.s) :
    (h.sample t).range = h.block.map (words h.c t) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,h.section_in v,funext fun i => h.section_eval i v⟩
  rintro _ ⟨X,hx,rfl⟩
  exact ⟨_,funext fun i => (h.eval (ht i.property) hx).symm⟩

theorem dim_D (ht : t ⊆ h.s) : h.d t = readWidth h.c h.block t := by
  have hh := (h.sample t).finrank_range_add_finrank_ker
  rw [h.sample_ker,h.sample_range ht,dimV] at hh
  have he := normal_dim (h.D t)
  exact Nat.add_right_cancel (he.trans hh.symm)

theorem d_full : h.d h.s = 3 := by
  rw [h.dim_D Set.Subset.rfl,block,←perp_cols]
  exact h.rim.excess

end Board

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

def Mutual (a b : I → M F₃) (s : Set I) :=
  ∀ X, synth a s (words b s X) = 0

theorem pair_dot_word (a : I → M F₃) (s : Set I) (f : s → F₃) (X : M F₃) :
    trace (synth a s f * X) = f ⬝ᵥ words a s X := by
  rw [synth,Fintype.linearCombination_apply,Finset.sum_mul,trace_sum]
  exact sum_congr rfl fun j _ => by rw [Matrix.smul_mul,trace_smul];rfl

namespace Mutual

variable (h : Mutual a b s)
include h

theorem opposite : Mutual b a s := by
  intro X
  have hh : synth b s (words a s X) ∈ perp (⊤ : Family F₃) := by
    refine mem_perp.mpr fun Y _ => ?_
    rw [pair_dot_word,dotProduct_comm,←pair_dot_word,h,zero_mul]
    exact trace_zero _ _
  have perp_top : perp (⊤ : Family F₃) = ⊥ := Submodule.finrank_eq_zero.mp (by
    have := perp_dim (⊤ : Family F₃)
    rw [finrank_top,dimM] at this
    omega)
  rwa [perp_top,Submodule.mem_bot] at hh

theorem range : (words b s).range ≤ (synth a s).ker := by
  rintro _ ⟨X,rfl⟩
  exact h X

theorem dims : width b s + width a s ≤ s.ncard := by
  have he := finrank_mono h.range
  rw [LinearMap.range_eq_map] at he
  change readWidth b ⊤ s ≤ _ at he
  rw [read_top] at he
  have := synth_dim a s
  omega

theorem sum (X : M F₃) :
    ∑ i ∈ s.toFinset, trace (b i * X) • a i = 0 := by
  rw [Finset.sum_subtype _ (fun i => Set.mem_toFinset) (f := fun i => trace (b i * X) • a i)]
  have he := h X
  rw [synth,Fintype.linearCombination_apply] at he
  exact he

theorem short (ht : t ⊆ s) (hx : X ∈ perp (hull b (s \ t))) :
    synth a t (words b t X) = 0 := by
  have he : ∑ i ∈ t.toFinset, trace (b i * X) • a i =
      ∑ i ∈ s.toFinset, trace (b i * X) • a i := by
    refine Finset.sum_subset (fun i hi => Set.mem_toFinset.mpr (ht (Set.mem_toFinset.mp hi))) ?_
    intro i hi hn
    rw [mem_perp_hull.mp hx i ⟨Set.mem_toFinset.mp hi,fun hh => hn (Set.mem_toFinset.mpr hh)⟩,
      zero_smul]
  rw [h.sum X,Finset.sum_subtype _ (fun i => Set.mem_toFinset)
    (f := fun i => trace (b i * X) • a i)] at he
  rw [synth,Fintype.linearCombination_apply]
  exact he

theorem bound (ht : t ⊆ s) :
    width a t + width b s ≤ t.ncard + width b (s \ t) := by
  have hl : (perp (hull b (s \ t))).map (words b t) ≤ (synth a t).ker := by
    rintro _ ⟨X,hx,rfl⟩
    exact h.short ht hx
  have hm := finrank_mono hl
  change readWidth b (perp (hull b (s \ t))) t ≤ _ at hm
  have he := read_drop b ⊤ s (s \ t)
  rw [read_top,read_top,top_inf_eq,Set.sdiff_sdiff_cancel_left ht] at he
  have := synth_dim a t
  omega

theorem exact (ht : t ⊆ s) (he : width a s + width b s = s.ncard) :
    width a t + width b s = t.ncard + width b (s \ t) := by
  have hv := h.opposite.bound (Set.sdiff_subset (s := s) (t := t))
  rw [Set.sdiff_sdiff_cancel_left ht] at hv
  have := h.bound ht
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

end Mutual

end

namespace Board

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem x_inside (hi : i ∉ h.s) : h.x i = 0 := by
  apply dotProduct_eq_zero
  intro v
  have he : dy h.p v ∈ byCols h.P := dy_cols (mem_span_singleton_self _) v
  rw [dotProduct_comm,← h.ray_read]
  exact not_ne_iff.mp (fun hh => hi (h.rim.scope.le ⟨_,he,hh⟩))

theorem block_zero (hx : X ∈ h.block) : X *ᵥ h.p = 0 := by
  ext i
  exact (mem_rows.mp hx i) _ (mem_span_singleton_self _)

theorem cancellation (hx : X ∈ h.block) (Y : M F₃) :
    ∑ i ∈ h.s.toFinset, (trace (h.b i * Y) * trace (h.c i * X)) • h.x i = 0 := by
  have he : (Y * X) *ᵥ h.p = 0 := by rw [← mulVec_mulVec,h.block_zero hx,mulVec_zero]
  rw [h.rim.formula.cycle.output,sum_mulVec] at he
  rw [← he,Finset.sum_subset (Finset.subset_univ h.s.toFinset)
    (f := fun i => (trace (h.b i * Y) * trace (h.c i * X)) • h.x i)
    (by intro i _ hi;rw [h.x_inside (fun hh => hi (Set.mem_toFinset.mpr hh)),smul_zero])]
  exact sum_congr rfl fun _ _ => (smul_mulVec _ _ _).symm

theorem coupled : Mutual h.product h.b h.s := by
  intro Y
  rw [synth,Fintype.linearCombination_apply]
  change ∑ i : h.s, trace (h.b i * Y) • h.product i = 0
  rw [← Finset.sum_subtype h.s.toFinset (fun i => Set.mem_toFinset)
    (f := fun i => trace (h.b i * Y) • h.product i)]
  ext m n
  have he := congrFun (h.cancellation (h.frame.rows n) Y) m
  rw [Finset.sum_apply,Pi.zero_apply] at he
  rw [Matrix.sum_apply,Matrix.zero_apply,← he]
  exact sum_congr rfl fun i _ => by
    change trace (h.b i * Y) * (h.x i m * h.w i n) = (trace (h.b i * Y) * h.w i n) * h.x i m
    ring

theorem four : h.dimG h.s ≤ 4 := by
  have he := h.coupled.dims
  rw [h.rim.width_b,h.rim.size] at he
  unfold dimG
  omega

theorem short_bound (ht : t ⊆ h.s) :
    h.dimB t + h.dimG h.s ≤ t.ncard + h.dimG (h.outer t) := h.coupled.opposite.bound ht

theorem product_dy (i : I) (y z : V F₃) :
    trace (h.product i * dy y z) = (h.w i ⬝ᵥ y) * (h.x i ⬝ᵥ z) := by
  rw [product,dy,dy,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul]

theorem projected_bound (ht : t ⊆ h.s)
    (hu : ∀ i ∈ t, ∃ z, h.x i ⬝ᵥ z ≠ 0 ∧ ∀ y, dy y z ∈ S) :
    h.d t ≤ readWidth h.product S t := by
  obtain ⟨g,hg,hg',he⟩ := Panel.basis_pivots h.product S t
  have hh : readWidth h.product S g = readWidth h.product S t := by
    rw [readWidth,he,finrank_top,finrank_pi,Set.fintypeCard_eq_ncard,hg']
  have hv : h.D t ≤ h.D g := by
    refine h.D_le.mpr fun i hi => ?_
    obtain ⟨z,hz,hz'⟩ := hu i hi
    rw [←normal_normal (h.D g)]
    intro y hy
    by_contra hn
    have hc : i ∈ seen h.product (dy y z) := by
      change trace _ ≠ 0
      rw [h.product_dy]
      exact mul_ne_zero hn hz
    refine (ne_of_lt (read_strict hg (hz' y) hi hc ?_)) hh
    intro j hj
    rw [h.product_dy,dotProduct_comm (h.w j),hy _ (h.mem_D hj),zero_mul]
  have hl := finrank_mono hv
  change h.d t ≤ h.d g at hl
  rw [h.dim_D (hg.trans ht)] at hl
  exact hl.trans ((read_le _ _ _).trans hg'.le)

theorem product_ge (ht : t ⊆ h.s) : h.d t ≤ h.dimG t := by
  rw [dimG,←read_top]
  refine h.projected_bound ht fun i hi => ?_
  obtain ⟨z,hz⟩ := dual_vector (h.x_ne (ht hi))
  exact ⟨_,hz ▸ one_ne_zero,fun _ => Submodule.mem_top⟩

theorem three : 3 ≤ h.dimG h.s := h.d_full.ge.trans (h.product_ge Set.Subset.rfl)

theorem group_rank (i : I) : h.dimG (h.group i) = h.d (h.group i) := by
  refine le_antisymm ?_ (h.product_ge (h.group_sub _))
  have hl : h.G (h.group i) ≤ (h.D (h.group i)).map (fan (h.x i)) := by
    refine hull_le.mpr fun j hj => ?_
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (h.group_at.mp hj).2
    refine ⟨_,smul_mem _ t (h.mem_D hj),?_⟩
    change dy (h.x i) (t • h.w j) = dy (h.x j) (h.w j)
    rw [←ht,dy,dy,vecMulVec_smul,smul_vecMulVec]
  exact (finrank_mono hl).trans (finrank_map_le _ _)

theorem other_vec (hj : j ∈ h.other i) :
    ∃ z, h.x j ⬝ᵥ z ≠ 0 ∧ z ∈ normal (F₃ ∙ h.x i) := by
  by_contra! hh
  refine hj.2 (h.group_at.mpr ⟨hj.1,?_⟩)
  rw [←normal_normal (F₃ ∙ h.x i)]
  exact fun z hz => by_contra fun he => hh z he hz

theorem drop (ht : t ⊆ h.s) (i : I) :
    h.d (t \ h.group i) + h.d (t ∩ h.group i) ≤ h.dimG t := by
  let L := byCols (F₃ ∙ h.x i)
  have he : h.d (t \ h.group i) ≤ readWidth h.product (perp L) t := by
    refine le_trans ?_ (read_mono _ _ (Set.sdiff_subset (s := t) (t := h.group i)))
    refine h.projected_bound (Set.sdiff_subset.trans ht) fun j hj => ?_
    obtain ⟨z,hz,hz'⟩ := h.other_vec (show j ∈ h.other i from ⟨ht hj.1,hj.2⟩)
    exact ⟨_,hz,fun _ => by rw [perp_cols];exact dy_rows hz' _⟩
  have hh : h.G (t ∩ h.group i) ≤ L ⊓ h.G t :=
    le_inf (hull_le.mpr fun _ hj => dy_cols (h.group_at.mp hj.2).2 _)
      (hull_mono _ Set.inter_subset_left)
  have hv := (h.product_ge (Set.inter_subset_left.trans ht)).trans (finrank_mono hh)
  exact (Nat.add_le_add he hv).trans (read_ext h.product L t).le

theorem drop_full (i : I) : h.d (h.other i) + h.d (h.group i) ≤ h.dimG h.s := by
  have hh := h.drop Set.Subset.rfl i
  rwa [Set.inter_eq_self_of_subset_right (h.group_sub _)] at hh

theorem remain_bound (ht : t ⊆ h.s) (L : Lines F₃) :
    h.d t ≤ readWidth h.product (perp (byRows L)) t + finrank F₃ L := by
  let S := perp (byRows L)
  obtain ⟨g,hg,hg',he⟩ := Panel.basis_pivots h.product S t
  have hh : readWidth h.product S g = readWidth h.product S t := by
    rw [readWidth,he,finrank_top,finrank_pi,Set.fintypeCard_eq_ncard,hg']
  have hv : h.D t ≤ h.D g ⊔ L := by
    refine h.D_le.mpr fun i hi => ?_
    obtain ⟨z,hz⟩ := dual_vector (h.x_ne (ht hi))
    rw [←normal_normal (h.D g ⊔ L)]
    intro y hy
    by_contra hn
    have hc : i ∈ seen h.product (dy y z) := by
      change trace _ ≠ 0
      rw [h.product_dy,hz,mul_one]
      exact hn
    have hm : dy y z ∈ S := by
      unfold S
      rw [perp_rows]
      exact dy_cols (normal_mem.mpr fun _ h => hy _ (mem_sup_right h)) _
    refine (ne_of_lt (read_strict hg hm hi hc ?_)) hh
    intro j hj
    rw [h.product_dy,dotProduct_comm (h.w j),hy _ (mem_sup_left (h.mem_D hj)),zero_mul]
  have hl := (finrank_mono hv).trans (dim_join _ _)
  have he' : h.d g ≤ readWidth h.product S t := by
    rw [h.dim_D (hg.trans ht)]
    exact (read_le _ _ _).trans hg'.le
  exact hl.trans (Nat.add_le_add_right he' _)

theorem product_rows (t : Set I) : h.G t ≤ byRows (h.D t) :=
  hull_le.mpr fun _ hi => dy_rows (h.mem_D hi) _

theorem excess_mono (ht : t ⊆ g) (hg : g ⊆ h.s) :
    h.d g + h.dimG t ≤ h.dimG g + h.d t := by
  have hh : h.dimG t ≤ finrank F₃ (byRows (h.D t) ⊓ h.G g : Family F₃) :=
    finrank_mono (le_inf (h.product_rows _) (hull_mono _ ht))
  have he := Nat.add_le_add (h.remain_bound hg (h.D t)) hh
  rw [add_right_comm _ (finrank F₃ (h.D t)),read_ext] at he
  exact he

theorem minimal (ht : t ⊆ g) (hg : g ⊆ h.s) (hh : h.dimG g = h.d g) :
    h.dimG t = h.d t := by
  have he := h.excess_mono ht hg
  rw [hh] at he
  exact le_antisymm (Nat.le_of_add_le_add_left he) (h.product_ge (ht.trans hg))

abbrev localWords (i : I) := normal (h.D (h.other i))
abbrev privateDim (i : I) := finrank F₃ (h.localWords i)
def shared (i : I) := h.privateDim i < h.d (h.group i)
def direct (i : I) := h.dimG (h.other i) + h.d (h.group i) = h.dimG h.s
def directAll := ∀ i ∈ h.s, h.direct i

theorem private_eq (i : I) : h.d (h.other i) + h.privateDim i = 3 :=
  normal_dim _

theorem private_bounds (i : I) :
    h.privateDim i ≤ h.d (h.group i) ∧ h.d (h.group i) ≤ h.privateDim i + 1 := by
  have he := h.drop_full i
  have hh := h.private_eq i
  have ht := h.four
  have hu : 3 ≤ h.d (h.other i) + h.d (h.group i) := by
    refine h.d_full.ge.trans ?_
    rw [h.dim_D Set.sdiff_subset,h.dim_D (h.group_sub _),h.dim_D Set.Subset.rfl]
    have hv := read_union h.c h.block (h.other i) (h.group i)
    rwa [other,outer,Set.sdiff_union_of_subset (h.group_sub _)] at hv
  omega

theorem rank_low (i : I) :
    h.dimG h.s ≤ h.dimG (h.other i) + h.d (h.group i) := by
  rw [← h.group_rank]
  have hv := width_union h.product (h.other i) (h.group i)
  rwa [other,outer,Set.sdiff_union_of_subset (h.group_sub _)] at hv

theorem private_direct (i : I) (hn : ¬ h.shared i) : h.direct i := by
  have hh := h.private_eq i
  have hu := h.excess_mono (show h.other i ⊆ h.s from Set.sdiff_subset) Set.Subset.rfl
  rw [h.d_full] at hu
  have he := h.rank_low i
  unfold shared at hn
  unfold direct
  omega

theorem shared_minimal (hi : h.shared i) (hd : h.direct i) :
    h.dimG (h.other i) = h.d (h.other i) := by
  have he := h.four
  have ht := h.private_eq i
  have hu := h.product_ge (show h.other i ⊆ h.s from Set.sdiff_subset)
  unfold shared at hi
  unfold direct at hd
  omega

theorem group_eq (hj : j ∈ h.group i) : h.group i = h.group j := cell_eq hj

theorem group_disjoint (hj : j ∉ h.group i) : Disjoint (h.group i) (h.group j) :=
  distinct_cells hj

theorem group_other (hj : j ∉ h.group i) : h.group j ⊆ h.other i :=
  fun _ hk => ⟨h.group_sub _ hk,fun hi => Set.disjoint_left.mp (h.group_disjoint hj) hi hk⟩

theorem direct_all (hi : h.shared i) (hd : h.direct i) : h.directAll := by
  intro j _
  by_cases hj : j ∈ h.group i
  · have hh := h.group_eq hj
    unfold direct other
    rw [← hh]
    exact hd
  have he := h.shared_minimal hi hd
  have ht : h.other i ⊆ h.s := Set.sdiff_subset
  have hh := h.drop ht j
  rw [Set.inter_eq_self_of_subset_right (h.group_other hj),
    ←h.minimal Set.sdiff_subset ht he] at hh
  have hv : h.dimG (h.other j) ≤ h.dimG (h.other i \ h.group j) + h.d (h.group i) := by
    refine le_trans (width_mono h.product (t := (h.other i \ h.group j) ∪ h.group i) ?_) ?_
    · intro k hk
      by_cases hg : k ∈ h.group i
      · exact Or.inr hg
      exact Or.inl ⟨⟨hk.1,hg⟩,hk.2⟩
    rw [← h.group_rank]
    exact width_union _ _ _
  have := h.rank_low j
  unfold direct at hd ⊢
  omega

theorem large (hi : h.shared i) : h.dimG h.s = 4 := by
  have := h.private_eq i
  have := h.drop_full i
  have := h.four
  unfold shared at hi
  omega

theorem has_shared (hn : ¬ h.directAll) : ∃ i ∈ h.s, h.shared i := by
  by_contra! hh
  exact hn fun i hi => h.private_direct i (hh i hi)

theorem dependent_four (hn : ¬ h.directAll) : h.dimG h.s = 4 := by
  obtain ⟨_,_,hi⟩ := h.has_shared hn
  exact h.large hi

theorem b_full : h.dimB h.s = 9 := h.rim.width_b

theorem total : h.s.ncard = 13 := h.rim.size

theorem cardinal (ht : t ⊆ h.s) : (h.outer t).ncard + t.ncard = 13 :=
  (Set.ncard_sdiff_add_ncard_of_subset ht).trans h.total

theorem exact_at (he : h.dimG h.s = 4) (ht : t ⊆ h.s) :
    h.dimB t + 4 = t.ncard + h.dimG (h.outer t) := by
  have hh : width h.b h.s + width h.product h.s = h.s.ncard := by
    change h.dimB h.s + h.dimG h.s = _
    rw [h.b_full,he,h.total]
  rw [←he]
  exact h.coupled.opposite.exact ht hh

theorem other_eq (he : h.dimG h.s = 4) (i : I) :
    h.dimB (h.other i) + (h.group i).ncard = 9 + h.d (h.group i) := by
  have hh := h.exact_at he (show h.other i ⊆ h.s from Set.sdiff_subset)
  have ht : h.outer (h.other i) = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub i)
  rw [ht,h.group_rank] at hh
  have hu : (h.other i).ncard + (h.group i).ncard = 13 := h.cardinal (h.group_sub _)
  omega

theorem short_eq (he : h.dimG h.s = 4) (hd : h.direct i) :
    h.dimB (h.group i) + h.d (h.group i) = (h.group i).ncard := by
  have hh : h.dimB (h.group i) + 4 = (h.group i).ncard + h.dimG (h.other i) :=
    h.exact_at he (h.group_sub i)
  unfold direct at hd
  omega

theorem dependent_eq (hn : ¬ h.directAll) (hi : h.shared i) :
    h.dimB (h.group i) + h.privateDim i = (h.group i).ncard := by
  have hh : h.dimB (h.group i) + 4 = (h.group i).ncard + h.dimG (h.other i) :=
    h.exact_at (h.dependent_four hn) (h.group_sub i)
  have hd : ¬ h.direct i := fun hv => hn (h.direct_all hi hv)
  have he := h.excess_mono (show h.other i ⊆ h.s from Set.sdiff_subset) Set.Subset.rfl
  rw [h.d_full,h.dependent_four hn] at he
  have ht := h.rank_low i
  have hp := h.private_eq i
  have := h.private_bounds i
  have := h.large hi
  unfold direct at hd
  omega

theorem private_cost (i : I) :
    h.dimB (h.group i) + h.privateDim i ≤ (h.group i).ncard := by
  have he : h.dimB (h.group i) + h.dimG h.s ≤ (h.group i).ncard + h.dimG (h.other i) :=
    h.short_bound (h.group_sub _)
  have ht := h.excess_mono (show h.other i ⊆ h.s from Set.sdiff_subset) Set.Subset.rfl
  have := h.private_eq i
  have := h.d_full
  omega

theorem other_cost (i : I) :
    h.dimB (h.other i) + (h.group i).ncard + h.dimG h.s ≤ 13 + h.d (h.group i) := by
  have hh := h.short_bound (show h.other i ⊆ h.s from Set.sdiff_subset)
  have ht : h.outer (h.other i) = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub i)
  rw [ht,h.group_rank] at hh
  have hu : (h.other i).ncard + (h.group i).ncard = 13 := h.cardinal (h.group_sub _)
  omega

theorem b_total (i : I) : h.dimB (h.group i) + h.dimB (h.other i) ≤ 10 := by
  have := h.private_cost i
  have hh := h.other_cost i
  have := h.drop_full i
  have := h.private_eq i
  omega

theorem b_direct (he : h.dimG h.s = 4) (hd : h.direct i) :
    h.dimB (h.group i) + h.dimB (h.other i) = 9 := by
  have := h.short_eq he hd
  have := h.other_eq he i
  omega

theorem d_zero : h.d t = 0 ↔ ∀ i ∈ t, h.w i = 0 := by
  rw [d,Submodule.finrank_eq_zero,← le_bot_iff,h.D_le]
  simp

abbrev observe (i : I) (t : Set I) := (h.B t).map (evalColumn (h.x i))

theorem other_rows (i : I) : byRows (normal (F₃ ∙ h.x i)) ≤ h.B (h.other i) := by
  let T := cut h.a (byCols h.P) i
  have he : normal (F₃ ∙ h.x i) ≤ rightDirs T := by
    intro z hz
    refine (dy_rows_iff h.nz).mp (right_min.mp le_rfl (show dy h.p z ∈ T from ?_))
    exact ⟨dy_cols (mem_span_singleton_self _) _,show trace (h.a i * dy h.p z) = 0 by
      rw [h.ray_read];exact hz _ (mem_span_singleton_self _)⟩
  exact (rows_sub he).trans (h.rim.formula.computes (h.rest i).le).right_dirs

theorem six (hi : i ∈ h.s) : 6 ≤ h.dimB (h.other i) := by
  have he := finrank_mono (h.other_rows i)
  rwa [rows_dim,normal_two (h.x_ne hi)] at he

theorem observe_dim (hi : i ∈ h.s) :
    finrank F₃ (h.observe i (h.other i)) + 6 = h.dimB (h.other i) := by
  have he := dim_map (evalColumn (h.x i)) (h.B (h.other i))
  rwa [evalColumn_ker,inf_eq_right.mpr (h.other_rows i),rows_dim,normal_two (h.x_ne hi)] at he

theorem six_off (hi : i ∈ h.s) (hd : h.dimB (h.other i) ≤ 6)
    (hj : j ∈ h.other i) : h.b j *ᵥ h.x i = 0 := by
  have hh : h.observe i (h.other i) = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := h.observe_dim hi;omega)
  exact (Submodule.mem_bot _).mp (hh.le ⟨_,mem_hull _ hj,rfl⟩)

theorem b_span (i : I) : h.B (h.group i) ⊔ h.B (h.other i) = ⊤ := by
  apply top_unique
  have he : h.B h.s = ⊤ := Submodule.eq_top_of_finrank_eq (h.b_full.trans dimM.symm)
  rw [←he]
  refine hull_le.mpr fun j hj => ?_
  by_cases hn : j ∈ h.group i
  · exact mem_sup_left (mem_hull _ hn)
  exact mem_sup_right (mem_hull _ ⟨hj,hn⟩)

theorem b_overlap (i : I) :
    9 + finrank F₃ (h.B (h.group i) ⊓ h.B (h.other i) : Family F₃) =
      h.dimB (h.group i) + h.dimB (h.other i) := by
  have he := finrank_sup_add_finrank_inf_eq (h.B (h.group i)) (h.B (h.other i))
  rwa [h.b_span,finrank_top,dimM] at he

theorem evaluator (hi : i ∈ h.s) (hd : h.dimB (h.group i) + h.dimB (h.other i) = 9) :
    Evaluator (h.B (h.group i)) (h.B (h.other i)) (h.x i) := by
  have he := h.b_overlap i
  exact ⟨h.x_ne hi,disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)),
    h.b_span i,by rw [evalColumn_ker];exact h.other_rows i⟩

theorem equal_six (he : h.dimG h.s = 4) (hi : i ∈ h.s)
    (ht : h.d (h.group i) + 3 ≤ (h.group i).ncard) :
    h.dimB (h.other i) = 6 := by
  have := h.other_eq he i
  have := h.six hi
  omega

abbrev axes := Set.range h.J
abbrev along := h.G h.axes

theorem axes_sub : h.axes ⊆ h.s := by
  rintro _ ⟨m,rfl⟩
  exact h.frame.outer m

theorem axis_mem (m : Axis) : h.J m ∈ h.axes := Set.mem_range_self _

theorem axes_D : h.D h.axes = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  have he := h.mem_D (h.axis_mem i)
  rw [h.axis_w] at he
  exact (show x i • (Pi.single i (1 : F₃) : V F₃) = Pi.single i (x i) from by
    ext j;simp [Pi.single_apply]) ▸ smul_mem _ (x i) he

theorem axes_dim : h.d h.axes = 3 := by rw [d,h.axes_D,finrank_top,dimV]

theorem along_dim : finrank F₃ h.along = 3 := by
  have he : h.axes.ncard ≤ 3 := by
    rw [axes,← Set.image_univ]
    refine (Set.ncard_image_le).trans ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact le_antisymm ((width_le _ _).trans he) (h.axes_dim.ge.trans (h.product_ge h.axes_sub))

theorem product_col (i : I) (m : Axis) :
    h.product i *ᵥ Pi.single m (1 : F₃) = h.w i m • h.x i := by
  rw [product,dy_project,dotProduct_single,mul_one]

theorem along_col (hx : X ∈ h.along) (m : Axis) :
    X *ᵥ Pi.single m (1 : F₃) ∈ F₃ ∙ h.x (h.J m) := by
  let L := (F₃ ∙ h.x (h.J m)).comap (evalColumn (Pi.single m (1 : F₃)))
  have he : h.along ≤ L := by
    apply hull_le.mpr
    rintro _ ⟨j,rfl⟩
    change h.product (h.J j) *ᵥ Pi.single m (1 : F₃) ∈ F₃ ∙ h.x (h.J m)
    rw [h.product_col,h.axis_w,Pi.single_apply]
    split
    next hj => rw [hj,one_smul];exact mem_span_singleton_self _
    next => rw [zero_smul];exact zero_mem _
  exact he hx

def extra (i : I) := i ∈ h.s ∧ h.product i ∉ h.along

theorem extra_active (hi : h.extra i) : h.w i ≠ 0 := by
  intro he
  exact hi.2 (by rw [product,he,dy,vecMulVec_zero];exact zero_mem _)

theorem extra_of (ht : t ⊆ h.s) (hd : h.dimG t ≠ h.d t) :
    ∃ i ∈ t, h.extra i := by
  by_contra! hh
  have he : h.G (t ∪ h.axes) ≤ h.along := by
    refine hull_le.mpr fun i hi => ?_
    rcases hi with hi|hi
    · exact by_contra fun hn => hh _ hi ⟨ht hi,hn⟩
    exact mem_hull _ hi
  refine hd (h.minimal Set.subset_union_left (Set.union_subset ht h.axes_sub) ?_)
  refine le_antisymm ?_ (h.product_ge (Set.union_subset ht h.axes_sub))
  exact (finrank_mono he).trans (h.along_dim.le.trans
    (h.axes_dim.ge.trans (finrank_mono (h.D_mono Set.subset_union_right))))

theorem extra_pick (hn : ¬ h.directAll) : ∃ i, h.extra i := by
  have ht : h.dimG h.s ≠ h.d h.s := by rw [h.dependent_four hn,h.d_full];decide
  obtain ⟨i,_,hi⟩ := h.extra_of Set.Subset.rfl ht
  exact ⟨i,hi⟩

theorem extra_next (hn : ¬ h.directAll) (hs : h.shared i) :
    ∃ j ∈ h.other i, h.extra j := by
  apply h.extra_of (show h.other i ⊆ h.s from Set.sdiff_subset)
  intro he
  apply hn
  apply h.direct_all hs
  have := h.private_eq i
  have := h.private_bounds i
  have := h.large hs
  unfold shared at hs
  unfold direct
  omega

theorem extra_span (hi : h.extra i) : h.G h.s = h.along ⊔ F₃ ∙ h.product i := by
  have hh : h.along < h.along ⊔ F₃ ∙ h.product i :=
    lt_of_le_not_ge le_sup_left (fun hn => hi.2 (hn (mem_sup_right (mem_span_singleton_self _))))
  have he := finrank_lt_finrank_of_lt hh
  rw [h.along_dim] at he
  exact (Submodule.eq_of_le_of_finrank_le
    (sup_le (hull_mono _ h.axes_sub)
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hi.1))) (h.four.trans he)).symm

theorem extra_factor (hi : h.extra i) (hj : j ∈ h.s) :
    ∃ α : F₃, ∀ m : Axis,
      h.w j m • h.x j - α • h.w i m • h.x i ∈ F₃ ∙ h.x (h.J m) := by
  have he : h.product j ∈ h.along ⊔ F₃ ∙ h.product i :=
    (h.extra_span hi).le (mem_hull _ hj)
  obtain ⟨X,hx,Y,hy,hu⟩ := Submodule.mem_sup.mp he
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hy
  rw [←eq_sub_iff_add_eq] at hu
  rw [hu] at hx
  refine ⟨α,fun m => ?_⟩
  have hh := h.along_col hx m
  rwa [sub_mulVec,smul_mulVec,h.product_col,h.product_col] at hh

abbrev sector (i j : I) := (F₃ ∙ h.x i ⊔ F₃ ∙ h.x j : Lines F₃)

theorem sector_left (i j : I) : h.x i ∈ h.sector i j :=
  mem_sup_left (mem_span_singleton_self _)

theorem sector_right (i j : I) : h.x j ∈ h.sector i j :=
  mem_sup_right (mem_span_singleton_self _)

theorem sector_dim (hi : i ∈ h.s) (hj : j ∈ h.other i) : finrank F₃ (h.sector i j) = 2 :=
  (show Apart F₃ (h.x i) (h.x j) from
    ⟨h.x_ne hi,fun hh => hj.2 (h.group_at.mpr ⟨hj.1,hh⟩)⟩).dim

theorem sector_axis (hi : h.extra i) (hj : j ∈ h.other i)
    (hj' : h.extra j) (hm : h.x (h.J m) ∉ h.sector i j) : h.w i m = 0 := by
  obtain ⟨α,hα⟩ := h.extra_factor hj' hi.1
  obtain ⟨β,hβ⟩ := mem_span_singleton.mp (hα m)
  have he : β • h.x (h.J m) ∈ h.sector i j := by
    rw [hβ]
    exact sub_mem (smul_mem _ _ (h.sector_left _ _))
      (smul_mem _ _ (smul_mem _ _ (h.sector_right _ _)))
  have hb : β = 0 := by_contra fun hn => hm ((smul_mem_iff _ hn).mp he)
  rw [hb,zero_smul,eq_comm,sub_eq_zero] at hβ
  by_contra hh
  have hu : h.x i ∈ F₃ ∙ h.x j :=
    (smul_mem_iff _ hh).mp (hβ.symm ▸ smul_mem _ α
      (smul_mem _ (h.w j m) (mem_span_singleton_self _)))
  have hv := h.group_eq (h.group_at.mpr ⟨hi.1,hu⟩)
  exact hj.2 (hv ▸ h.point hj.1)

theorem outside_group (hk : k ∈ h.s) (hl : l ∈ h.group k) (hx : h.x k ∉ L) :
    h.x l ∉ L := by
  intro he
  have hh : k ∈ h.group l := h.group_eq hl ▸ h.point hk
  obtain ⟨α,hα⟩ := mem_span_singleton.mp (h.group_at.mp hh).2
  exact hx (hα ▸ smul_mem _ _ he)

theorem sector_col (hi : h.extra i) (hj : j ∈ h.other i) (hj' : h.extra j)
    (hk : k ∈ h.s) (ho : h.x k ∉ h.sector i j) (hm : h.w k m ≠ 0) :
    h.x (h.J m) ∉ h.sector i j ∧ k ∈ h.group (h.J m) := by
  obtain ⟨α,hα⟩ := h.extra_factor hi hk
  have he : h.x (h.J m) ∉ h.sector i j := by
    intro hv
    have hu := (span_singleton_le_iff_mem _ _).mpr hv (hα m)
    have hh := add_mem hu (smul_mem _ α (smul_mem _ (h.w i m) (h.sector_left _ _)))
    rw [sub_add_cancel] at hh
    exact ho ((smul_mem_iff _ hm).mp hh)
  have hh := hα m
  rw [h.sector_axis hi hj hj' he,zero_smul,smul_zero,sub_zero] at hh
  exact ⟨he,h.group_at.mpr ⟨hk,(smul_mem_iff _ hm).mp hh⟩⟩

theorem sector_orth (hi : h.extra i) (hj : j ∈ h.other i) (hj' : h.extra j)
    (hk : k ∈ h.s) (ho : h.x k ∉ h.sector i j)
    (hl : l ∈ h.group k) {u : I} (hu : u ∈ h.other k) : h.w l ⬝ᵥ h.w u = 0 := by
  apply sum_eq_zero
  intro m _
  by_cases hm : h.w l m = 0
  · rw [hm,zero_mul]
  obtain ⟨ha,hb⟩ := h.sector_col hi hj hj' (h.group_sub _ hl) (h.outside_group hk hl ho) hm
  obtain ⟨α,hα⟩ := h.extra_factor hi hu.1
  have hh := hα m
  rw [h.sector_axis hi hj hj' ha,zero_smul,smul_zero,sub_zero] at hh
  have hv : h.w u m = 0 := by
    by_contra hn
    have hh' := h.group_at.mpr ⟨hu.1,(smul_mem_iff _ hn).mp hh⟩
    exact hu.2 (by rw [h.group_eq hl,← h.group_eq hb];exact hh')
  rw [hv,mul_zero]

def shares := ∀ i ∈ h.s, h.w i ≠ 0 → h.shared i
def light := {i ∈ h.s | h.w i ≠ 0}
def dark := {i ∈ h.s | h.w i = 0}

theorem sector_private (hi : h.extra i) (hj : j ∈ h.other i) (hj' : h.extra j)
    (hk : k ∈ h.s) (ho : h.x k ∉ h.sector i j) : ¬ h.shared k := by
  have hh : h.D (h.group k) ≤ h.localWords k := by
    refine h.D_le.mpr fun l hl z hz => ?_
    have ht : h.D (h.other k) ≤ normal (F₃ ∙ h.w l) :=
      h.D_le.mpr (fun _ hu => dot_at_line.mpr (h.sector_orth hi hj hj' hk ho hl hu))
    exact (dotProduct_comm _ _).trans (ht hz _ (mem_span_singleton_self _))
  exact not_lt_of_ge (finrank_mono hh)

theorem one_plane (hn : ¬ h.directAll) (hs : h.shares) :
    ∃ q, q ≠ 0 ∧ ∀ i ∈ h.light, h.x i ⬝ᵥ q = 0 := by
  obtain ⟨i,hi⟩ := h.extra_pick hn
  obtain ⟨j,hj,hj'⟩ := h.extra_next hn (hs _ hi.1 (h.extra_active hi))
  obtain ⟨q,hq,hq'⟩ := line_shape (normal_line (h.sector_dim hi.1 hj))
  refine ⟨q,hq,fun k hk => ?_⟩
  have he : h.x k ∈ h.sector i j := by
    by_contra ht
    exact h.sector_private hi hj hj' hk.1 ht (hs _ hk.1 hk.2)
  exact (dotProduct_comm _ _).trans ((hq'.ge (mem_span_singleton_self _)) _ he)

theorem dark_cols : hull h.c h.dark ≤ byCols h.P := by
  rw [← perp_perp (byCols h.P),perp_cols]
  refine hull_le.mpr fun i hi => mem_perp.mpr fun X hx => ?_
  rw [h.eval hi.1 hx,hi.2,zero_dotProduct]

theorem dark_cap : h.dark.ncard ≤ 3 :=
  Residual.col_cap h.rim.formula.cycle.cycle h.rim.count
    h.rim.line h.dark_cols

theorem light_sub : h.light ⊆ h.s := fun _ hi => hi.1

theorem light_eq : h.light = h.outer h.dark := by
  ext i
  simp [light,dark,outer]

structure Separated (q : V F₃) : Prop where
  nz : q ≠ 0
  atom : Atomic h.a h.b h.c (dy h.p q)
  dark : seen h.a (dy h.p q) = h.dark

theorem separated (hn : ¬ h.directAll) (hs : h.shares) : ∃ q, h.Separated q := by
  obtain ⟨q,hq,hq'⟩ := h.one_plane hn hs
  have he : seen h.a (dy h.p q) ⊆ h.dark := by
    intro i hi
    have hu := h.rim.scope.le (seen_active h.a
      (show dy h.p q ∈ byCols h.P from dy_cols (mem_span_singleton_self _) _) hi)
    refine ⟨hu,?_⟩
    by_contra ht
    exact hi (by rw [h.ray_read,dotProduct_comm];exact hq' _ ⟨hu,ht⟩)
  have ht := dy_rank h.nz hq
  have hh : wt h.a (dy h.p q) ≤ 3 := (Set.ncard_mono he).trans h.dark_cap
  have hv := (Residual.dyad h.rim.formula h.rim.count ht).resolve_right (by omega)
  exact ⟨q,hq,⟨h.rim.formula,h.rim.count,ht,hv⟩,
    Set.eq_of_subset_of_ncard_le he (h.dark_cap.trans hv.ge)⟩

theorem dark_size (hq : h.Separated q) : h.dark.ncard = 3 :=
  hq.dark ▸ hq.atom.three

theorem light_size (hq : h.Separated q) : h.light.ncard = 10 := by
  have ht : h.dark ⊆ h.s := fun _ hi => hi.1
  have hh := h.cardinal ht
  rw [h.dark_size hq] at hh
  rw [h.light_eq]
  omega

theorem light_axis (hq : h.Separated q) (hi : i ∈ h.light) : h.x i ⬝ᵥ q = 0 := by
  rw [dotProduct_comm,← h.ray_read]
  exact not_ne_iff.mp fun he => hi.2 (hq.dark.le he).2

theorem dark_axis (hq : h.Separated q) (hi : i ∈ h.dark) : h.x i ⬝ᵥ q ≠ 0 := by
  rw [dotProduct_comm,← h.ray_read]
  exact hq.dark.ge hi

abbrev F := h.s → F₃
abbrev dualP := (dual_vector h.nz).choose

theorem dualP_dot : h.dualP ⬝ᵥ h.p = 1 :=
  (dotProduct_comm _ _).trans (dual_vector h.nz).choose_spec

def assembly : M F₃ →ₗ[F₃] h.F where
  toFun Y i := (h.dualP ᵥ* h.c i) ⬝ᵥ Y *ᵥ h.x i
  map_add' X Y := by ext i;rw [add_mulVec,dotProduct_add];rfl
  map_smul' a X := by ext i;rw [smul_mulVec,dotProduct_smul];rfl

theorem assembly_dy (v z : V F₃) : synth h.b h.s (h.assembly (dy v z)) = dy v z := by
  have he := h.rim.formula.cycle.cycle.output (dy v h.dualP) (dy h.p z)
  have ht : dy v h.dualP * dy h.p z = dy v z := by
    rw [dy,dy,vecMulVec_mul_vecMulVec,h.dualP_dot,one_smul]
  rw [ht,← Finset.sum_subset (Finset.subset_univ h.s.toFinset)
    (f := fun i => (trace (h.c i * dy v h.dualP) * trace (h.a i * dy h.p z)) • h.b i)
    (by intro i _ hi;rw [h.ray_read,h.x_inside (fun hh => hi (Set.mem_toFinset.mpr hh)),
      dotProduct_zero,mul_zero,zero_smul])] at he
  refine Eq.trans ?_ he.symm
  rw [synth,Fintype.linearCombination_apply,Finset.sum_subtype _ (fun i => Set.mem_toFinset)
    (f := fun i => (trace (h.c i * dy v h.dualP) * trace (h.a i * dy h.p z)) • h.b i)]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  change (h.dualP ᵥ* h.c i) ⬝ᵥ dy v z *ᵥ h.x i = _
  rw [dy_project,dotProduct_smul,smul_eq_mul,h.ray_read,dy,mul_vecMulVec,trace_vecMulVec,
    dotProduct_comm (h.c i *ᵥ v),dotProduct_mulVec h.dualP,mul_comm]

theorem assembly_total (Y : M F₃) : synth h.b h.s (h.assembly Y) = Y := by
  have hh : ∑ i, dy (Y.col i) (Pi.single i (1 : F₃)) = Y := by
    ext j k
    simp [dy,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,Matrix.col]
  conv_lhs => rw [←hh]
  rw [map_sum,map_sum]
  exact (sum_congr rfl fun _ _ => h.assembly_dy _ _).trans hh

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {u₁ u₂ v₁ v₂ f₁ f₂ : h.F}

def portion (i : I) : h.F →ₗ[F₃] (h.group i → F₃) where
  toFun f j := f ⟨j,h.group_sub i j.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev partMap (i : I) := (synth h.b (h.group i)).comp (h.portion i)

theorem partMap_mem (i : I) (f : h.F) : h.partMap i f ∈ h.B (h.group i) := by
  rw [partMap,LinearMap.comp_apply,synth,Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun j _ => smul_mem _ _ (mem_hull _ j.property)

theorem partMap_zero (hv : ∀ j : h.s, j.val ∈ h.group i → u₁ j = 0) : h.partMap i u₁ = 0 := by
  have he : h.portion i u₁ = 0 := funext fun j => hv _ j.property
  rw [partMap,LinearMap.comp_apply,he,map_zero]

theorem partMap_full (hv : ∀ j : h.s, j.val ∉ h.group i → u₁ j = 0) :
    h.partMap i u₁ = synth h.b h.s u₁ := by
  let f : I → F₃ := fun j => if hi : j ∈ h.s then u₁ ⟨j,hi⟩ else 0
  have he : ∑ j ∈ (h.group i).toFinset, f j • h.b j =
      ∑ j ∈ h.s.toFinset, f j • h.b j := by
    refine Finset.sum_subset (fun j hj => Set.mem_toFinset.mpr (h.group_sub _ (Set.mem_toFinset.mp hj))) ?_
    intro j hj hn
    unfold f
    rw [dite_eq_left (Set.mem_toFinset.mp hj),
      hv ⟨j,Set.mem_toFinset.mp hj⟩ (fun hh => hn (Set.mem_toFinset.mpr hh)),zero_smul]
  rw [Finset.sum_subtype _ (fun j => Set.mem_toFinset)
    (f := fun j => f j • h.b j),Finset.sum_subtype _ (fun j => Set.mem_toFinset)
    (f := fun j => f j • h.b j)] at he
  rw [partMap,LinearMap.comp_apply,synth,synth,Fintype.linearCombination_apply,
    Fintype.linearCombination_apply]
  have hl (j : h.group i) : f j = h.portion i u₁ j := by unfold f;rw [dite_eq_left (h.group_sub _ j.property)];rfl
  have hr (j : h.s) : f j = u₁ j := by unfold f;rw [dite_eq_left j.property]
  simp only [hl,hr] at he
  exact he

abbrev rel := (synth h.b h.s).ker
abbrev productWords := (words h.product h.s).range

theorem rel_dim : finrank F₃ h.rel = 4 := by
  have he := synth_dim h.b h.s
  change h.dimB h.s + finrank F₃ h.rel = _ at he
  rw [h.b_full,h.total] at he
  omega

theorem productWords_dim : finrank F₃ h.productWords = h.dimG h.s := by
  rw [productWords,LinearMap.range_eq_map]
  exact read_top _ _

theorem productWords_rel : h.productWords ≤ h.rel := h.coupled.opposite.range

theorem productWords_zero (hd : h.direct i) (hu : u₁ ∈ h.productWords) :
    h.partMap i u₁ = 0 := by
  obtain ⟨X,rfl⟩ := hu
  have he : h.s \ h.other i = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub _)
  have he' : readWidth h.product ⊤ h.s = readWidth h.product ⊤ (h.s \ h.other i) +
      readWidth h.product ⊤ (h.other i) := by
    rw [he,read_top,read_top,read_top,add_comm]
    exact (congrArg _ (h.group_rank _)).trans hd |>.symm
  obtain ⟨Y,_,hy,hz⟩ := read_isolate h.product ⊤ h.s (h.other i) he' (Z := X) mem_top
  rw [he] at hy
  have hp : h.portion i (words h.product h.s X) = words h.product (h.group i) Y :=
    funext fun j => (hy _ j.property).symm
  rw [partMap,LinearMap.comp_apply,hp]
  exact h.coupled.opposite.short (h.group_sub _) (mem_perp_hull.mpr hz)

theorem direct_three (he : h.dimG h.s = 3) (i : I) : h.direct i := by
  apply h.private_direct
  intro hi
  exact (by decide : (3 : ℕ) ≠ 4) (he.symm.trans (h.large hi))

theorem detect (he : h.dimG h.s = 3)
    (hu : u₁ ∈ h.rel) (hx : h.partMap i u₁ ∉ S)
    (hv : v₁ ∈ h.rel) (hy : h.partMap i v₁ ∈ S) (j : I) : h.partMap j v₁ = 0 := by
  let R := h.rel ⊓ S.comap (h.partMap i)
  have hl : h.productWords ≤ R := by
    refine le_inf h.productWords_rel ?_
    intro u hh
    rw [mem_comap,h.productWords_zero (h.direct_three he i) hh]
    exact zero_mem _
  have ht : R < h.rel := lt_of_le_not_ge inf_le_left fun hh => hx (hh hu).2
  have hd := Submodule.finrank_lt_finrank_of_lt ht
  rw [h.rel_dim] at hd
  have hh : h.productWords = R := eq_of_le_of_finrank_le hl (by
    rw [h.productWords_dim,he]
    omega)
  exact h.productWords_zero (h.direct_three he j) (hh.symm ▸ (show v₁ ∈ R from ⟨hv,hy⟩))

abbrev operator (i : I) := (h.partMap i).comp h.assembly

theorem bridge (hx : X ∈ h.B (h.group i)) :
    ∃ v ∈ h.rel, h.partMap i v = h.operator i X - X ∧
        ∀ j ∉ h.group i, h.partMap j v = h.operator j X := by
  obtain ⟨u,hu,hu'⟩ := synth_with_support (h.group_sub _) hx
  refine ⟨h.assembly X - u, ?_, ?_, ?_⟩
  · rw [rel,LinearMap.mem_ker,map_sub,h.assembly_total,hu,sub_self]
  · rw [map_sub,h.partMap_full hu',hu]
    rfl
  · intro j hj
    have hz : h.partMap j u = 0 := by
      exact h.partMap_zero fun k hk => hu' k (h.group_other hj hk).2
    rw [map_sub,hz,sub_zero]
    rfl

end

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

def faithful (i : I) := ∀ X, h.operator i X = 0 → X *ᵥ h.x i = 0

theorem operator_zero (hx : X *ᵥ h.x i = 0) : h.operator i X = 0 := by
  refine h.partMap_zero ?_
  intro j hj
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (h.group_at.mp hj).2
  change (h.dualP ᵥ* h.c j) ⬝ᵥ X *ᵥ h.x j = 0
  rw [←ha,mulVec_smul,hx,smul_zero,dotProduct_zero]

theorem operator_ker (i : I) : (evalColumn (h.x i)).ker ≤ (h.operator i).ker :=
  fun _ hx => LinearMap.mem_ker.mpr (h.operator_zero (LinearMap.mem_ker.mp hx))

theorem operator_range (i : I) : (h.operator i).range ≤ h.B (h.group i) :=
  by rintro _ ⟨_,rfl⟩;exact h.partMap_mem _ _

theorem faithful_of (hi : i ∈ h.s) (hd : h.dimB (h.group i) = 3)
    (hh : h.B (h.group i) ≤ (h.operator i).range) : h.faithful i := by
  have he := (h.operator i).finrank_range_add_finrank_ker
  rw [dimM,le_antisymm (h.operator_range i) hh] at he
  change h.dimB (h.group i) + _ = _ at he
  have hk : (evalColumn (h.x i)).ker = (h.operator i).ker :=
    eq_of_le_of_finrank_le (h.operator_ker i) (by
      rw [evalColumn_ker,rows_dim,normal_two (h.x_ne hi)]
      omega)
  exact fun _ hh => LinearMap.mem_ker.mp (hk.ge (LinearMap.mem_ker.mpr hh))

theorem inadequate (hi : i ∈ h.s) (hd : h.dimB (h.group i) = 3)
    (hh : ¬ h.faithful i) : ∃ v ∈ h.rel, h.partMap i v ∉ (h.operator i).range := by
  have hne := mt (h.faithful_of hi hd) hh
  obtain ⟨Y,hy,hz⟩ := Set.not_subset.mp hne
  obtain ⟨v,hv,he,_⟩ := h.bridge hy
  refine ⟨v,hv,?_⟩
  rw [he]
  intro hw
  have := sub_mem (show h.operator i Y ∈ (h.operator i).range from ⟨_,rfl⟩) hw
  rw [sub_sub_cancel] at this
  exact hz this

theorem other_flip (hi : i ∈ h.s) (hj : j ∈ h.other i) : i ∈ h.other j :=
  ⟨hi,fun hh => hj.2 ((h.group_eq hh).le (h.point hj.1))⟩

theorem bad_bridge (he : h.dimG h.s = 3) (hk : k ∈ h.s)
    (ck : h.dimB (h.group k) = 3) (bk : ¬ h.faithful k)
    (hi : i ∈ h.other k) (hx : X ∈ h.B (h.group i)) :
    h.operator i X = X ∧ ∀ j ∉ h.group i, h.operator j X = 0 := by
  obtain ⟨u,hu,hu'⟩ := h.inadequate hk ck bk
  obtain ⟨v,hv,hv',hv''⟩ := h.bridge hx
  have hm : h.partMap k v ∈ (h.operator k).range :=
    ⟨_,(hv'' _ (h.other_flip hk hi).2).symm⟩
  have hz := h.detect he hu hu' hv hm
  exact ⟨sub_eq_zero.mp (hv'.symm.trans (hz i)),fun j hj => (hv'' j hj).symm.trans (hz j)⟩

theorem bad_other (he : h.dimG h.s = 3) (hk : k ∈ h.s)
    (ck : h.dimB (h.group k) = 3) (bk : ¬ h.faithful k)
    (hi : i ∈ h.other k) (ci : h.dimB (h.group i) = 3) : h.faithful i := by
  exact h.faithful_of hi.1 ci fun _ hx => ⟨_,(h.bad_bridge he hk ck bk hi hx).1⟩

def supplies (i : I) := ∃ r, ∀ z, ∃ Y ∈ h.B (h.group i), r ᵥ* Y = z

theorem supply_eval (hs : h.supplies k) (hi : i ∈ h.s) :
    ∃ Y ∈ h.B (h.group k), Y *ᵥ h.x i ≠ 0 := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨z,hz⟩ := dual_vector (h.x_ne hi)
  obtain ⟨Y,hy,hy'⟩ := hr z
  refine ⟨Y,hy,fun ht => one_ne_zero (α := F₃) ?_⟩
  rw [←hz,dotProduct_comm,←hy',←dotProduct_mulVec,ht,dotProduct_zero]

theorem supply_pair (hs : h.supplies k) (hi : i ∈ h.s) (hj : j ∈ h.other i)
    (hk : k ∈ h.other i) (ci : 3 ≤ h.dimB (h.group i)) :
    ∃ Y ∈ h.B (h.group k), Y *ᵥ h.x i = 0 ∧ Y *ᵥ h.x j ≠ 0 := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨z,hz⟩ := dual_vector (h.x_ne hi)
  obtain ⟨X,hx,hx'⟩ := hr z
  have he : r ⬝ᵥ X *ᵥ h.x i = 1 := by rw [dotProduct_mulVec,hx',dotProduct_comm,hz]
  have hn : X *ᵥ h.x i ≠ 0 := by
    intro hh
    rw [hh,dotProduct_zero] at he
    exact zero_ne_one he
  have hd : finrank F₃ (h.observe i (h.other i)) ≤ 1 := by
    have := h.observe_dim hi
    have := h.b_total i
    omega
  have hm := line_of_mem (P := h.observe i (h.other i)) ⟨X,hull_mono h.b (h.group_other hk.2) hx,rfl⟩ hn hd
  obtain ⟨z',hzj,hzi⟩ := h.other_vec hj
  obtain ⟨Y,hy,hy'⟩ := hr z'
  refine ⟨Y,hy,?_,?_⟩
  · have ht : Y *ᵥ h.x i ∈ F₃ ∙ (X *ᵥ h.x i) :=
      hm.le ⟨_,hull_mono h.b (h.group_other hk.2) hy,rfl⟩
    obtain ⟨a,ha⟩ := mem_span_singleton.mp ht
    have hzero : r ⬝ᵥ Y *ᵥ h.x i = 0 := by
      rw [dotProduct_mulVec,hy',dotProduct_comm,dot_at_line.mp hzi]
    rw [←ha,dotProduct_smul,he,smul_eq_mul,mul_one] at hzero
    rw [←ha,hzero,zero_smul]
  · intro hn'
    apply hzj
    rw [dotProduct_comm,←hy',←dotProduct_mulVec,hn',dotProduct_zero]

theorem three_bad (he : h.dimG h.s = 3) (hk : k ∈ h.s)
    (ck : h.dimB (h.group k) = 3) (hi : i ∈ h.other k) (hj : j ∈ h.other k)
    (hj' : j ∈ h.other i) (cj : h.dimB (h.group j) = 3)
    (hs : h.supplies i) : h.faithful k := by
  by_contra bk
  obtain ⟨Y,hy,hy'⟩ := h.supply_eval hs hj.1
  exact hy' (h.bad_other he hk ck bk hj cj Y ((h.bad_bridge he hk ck bk hi hy).2 j hj'.2))

theorem three_good (he : h.dimG h.s = 3)
    (hi : i ∈ h.other k) (hj : j ∈ h.other k) (hj' : j ∈ h.other i)
    (ci : 3 ≤ h.dimB (h.group i)) (bi : h.faithful i)
    (bj : h.faithful j) (hs : h.supplies k) (hk : k ∈ h.s) : False := by
  obtain ⟨X,hx,hx'⟩ := h.supply_eval hs hi.1
  obtain ⟨u,hu,_,hu'⟩ := h.bridge hx
  obtain ⟨Y,hy,hy',hy''⟩ := h.supply_pair hs hi.1 hj' (h.other_flip hk hi) ci
  obtain ⟨v,hv,_,hv'⟩ := h.bridge hy
  have hn : h.partMap i u ∉ (⊥ : Family F₃) := by
    rw [hu' i hi.2,Submodule.mem_bot]
    exact mt (bi X) hx'
  have hz : h.partMap i v ∈ (⊥ : Family F₃) := by
    rw [hv' i hi.2,Submodule.mem_bot]
    exact h.operator_zero hy'
  exact hy'' (bj Y ((hv' j hj.2).symm.trans (h.detect he hu hn hv hz _)))

theorem three_clash (he : h.dimG h.s = 3) (hk : k ∈ h.s)
    (hi : i ∈ h.other k) (hj : j ∈ h.other k) (hj' : j ∈ h.other i)
    (ci : h.dimB (h.group i) = 3)
    (cj : h.dimB (h.group j) = 3) (hs : h.supplies k) : False := by
  have bi := h.three_bad he hi.1 ci (h.other_flip hk hi) hj' hj cj hs
  have bj := h.three_bad he hj.1 cj (h.other_flip hk hj) (h.other_flip hi.1 hj') hi ci hs
  exact h.three_good he hi hj hj' ci.ge bi bj hs hk

structure Estimates : Prop where
  short : ∀ i ∈ h.s, h.privateDim i ≤ 1
  cost : ∀ i ∈ h.s, 0 < h.privateDim i → 3 ≤ h.dimB (h.group i)
  six : ∀ i ∈ h.s, h.dimB (h.other i) = 6 → 2 ≤ h.d (h.group i)
  pair : ∀ i ∈ h.s, ∀ j ∈ h.other i, 0 < h.privateDim i → 0 < h.privateDim j →
    h.supplies i ∨ h.supplies j

theorem axis_active (m : Axis) : h.w (h.J m) ≠ 0 := by
  intro he
  rw [h.axis_w] at he
  exact one_ne_zero (α := F₃) (by simpa using congrFun he m)

theorem split_axes (hm : h.d (h.group (h.J m)) ≤ 1) (hmn : m ≠ n) :
    h.J n ∈ h.other (h.J m) := by
  refine ⟨h.frame.outer _,?_⟩
  intro hn
  have he := line_of_mem (h.mem_D (h.point (h.frame.outer m))) (h.axis_active _) hm
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (he.le (h.mem_D hn))
  rw [h.axis_w,h.axis_w] at ha
  have := congrFun ha n
  simp [Pi.single_eq_of_ne hmn.symm] at this

theorem cost_three (hb : h.Estimates) (hi : i ∈ h.s) (hw : h.w i ≠ 0)
    (hn : ¬ h.shared i) : h.privateDim i = 1 ∧ h.d (h.group i) = 1 ∧
        h.dimB (h.group i) = 3 := by
  have hx : h.d (h.group i) ≠ 0 := fun hh => hw (h.d_zero.mp hh _ (h.point hi))
  unfold shared at hn
  have := hb.short _ hi
  have := h.private_bounds i
  have hp : h.privateDim i = 1 := by omega
  have hd : h.d (h.group i) = 1 := by omega
  have ht := hb.cost i hi (by omega)
  have he : h.dimB (h.other i) ≠ 6 := fun hh => (show ¬ 2 ≤ h.d (h.group i) by omega)
    (hb.six _ hi hh)
  have := h.six hi
  have := h.b_total i
  exact ⟨hp,hd,by omega⟩

theorem must_four (hb : h.Estimates) : h.dimG h.s = 4 := by
  by_contra hn
  have he : h.dimG h.s = 3 := by
    have := h.four
    have := h.three
    omega
  have hc (m : Axis) := h.cost_three hb (h.frame.outer m) (h.axis_active m) (mt
    (fun hs => h.large (i := h.J m) hs) hn)
  have hi := h.split_axes (hc 0).2.1.le (n := 1) (by decide)
  have hj := h.split_axes (hc 0).2.1.le (n := 2) (by decide)
  have hj' := h.split_axes (hc 1).2.1.le (n := 2) (by decide)
  rcases hb.pair _ (h.frame.outer 0) _ hi (by rw [(hc 0).1];decide) (by rw [(hc 1).1];decide)
    with hs|hs
  · exact h.three_clash he (h.frame.outer 0) hi hj hj' (hc 1).2.2 (hc 2).2.2 hs
  · exact h.three_clash he (h.frame.outer 1) (h.other_flip (h.frame.outer 0) hi) hj' hj
      (hc 0).2.2 (hc 2).2.2 hs

theorem must_share (hb : h.Estimates) : h.shares := by
  intro i hi hw
  by_contra hn
  obtain ⟨_,hd,hc⟩ := h.cost_three hb hi hw hn
  have ht := h.b_direct (h.must_four hb) (h.private_direct i hn)
  have := hb.six i hi (by omega)
  omega

theorem dichotomy (hb : h.Estimates) : h.directAll ∨ ∃ q, h.Separated q := by
  by_cases hn : h.directAll
  · exact Or.inl hn
  exact Or.inr (h.separated hn (h.must_share hb))

abbrev trim (t : Set I) := normal (h.D (h.outer t))
abbrev actor (z : V F₃) := extent h.a h.b h.c h.s (h.sectionMap z)
abbrev floor (t : Set I) := h.U t ⊓ h.block
abbrev weight (z : V F₃) (i : I) := h.w i ⬝ᵥ z
def probe (r q : V F₃) := ∀ i ∉ h.s, r ᵥ* h.b i = 0 ∨ h.a i *ᵥ q = 0
abbrev reading (r q z : V F₃) := r ⬝ᵥ h.sectionMap z *ᵥ q

theorem on_trim : z ∈ h.trim t ↔ ∀ i ∈ h.s, i ∉ t → h.weight z i = 0 := by
  constructor
  · intro hz i hi ht
    rw [weight,dotProduct_comm]
    exact hz _ (h.mem_D (show i ∈ h.outer t from ⟨hi,ht⟩))
  · intro hh
    apply (show z ∈ normal (h.D (h.outer t)) from ?_)
    intro x hx
    rw [dotProduct_comm]
    exact ((h.D_le (t := h.outer t) (L := normal (F₃ ∙ z))).mpr (fun i hi =>
      dot_at_line.mpr ((dotProduct_comm _ _).trans (hh i hi.1 hi.2))) hx) _
        (mem_span_singleton_self _)

theorem actor_sum (z : V F₃) (Y : M F₃) :
    h.actor z Y = ∑ i ∈ h.s.toFinset, (h.weight z i * trace (h.b i * Y)) • h.a i := by
  simp only [actor,extent_sum,h.section_eval,weight]

theorem actor_image (hz : z ∈ h.trim t) : ExteriorImage (h.B t) (h.actor z) := by
  constructor
  intro X hx
  rw [LinearMap.mem_ker,h.actor_sum]
  apply sum_eq_zero
  intro i hi
  by_cases hn : i ∈ t
  · rw [mem_perp_hull.mp hx i hn,mul_zero,zero_smul]
  rw [h.on_trim.mp hz _ (Set.mem_toFinset.mp hi) hn,zero_mul,zero_smul]

theorem actor_block (z : V F₃) (Y : M F₃) : h.actor z Y ∈ h.block := by
  have he := extent_pair h.rim.formula h.s (h.sectionMap z) Y
  rw [actor,eq_sub_iff_add_eq.mpr he]
  refine sub_mem ?_ ?_
  · rw [block,P,←evalColumn_ker,LinearMap.mem_ker]
    change (Y * h.sectionMap z) *ᵥ h.p = 0
    rw [←mulVec_mulVec,h.block_zero (h.section_in _),mulVec_zero]
  apply h.rim.inside
  rw [extent_sum]
  apply Submodule.sum_mem
  intro j hj
  simp only [Set.mem_toFinset] at hj
  exact smul_mem _ _ (mem_hull h.a hj)

theorem actor_le (hz : z ∈ h.trim t) : (h.actor z).range ≤ h.floor t := by
  rintro _ ⟨Y,rfl⟩
  refine ⟨?_,h.actor_block _ _⟩
  rw [h.actor_sum]
  apply Submodule.sum_mem
  intro i hi
  by_cases hn : i ∈ t
  · exact smul_mem _ _ (mem_hull _ hn)
  rw [h.on_trim.mp hz _ (Set.mem_toFinset.mp hi) hn,zero_mul,zero_smul]
  exact zero_mem _

def rowMap (r : V F₃) : M F₃ →ₗ[F₃] V F₃ where
  toFun X := r ᵥ* X
  map_add' _ _ := vecMul_add _ _ _
  map_smul' _ _ := vecMul_smul _ _ _

theorem dy_trace (r x : V F₃) (Y : M F₃) :
    trace (Y * dy x r) = (r ᵥ* Y) ⬝ᵥ x := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem probe_extent (hp : h.probe r q) (X : M F₃) (x : V F₃) :
    extent h.a h.b h.c h.s X (dy x r) *ᵥ q = (r ⬝ᵥ X *ᵥ q) • x := by
  have he := extent_pair h.rim.formula h.s X (dy x r)
  rw [eq_sub_iff_add_eq.mpr he,sub_mulVec,←mulVec_mulVec,dy_project]
  suffices hh : extent h.a h.b h.c h.sᶜ X (dy x r) *ᵥ q = 0 by rw [hh,sub_zero]
  rw [extent_sum,Matrix.sum_mulVec]
  apply sum_eq_zero
  intro i hi
  simp only [Set.mem_toFinset,Set.mem_compl_iff] at hi
  rw [smul_mulVec,dy_trace]
  rcases hp i hi with hb|ha
  · rw [hb,zero_dotProduct,mul_zero,zero_smul]
  rw [ha,smul_zero]

theorem actor_probe (hp : h.probe r q) (z x : V F₃) :
    h.actor z (dy x r) *ᵥ q = h.reading r q z • x := h.probe_extent hp _ _

theorem actor_observe (hp : h.probe r q) (hy : h.reading r q z ≠ 0) :
    (h.actor z).range.map (evalColumn q) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  exact ⟨_,⟨dy ((h.reading r q z)⁻¹ • y) r,rfl⟩,
    (h.actor_probe hp _ _).trans (smul_inv_smul₀ hy _)⟩

theorem actor_large (hp : h.probe r q) (hy : h.reading r q z ≠ 0) :
    3 ≤ finrank F₃ (h.actor z).range := by
  have he := dim_map (evalColumn q) (h.actor z).range
  rw [h.actor_observe hp hy,finrank_top,dimV] at he
  omega

abbrev ySpace (t : Set I) (r : V F₃) := (h.B t).map (rowMap r)
abbrev onto (t : Set I) (r : V F₃) := h.ySpace t r = ⊤

theorem dy_perp : dy x r ∈ perp (h.B t) ↔ x ∈ normal (h.ySpace t r) := by
  rw [mem_perp]
  constructor
  · intro hx y hy
    obtain ⟨Y,hy,rfl⟩ := hy
    change x ⬝ᵥ (r ᵥ* Y) = 0
    rw [dotProduct_comm,←dy_trace,trace_mul_comm]
    exact hx _ hy
  intro hx Y hy
  rw [trace_mul_comm,dy_trace,dotProduct_comm]
  exact hx _ ⟨_,hy,rfl⟩

theorem proj_of_probe (hz : z ∈ h.trim t) (hp : h.probe r q)
    (hy : h.reading r q z ≠ 0) : h.onto t r := by
  have he : normal (h.ySpace t r) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hw := (h.actor_image hz).bound (h.dy_perp.mpr hx)
    have hh := h.actor_probe hp z x
    rw [LinearMap.mem_ker.mp hw,zero_mulVec] at hh
    exact (Submodule.mem_bot _).mpr ((smul_eq_zero.mp hh.symm).resolve_left hy)
  have := normal_dim (h.ySpace t r)
  rw [he,finrank_bot] at this
  exact eq_top_of_finrank_eq (by rw [dimV];omega)

theorem proj_full (ho : h.onto t r) (y : V F₃) :
    ∃ Y ∈ h.B t, r ᵥ* Y = y :=
  ho.ge (mem_top (x := y))

theorem proj_supply (ho : h.onto (h.group i) r) : h.supplies i :=
  ⟨r,h.proj_full ho⟩

theorem proj_dim (ho : h.onto t r) : 3 ≤ h.dimB t := by
  have hh : finrank F₃ (h.ySpace t r) ≤ h.dimB t := Submodule.finrank_map_le _ _
  rwa [ho,finrank_top,dimV] at hh

theorem proj_nonzero (ho : h.onto t r) : r ≠ 0 := by
  obtain ⟨Y,_,hy⟩ := h.proj_full ho h.p
  intro hr
  rw [hr,zero_vecMul] at hy
  exact h.nz hy.symm

theorem proj_disjoint (ho : h.onto t r) : Disjoint (perp (h.B t)) (byRows (F₃ ∙ r)) := by
  rw [Submodule.disjoint_def]
  intro X hx hr
  obtain ⟨x,rfl⟩ := mem_rows_ray.mp hr
  rw [h.dy_perp,ho] at hx
  by_cases hn : x = 0
  · rw [hn,dy,zero_vecMulVec]
  obtain ⟨u,hu⟩ := dual_vector hn
  exact (one_ne_zero (hu.symm.trans (hx u mem_top))).elim

theorem proj_plus (ho : h.onto t r) (hd : h.dimB t ≤ 3) :
    perp (h.B t) ⊔ byRows (F₃ ∙ r) = ⊤ := by
  have he := finrank_sup_add_finrank_inf_eq (perp (h.B t)) (byRows (F₃ ∙ r))
  rw [(h.proj_disjoint ho).eq_bot,finrank_bot,rows_dim] at he
  have hm := normal_dim (F₃ ∙ r)
  rw [normal_two (h.proj_nonzero ho)] at hm
  have hp : h.dimB t + finrank F₃ (perp (h.B t)) = 9 := perp_dim _
  have := h.proj_dim ho
  exact eq_top_of_finrank_eq (by rw [dimM];omega)

theorem actor_rows (hz : z ∈ h.trim t) (ho : h.onto t r) (hd : h.dimB t ≤ 3) (Y : M F₃) :
    ∃ x, h.actor z Y = h.actor z (dy x r) := by
  obtain ⟨A,ha,B,hb,rfl⟩ := Submodule.mem_sup.mp ((h.proj_plus ho hd).ge (mem_top (x := Y)))
  obtain ⟨x,rfl⟩ := mem_rows_ray.mp hb
  exact ⟨x,by rw [map_add,LinearMap.mem_ker.mp ((h.actor_image hz).bound ha),zero_add]⟩

theorem actor_closed (hz : z ∈ h.trim t) (ho : h.onto t r) (hd : h.dimB t ≤ 3)
    (hp : h.probe r q) (hy : h.reading r q z = 0) :
    (h.actor z).range ≤ (evalColumn q).ker := by
  rintro _ ⟨Y,rfl⟩
  obtain ⟨x,hx⟩ := h.actor_rows hz ho hd Y
  rw [LinearMap.mem_ker,hx]
  change h.actor z (dy x r) *ᵥ q = 0
  rw [h.actor_probe hp,hy,zero_smul]

theorem floor_six (hw : w ∈ h.trim t) (hp : h.probe r q)
    (hy : h.reading r q w ≠ 0) (hz : z ∈ h.trim t)
    (hk : (h.actor z).range ≤ (evalColumn q).ker)
    (ht : 3 ≤ finrank F₃ (h.actor z).range) : 6 ≤ finrank F₃ (h.floor t) := by
  have he := dim_map (evalColumn q) (h.floor t)
  have ho : (h.floor t).map (evalColumn q) = ⊤ :=
    top_unique ((h.actor_observe hp hy).ge.trans (Submodule.map_mono (h.actor_le hw)))
  rw [ho,finrank_top,dimV] at he
  have hm := ht.trans (finrank_mono (le_inf (h.actor_le hz) hk))
  omega

theorem floor_cap (ht : t ⊆ h.s) (hn : t.Nonempty) : finrank F₃ (h.floor t) < t.ncard := by
  obtain ⟨i,hi⟩ := hn
  have hh : h.floor t < h.U t := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hh
    exact h.x_ne (ht hi) (h.block_zero (hh (mem_hull _ hi)).2)
  exact (Submodule.finrank_lt_finrank_of_lt hh).trans_le (width_le _ _)

theorem actor_two (hw : w ∈ h.trim t) (hp : h.probe r q)
    (hy : h.reading r q w ≠ 0) (hz : z ∈ h.trim t)
    (hx : h.reading r q z = 0) (hd : h.dimB t ≤ 3)
    (ht : 3 ≤ finrank F₃ (h.actor z).range) : 6 ≤ finrank F₃ (h.floor t) :=
  h.floor_six hw hp hy hz (h.actor_closed hz (h.proj_of_probe hw hp hy) hd hp hx) ht

def meter (r q : V F₃) : V F₃ →ₗ[F₃] F₃ where
  toFun := h.reading r q
  map_add' x y := by rw [reading,map_add,add_mulVec,dotProduct_add]
  map_smul' a x := by rw [reading,map_smul,smul_mulVec,dotProduct_smul];rfl

structure Hole (L : Lines F₃) (r z : V F₃) : Prop where
  positive : 2 ≤ finrank F₃ (h.actor z).range
  nonzero : ∀ i ∈ h.s, r ᵥ* h.b i ≠ 0
  pivot : ∀ x, h.actor z (dy x r) = 0
  measures : ∀ w ∉ L, ∃ q, h.probe r q ∧ h.reading r q w ≠ 0

structure Stencil (L : Lines F₃) (r : V F₃) : Prop where
  dim : finrank F₃ L ≤ 1
  ordinary : ∀ w ∉ L, ∃ y q, h.probe y q ∧ h.reading y q w ≠ 0
  exceptional : ∀ z ∈ L, z ≠ 0 → h.Hole L r z

theorem trim_disjoint (hd : Disjoint t g) : Disjoint (h.trim t) (h.trim g) := by
  apply Submodule.disjoint_def.mpr
  intro z ht hg
  have he : z ∈ normal (h.D h.s) := by
    have hu : h.trim ∅ = normal (h.D h.s) := by simp [trim,outer]
    rw [←hu,h.on_trim]
    intro i hi _
    by_cases hn : i ∈ t
    · exact h.on_trim.mp hg _ hi (Set.disjoint_left.mp hd hn)
    exact h.on_trim.mp ht _ hi hn
  have hz : finrank F₃ (normal (h.D h.s)) = 0 := by
    have ht : h.d h.s + finrank F₃ (normal (h.D h.s)) = 3 := normal_dim _
    rw [h.d_full] at ht
    omega
  rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at he
  exact he

theorem trim_nonzero (hh : 0 < h.privateDim i) : ∃ z ∈ h.trim (h.group i), z ≠ 0 := by
  apply (Submodule.ne_bot_iff _).mp
  intro he
  exact hh.ne' (Submodule.finrank_eq_zero.mpr he)

theorem hole_cost (hf : h.Hole L r z) (hz : z ∈ h.trim t)
    (hi : i ∈ t) (hi' : i ∈ h.s) : 3 ≤ h.dimB t := by
  have hn : finrank F₃ (h.actor z).range < h.dimB t := by
    refine lt_of_le_of_ne (h.actor_image hz).dim ?_
    intro he
    have hk := (h.actor_image hz).exact_ker he
    obtain ⟨x,hx⟩ := dual_vector (hf.nonzero _ hi')
    have hy : dy x r ∈ perp (h.B t) := hk.le (LinearMap.mem_ker.mpr (hf.pivot _))
    exact one_ne_zero (hx.symm.trans ((dy_trace _ _ _).symm.trans (mem_perp_hull.mp hy _ hi)))
  exact (hf.positive.trans_lt hn)

theorem hole_at_three (hf : h.Hole L r z) (hz : z ∈ h.trim t)
    (hd : h.dimB t ≤ 3) : h.trim t ≤ L := by
  intro w hw
  by_contra hn
  obtain ⟨q,hq,hw'⟩ := hf.measures _ hn
  have ht := h.proj_of_probe hw hq hw'
  have he : (h.actor z).range = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨Y,rfl⟩
    obtain ⟨x,hx⟩ := h.actor_rows hz ht hd Y
    rw [hx,hf.pivot]
    exact zero_mem _
  have := hf.positive
  rw [he,finrank_bot] at this
  omega

theorem trim_one (hb : h.Stencil L r) (hd : h.dimB t ≤ 3) (hu : finrank F₃ (h.floor t) < 6) :
    finrank F₃ (h.trim t) ≤ 1 := by
  by_contra! hh
  have hn : ¬ h.trim t ≤ L := fun ht => hh.not_ge ((finrank_mono ht).trans hb.dim)
  obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp hn
  obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hw'
  have hex : h.trim t ⊓ (h.meter y q).ker ≠ ⊥ := by
    intro he
    have hu := dim_map (h.meter y q) (h.trim t)
    rw [he,finrank_bot,add_zero] at hu
    have ht := Submodule.finrank_le ((h.trim t).map (h.meter y q))
    rw [hu,Module.finrank_self] at ht
    omega
  obtain ⟨z,⟨hz,hx⟩,hz'⟩ := (Submodule.ne_bot_iff _).mp hex
  have hm : z ∉ L := fun hl =>
    hn (h.hole_at_three (hb.exceptional _ hl hz') hz hd)
  obtain ⟨y',q',hp',hy'⟩ := hb.ordinary _ hm
  exact hu.not_ge (h.actor_two hw hp hy hz (LinearMap.mem_ker.mp hx)
    hd (h.actor_large hp' hy'))

theorem trim_private (hb : h.Stencil L r) (hi : i ∈ h.s) : h.privateDim i ≤ 1 := by
  have hp := h.private_cost i
  have hh := h.group_cap hi
  by_cases hd : h.dimB (h.group i) ≤ 3
  · exact h.trim_one hb hd ((h.floor_cap (h.group_sub _) ⟨_,h.point hi⟩).trans_le
      (hh.trans (by decide)))
  omega

theorem trim_cost (hb : h.Stencil L r) (hi : i ∈ h.s) (hh : 0 < h.privateDim i) :
    3 ≤ h.dimB (h.group i) := by
  obtain ⟨z,hz,hz'⟩ := h.trim_nonzero hh
  by_cases hl : z ∈ L
  · exact h.hole_cost (hb.exceptional z hl hz') hz (h.point hi) hi
  obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hl
  exact h.proj_dim (h.proj_of_probe hz hp hy)

theorem trim_pair (hb : h.Stencil L r) (hj : j ∈ h.other i)
    (hi' : 0 < h.privateDim i) (hj' : 0 < h.privateDim j) :
    h.supplies i ∨ h.supplies j := by
  obtain ⟨z,hz,hz'⟩ := h.trim_nonzero hi'
  obtain ⟨w,hw,hw'⟩ := h.trim_nonzero hj'
  by_cases hl : z ∈ L
  · have hm : w ∉ L := by
      intro hwL
      rw [line_of_mem hl hz' hb.dim] at hwL
      exact hw' (Submodule.disjoint_def.mp (h.trim_disjoint (h.group_disjoint hj.2)) w
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) hwL) hw)
    obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hm
    exact Or.inr (h.proj_supply (h.proj_of_probe hw hp hy))
  obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hl
  exact Or.inl (h.proj_supply (h.proj_of_probe hz hp hy))

theorem trim_null (hb : h.Stencil L r) (hx : x ≠ 0) (hh : ∀ i ∈ t, h.b i *ᵥ x = 0) :
    h.trim t ≤ L := by
  intro z hz
  by_contra hn
  obtain ⟨y,q,hp,hy⟩ := hb.ordinary _ hn
  have he : dy x y ∈ perp (h.B t) := by
    refine mem_perp_hull.mpr ?_
    intro i hi
    rw [dy_trace,←dotProduct_mulVec,hh i hi,dotProduct_zero]
  have hw := (h.actor_image hz).bound he
  have hu := h.actor_probe hp z x
  rw [LinearMap.mem_ker.mp hw,zero_mulVec] at hu
  exact (smul_ne_zero hy hx) hu.symm

theorem trim_six (hb : h.Stencil L r) (hi : i ∈ h.s) (hd : h.dimB (h.other i) = 6) :
    normal (h.D (h.group i)) ≤ L := by
  have hh := h.trim_null hb (h.x_ne hi) (fun _ hj => h.six_off hi hd.le hj)
  have he : h.outer (h.other i) = h.group i := Set.sdiff_sdiff_cancel_left (h.group_sub _)
  rwa [trim,he] at hh

theorem trim_two (hb : h.Stencil L r) (hi : i ∈ h.s) (hd : h.dimB (h.other i) = 6) :
    2 ≤ h.d (h.group i) := by
  have hh := (finrank_mono (h.trim_six hb hi hd)).trans hb.dim
  have hu : h.d (h.group i) + finrank F₃ (normal (h.D (h.group i))) = 3 := normal_dim _
  omega

theorem estimates (hb : h.Stencil L r) : h.Estimates :=
  ⟨fun _ hi => h.trim_private hb hi,fun _ hi => h.trim_cost hb hi,
    fun _ hi => h.trim_two hb hi,fun _ _ _ hj => h.trim_pair hb hj⟩

end

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev panel (r : V F₃) := byCols (normal (F₃ ∙ r))
abbrev zone (r : V F₃) := rectangle (normal (F₃ ∙ r)) (normal h.P)
abbrev shadow (r : V F₃) := (panel r).comap h.sectionMap
abbrev y (r : V F₃) (i : I) := r ᵥ* h.b i

structure Square (r : V F₃) : Prop where
  nz : r ≠ 0
  cols : h.H ≤ panel r

theorem panel_iff : X ∈ panel r ↔ r ᵥ* X = 0 := by
  rw [←mulVec_transpose]
  change X ∈ _ ↔ evalColumn r Xᵀ = 0
  rw [←LinearMap.mem_ker,evalColumn_ker,mem_rows]
  exact mem_cols

theorem square_of (hd : finrank F₃ Q = 2) (hh : h.H ≤ byCols Q) :
    ∃ r, h.Square r := by
  have he := normal_dim Q
  obtain ⟨r,hr,hr'⟩ := (Submodule.ne_bot_iff (normal Q)).mp
    (by intro hk;rw [hk,finrank_bot] at he;omega)
  have he' := line_of_mem hr hr' (by omega)
  exact ⟨r,hr',by rwa [panel,←he',normal_normal]⟩

theorem zone_le (hs : h.Square r) : h.H ≤ h.zone r :=
  le_inf hs.cols h.rim.row_block

theorem zone_dim (hs : h.Square r) : finrank F₃ (h.zone r) = 4 := by
  rw [zone,rect_dim (normal_two hs.nz),h.rim.plane]

theorem zone_plus (hs : h.Square r) (hx : X ∈ h.zone r) (hx' : X ∉ h.H) :
    h.H ⊔ F₃ ∙ X = h.zone r := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (h.zone_le hs) (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hx)
  rw [Submodule.finrank_sup_span_singleton hx',h.zone_dim hs]
  exact congrArg (· + 1) h.rim.triple

theorem shadow_iff : z ∈ h.shadow r ↔ h.sectionMap z ∈ h.zone r :=
  ⟨fun hz => ⟨hz,h.section_in _⟩,fun hz => hz.1⟩

theorem shadow_miss (hz : z ≠ 0) : h.sectionMap z ∉ h.H :=
  fun hh => hz ((h.section_coords z).symm.trans ((h.coords_ker (h.section_in _)).mpr hh))

theorem coords_sub (hx : X ∈ h.block) : X - h.sectionMap (h.coords X) ∈ h.H := by
  apply (h.coords_ker (sub_mem hx (h.section_in _))).mp
  ext m
  rw [coords,Matrix.mul_sub,trace_sub]
  exact sub_eq_zero.mpr (congrFun (h.section_coords (h.coords X) |>.symm) m)

end Board

end

end Lemmata.MatmulRank23.Ternary.Cp
