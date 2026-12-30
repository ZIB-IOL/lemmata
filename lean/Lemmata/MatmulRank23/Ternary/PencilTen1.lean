module

public import Lemmata.MatmulRank23.Ternary.FiveSections4
public import Lemmata.MatmulRank23.Ternary.Fourteen1

/-!
# Ten positions for a ruling pencil (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem through_cols (hc : CqMiddle I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hs : byCols P ≤ hull a s) :
    (width a s ≤ 4 → s.ncard ≤ 5) ∧ (width a s ≤ 5 → s.ncard ≤ 8) := by
  have hh := flip_subset (perp_hull_le_rows hs)
  have he : active (flipList a) (turn (perp (hull a s))) ⊆ sᶜ := by
    rw [flip_active]; exact perp_scope _ _
  have := dim_perp_hull a s
  have := ncard_parts s
  constructor
  · intro hm
    have := hc.five17 h.flip (plane_normal hp) hh (by rw [turn_dim];omega) he
    omega
  intro hm
  have := hc.four14 h.flip (plane_normal hp) hh (by rw [turn_dim];omega) he
  omega

theorem through_rows (hc : CqMiddle I) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hs : byRows P ≤ hull a s) :
    (width a s ≤ 4 → s.ncard ≤ 5) ∧ (width a s ≤ 5 → s.ncard ≤ 8) := by
  have he := through_cols hc h.flip hn hp (s := s) (by rw [turn_hull];exact flip_subset hs)
  rwa [flip_width] at he

theorem ruling_plane (hq : finrank F₃ Q = 1) (hl : S ≤ byCols Q) (hd : finrank F₃ S = 2) :
    finrank F₃ (rightDirs S) = 2 ∧ S = rectangle Q (rightDirs S) := by
  obtain ⟨X,hx,Y,hy,ha⟩ := some_pair hd.ge
  have hs : F₃ ∙ X ⊔ F₃ ∙ Y = S := Submodule.eq_of_le_of_finrank_eq
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy))
    (ha.dim.trans hd.symm)
  have hh : rightDirs S ≤ rPart X ⊔ rPart Y := by
    refine right_min.mpr ?_
    rw [← hs]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_left))
      ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_right))
  have hr := (finrank_mono hh).trans (dim_join _ _)
  rw [rPart_dim,rPart_dim] at hr
  have : finrank F₃ (rightDirs S) = 2 := by
    have := rank_le_cols (hl hx);have := rank_le_cols (hl hy)
    have := column_ruling_dim hq hl;omega
  exact ⟨this,Submodule.eq_of_le_of_finrank_eq (le_inf hl (right_min.mp le_rfl))
    (hd.trans (pencil_dim_rows hq this).symm)⟩

/-- A ruling pencil on eight places with the bounds from the preceding cuts. -/
structure Pencil (a b c : I → M F₃) (t : Set I) (P Q : Lines F₃) : Prop where
  formula : Formula a b c
  caps : CqMiddle I
  count : Fintype.card I ≤ 22
  line : finrank F₃ Q = 1
  plane : finrank F₃ P = 2
  size : t.ncard = 8
  scope : active c (rectangle Q P) = t

theorem of_eight (hc : CqMiddle I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hq : finrank F₃ Q = 1) (hl : S ≤ byCols Q) (hd : finrank F₃ S = 2)
    (hs : active c S = t) (ht : t.ncard = 8) : Pencil a b c t (rightDirs S) Q := by
  obtain ⟨hp,he⟩ := ruling_plane hq hl hd
  exact ⟨hf,hc,hn,hq,hp,ht,by rwa [← he]⟩

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem dim (h : Pencil a b c t P Q) : finrank F₃ (rectangle Q P) = 2 := pencil_dim_rows h.line h.plane

theorem interior (h : Pencil a b c t P Q) :
    Computes c a b t (rectangle Q (P)) := h.formula.cycle.cycle.computes h.scope.le

theorem inside_left (h : Pencil a b c t P Q) : byCols Q ≤ hull b t := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := P) (by rw [h.plane];decide)
  have he := (h.interior (dy_rect hq hr)).left_space
  rw [cPart_dy hr0] at he
  rwa [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hq)
    ((finrank_span_singleton hq0).trans h.line.symm)] at he

theorem inside_right (h : Pencil a b c t P Q) : byRows (P) ≤ hull a t := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  refine rows_le_iff.mpr fun r hr v => ?_
  have he := (h.interior (dy_rect hq hr)).right_space
  rw [rPart_dy hq0] at he
  exact rows_ray.mp he v

theorem least (h : Pencil a b c t P Q) : LeastSupport c (rectangle Q P) := by
  intro a' b' c' h'
  rw [h.scope,h.size]
  exact h'.panel_pencil_cols h.count h.line inf_le_left h.dim.ge (.refl _)

theorem widths (h : Pencil a b c t P Q) :
    width b t = 5 ∧ hull a t = byRows P := by
  have he := (pencil_cost_rows I h.line h.plane).joint h.interior h.scope.ge inf_le_left inf_le_right
  rw [h.line,h.plane,h.size] at he
  have hh : 5 ≤ width b t := by
    by_contra! hsmall
    have := (through_cols h.caps h.formula.cycle h.count h.line h.inside_left).1 (by omega)
    have := h.size
    omega
  have ht := plane_width' h.plane h.inside_right
  refine ⟨by omega,(Submodule.eq_of_le_of_finrank_le h.inside_right ?_).symm⟩
  rw [rows_dim,h.plane]
  change width a t ≤ 3 * 2
  omega

theorem six (h : Pencil a b c t P Q) : width a t = 6 := by rw [width,h.widths.2,rows_dim,h.plane]

theorem two (h : Pencil a b c t P Q) : readWidth b (perp (byCols Q)) t = 2 := by
  have he : readWidth b (perp (byCols Q)) t + 3 * finrank F₃ Q = width b t :=
    exteriorTests_dim h.inside_left
  rw [h.line,h.widths.1] at he
  omega

theorem tight (h : Pencil a b c t P Q) :
    width a t + readWidth b (perp (byCols Q)) t = t.ncard := by
  rw [h.six,h.two,h.size]

theorem complement (h : Pencil a b c t P Q) : tᶜ.ncard = 14 := by
  have := Near.twenty_two h.formula;have := h.count
  have := h.size;have := ncard_parts t;omega

theorem extended (h : Pencil a b c t P Q) (hi : i ∉ t) : a i ∉ byRows P := by
  intro hn
  have hs : hull a (insert i t) ≤ byRows P := by
    refine hull_le.mpr fun j hj => ?_
    rcases Set.mem_insert_iff.mp hj with rfl|hj
    · exact hn
    exact h.widths.2.le (mem_hull a hj)
  exact h.caps.neighbor h.formula h.plane hs (by rw [Set.ncard_insert_of_notMem hi,h.size])
    h.line (.inl inf_le_left) h.dim.ge (h.scope.le.trans (Set.subset_insert _ _))

theorem support (h : Pencil a b c t P Q) : active a (byCols (normal P)) = tᶜ := by
  apply Set.ext
  intro i
  rw [← not_iff_not,inactive,perp_cols,normal_normal,Set.notMem_compl_iff]
  exact ⟨fun hi => by_contra fun hn => h.extended hn hi,
    fun hi => h.widths.2.le (mem_hull a hi)⟩

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem dyad (hc : CqMiddle I) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) :
    wt a X = 3 ∨ (wt a X = 5 ∧ width b (seen a X) = 4 ∧ width c (seen a X) = 4)
      ∨ 7 ≤ wt a X := by
  rcases Residual.dyad h hn hx with hh|⟨hh,hb,hc'⟩
  · exact .inl hh
  have hw := h.factor_rank X
  rw [hx] at hw
  have ht := h.gives (Set.Subset.refl (seen a X))
  have hl := (through_cols hc h.cycle.cycle hn ((cPart_dim _).trans hx) ht.left_space).1
  have hr := (through_rows hc h.cycle hn ((rPart_dim _).trans hx) ht.right_space).1
  unfold wt at *;omega

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

abbrev packet (c : I → M F₃) (P Q : Lines F₃) (i : I) := cell c (rectangle Q P) i
abbrev out (b : I → M F₃) (Q : Lines F₃) (v : Set I) := readWidth b (perp (byCols Q)) v

theorem sub (h : Pencil a b c t P Q) (i : I) : packet c P Q i ⊆ t :=
  cell_sub_active.trans h.scope.le

theorem read (h : Pencil a b c t P Q) (hi : i ∈ t) :
    ∃ X ∈ rectangle Q P, X.rank = 1 ∧ seen c X = t \ packet c P Q i := by
  let D := cut c (rectangle Q P) i
  have hd : finrank F₃ D = 1 := by
    have := dim_cut c _ (h.scope.ge hi);have := h.dim
    unfold D cut;omega
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := D) (by omega)
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hx0).trans hd.symm)
  refine ⟨X,hx.1,pure_cols h.line inf_le_left _ hx.1 hx0,?_⟩
  rw [← h.scope,packet,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)]
  rw [← active_line]
  exact congrArg (active c) he

theorem split (h : Pencil a b c t P Q) (hi : i ∈ t) :
    width a (packet c P Q i) + out b Q (packet c P Q i) = (packet c P Q i).ncard ∧
    width a (packet c P Q i) + width a (t \ packet c P Q i) = 6 ∧
    out b Q (packet c P Q i) + out b Q (t \ packet c P Q i) = 2 := by
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  obtain ⟨hv,_,hw,hr⟩ := h.formula.cycle.cycle.split_count (cols_sends (show rectangle Q P ≤ byCols Q from inf_le_left))
    rfl rfl (cut_le (i := i)) (by rw [h.scope];exact h.tight) hx (cell_seen hx hxi)
  rw [show active c (rectangle Q P) \ active c (cut c (rectangle Q P) i) = packet c P Q i from rfl] at hv hw hr
  have he : t \ packet c P Q i = active c (cut c (rectangle Q P) i) := by
    rw [← h.scope,packet,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le)]
  rw [← he,h.scope,h.six] at hw
  rw [← he,h.scope,h.two] at hr
  exact ⟨hv,hw.symm,hr.symm⟩

theorem alternatives (h : Pencil a b c t P Q) (hi : i ∈ t) :
    ((packet c P Q i).ncard = 1 ∧ width a (packet c P Q i) = 1 ∧ out b Q (packet c P Q i) = 0)
    ∨ ((packet c P Q i).ncard = 3 ∧ width a (packet c P Q i) = 2 ∧ out b Q (packet c P Q i) = 1)
    ∨ ((packet c P Q i).ncard = 5 ∧ width a (packet c P Q i) = 3 ∧ out b Q (packet c P Q i) = 2) := by
  obtain ⟨X,hX,hx,he⟩ := h.read hi
  have hw := dyad h.caps h.formula.cycle.cycle h.count hx
  rw [wt,he] at hw
  obtain ⟨hp,hq,_⟩ := h.split hi
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size
  have hpos := Set.ncard_mono (Set.singleton_subset_iff.mpr (in_cell (h.scope.ge hi)))
  rw [Set.ncard_singleton] at hpos
  change 1 ≤ (packet c P Q i).ncard at hpos
  have := width_le a (t \ packet c P Q i)
  have hr := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c X))).right_space
  have hd := finrank_mono hr;rw [rows_dim,rPart_dim,hx,← width,he] at hd
  have hh : 1 ≤ out b Q (packet c P Q i) →
      2 + out b Q (packet c P Q i) ≤ (packet c P Q i).ncard :=
    h.least.cell_bound h.formula.cycle.cycle (cols_sends inf_le_left) h.scope
      h.tight (h.scope.ge hi)
  omega

end Oc.Pencil

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem single_read (hi : i ∈ t) (hd : out b Q (packet c P Q i) = 0) :
    packet c P Q i = {i} ∧ b i ∈ byCols Q := by
  have hh := h.alternatives hi
  have hh' : i ∈ packet c P Q i := in_cell (h.scope.ge hi)
  have he := Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hh')
    (by rw [Set.ncard_singleton];omega)
  refine ⟨he.symm,?_⟩
  rw [← perp_perp (byCols Q)]
  exact inactive.mp ((read_zero _ _ _).mp hd hh')

theorem single_pair (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    (hi' : packet c P Q i = {i}) (hj' : packet c P Q j = {j}) :
    Apart F₃ (b i) (b j) := by
  obtain ⟨k,hk,_,hd⟩ := new_cell (a := c) (S := rectangle Q P) (t := ∅)
    (c := b) (L := perp (byCols Q)) (by
      rw [h.scope,show readWidth b (perp (byCols Q)) t = 2 from h.two]
      rw [(read_zero _ _ _).mpr (Set.empty_subset _)];decide)
  have ht := h.scope.le hk
  have hg := h.alternatives ht
  change 1 ≤ out b Q (packet c P Q k) at hd
  have hm : 3 ≤ (packet c P Q k).ncard := by omega
  have hu {l} (hl : packet c P Q l = {l}) : l ∉ packet c P Q k := by
    intro hn
    have hh : packet c P Q k = {l} := (cell_eq hn).trans hl
    rw [hh,Set.ncard_singleton] at hm
    omega
  obtain ⟨X,hX,hx,he⟩ := h.read ht
  have hx' := he.ge (show i ∈ t \ packet c P Q k from ⟨hi,hu hi'⟩)
  have hy' := he.ge (show j ∈ t \ packet c P Q k from ⟨hj,hu hj'⟩)
  have hwt : wt c X ≤ 5 := by
    rw [wt,he]
    have := Set.ncard_sdiff_add_ncard_of_subset (h.sub k)
    have := h.size;omega
  rcases dyad h.caps h.formula.cycle.cycle h.count hx with hv|hv|hv
  · have hh : LeastSupport c (F₃ ∙ X) := by
      intro c' a' b' hf
      rw [active_line,active_line,show (seen c X).ncard = 3 from hv]
      exact hf.initial _ hx
    exact FiveSwap.third hh h.formula.cycle.cycle (fun _ hl => cell_ray hx' hl) hx' hy' hne
  · exact h.formula.cycle.cycle.five_last h.count hx hv.1 hx' hy' hne
  omega

theorem part_three (hi : i ∈ t) (hd : (packet c P Q i).ncard = 3) :
    width a (packet c P Q i) = 2 ∧ out b Q (packet c P Q i) = 1 ∧
    width b (packet c P Q i) = 3 := by
  have hh := h.alternatives hi
  exact ⟨by omega,by omega,FiveSwap.also_three h.least h.formula.cycle.cycle
    (Set.Subset.refl _) hd (by omega)⟩

theorem part_five (hi : i ∈ t) (hd : (packet c P Q i).ncard = 5) :
    width a (packet c P Q i) = 3 ∧ out b Q (packet c P Q i) = 2 ∧
    width b (t \ packet c P Q i) = 3 := by
  have hh := h.alternatives hi
  obtain ⟨X,hX,hx,he⟩ := h.read hi
  have hv := (h.formula.cycle.cycle.gives (Set.Subset.refl (seen c X))).left_space
  have hl := finrank_mono hv
  rw [cols_dim,cPart_dim,hx,← width,he] at hl
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i);have := h.size
  have := width_le b (t \ packet c P Q i)
  exact ⟨by omega,by omega,by omega⟩

theorem pattern :
    (∃ i ∈ t, (packet c P Q i).ncard = 5)
    ∨ (∃ i ∈ t, ∃ j ∈ t, (packet c P Q i).ncard = 3 ∧
      (packet c P Q j).ncard = 3 ∧ Disjoint (packet c P Q i) (packet c P Q j)) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have far (u : Set I) (hu : out b Q u ≤ 1) :
      ∃ i ∈ t, i ∉ u ∧ (packet c P Q i).ncard = 3 := by
    obtain ⟨i,hi,he,hd⟩ := new_cell (a := c) (S := rectangle Q P) (t := u)
      (c := b) (L := perp (byCols Q)) (by rw [h.scope,h.two];exact Nat.lt_succ_iff.mpr hu)
    have ht := h.scope.le hi
    have hh := h.alternatives ht
    change 1 ≤ out b Q (packet c P Q i) at hd
    have hv : (packet c P Q i).ncard ≠ 5 := fun hh => hn ⟨_,ht,hh⟩
    exact ⟨i,ht,he,by omega⟩
  obtain ⟨i,hi,_,h₁⟩ := far ∅ (by unfold out;rw [(read_zero _ _ _).mpr (Set.empty_subset _)];decide)
  obtain ⟨j,hj,hij,h₂⟩ := far _ (h.part_three hi h₁).2.1.le
  exact ⟨_,hi,_,hj,h₁,h₂,distinct_cells hij⟩

theorem left_five (hi : i ∈ t) (hd : (packet c P Q i).ncard = 5)
    (hj : j ∈ t \ packet c P Q i) : packet c P Q j = {j} ∧ b j ∈ byCols Q := by
  have hh := (h.split hi).2.2
  rw [(h.part_five hi hd).2.1] at hh
  have hv := read_mono b (perp (byCols Q)) (show packet c P Q j ⊆ t \ packet c P Q i from
    fun _ hk => ⟨h.sub _ hk,Set.disjoint_left.mp (distinct_cells hj.2).symm hk⟩)
  apply h.single_read hj.1
  unfold out at *;omega

theorem left_three (_hi : i ∈ t) (_hj : j ∈ t) (hd : (packet c P Q i).ncard = 3)
    (he : (packet c P Q j).ncard = 3) (hu : Disjoint (packet c P Q i) (packet c P Q j))
    (hk : k ∈ t \ (packet c P Q i ∪ packet c P Q j)) :
    packet c P Q k = {k} ∧ b k ∈ byCols Q := by
  have hv := Set.ncard_mono (Set.union_subset
    (Set.union_subset (h.sub i) (h.sub j)) (h.sub k))
  have hg : Disjoint (packet c P Q i ∪ packet c P Q j) (packet c P Q k) :=
    Disjoint.union_left (distinct_cells (fun hm => hk.2 (.inl hm)))
      (distinct_cells (fun hm => hk.2 (.inr hm)))
  rw [Set.ncard_union_eq hg,Set.ncard_union_eq hu,hd,he,h.size] at hv
  have := h.alternatives hk.1
  exact h.single_read hk.1 (by omega)

end Oc.Pencil

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem pencil_cost (hc : CqMiddle I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (ha : active a S = s) (hs : 9 ≤ s.ncard) :
    6 ≤ width c s ∧ 6 ≤ width b s ∧ width b s + width c s ≤ s.ncard + 3 ∧
    (width b s = 6 → ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ hull b s = byRows Q) ∧
    byCols P ≤ hull c s := by
  obtain ⟨hq,he⟩ := ruling_plane hp hl hd
  have hh := hf.computes ha.le
  have hb := hh.right_dirs
  have hw := (pencil_cost_rows I hp hq).joint (he ▸ hh) (he ▸ ha.ge) inf_le_left inf_le_right
  rw [hp,hq] at hw
  obtain ⟨X,hX,hX0⟩ := nonzero_of_dim (A := S) (by omega)
  have hc' := (hh hX).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hX))
    ((cPart_dim _).trans ((pure_cols hp hl _ hX hX0).trans hp.symm))] at hc'
  have := (through_cols hc hf.cycle.cycle hn hp hc').2
  have := hh.right_dim
  refine ⟨by omega,by omega,by omega,fun he => ⟨_,hq,?_⟩,hc'⟩
  exact (Submodule.eq_of_le_of_finrank_eq hb (by rw [rows_dim,hq,← width,he])).symm

theorem no_nine (hc : CqMiddle I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (ha : active a S = s) (hs : s.ncard = 9) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := pencil_cost hc hf hn hp hl hd ha hs.ge
  obtain ⟨Q,hq,hh⟩ := h₄ (by omega)
  exact hc.neighbor hf.cycle hq hh.le hs hp (.inl hl) hd.ge ha.le

export TightRay (group)
abbrev vRank (c : I → M F₃) (P : Lines F₃) (s : Set I) := readWidth c (perp (byCols P)) s

/-- An exterior ruling with no class of six places. -/
structure Ray (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop
    extends RulingFrame a b c s P where
  caps : CqMiddle I
  count : Fintype.card I ≤ 22
  size : s.ncard = 14
  small : ∀ i ∈ s, (group a P i).ncard ≤ 4
  apart : ∀ i ∈ s, FiveSwap.Distinct b (group a P i)

end Oc

namespace Oc.Pencil

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Pencil a b c t P Q)
include h

theorem side (hi : i ∉ t) :
    let S := cut a (byCols (normal P)) i
    finrank F₃ S = 2 ∧ active a S = tᶜ \ group a (normal P) i := by
  constructor
  · have := dim_cut a (byCols (normal P)) (h.support.ge hi)
    rw [cols_dim,normal_line h.plane] at this
    unfold cut;omega
  have ht := active_mono a (cut_le (a := a) (S := byCols (normal P)) (i := i))
  rw [← h.support,group,cell,Set.sdiff_sdiff_cancel_left ht]

theorem class_bound (hi : i ∉ t) :
    (group a (normal P) i).ncard ≤ 4 ∨ (group a (normal P) i).ncard = 6 := by
  obtain ⟨hd,ha⟩ := h.side hi
  have := h.formula.panel_pencil_cols h.count (normal_line h.plane) cut_le hd.ge ha.le
  have hh : (tᶜ \ group a (normal P) i).ncard ≠ 9 := no_nine h.caps h.formula h.count (normal_line h.plane) cut_le hd ha
  have ht : group a (normal P) i ⊆ tᶜ := cell_sub_active.trans h.support.le
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.complement;omega

theorem class_distinct (i : I) : FiveSwap.Distinct b (group a (normal P) i) := by
  intro j hj k hk hjk
  refine ⟨h.formula.cycle.live22 h.count _,fun hm => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hm
  obtain ⟨r,hr⟩ := cell_ratio hk.1 (FiveSwap.related
    (Set.Subset.refl (group a (normal P) i)) hk hj)
  have he := h.formula.pair_move hjk.symm hd.symm r
  have hj' : j ∉ t := h.support.le hj.1
  have hk' : k ∉ t := h.support.le hk.1
  refine h.caps.neighbor he h.plane (s := insert k t) ?_
    (by rw [Set.ncard_insert_of_notMem hk',h.size]) h.line (.inl inf_le_left) h.dim.ge ?_
  · refine hull_le.mpr fun l hl => ?_
    by_cases hn : l = k
    · subst l
      rw [ite_eq_left rfl,← normal_normal P,← perp_cols]
      exact mem_perp.mpr hr
    rw [ite_eq_right hn]
    exact h.widths.2.le (mem_hull a ((Set.mem_insert_iff.mp hl).resolve_left hn))
  rintro l ⟨A,hA,hA'⟩
  refine Set.mem_insert_of_mem _ (by_contra fun hl => hA' ?_)
  have hv : ∀ l ∉ t, trace (c l * A) = 0 :=
    fun m hm => not_not.mp fun hn => hm (h.scope.le ⟨_,hA,hn⟩)
  change trace ((if l = j then c j + (r * d) • c k else c l) * A) = 0
  by_cases hn : l = j
  · subst l
    rw [ite_eq_left rfl,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,hv j hj',hv k hk',
      smul_zero,add_zero]
  rw [ite_eq_right hn,hv _ hl]

theorem next :
    Ray a b c tᶜ (normal P) ∨ ∃ u L, Pencil b c a u L (normal P) ∧ u ⊆ tᶜ := by
  by_cases he : ∃ i ∉ t, (group a (normal P) i).ncard = 6
  · obtain ⟨i,hi,hh⟩ := he
    obtain ⟨hd,ht⟩ := h.side hi
    have := Set.ncard_sdiff_add_ncard_of_subset (show group a (normal P) i ⊆ tᶜ from
      cell_sub_active.trans h.support.le)
    have := h.complement
    exact .inr ⟨_,_,of_eight h.caps h.formula.cycle h.count (normal_line h.plane) cut_le
      hd ht (by omega),Set.sdiff_subset⟩
  exact .inl ⟨⟨h.formula,normal_line h.plane,h.support⟩,h.caps,h.count,h.complement,
    fun i hi => (h.class_bound hi).resolve_right (fun hh => he ⟨i,hi,hh⟩),
    fun i _ => h.class_distinct i⟩

end Oc.Pencil

namespace Oc.Ray

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem code (h : Ray a b c s P) : 7 ≤ width c s ∧ width c s ≤ 8 := by
  have := (h.exterior.ruling_width h.line).2.2
  have := h.size
  have := ncard_parts s;have := h.count
  have := dim_perp_hull c s
  have hx : 3 ≤ finrank F₃ (perp (hull c s)) → 10 ≤ sᶜ.ncard := by
    intro ht
    apply h.caps.triple10 h.formula.cycle.cycle.flip h.plane (flip_subset h.block)
    · rwa [turn_dim]
    rw [flip_active]; exact perp_scope c s
  omega

theorem excess (h : Ray a b c s P) :
    4 ≤ vRank c P s ∧ vRank c P s ≤ 5 ∧ vRank c P s + 3 = width c s := by
  have he : vRank c P s + 3 * finrank F₃ P = width c s :=
    exteriorTests_dim h.common
  have := h.code;rw [h.line] at he;omega

theorem opposite (h : Ray a b c s P) (hi : i ∈ s) :
    let t := s \ group a P i
    7 ≤ width b t ∧ 6 ≤ width c t ∧ width b t + width c t ≤ t.ncard + 3 ∧
    vRank c P t + 3 = width c t := by
  dsimp only
  have hs := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size;have := h.small i hi
  obtain ⟨hl,hr,hj,he,hc⟩ := pencil_cost h.caps h.formula h.count h.line cut_le
    (h.cut_dim hi) (h.rest i) (by omega)
  have hh : vRank c P (s \ group a P i) + 3 * finrank F₃ P = width c (s \ group a P i) :=
    exteriorTests_dim hc
  rw [h.line] at hh
  refine ⟨?_,hl,hj,hh⟩
  by_contra! hsmall
  obtain ⟨Q,hq,hb⟩ := he (by omega)
  have := h.caps.physical9 h.formula.cycle hq hb.le
  omega

variable (h : Ray a b c s P)
include h

theorem prices (hX : X ∈ byCols P) (ht : t ⊆ seen a X) :
    9 + vRank c P t ≤ width b (s \ t) + t.ncard ∧
    width b t + vRank c P s ≤ t.ncard + vRank c P (s \ t) := by
  let u := s \ t
  let W := perp (byCols P)
  have he : s \ u = t := Set.sdiff_sdiff_cancel_left
    (ht.trans ((seen_active a hX).trans h.scope.le))
  have cross {A B : Family F₃} (ha : A ≤ perp (hull b u) ∨ B ≤ perp (hull c u))
      (hb : B ≤ W) : readWidth b A t + readWidth c B t ≤ t.ncard := by
    refine h.formula.read_orth_cross (s := uᶜ)
      (fun i hi => by_contra fun hn => hi.1 ⟨h.scope.le (seen_active a hX hi.2),hn⟩)
      (Set.subset_inter (fun _ hh g => g.2 hh) ht) ?_ ?_
    · intro Y _ Z hz
      rw [trace_mul_cycle,perp_cols_mul (hb hz) hX,Matrix.zero_mul,trace_zero]
    intro Y hy Z hz i hi
    have h₀ : i ∈ u := not_not.mp hi
    rcases ha with h|h
    · rw [mem_perp_hull.mp (h hy) _ h₀,zero_mul]
    rw [mem_perp_hull.mp (h hz) _ h₀,mul_zero]
  have hc := cross (.inl (le_refl _)) (le_refl W)
  have hu : 9 ≤ readWidth b (perp (hull b u)) t + width b u := by
    rw [← he]; exact h.full.ge.trans (dim_shortened b s u)
  have hv := cross (A := ⊤) (B := W ⊓ perp (hull c u)) (.inr inf_le_right) inf_le_left
  rw [read_top] at hv
  have hh := read_drop c W s u
  rw [he] at hh
  change 9 + readWidth c W t ≤ width b u + t.ncard ∧
    width b t + readWidth c W s ≤ t.ncard + readWidth c W u
  omega

theorem private_cost (hi : i ∈ s) :
    let G := group a P i
    9 + vRank c P G ≤ width b (s \ G) + G.ncard ∧
    width b G + vRank c P s ≤ G.ncard + vRank c P (s \ G) := by
  obtain ⟨X,hX,hx⟩ := h.scope.ge hi
  exact h.prices hX (cell_seen hX hx)

theorem private_bounds (hi : i ∈ s) :
    let G := group a P i
    vRank c P G + vRank c P (s \ G) ≤ 5 ∧
    vRank c P G ≤ 2 ∧ 3 ≤ vRank c P (s \ G) ∧ vRank c P (s \ G) + G.ncard ≤ 7 := by
  dsimp only
  have hh := h.private_cost hi
  have hm := h.opposite hi
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i);have := h.size
  omega

end Oc.Ray

namespace Oc

open FyAngle FyProd FiveOuter

variable {γ : V F₃}

structure Chart (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (γ : V F₃) : Prop extends Ray a b c s P, RulingChart a b c s P γ

theorem Ray.chart (h : Ray a b c s P) : ∃ γ, Chart a b c s P γ := by
  obtain ⟨γ,hg,hg0⟩ := nonzero_of_dim (A := P) h.line.ge
  exact ⟨_,h,hg,hg0⟩

end Oc

namespace Oc.Chart

open FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}
variable (h : Chart a b c s P γ)

theorem Wrank (G : Set I) : h.grid.b G = vRank c P G := FyAngle.exterior_rank _ _ _

theorem read : 4 ≤ h.grid.r ∧ h.grid.r ≤ 5 ∧ h.grid.r + 3 = width c s := by
  change 4 ≤ h.grid.b s ∧ h.grid.b s ≤ 5 ∧ h.grid.b s + 3 = width c s
  rw [h.Wrank];exact h.excess

theorem range : h.grid.r ≤ h.grid.k ∧ h.grid.k ≤ 5 := by
  refine ⟨h.grid.minRank,?_⟩
  have hh := (h.costs (G := s) Set.Subset.rfl).2.2
  have he : h.grid.d ∅ = 0 := FyProd.zero _
  rw [Set.sdiff_self,he,Nat.add_zero,h.full,h.size] at hh;omega

theorem g_costs (_hQ : Q ∈ h.grid.points) :
    fyDim b s (h.grid.g Q) + h.grid.a Q ≤ h.grid.m Q ∧
    h.grid.m Q + 9 + h.grid.k ≤ fyDim b s (h.grid.g Q) + h.grid.a Q + s.ncard ∧
    width b (h.grid.g Q) + h.grid.t Q ≤ h.grid.m Q := by
  have hh := h.costs (G := h.grid.g Q) (h.grid.g_in _)
  rw [h.grid.g_rank] at hh
  have ht := h.grid.t_eq Q
  change _ + h.grid.d (s \ h.grid.g Q) = _ at ht
  unfold FyArray.m
  omega

theorem g_min (hQ : Q ∈ h.grid.points) :
    1 ≤ width b (h.grid.g Q) ∧ (2 ≤ h.grid.m Q → 2 ≤ width b (h.grid.g Q)) := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty hQ
  have hh : FiveSwap.Distinct b (h.grid.g Q) := by
    rw [← hi.2,h.g_eq hi.1];exact h.apart i hi.1
  have ht := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (h.formula.cycle.live22 h.count _)] at ht
  refine ⟨ht,fun h2 => ?_⟩
  obtain ⟨j,k,hj,hk,hjk⟩ := (Set.one_lt_ncard_iff (s := h.grid.g Q)).mp h2
  have he := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk)))
  rw [(hh hj hk hjk).dim] at he
  exact he

theorem sub_bound (hQ : Q ∈ h.grid.points) :
    h.grid.m Q ≤ 4 ∧ h.grid.a Q ≤ 2 ∧ fyDim b s (h.grid.g Q) ≤ 2 ∧
    h.grid.p Q + 3 ≤ h.grid.r := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty hQ
  have he := h.grid.p_eq Q
  change _ + h.grid.b (s \ h.grid.g Q) = _ at he
  rw [h.Wrank,← hi.2,h.g_eq hi.1] at he
  have hv := h.private_bounds hi.1;have := h.opposite hi.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [m,← hi.2,h.g_eq hi.1];exact h.small _ hi.1
  · rw [FyArray.a,h.Wrank,← hi.2,h.g_eq hi.1];exact hv.2.1
  · rw [← hi.2,h.g_eq hi.1];unfold fyDim focus
    have := dim_perp_hull b (s \ group a P i);omega
  rw [← hi.2];omega

theorem point_bounds (hQ : Q ∈ h.grid.points) :
    1 ≤ h.grid.a Q ∧ h.grid.m Q ≤ 4 ∧
    h.grid.m Q + h.grid.k ≤ h.grid.a Q + 7 ∧
    (1 ≤ h.grid.t Q → h.grid.t Q + 2 ≤ h.grid.m Q) ∧ h.grid.a Q ≤ 2 := by
  have := h.g_costs hQ;have := h.sub_bound hQ
  have := h.g_min hQ;have := h.size
  exact ⟨hQ,by omega⟩

theorem band_scope (hu : G ⊆ h.grid.band L) : focus b s G ≤ byCols L := by
  have hr : byRows (normal L) ≤ hull b (s \ G) := by
    refine rows_le_iff.mpr fun r hr v => ?_
    have ht : seen a (dy γ r) ⊆ s \ G := by
      intro i hi
      refine ⟨h.scope.le (seen_active _ (dy_cols h.basis _) hi),fun hn => ?_⟩
      exact (h.tests r i).mp hi ((dotProduct_comm _ _).trans (normal_mem.mp hr _ (hu hn).2))
    have hv := (h.formula.gives ht).right_space
    rw [rPart_dy h.basis0] at hv
    exact rows_ray.mp hv v
  have hh := perp_hull_le_cols hr
  rwa [normal_normal] at hh

include h in
theorem spare : sᶜ.ncard = 8 := by
  have := Near.twenty_two h.formula;have := h.count
  have := ncard_parts s;have := h.size;omega

theorem band_short (hl : finrank F₃ L = 2) (hu : G ⊆ h.grid.band L) :
    (4 ≤ fyDim b s G → 6 ≤ G.ncard) ∧
    (5 ≤ fyDim b s G → 9 ≤ G.ncard) ∧
    (6 ≤ fyDim b s G → 11 ≤ G.ncard) := by
  have hh := h.band_scope hu
  have he (hd : 4 ≤ finrank F₃ (focus b s G)) := h.caps.four14 h.formula.cycle hl hh hd (focus_scope _ _ _)
  have hv (hd : 5 ≤ finrank F₃ (focus b s G)) := h.caps.five17 h.formula.cycle hl hh hd (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ G;have := h.spare
  unfold fyDim
  refine ⟨by omega,by omega,fun hd => ?_⟩
  have he := Submodule.eq_of_le_of_finrank_le hh (by rw [cols_dim,hl];exact hd)
  have hm : byRows (normal L) = hull b (s \ G) := by
    rw [← perp_cols,← he,focus,perp_perp]
  have hv := Residual.row_cap h.formula.cycle h.count (normal_line hl) hm.ge
  have := Set.ncard_sdiff_add_ncard_of_subset (show G ⊆ s from hu.trans (h.grid.band_in _))
  have := h.size;omega

theorem mark_cap (hv : h.grid.b G ≤ 1) : G.ncard ≤ 5 := by
  have he := read_sum c (perp (byCols P)) G
  have hk : perp (byCols P) ⊓ perp (hull c G) ≤ byRows (normal P) := by
    rw [← perp_cols];exact inf_le_left
  have hu : active (flipList c) (turn (perp (byCols P) ⊓ perp (hull c G))) ⊆ Gᶜ := by
    rw [flip_active];exact (active_mono _ inf_le_right).trans (perp_scope _ _)
  rw [h.Wrank] at hv
  have hd := perp_dim (byCols P);rw [cols_dim,h.line] at hd
  unfold vRank at hv
  have := h.caps.five17 h.formula.cycle.cycle.flip h.plane (flip_subset hk)
    (by rw [turn_dim];omega) hu
  have := ncard_parts G;have := h.count;omega

theorem blank_cap (hv : h.grid.b G = 0) : G.ncard ≤ 3 := by
  rw [h.Wrank,vRank,read_zero] at hv
  refine Residual.col_cap h.formula.cycle.cycle h.count h.line (hull_le.mpr ?_)
  intro i hi
  rw [← perp_perp (byCols P)]
  exact inactive.mp (hv hi)

theorem population : total h.grid.points h.grid.m + h.grid.off.ncard = 14 ∧
    h.grid.off.ncard ≤ 3 :=
  ⟨h.grid.population.trans h.size,h.blank_cap h.grid.b_off⟩

theorem cost_five (hk : h.grid.k = 5) (hg : G ⊆ s) :
    fyDim b s G + h.grid.d G = G.ncard := by
  have := h.costs hg;have := h.size;omega

theorem direct_local (hk : h.grid.k = 5) (hd : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q)
    (hQ : Q ∈ h.grid.points) : h.grid.m Q = h.grid.a Q + 2 := by
  obtain ⟨h₁,_,h₂,h₃,_⟩ := h.point_bounds hQ
  rw [hd Q hQ] at h₃;omega

theorem direct_sum (hk : h.grid.k = 5) (hd : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q)
    {ρ : Set (Lines F₃)} (hs : ρ ⊆ h.grid.points) :
    total ρ h.grid.m = total ρ h.grid.a + ρ.ncard * 2 := by
  have he := total_eq (ρ := ρ) (f := h.grid.m) (g' := fun Q => h.grid.a Q + 2)
    (fun Q hQ => h.direct_local hk hd (hs hQ))
  rwa [total_add,total_const] at he

theorem direct_count (hk : h.grid.k = 5) (hd : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q) :
    h.grid.points.ncard = 4 ∧ h.grid.off.ncard = 1 := by
  have he := h.direct_sum hk hd Set.Subset.rfl
  rw [← h.grid.k_exact hd,hk] at he
  have := h.population
  have hi : ∃ Q ∈ h.grid.points, h.grid.a Q = 1 := by
    by_contra! hbad
    have hh := le_each (ρ := h.grid.points) (n := 2) (f := h.grid.a)
      (fun Q hQ => by have := (h.point_bounds hQ).1;have := hbad Q hQ;omega)
    rw [← h.grid.k_exact hd,hk] at hh
    omega
  obtain ⟨Q,hQ,hQ'⟩ := hi
  have hb : h.grid.b (h.grid.g Q ∪ h.grid.off) ≤ 1 := by
    have hh := h.grid.badd (h.grid.g Q) h.grid.off
    rw [h.grid.b_off,add_zero] at hh;exact hh.trans hQ'.le
  have hu := h.mark_cap hb
  have hd' : Disjoint (h.grid.g Q) h.grid.off :=
    Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.grid.marks_g hQ hi)
  rw [Set.ncard_union_eq hd',← FyArray.m,h.direct_local hk hd hQ,hQ'] at hu
  omega

theorem chart_arc (hk : h.grid.k = 5) (hd : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q)
    (hl : finrank F₃ L = 2) :
    (h.grid.points ∩ lanes L).ncard ≤ 2 ∧
    (2 ≤ (h.grid.points ∩ lanes L).ncard → h.grid.band L ⊆ h.grid.marks h.grid.points) := by
  let ρ := h.grid.points ∩ lanes L
  let G := h.grid.band L
  have hs : ρ ⊆ h.grid.points := Set.inter_subset_left
  have hr := h.direct_sum hk hd hs
  obtain ⟨hc,ho⟩ := h.direct_count hk hd
  have hρ : total ρ h.grid.a ≤ ρ.ncard + 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hs
    have hh := diff hs h.grid.a
    rw [← h.grid.k_exact hd,hk] at hh
    have hv := le_each (ρ := h.grid.points \ ρ) (n := 1) (f := h.grid.a)
      (fun _ hQ => (h.point_bounds hQ.1).1)
    omega
  have hh : total ρ h.grid.m ≤ G.ncard ∧ G.ncard ≤ total ρ h.grid.m + h.grid.off.ncard :=
    h.grid.n_line L
  have hp := h.band_short hl (Set.Subset.refl G)
  have he : fyDim b s G + h.grid.d G = G.ncard := h.cost_five hk (h.grid.band_in L)
  have hv : h.grid.d G ≤ total ρ h.grid.a := h.grid.d_line L
  have hd' : fyDim b s G ≤ 6 := by
    have hu := finrank_mono (h.band_scope (Set.Subset.refl G))
    rw [cols_dim,hl] at hu;exact hu
  change ρ.ncard ≤ 2 ∧ (2 ≤ ρ.ncard → G ⊆ h.grid.marks h.grid.points)
  have hu : ρ.ncard ≤ 2 := by omega
  refine ⟨hu,fun h2 => ?_⟩
  have hinc : h.grid.marks ρ ⊆ G :=
    (h.grid.marks_le Set.inter_subset_right).trans (h.grid.marks_here L).le
  have hsize : G.ncard ≤ (h.grid.marks ρ).ncard := by rw [h.grid.tally];omega
  exact (Set.eq_of_subset_of_ncard_le hinc hsize).ge.trans (h.grid.marks_le hs)

theorem not_direct (hk : h.grid.k = 5) : ∃ Q, h.grid.t Q < h.grid.a Q := by
  by_contra! hbad
  have hd : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q :=
    fun Q _ => le_antisymm (h.grid.t_a _) (hbad Q)
  obtain ⟨hc,ho⟩ := h.direct_count hk hd
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show h.grid.off.ncard ≠ 0 from
    ho.trans_ne one_ne_zero)
  let R := h.grid.atPt i
  have hn : R ∉ h.grid.points := fun hu => hi.2 (h.grid.marks_g hu (h.grid.in_g hi.1))
  have hv : flat (insert R h.grid.points) := by
    intro Q hQ
    rcases Set.mem_insert_iff.mp hQ with rfl|hQ
    · exact h.grid.pt_dim hi.1
    exact h.grid.point_dim hQ
  have hu := FyArray.arc hv
  rw [Set.ncard_insert_of_notMem hn,hc] at hu
  refine Nat.not_succ_le_self 4 (hu fun L hl => ?_)
  obtain ⟨h₁,h₂⟩ := h.chart_arc hk hd hl
  by_cases hr : R ∈ lanes L
  · have hh : ¬ 2 ≤ (h.grid.points ∩ lanes L).ncard :=
      fun he => hi.2 (h₂ he ((h.grid.band_pt hi.1).mp hr.2))
    rw [Set.insert_inter_of_mem hr,Set.ncard_insert_of_notMem (fun he => hn he.1)];omega
  rw [Set.insert_inter_of_notMem hr]
  exact h₁

theorem four : h.grid.r = 4 := by
  have := h.read;have := h.range
  by_contra hn
  obtain ⟨Q,hQ⟩ := h.not_direct (by omega)
  exact (ne_of_lt hQ) (h.grid.minimal (by omega) Q).2

include h in
theorem seven : width c s = 7 := by have := h.read;have := h.four;omega

end Oc.Chart

theorem Oc.Ray.seven (h : Oc.Ray a b c s P) : width c s = 7 := by
  obtain ⟨γ,hg⟩ := h.chart
  exact hg.seven

structure Oc.Small (I : Type) [Fintype I] : Prop extends CqMiddle I where
  none : ∀ {a b c : I → M F₃} {t : Set I} {P Q : Lines F₃}, Oc.Pencil a b c t P Q → False

namespace Oc.Small

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (hc : Small I) (hn : Fintype.card I ≤ 22)
include hc hn

theorem physical (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (ht : hull a t ≤ byRows P) : t.ncard ≤ 8 := by
  by_contra! hbad
  have hh : t.ncard = 9 := le_antisymm (hc.physical9 hf hp ht) hbad
  obtain ⟨L,S,hL,hs,hd,ha⟩ := hc.peak hf hp ht hh
  exact hc.none (of_eight hc.toCqMiddle hf.cycle hn hL hs hd rfl ha)

theorem least (_hf : Formula a b c) (hp : finrank F₃ P = 1) (hs : active a (byCols P) = s)
    (hw : s.ncard = 14) : LeastSupport a (byCols P) := by
  intro a' b' c' h
  let t := active a' (byCols P)
  have he : hull a' tᶜ ≤ byRows (normal P) := by
    rw [← perp_cols];exact hull_le.mpr fun _ hi => inactive.mp hi
  rw [hs,hw]
  change 14 ≤ t.ncard
  have := hc.physical hn h (plane_normal hp) he
  have := ncard_parts t;have := Near.twenty_two h;omega

theorem pencil (hf : Formula a b c) (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : 2 ≤ finrank F₃ S) (hs : active a S = s) :
    10 ≤ s.ncard ∧ (s.ncard = 10 → width c s = 6 ∧ width b s = 7) := by
  by_cases hh : 10 < s.ncard
  · exact ⟨hh.le,fun hn => (hh.ne hn.symm).elim⟩
  have he := finrank_mono hl;rw [cols_dim,hp] at he
  have hv : finrank F₃ S = 2 := by
    by_contra hm
    have hu := Submodule.eq_of_le_of_finrank_eq hl (by rw [cols_dim,hp];omega)
    have := Cp.ruling13 hn hf hp (hu ▸ hs.le)
    omega
  have hh := hf.panel_pencil_cols hn hp hl hd hs.le
  have he' : s.ncard ≠ 8 := fun he => hc.none
    (of_eight hc.toCqMiddle hf.cycle hn hp hl hv hs he)
  have he'' : s.ncard ≠ 9 := no_nine hc.toCqMiddle hf hn hp hl hv hs
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := pencil_cost hc.toCqMiddle hf hn hp hl hv hs (by omega)
  have hb : width b s ≠ 6 := by
    intro he
    obtain ⟨Q,hq,hb⟩ := h₄ he
    have := hc.physical hn hf.cycle hq hb.le;omega
  omega

theorem pencil_cols (hf : Formula a b c) (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : 2 ≤ finrank F₃ S) (hs : active a S ⊆ s) : 10 ≤ s.ncard :=
  (hc.pencil hn hf hp hl hd rfl).1.trans (Set.ncard_mono hs)

theorem pencil_rows (hf : Formula a b c) (hp : finrank F₃ P = 1) (hl : S ≤ byRows P)
    (hd : 2 ≤ finrank F₃ S) (hs : active a S ⊆ s) : 10 ≤ s.ncard :=
  hc.pencil_cols hn hf.flip hp (flip_subset hl) (by rwa [turn_dim]) (by rwa [flip_active])

end Oc.Small

end

end Lemmata.MatmulRank23.Ternary
