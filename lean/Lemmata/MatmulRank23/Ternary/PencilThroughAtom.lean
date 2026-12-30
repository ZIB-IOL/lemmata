module

public import Lemmata.MatmulRank23.Ternary.FourOnFourteen

/-!
# A ruling pencil through an atom
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Ap

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Rt Oc FiveOuter FyArray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L R U V' : Lines F₃} {X Y Z : M F₃}
    {s t u v g G H D E F w : Set I} {γ η ξ f x y z p q r m n o : V F₃} {i j k l : I}
    {S T W J : Family F₃}
variable {x' y' z' p' q' r' d u' v' : V F₃} {A B C X' Y' Z' : M F₃} {P' Q' L' O : Lines F₃}
variable {t₁ t₂ t₃ : Set I} {α β δ : F₃} {S₁ S₂ S₃ : Family F₃}

/-- The possible exceptions to the remaining support estimate for a pencil
through an atom. The set s lies outside the support of the pencil. -/
structure Through (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) (γ p : V F₃) : Prop where
  atom : (Cp.Atomic a b c (dy γ p))
  caps : RtCaps I
  point : F₃ ∙ γ = P
  axis : finrank F₃ Q = 1
  on_axis : p ∈ (normal Q)
  scope : active a (rectangle P (normal Q)) = (sᶜ)
  short : (sᶜ).ncard ≤ 11
  bad : (sᶜ).ncard = 10 ∨ width c (sᶜ) ≠ 6

namespace Through

variable (h : (Through a b c s P Q γ p))
include h

theorem formula : Formula a b c := h.atom.formula
theorem count : Fintype.card I ≤ 22 := h.atom.count
theorem g0 : γ ≠ 0 := by
  intro he;have := h.atom.rank;rw [he,dy,zero_vecMulVec,rank_zero] at this;omega
theorem p0 : p ≠ 0 := by
  intro he;have := h.atom.rank;rw [he,dy,vecMulVec_zero,rank_zero] at this;omega
theorem line : finrank F₃ P = 1 := h.point ▸ finrank_span_singleton h.g0
theorem plane : finrank F₃ (normal Q) = 2 := plane_normal h.axis
theorem gamma : γ ∈ P := h.point ▸ mem_span_singleton_self _
theorem inside : (dy γ p) ∈ (rectangle P (normal Q)) := dy_rect h.gamma h.on_axis
theorem dim : finrank F₃ (rectangle P (normal Q)) = 2 := pencil_dim_rows h.line h.plane
theorem part : (seen a (dy γ p)) ⊆ (sᶜ) := (seen_active a h.inside).trans h.scope.le
theorem three : (seen a (dy γ p)).ncard = 3 := h.atom.three
theorem small_side : (hull c (seen a (dy γ p))) = (byCols P) := by rw [h.atom.cols,cPart_dy h.p0,h.point]

theorem fresh (hi : i ∈ s) : c i ∉ (byCols P) := by
  have he := h.atom.at_col (i := i)
  rw [cPart_dy h.p0,h.point] at he
  exact fun hn => h.part (he.mp hn) hi

theorem length : 10 ≤ (sᶜ).ncard :=
  (h.caps.pencil10 h.formula h.line inf_le_left h.dim.ge h.scope).1

theorem rest : 7 ≤ (sᶜ \ (seen a (dy γ p))).ncard ∧ (sᶜ \ (seen a (dy γ p))).ncard ≤ 8 := by
  have := h.short;have := h.length;have := h.three
  have := Set.ncard_sdiff_add_ncard_of_subset h.part;omega

theorem outer : s.ncard ≤ 12 := by
  have := h.length;have := h.count;have := ncard_parts s;omega

theorem ranks : 7 ≤ width b (sᶜ) ∧ 6 ≤ width c (sᶜ) := by
  obtain ⟨hl,he,_,hr,_⟩ := Oc.pencil_cost (small h.caps.toCqCaps).toCqMiddle
    h.formula h.count h.line inf_le_left h.dim h.scope (by have := h.length;omega)
  refine ⟨?_,hl⟩
  by_contra! hh
  obtain ⟨L,hL,hb⟩ := hr (by omega)
  have := h.caps.physical h.formula.cycle hL hb.le
  have := h.length;omega

theorem projected : readWidth c (perp (byCols P)) (sᶜ \ (seen a (dy γ p))) + 3 = width c (sᶜ) := by
  have he := Panel.read_extra c (byCols P) (sᶜ \ (seen a (dy γ p)))
  have hu : (hull c (sᶜ \ (seen a (dy γ p)))) ⊔ (byCols P) = (hull c (sᶜ)) := by
    rw [← h.small_side,← hull_union_eq,Set.sdiff_union_of_subset h.part]
  have hv := finrank_sup_add_finrank_inf_eq (hull c (sᶜ \ (seen a (dy γ p)))) (byCols P)
  rw [hu,cols_dim,h.line,← width,← width] at hv;omega

theorem second (hx : X ∈ (rectangle P (normal Q))) (he : X ∉ F₃ ∙ (dy γ p)) : (sᶜ \ (seen a (dy γ p))) ⊆ seen a X := by
  have ha : Apart F₃ (dy γ p) X := ⟨dy_ne h.g0 h.p0,he⟩
  have hu := ha.seen_union h.dim h.inside hx a
  rw [h.scope] at hu
  exact fun _ hi => (hu.ge hi.1).resolve_left hi.2

theorem bound : width b (sᶜ \ (seen a (dy γ p))) + width c (sᶜ) ≤ (sᶜ \ (seen a (dy γ p))).ncard + 3 := by
  obtain ⟨X,hx,he⟩ := Lemmata.MatmulRank23.Ternary.outside (A := (rectangle P (normal Q))) (B := F₃ ∙ (dy γ p))
    (by rw [h.dim,finrank_span_singleton (dy_ne h.g0 h.p0)];decide)
  have hh := h.formula.read_orth hx (cols_sends (show (rectangle P (normal Q)) ≤ (byCols P) from inf_le_left))
    ((seen_active _ hx).trans h.scope.le) (h.second hx he)
    (B := ⊤) (C := perp (byCols P)) le_rfl (by
      intro Y _ Z hz i hi
      rw [mem_perp'.mp hz _ (h.small_side.le (mem_hull c hi)),mul_zero])
  rw [read_top] at hh
  have := h.projected;omega

theorem rank_rest : (width b (sᶜ \ (seen a (dy γ p))) = 4) := by
  have he := width_union b (sᶜ \ (seen a (dy γ p))) (seen a (dy γ p))
  rw [Set.sdiff_union_of_subset h.part] at he
  have := h.ranks;have := h.bound;have := h.bad
  have := width_le b (seen a (dy γ p));have := h.three
  have := Set.ncard_sdiff_add_ncard_of_subset h.part
  have := h.rest;omega

theorem rank_all : (width b (sᶜ) = 7) := by
  have he := width_union b (sᶜ \ (seen a (dy γ p))) (seen a (dy γ p))
  rw [Set.sdiff_union_of_subset h.part] at he
  have := h.ranks;have := h.rank_rest
  have := width_le b (seen a (dy γ p));have := h.three;omega

omit [Fintype I] h in
theorem evaluated (i : I) (y : V F₃) : trace (a i * (dy γ y)) = (a i *ᵥ γ) ⬝ᵥ y := by
  rw [dy,mul_vecMulVec,trace_vecMulVec]

theorem sees_two (hi : i ∈ (seen a (dy γ p))) (hj : j ∈ (seen a (dy γ p))) (hne : i ≠ j) (hy : y ∈ (normal Q)) (hy0 : y ≠ 0)
    (h1 : i ∉ (seen a (dy γ y))) (h2 : j ∉ (seen a (dy γ y))) : False := by
  have hr := dy_rank h.g0 hy0
  have hm : (dy γ y) ∉ F₃ ∙ (dy γ p) := by
    intro he
    have hu := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr he)
      ((finrank_span_singleton (dy_ne h.g0 hy0)).trans
        (finrank_span_singleton (dy_ne h.g0 h.p0)).symm)
    have hh := congrArg (active a) hu
    rw [active_line,active_line] at hh
    exact h1 (hh.ge hi)
  have he : (dy γ y) ∈ (rectangle P (normal Q)) := dy_rect h.gamma hy
  have ht := h.second he hm
  have hv : (seen a (dy γ y)) ⊆ (sᶜ \ (seen a (dy γ p))) ∪ ((seen a (dy γ p)) \ {i,j}) := by
    intro l hl
    have hs := h.scope.le (seen_active a he hl)
    by_cases hd : l ∈ (seen a (dy γ p))
    · exact .inr ⟨hd,by rintro (rfl|rfl);exact h1 hl;exact h2 hl⟩
    exact .inl ⟨hs,hd⟩
  have hh : ((seen a (dy γ p)) \ {i,j}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)),Set.ncard_pair hne,h.three]
  have hw := (width_mono b hv).trans (width_union b _ _)
  have := width_le b ((seen a (dy γ p)) \ {i,j})
  have := h.rank_rest
  have hr' := (h.formula.gives (Set.Subset.refl (seen a (dy γ y)))).right_space
  have hc := Oc.through_rows (small h.caps.toCqCaps).toCqMiddle h.formula.cycle h.count
    ((rPart_dim _).trans hr) hr'
  have := hc.2 (by omega)
  have hn := no_eight h.caps.toCqCaps h.count h.formula hr
  unfold wt at hn
  have := h.rest
  have := Set.ncard_mono ht
  have hu : (sᶜ \ (seen a (dy γ p))) = (seen a (dy γ y)) := Set.eq_of_subset_of_ncard_le ht (by omega)
  have := hc.1 (by rw [← hu,h.rank_rest])
  omega

theorem independent (hi : i ∈ (seen a (dy γ p))) (hj : j ∈ (seen a (dy γ p))) (hne : i ≠ j) :
    (Q ⊔ ((F₃ ∙ (a i *ᵥ γ)) ⊔ (F₃ ∙ (a j *ᵥ γ))) : Lines F₃) = ⊤ := by
  by_contra hn
  have hc := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,dimV] at hc
  obtain ⟨y,hy,hy0⟩ := nonzero_of_dim (A := normal (Q ⊔ ((F₃ ∙ (a i *ᵥ γ)) ⊔ (F₃ ∙ (a j *ᵥ γ))) : Lines F₃))
    (by have := normal_dim (Q ⊔ ((F₃ ∙ (a i *ᵥ γ)) ⊔ (F₃ ∙ (a j *ᵥ γ))) : Lines F₃);omega)
  apply h.sees_two hi hj hne (normal_mem.mpr fun w hw => normal_mem.mp hy w (mem_sup_left hw)) hy0
  · intro hm
    apply hm
    rw [evaluated,dotProduct_comm]
    exact normal_mem.mp hy _ (mem_sup_right (mem_sup_left (mem_span_singleton_self _)))
  intro hm
  apply hm
  rw [evaluated,dotProduct_comm]
  exact normal_mem.mp hy _ (mem_sup_right (mem_sup_right (mem_span_singleton_self _)))

theorem fixed : (rectangle P (normal Q)) ≤ perp (hull a s) := by
  refine fun X hx => mem_perp_hull.mpr ?_
  exact fun i hi => not_ne_iff.mp fun he => h.scope.le (seen_active _ hx he) hi

theorem focus_dim : finrank F₃ (perp (hull b (sᶜ))) = 2 := by
  have := dim_perp_hull b (sᶜ);have := h.rank_all;omega

theorem focus_sub : (perp (hull b (sᶜ))) ≤ (byCols Q) := by
  intro Y hy
  rw [show (byCols Q) = perp (byRows (normal Q)) by rw [perp_rows,normal_normal]]
  apply mem_perp'.mpr
  intro X hx
  have hu (w : V F₃) (hw : w ∈ (normal Q)) : w ᵥ* Y = 0 := by
    have he := h.formula.inter_product
      ((seen_active _ (dy_rect h.gamma hw)).trans h.scope.le)
      (show seen b Y ⊆ s from fun i hi => by_contra fun hn =>
        hi (mem_perp_hull.mp hy i hn))
    have hc : (sᶜ) ∩ s = ∅ := by simp
    have hh : hull c ∅ = ⊥ := le_bot_iff.mp (hull_le.mpr fun _ h => h.elim)
    rw [hc,hh,dy,vecMulVec_mul] at he
    by_contra hn
    exact dy_ne h.g0 hn he
  have hz : X * Y = 0 := funext fun i => hu _ (mem_rows.mp hx i)
  rw [hz,trace_zero]

theorem ruling : finrank F₃ (rightDirs (perp (hull b (sᶜ)))) = 2 ∧ (perp (hull b (sᶜ))) = (rectangle Q (rightDirs (perp (hull b (sᶜ))))) :=
  Oc.ruling_plane h.axis h.focus_sub h.focus_dim

omit [Fintype I] h in
theorem supported : (active b (perp (hull b (sᶜ)))) ⊆ s := by
  exact (perp_scope _ _).trans (by rw [compl_compl])

theorem unique_label (hi : i ∈ (seen a (dy γ p))) : b i ∉ hull b ((sᶜ) \ {i}) := by
  intro hn
  have hh : (hull b (sᶜ)) ≤ hull b ((sᶜ) \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases h : j = i
    · rwa [h]
    exact mem_hull b ⟨hj,h⟩
  have ht : ((sᶜ) \ {i}) ⊆ (sᶜ \ (seen a (dy γ p))) ∪ ((seen a (dy γ p)) \ {i}) := by
    intro j hj
    by_cases hg : j ∈ (seen a (dy γ p))
    · exact .inr ⟨hg,hj.2⟩
    exact .inl ⟨hj.1,hg⟩
  have hu := (show width b (sᶜ) ≤ width b ((sᶜ) \ {i}) from finrank_mono hh).trans
    ((width_mono b ht).trans (width_union _ _ _))
  have := width_le b ((seen a (dy γ p)) \ {i})
  have := Set.ncard_sdiff_singleton_of_mem hi
  have := h.rank_all;have := h.rank_rest;have := h.three;omega

def input (i : I) := if hi : i ∈ (seen a (dy γ p)) then (separator (h.unique_label hi)).choose else 0

theorem isolated (hi : i ∈ (seen a (dy γ p))) : (h.input i) ∈ (perp (hull b ((sᶜ) \ {i}))) ∧ (trace (b i * (h.input i))) ≠ 0 := by
  rw [input,dite_eq_left hi];exact (separator (h.unique_label hi)).choose_spec

theorem input_sub (hi : i ∈ (seen a (dy γ p))) : seen b (h.input i) ⊆ insert i s := by
  intro j hj
  by_cases he : j = i
  · exact .inl he
  exact .inr (by_contra fun hn => hj (mem_perp_hull.mp (h.isolated hi).1 _ ⟨hn,he⟩))

theorem input_vector (hi : i ∈ (seen a (dy γ p))) :
    ∃ u ≠ 0, (trace (b i * (h.input i))) • c i = dy γ u := by
  have hc : c i ∈ (byCols P) := h.small_side.le (mem_hull c hi)
  have he : c i ≠ 0 := fun hh => by
    have hn := Set.ncard_sdiff_singleton_of_mem hi
    have ht : (byCols P) ≤ hull c ((seen a (dy γ p)) \ {i}) := h.small_side.ge.trans (hull_le.mpr fun j hj => by
      by_cases hj' : j = i
      · rw [hj',hh];exact zero_mem _
      exact mem_hull c ⟨hj,hj'⟩)
    have hw := (finrank_mono ht).trans (width_le c _)
    rw [cols_dim,h.line] at hw
    have := h.three;omega
  rw [← h.point] at hc
  exact cols_repr (smul_mem _ (trace (b i * (h.input i))) hc) (smul_ne_zero (h.isolated hi).2 he)

def dir (i : I) := if hi : i ∈ (seen a (dy γ p)) then (h.input_vector hi).choose else 0

theorem vector (hi : i ∈ (seen a (dy γ p))) : (h.dir i) ≠ 0 ∧ (trace (b i * (h.input i))) • c i = (dy γ (h.dir i)) := by
  rw [dir,dite_eq_left hi];exact (h.input_vector hi).choose_spec

theorem in_rows (hi : i ∈ (seen a (dy γ p))) : c i ∈ (byRows (F₃ ∙ (h.dir i))) := by
  apply (Submodule.smul_mem_iff _ (h.isolated hi).2).mp
  rw [(h.vector hi).2];exact dy_rows (mem_span_singleton_self _) _

theorem dual (i : I) (hi : i ∈ (seen a (dy γ p))) :
    ∃ d, (h.dir i) ⬝ᵥ d = (1 : F₃) ∧ ∀ j ∈ (seen a (dy γ p)), i ≠ j → (h.dir j) ⬝ᵥ d = 0 := by
  apply three_dual h.three _ i hi
  intro U hu
  have he : (byCols P) ≤ byRows U := h.small_side.ge.trans (hull_le.mpr fun j hj =>
    rows_sub ((span_singleton_le_iff_mem _ _).mpr (hu _ hj)) (h.in_rows hj))
  exact top_unique fun w _ => (dy_rows_iff h.g0).mp (he (dy_cols h.gamma w))

theorem on_row (hi : i ∈ (seen a (dy γ p))) (hy : y ∈ (normal Q)) :
    y ᵥ* (h.input i) = (y ⬝ᵥ (a i *ᵥ γ)) • (h.dir i) := by
  have he := Formula.single_test h.formula (show seen a (dy γ y) ∩ seen b (h.input i) ⊆ {i} from
    fun _ hj => (h.input_sub hi hj.2).resolve_right (h.scope.le
      (seen_active a (dy_rect h.gamma hy) hj.1)))
  rw [evaluated,dotProduct_comm (a i *ᵥ γ) y,mul_smul,(h.vector hi).2] at he
  apply dy_inj h.g0
  rw [dy,dy,vecMulVec_smul]
  rwa [dy,vecMulVec_mul] at he

theorem response (hi : i ∈ (seen a (dy γ p))) (hx : X ∈ (byRows (normal Q))) : X * (h.input i) = dy (X *ᵥ (a i *ᵥ γ)) (h.dir i) := by
  exact funext fun l => h.on_row hi (mem_rows.mp hx l)

def recovery : Recovery a b c s P Q where
  formula := h.formula
  line := h.line
  axis := h.axis
  fixed := h.fixed
  E := (seen a (dy γ p))
  three := h.three
  v := fun i => (a i *ᵥ γ)
  u := h.dir
  test := h.input
  independent := fun _ hi _ hj => h.independent hi hj
  separate := h.dual
  response := fun _ hi _ hx => h.response hi hx
  outside := by
    intro i hi j hj
    have he := (h.input_sub hi hj.1).resolve_right hj.2
    exact h.small_side.le (mem_hull c (show j ∈ (seen a (dy γ p)) from (show j = i from he).symm ▸ hi))

theorem total : ((hull c s) ⊔ (byCols P) : Family F₃) = ⊤ := by
  have hh := h.recovery.estimate (S := (byRows (normal Q))) le_rfl (show active a (byRows (normal Q)) ∩ s ⊆ s from Set.inter_subset_right)
  rw [rows_dim,h.plane] at hh
  refine Submodule.eq_top_of_finrank_eq ?_
  have hi := ((hull c s) ⊔ (byCols P) : Family F₃).finrank_le
  rw [dimM] at hi ⊢;omega

theorem active_subset : active b (rectangle Q (rightDirs (perp (hull b (sᶜ))))) ⊆ s := by
  rw [← h.ruling.2];exact supported

theorem varied : (byRows (rightDirs (perp (hull b (sᶜ))))) ≤ (hull c s) := by
  have he := h.formula.cycle.flip.computes (show active (flipList b) (rectangle (rightDirs (perp (hull b (sᶜ)))) Q) ⊆ s
    by rw [← turn_box,flip_active];exact h.active_subset)
  have ht := flip_subset (he.rect_cols h.axis)
  rwa [turn_hull,turn_twice,turn_cols] at ht

theorem varying : 8 ≤ width c s := by
  have hh := finrank_sup_add_finrank_inf_eq (hull c s) (byCols P)
  rw [h.total,finrank_top,dimM,← width,cols_dim,h.line] at hh
  have hh' := finrank_mono (show rectangle P (rightDirs (perp (hull b (sᶜ)))) ≤ ((hull c s) ⊓ (byCols P) : Family F₃) from
    le_inf (inf_le_right.trans h.varied) inf_le_left)
  rw [line_rect h.line,h.ruling.1] at hh';omega

def data : PencilData a b c s (active b (perp (hull b (sᶜ)))) P Q (rightDirs (perp (hull b (sᶜ)))) where
  toRecovery := h.recovery
  caps := h.caps.toCqCaps
  count := h.count
  plane := h.ruling.1
  support := congrArg (active b) h.ruling.2.symm
  scope := supported
  size := h.outer
  varying := h.varying
  live := fun _ => h.fresh

theorem size_m : (active b (perp (hull b (sᶜ)))).ncard = 12 := h.data.twelve (fun _ hi => h.input_sub hi)

theorem twelve : (s.ncard = 12) := le_antisymm h.outer (h.size_m.ge.trans (Set.ncard_mono supported))
theorem all : (active b (perp (hull b (sᶜ)))) = s := Set.eq_of_subset_of_ncard_le supported (h.outer.trans h.size_m.ge)

def sheet : PencilData a b c s s P Q (rightDirs (perp (hull b (sᶜ)))) where
  toRecovery := h.recovery
  caps := h.caps.toCqCaps
  count := h.count
  plane := h.ruling.1
  support := h.data.support.trans h.all
  scope := Set.Subset.refl _
  size := h.outer
  varying := h.varying
  live := fun _ => h.fresh

theorem long : width c s = 8 := (h.sheet.whole (by rw [h.twelve];decide)).2
theorem excess : readWidth a (perp (byCols Q)) s = 4 := h.sheet.read_all (by rw [h.twelve];decide)

abbrev bunch (_h : (Through a b c s P Q γ p)) (i : I) := cell b (rectangle Q (rightDirs (perp (hull b (sᶜ))))) i
abbrev rankAt (i : I) := readWidth a (perp (byCols Q)) (h.bunch i)

theorem inside_bunch (i : I) : (h.bunch i) ⊆ s := h.sheet.inside i
theorem self (hi : i ∈ s) : i ∈ (h.bunch i) := h.sheet.self hi
theorem apart (hi : j ∈ (s \ (h.bunch i))) : Disjoint (h.bunch i) (h.bunch j) :=
  disjoint_cells (h.sheet.support.ge hi.1) hi.2

theorem cap (ht : t ⊆ s) (hu : finrank F₃ U = 2) (hp : P ≤ U)
    (hc : hull c t ≤ byCols U) : t.ncard ≤ 4 := by
  have he : hull (flipList c) (t ∪ (seen a (dy γ p))) ≤ byRows U := by
    rw [turn_hull,← turn_cols];apply flip_subset
    rw [hull_union_eq,h.small_side];exact sup_le hc (cols_sub hp)
  have ht' : Disjoint t (seen a (dy γ p)) := Set.disjoint_left.mpr fun _ hi hj => h.part hj (ht hi)
  have := h.caps.physical h.formula.cycle.cycle.flip hu he
  rw [Set.ncard_union_eq ht', h.three] at this;omega

theorem lone (hi : i ∈ s) (ha : 1 ≤ (h.rankAt i)) :
    (h.rankAt i) = 1 ∧ (h.bunch i).ncard = 3 ∧ width c (h.bunch i) = 2 := by
  obtain ⟨U,hu,hp,_,hc⟩ := h.sheet.c_plane h.twelve hi ha
  have hh := h.sheet.cell_profile h.twelve hi ha
  have he := h.cap (h.inside_bunch i) hu hp hc
  change (h.rankAt i) ≤ 2 ∧ (h.bunch i).ncard = 2 * (h.rankAt i) + 1 ∧ width c (h.bunch i) = (h.rankAt i) + 1 ∧ _ at hh
  omega

abbrev localTests (i : I) := perp (hull a (s \ (h.bunch i)))
def activeCell (i : I) := i ∈ s ∧ 1 ≤ (h.rankAt i)
def misses (i j : I) := ∀ X ∈ (h.localTests i), X *ᵥ (a j *ᵥ γ) ∈ P
def killed (i j : I) := (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) ≤ perp (hull a (h.bunch i))

theorem eleven : 11 ≤ s.ncard := by rw [h.twelve];decide

theorem inner : (perp (hull a s)) = (rectangle P (normal Q)) := by
  refine (Submodule.eq_of_le_of_finrank_le h.fixed ?_).symm
  have := dim_perp_hull a s
  have := (h.sheet.above h.eleven).1
  have := h.dim;omega

theorem positive (hi : i ∈ s) (ha : i ∈ active a (byRows (normal Q))) : (h.activeCell i) :=
  ⟨hi,h.sheet.positive hi ha⟩

theorem local_has (i : I) : (rectangle P (normal Q)) ≤ (h.localTests i) := h.sheet.cell_has i

theorem local_dim (hi : (h.activeCell i)) : finrank F₃ (h.localTests i) = 3 :=
  (h.sheet.cell_level h.eleven hi.1).trans
    (congrArg (· + 2) (h.lone hi.1 hi.2).1)

theorem local_sub (hi : i ∈ s) : (h.localTests i) ≤ (byRows (normal Q)) := h.sheet.cell_sub hi

theorem local_plane (hi : (h.activeCell i)) :
    ∃ U : Lines F₃, finrank F₃ U = 2 ∧ P ≤ U ∧ (h.localTests i) ≤ byCols U ∧ (hull c (h.bunch i)) ≤ byCols U :=
  h.sheet.c_plane h.twelve hi.1 hi.2

theorem local_pick (hi : i ∈ s) (hx : X ∈ (byRows (normal Q))) :
    ∃ A ∈ (h.localTests i), ∀ j ∈ (h.bunch i), trace (a j * A) = trace (a j * X) := by
  obtain ⟨A,_,ha,hv⟩ := isolate (h.inside_bunch i) (h.sheet.tight h.eleven hi).2
    X (by rw [perp_cols];exact hx)
  exact ⟨_,mem_perp_hull.mpr (fun j hj => not_ne_iff.mp fun hn => hj.2 (ha ⟨hn,hj.1⟩)),hv⟩

theorem outer_test (hi : (h.activeCell i)) : ∃ X ∈ (h.localTests i), X ∉ (rectangle P (normal Q)) := by
  exact Lemmata.MatmulRank23.Ternary.outside (by rw [h.local_dim hi,h.dim];decide)

theorem local_span (hi : (h.activeCell i)) (hx : X ∈ (h.localTests i)) (hx' : X ∉ (rectangle P (normal Q))) : (h.localTests i) = (rectangle P (normal Q)) ⊔ F₃ ∙ X := by
  have he : (rectangle P (normal Q)) < (rectangle P (normal Q)) ⊔ F₃ ∙ X :=
    ⟨le_sup_left,fun hn => hx' (hn (mem_sup_right (mem_span_singleton_self _)))⟩
  have ht := Submodule.finrank_lt_finrank_of_lt he
  rw [h.dim] at ht
  exact (Submodule.eq_of_le_of_finrank_le (sup_le (h.local_has i)
    ((span_singleton_le_iff_mem _ _).mpr hx)) (by rw [h.local_dim hi];omega)).symm

theorem miss_of (hi : (h.activeCell i)) (hx : X ∈ (h.localTests i)) (hx' : X ∉ (rectangle P (normal Q))) (he : X *ᵥ (a j *ᵥ γ) ∈ P) :
    (h.misses i j) := by
  intro Y hy
  rw [h.local_span hi hx hx'] at hy
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_sup.mp hy
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hb
  rw [add_mulVec,smul_mulVec]
  exact add_mem (cols_image.mp ha.1 ⟨_,rfl⟩) (smul_mem _ _ he)

theorem miss_unique (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (hk : k ∈ (seen a (dy γ p))) (hj' : (h.misses i j))
    (hk' : (h.misses i k)) : j = k := by
  by_contra hn
  obtain ⟨X,hx,hx'⟩ := h.outer_test hi
  have hu := h.local_sub hi.1 hx
  exact hx' ⟨h.recovery.detect hj hk hn hu (hj' X hx) (hk' X hx),hu⟩

theorem miss_exists (hi : (h.activeCell i)) : ∃ j ∈ (seen a (dy γ p)), (h.misses i j) := by
  have hh : finrank F₃ ((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ≤ 5 := by
    have := dim_join (hull c (h.bunch i)) (byCols P)
    rw [cols_dim,h.line,← width,(h.lone hi.1 hi.2).2.2] at this;omega
  obtain ⟨j,hj,hj'⟩ := h.recovery.missed (h.local_has i) (h.local_sub hi.1)
    (show active a (h.localTests i) ∩ s ⊆ (h.bunch i) from fun _ hl =>
      by_contra fun hn => perp_scope _ _ hl.1 ⟨hl.2,hn⟩) hh
  exact ⟨j,hj,fun X hx => hj'.le ⟨X,hx,rfl⟩⟩

theorem distinct_cells (_hi : (h.activeCell i)) (hj : (h.activeCell j)) (he : (h.bunch i) ≠ (h.bunch j)) :
    Disjoint (h.bunch i) (h.bunch j) := h.apart ⟨hj.1,fun hn => he (cell_eq hn)⟩

theorem tight (hi : i ∈ s) : width c (h.bunch i) + width c (s \ (h.bunch i)) ≤ width c s :=
  (h.sheet.tight h.eleven hi).1

theorem direct (hi : i ∈ s) : Disjoint (hull c (h.bunch i)) (hull c (s \ (h.bunch i))) := by
  have hh := finrank_sup_add_finrank_inf_eq (hull c (h.bunch i)) (hull c (s \ (h.bunch i)))
  rw [← hull_union_eq,Set.union_sdiff_cancel (h.inside_bunch i),← width,← width,← width] at hh
  have := h.tight hi
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

theorem line_at (hj : j ∈ (seen a (dy γ p))) : finrank F₃ (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃)) = 1 :=
  normal_line (h.recovery.test_plane hj)

omit [Fintype I] h in
theorem rows_subspace : (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) ≤ (byRows (normal Q)) := rows_sub (fun _ hn => normal_mem.mpr fun _ hv => normal_mem.mp hn _ (mem_sup_left hv))

theorem projection (hi : i ∈ s) (hj : j ∈ (seen a (dy γ p))) (hx : X ∈ (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))))
    (hl : l ∈ (h.bunch i)) (hl' : l ∈ seen a X) :
    ∃ A ∈ (h.localTests i), A ∉ (rectangle P (normal Q)) ∧ (A * (h.input j)) ∈ (((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊓ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) : Family F₃) ∧ (j ∉ seen a X → (A * (h.input j)) ∈ (byCols P)) := by
  obtain ⟨A,ha,hA⟩ := h.local_pick hi (rows_subspace hx)
  have he : X * (h.input j) = 0 := normal_product (h.recovery.test_cols hj) hx
  have hc : (partSum c a b (h.bunch i) X (h.input j)) = (partSum c a b (h.bunch i) A (h.input j)) := by
    refine sum_congr rfl ?_
    intro k hk
    rw [hA k (Set.mem_toFinset.mp hk)]
  have hw : (partSum c a b (h.bunch i) X (h.input j)) ∈ (hull c (h.bunch i)) := part_mem fun _ hm _ _ => mem_hull _ hm
  have hu : (partSum c a b (h.bunch i) X (h.input j)) ∈ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) := by
    have hh := parts h.formula.cycle.cycle (h.bunch i) X (h.input j)
    rw [he] at hh
    have hm : (partSum c a b (h.bunch i)ᶜ X (h.input j)) ∈ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) := by
      refine part_mem fun k hk _ hb => ?_
      rcases h.input_sub hj hb with h'|h'
      · exact mem_sup_right (h.small_side.le (mem_hull c (show k ∈ (seen a (dy γ p)) from
          (show k = j from h').symm ▸ hj)))
      exact mem_sup_left (mem_hull c ⟨h',hk⟩)
    rwa [eq_neg_of_add_eq_zero_left hh.symm,neg_mem_iff]
  have hv : (partSum c a b (h.bunch i)ᶜ A (h.input j)) ∈ (byCols P) := by
    refine part_mem fun k hk hm hb => h.small_side.le (mem_hull c ?_)
    have hn : k ∉ s := fun hs => perp_scope _ _ (seen_active a ha hm) ⟨hs,hk⟩
    exact (show k = j from (h.input_sub hj hb).resolve_right hn).symm ▸ hj
  refine ⟨A,ha,fun hn => hl' ?_,?_,?_⟩
  · rw [← hA l hl];exact mem_perp_hull.mp (h.fixed hn) l (h.inside_bunch _ hl)
  · rw [parts h.formula.cycle.cycle (h.bunch i) A (h.input j),← hc]
    exact ⟨add_mem (mem_sup_left hw) (mem_sup_right hv),add_mem hu (mem_sup_right hv)⟩
  intro hn
  have hh := parts h.formula.cycle.cycle (h.bunch i) X (h.input j)
  rw [he] at hh
  have hm : (partSum c a b (h.bunch i)ᶜ X (h.input j)) ∈ (hull c (s \ (h.bunch i))) := by
    refine part_mem fun k hk ha hb => mem_hull c ⟨(h.input_sub hj hb).resolve_left ?_,hk⟩
    intro he
    exact hn ((show k = j from he) ▸ ha)
  have hz : (partSum c a b (h.bunch i) X (h.input j)) = 0 := Submodule.disjoint_def.mp (h.direct hi) _ hw
    (by rw [eq_neg_of_add_eq_zero_left hh.symm];exact neg_mem hm)
  rw [parts h.formula.cycle.cycle (h.bunch i) A (h.input j),← hc,hz,zero_add];exact hv

theorem row_choice (hj : j ∈ (seen a (dy γ p))) : ∃ X ∈ (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))), X ∉ (rectangle P (normal Q)) ∧ j ∉ seen a X := by
  have hh := read_sum a (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) {j}
  rw [rows_dim,h.line_at hj] at hh
  have ht := read_le a (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) {j}
  rw [Set.ncard_singleton] at ht
  obtain ⟨X,hx,hx'⟩ := Lemmata.MatmulRank23.Ternary.outside (A := ((byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) ⊓ perp (hull a {j}) : Family F₃))
    (B := rectangle P (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) (by rw [line_rect h.line,h.line_at hj];omega)
  exact ⟨X,hx.1,fun hn => hx' ⟨hn.1,hx.1⟩,
    fun hn => hn (mem_perp_hull.mp hx.2 _ (Set.mem_singleton j))⟩

theorem missed_somewhere (hj : j ∈ (seen a (dy γ p))) : ∃ i, (h.activeCell i) ∧ (h.misses i j) := by
  obtain ⟨X,hx,hx',hm⟩ := h.row_choice hj
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∈ seen a X := by
    by_contra! hno
    apply hx'
    rw [← h.inner];exact mem_perp_hull.mpr fun i hi => not_ne_iff.mp (hno _ hi)
  have hp := h.positive hi (seen_active a (rows_subspace hx) hi')
  obtain ⟨A,ha,ha',_,hv⟩ := h.projection hi hj hx (h.self hi) hi'
  have hu := hv hm
  rw [h.response hj (h.local_sub hi ha)] at hu
  exact ⟨i,hp,h.miss_of hp ha ha' ((dy_cols_iff (h.vector hj).1).mp hu)⟩

theorem overlap_bound (hi : (h.activeCell i)) : finrank F₃ (((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊓ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) : Family F₃) ≤ 4 := by
  obtain ⟨Y,hy,hr,he⟩ := h.sheet.cutting hi.1
  have hh : byRows (rPart Y) ≤ (hull c (s \ (h.bunch i))) := (h.formula.cycle.gives he.le).right_space
  have hd := finrank_mono (show rectangle P (rPart Y) ≤ (hull c (s \ (h.bunch i))) ⊓ (byCols P) from
    le_inf (inf_le_right.trans hh) inf_le_left)
  rw [line_rect h.line,rPart_dim,hr] at hd
  have hu : ((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊔ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) = ⊤ := by
    refine top_unique (h.total.ge.trans (sup_le ?_ (le_sup_left.trans' le_sup_right)))
    conv => lhs;rw [← Set.union_sdiff_cancel (h.inside_bunch i),hull_union_eq]
    exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have he := finrank_sup_add_finrank_inf_eq ((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃)
  rw [hu,finrank_top,dimM] at he
  have hf := finrank_sup_add_finrank_inf_eq (hull c (s \ (h.bunch i))) (byCols P)
  rw [cols_dim,h.line,← width] at hf
  have hg := dim_join (hull c (h.bunch i)) (byCols P)
  rw [cols_dim,h.line,← width] at hg
  have := h.tight hi.1
  have := h.long;omega

theorem overlap_label (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (hm : ¬ (h.misses i j)) (hn : ¬ (h.killed i j)) :
    ∃ z ∉ P, dy z (h.dir j) ∈ (((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊓ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) : Family F₃) := by
  obtain ⟨X,hx,hx'⟩ := Set.not_subset.mp (show ¬ ((byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) : Set (M F₃)) ⊆ perp (hull a (h.bunch i)) from hn)
  obtain ⟨l,hl,hl'⟩ : ∃ l ∈ (h.bunch i), l ∈ seen a X := by
    by_contra! hno
    exact hx' (mem_perp_hull.mpr fun l hl => not_ne_iff.mp (hno _ hl))
  obtain ⟨A,ha,ha',hh,_⟩ := h.projection hi.1 hj hx hl hl'
  rw [h.response hj (h.local_sub hi.1 ha)] at hh
  exact ⟨_,fun he => hm (h.miss_of hi ha ha' he),hh⟩

theorem overlap_unique (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (hk : k ∈ (seen a (dy γ p))) (hj' : ¬ (h.misses i j)) (hk' : ¬ (h.misses i k))
    (hj'' : ¬ (h.killed i j)) (hk'' : ¬ (h.killed i k)) : j = k := by
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := h.overlap_label hi hj hj' hj''
  obtain ⟨z,hz,hz'⟩ := h.overlap_label hi hk hk' hk''
  let T := (byCols P) ⊔ F₃ ∙ dy y (h.dir j)
  have ht : (byCols P) < T := by
    refine ⟨le_sup_left,fun he => hy ?_⟩
    exact (dy_cols_iff (h.vector hj).1).mp (he (mem_sup_right (mem_span_singleton_self _)))
  have ht' : T ≤ (((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊓ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) : Family F₃) := sup_le (le_inf le_sup_right le_sup_right)
    ((span_singleton_le_iff_mem _ _).mpr hy')
  have ht'' : T = (((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) ⊓ ((hull c (s \ (h.bunch i))) ⊔ (byCols P) : Family F₃) : Family F₃) := by
    have := h.overlap_bound hi
    have he := Submodule.finrank_lt_finrank_of_lt ht
    rw [cols_dim,h.line] at he
    exact Submodule.eq_of_le_of_finrank_le ht' (by omega)
  obtain ⟨X,hX,A,hA,he⟩ := mem_sup.mp (ht''.ge hz')
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hA
  obtain ⟨d,hd,hd'⟩ := h.dual k hk
  have hh := congrArg (fun B : M F₃ => B *ᵥ d) he
  rw [add_mulVec,smul_mulVec,dy,dy,vecMulVec_mulVec,vecMulVec_mulVec,
    op_smul_eq_smul,op_smul_eq_smul,hd,hd' _ hj (Ne.symm hn),one_smul,zero_smul,smul_zero,add_zero] at hh
  exact hz (cols_image.mp hX ⟨d,hh⟩)

theorem some_killed (hi : (h.activeCell i)) : ∃ j ∈ (seen a (dy γ p)), (h.killed i j) := by
  by_contra! hn
  obtain ⟨l,hl,hl'⟩ := h.miss_exists hi
  obtain ⟨j,k,hj,hk,h1,h2,h3⟩ := h.recovery.two_more hl
  exact h3 (h.overlap_unique hi hj hk (fun hm => h1 (h.miss_unique hi hl hj hl' hm))
    (fun hm => h2 (h.miss_unique hi hl hk hl' hm)) (hn _ hj) (hn _ hk))

theorem killed_not_missed (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (he : (h.killed i j)) : ¬ (h.misses i j) := by
  intro hn
  obtain ⟨X,hx,hx'⟩ := h.outer_test hi
  obtain ⟨z,hz,hz'⟩ := h.recovery.dual_exists hj
  change z ⬝ᵥ (a j *ᵥ γ) = 1 at hz'
  let A := dy (X *ᵥ (a j *ᵥ γ)) z
  have ha : A ∈ (rectangle P (normal Q)) := dy_rect (hn X hx) hz
  have hh : X - A ∈ (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) := by
    refine rows_ker.mpr (sup_le (rows_ker.mp (show X - A ∈ (byRows (normal Q)) from
      sub_mem (h.local_sub hi.1 hx) ha.2)) ((span_singleton_le_iff_mem _ _).mpr ?_))
    change (X - A) *ᵥ (a j *ᵥ γ) = 0
    rw [Matrix.sub_mulVec,show A = dy (X *ᵥ (a j *ᵥ γ)) z from rfl,dy,vecMulVec_mulVec,
        op_smul_eq_smul,hz',one_smul,sub_self]
  apply hx'
  rw [← h.inner]
  apply mem_perp_hull.mpr
  intro k hk
  by_cases hk' : k ∈ (h.bunch i)
  · have hm := mem_perp_hull.mp (he hh) k hk'
    rwa [Matrix.mul_sub,trace_sub,mem_perp_hull.mp (h.fixed ha) k hk,sub_zero] at hm
  exact mem_perp_hull.mp hx k ⟨hk,hk'⟩

theorem image_bound (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (he : (h.killed i j)) :
    finrank F₃ (((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃).map (atVec (a j *ᵥ γ))) ≤ 2 := by
  have hu := read_sum a (perp (byCols Q)) (h.bunch i)
  rw [show readWidth a (perp (byCols Q)) (h.bunch i) = 1 from (h.lone hi.1 hi.2).1,
    perp_cols,rows_dim,h.plane] at hu
  have hv : (byRows (normal (Q ⊔ (F₃ ∙ (a j *ᵥ γ)) : Lines F₃))) ≤ ((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃) ⊓ (atVec (a j *ᵥ γ)).ker := by
    refine le_inf (le_inf rows_subspace he) ?_
    intro X hx
    exact rows_ker.mp hx (mem_sup_right (mem_span_singleton_self _))
  have hl := finrank_mono hv
  rw [rows_dim,h.line_at hj] at hl
  have := dim_map (atVec (a j *ᵥ γ)) ((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃)
  omega

theorem same_plane (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (he : (h.killed i j))
    (hk : (h.activeCell k)) (hne : (h.bunch i) ≠ (h.bunch k)) (hm : ¬ h.misses k j) :
    finrank F₃ (((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃).map (atVec (a j *ᵥ γ))) = 2 ∧ P ≤ (((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃).map (atVec (a j *ᵥ γ))) ∧ (hull c (h.bunch k)) ≤ byCols (((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃).map (atVec (a j *ᵥ γ))) := by
  have hl : (h.localTests k) ≤ ((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃) := le_inf (h.local_sub hk.1) (perp_anti (hull_mono _
    (show (h.bunch i) ⊆ (s \ (h.bunch k)) from fun _ hu => ⟨h.inside_bunch _ hu,
      Set.disjoint_left.mp (h.distinct_cells hi hk hne) hu⟩)))
  have ht : P < (h.localTests k).map (atVec (a j *ᵥ γ)) := ⟨h.recovery.image_has hj (h.local_has k),
    fun hn => hm fun X hx => hn ⟨X,hx,rfl⟩⟩
  have hd := Submodule.finrank_lt_finrank_of_lt ht
  rw [h.line] at hd
  obtain ⟨U,hu,hp,ha,hc⟩ := h.local_plane hk
  have hu' : (h.localTests k).map (atVec (a j *ᵥ γ)) = U := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨X,hx,rfl⟩;exact cols_image.mp (ha hx) ⟨(a j *ᵥ γ),rfl⟩) (by omega)
  have heq : U = (((byRows (normal Q)) ⊓ perp (hull a (h.bunch i)) : Family F₃).map (atVec (a j *ᵥ γ))) := Submodule.eq_of_le_of_finrank_le
    (hu'.ge.trans (Submodule.map_mono hl)) ((h.image_bound hi hj he).trans hu.ge)
  rw [← heq];exact ⟨hu,hp,hc⟩

theorem two_others (hi : (h.activeCell i)) (hj : j ∈ (seen a (dy γ p))) (he : (h.killed i j))
    (hk : (h.activeCell k)) (hl : (h.activeCell l)) (hk' : (h.bunch i) ≠ (h.bunch k)) (hl' : (h.bunch i) ≠ (h.bunch l))
    (hne : (h.bunch k) ≠ (h.bunch l)) : h.misses k j ∨ h.misses l j := by
  by_contra! hn
  obtain ⟨hu,hp,h1⟩ := h.same_plane hi hj he hk hk' hn.1
  obtain ⟨_,_,h2⟩ := h.same_plane hi hj he hl hl' hn.2
  have hh := h.cap (Set.union_subset (h.inside_bunch k) (h.inside_bunch l)) hu hp
    (by rw [hull_union_eq];exact sup_le h1 h2)
  rw [Set.ncard_union_eq (h.distinct_cells hk hl hne),(h.lone hk.1 hk.2).2.1,
    (h.lone hl.1 hl.2).2.1] at hh
  omega

theorem unique_group (hj : j ∈ (seen a (dy γ p))) (hi : (h.activeCell i)) (hk : (h.activeCell k)) (hi' : (h.misses i j))
    (hk' : h.misses k j) : (h.bunch i) = (h.bunch k) := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := h.some_killed hi
  have hjl : j ≠ l := by
    rintro rfl
    exact h.killed_not_missed hi hj he hi'
  obtain ⟨m,hm,hml⟩ := Set.not_subset.mp (show ¬ (seen a (dy γ p)) ⊆ {j,l} by
    intro ht
    have := Set.ncard_mono ht
    rw [Set.ncard_pair hjl,h.three] at this;omega)
  have hjm : j ≠ m := fun hj => hml (.inl hj.symm)
  have hlm : l ≠ m := fun hl => hml (.inr hl.symm)
  obtain ⟨n,hna,hnb⟩ := h.missed_somewhere hm
  have hne : ∀ r : I, h.activeCell r → h.misses r j → h.bunch r ≠ h.bunch n := by
    intro r hr hr' h'
    have hnm : h.misses r m := by
      unfold misses localTests
      rw [h'];exact hnb
    exact hjm (h.miss_unique hr hj hm hr' hnm)
  rcases h.two_others hi hl he hk hna hn (hne _ hi hi') (hne _ hk hk') with h'|h'
  · exact hjl (h.miss_unique hk hj hl hk' h')
  exact hlm (h.miss_unique hna hl hm h' hnb)

theorem fourth (hi : (h.activeCell i)) (hj : (h.activeCell j)) (hk : (h.activeCell k)) :
    ∃ l, (h.activeCell l) ∧ l ∉ ((h.bunch i) ∪ (h.bunch j) ∪ (h.bunch k)) := by
  let G := (h.bunch i) ∪ (h.bunch j) ∪ (h.bunch k)
  have hr : readWidth a (perp (byCols Q)) G ≤ 3 := by
    have he := read_union a (perp (byCols Q)) ((h.bunch i) ∪ (h.bunch j)) (h.bunch k)
    have hf := read_union a (perp (byCols Q)) (h.bunch i) (h.bunch j)
    have hm : readWidth a (perp (byCols Q)) (h.bunch i) = 1 := (h.lone hi.1 hi.2).1
    have hn : readWidth a (perp (byCols Q)) (h.bunch j) = 1 := (h.lone hj.1 hj.2).1
    have ho : readWidth a (perp (byCols Q)) (h.bunch k) = 1 := (h.lone hk.1 hk.2).1
    unfold G;omega
  have ht : G ⊆ s := Set.union_subset (Set.union_subset (h.inside_bunch _) (h.inside_bunch _))
    (h.inside_bunch _)
  have he := read_union a (perp (byCols Q)) G (s \ G)
  rw [Set.union_sdiff_cancel ht,h.excess] at he
  obtain ⟨l,hl,ha⟩ := Set.not_subset.mp (show ¬ s \ G ⊆ (active a (perp (byCols Q)))ᶜ by
    rw [← read_zero];omega)
  rw [Set.mem_compl_iff,not_not,perp_cols] at ha
  exact ⟨l,h.positive hl.1 ha,hl.2⟩

theorem impossible : False := by
  obtain ⟨u,v,w,_,_,_,he⟩ := Set.ncard_eq_three.mp h.three
  have hu : u ∈ (seen a (dy γ p)) := by rw [he];simp
  have hv : v ∈ (seen a (dy γ p)) := by rw [he];simp
  have hw : w ∈ (seen a (dy γ p)) := by rw [he];simp
  obtain ⟨i,hi,hi'⟩ := h.missed_somewhere hu
  obtain ⟨j,hj,hj'⟩ := h.missed_somewhere hv
  obtain ⟨k,hk,hk'⟩ := h.missed_somewhere hw
  obtain ⟨l,hl,hl'⟩ := h.fourth hi hj hk
  obtain ⟨n,hn,hn'⟩ := h.miss_exists hl
  have ha := h.self hl.1
  apply hl'
  rw [he] at hn
  rcases hn with rfl|rfl|rfl
  · exact .inl (.inl ((h.unique_group hu hi hl hi' hn').ge ha))
  · exact .inl (.inr ((h.unique_group hv hj hl hj' hn').ge ha))
  exact .inr ((h.unique_group hw hk hl hk' hn').ge ha)

end Through

theorem atom_case (hc : RtCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 1) (hl : S ≤ (byCols P)) (hd : 2 ≤ finrank F₃ S) (hs : active a S = s)
    (hz : Z ∈ S) (hw : wt a Z = 3) (hu : s.ncard ≤ 11)
    (hb : s.ncard = 10 ∨ width c s ≠ 6) : False := by
  have he : finrank F₃ S = 2 := by
    by_contra ht
    have hh : S = (byCols P) := Submodule.eq_of_le_of_finrank_le hl (by rw [cols_dim,hp];omega)
    have hm : (hull a (sᶜ)) ≤ byRows (normal P) := by
      rw [← perp_cols,← hh]
      exact hull_le.mpr fun i hi => mem_perp.mpr fun X hx => not_ne_iff.mp
        fun hn => hi (hs.le (seen_active a hx hn))
    have := hc.physical hf (plane_normal hp) hm
    have := ncard_parts s;have := Near.twenty_two hf;omega
  obtain ⟨hl',he'⟩ := Oc.ruling_plane hp hl he
  have hz0 : Z ≠ 0 := by
    intro hz0
    have hh : seen a Z = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun i hi => hi ?_
      rw [hz0,mul_zero,trace_zero]
    rw [wt,hh,Set.ncard_empty] at hw;omega
  obtain ⟨γ,p,hγ,hp0,rfl⟩ := as_dy (pure_cols hp hl _ hz hz0)
  have heγ := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ((dy_cols_iff hp0).mp (hl hz)))
    ((finrank_span_singleton hγ).trans hp.symm)
  have hm : Through a b c sᶜ P (normal (rightDirs S)) γ p := by
    refine ⟨⟨hf,hn,dy_rank hγ hp0,hw⟩,hc,heγ,normal_line hl',?_,?_,?_,?_⟩
    · rw [normal_normal];exact (dy_rows_iff hγ).mp ((he'.le hz).2)
    · rw [normal_normal,← he',compl_compl,hs]
    · rwa [compl_compl]
    rwa [compl_compl]
  exact hm.impossible

/-- All estimates required by the residual cases. -/
theorem limits (hc : RtCaps I) (hn : Fintype.card I ≤ 22) : AtCaps I where
  physical := hc.physical
  block := fun hf hp hl hs => ⟨fun hd => hc.triple11 hf hp hl hd hs,
    fun hd => hc.four15 hf hp hl hd hs,fun hd => hc.five17 hf hp hl hd hs⟩
  pencil := by
    intro a b c P S s hf hp hl hd hs
    obtain ⟨ht,hh⟩ := hc.pencil10 hf hp hl hd hs
    refine ⟨ht,hh,fun Z hz hw => ?_⟩
    have he := atom_case hc hn hf hp hl hd hs hz hw
    exact ⟨by_contra fun hm => he (by omega) (.inl (by omega)),
      fun h₁ => by_contra fun hm => he h₁.le (.inr hm)⟩

end

end Lemmata.MatmulRank23.Ternary.Ap
