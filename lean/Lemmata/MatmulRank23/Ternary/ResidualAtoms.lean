module

public import Lemmata.MatmulRank23.Ternary.FiveExterior1
public import Lemmata.MatmulRank23.Ternary.FourLabels

/-!
# Support hypotheses and the choice of an atom
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

namespace Residual

/-- Two atoms on different slots have disjoint support. -/
def DisjointPair (I : Type) [Fintype I] : Prop :=
  ∃ (a b c : I → M F₃) (X Y : M F₃), Formula a b c ∧
    X.rank = 1 ∧ wt a X = 3 ∧ Y.rank = 1 ∧ wt b Y = 3 ∧
    Disjoint (seen a X) (seen b Y)

theorem product (hd : ¬ DisjointPair I) (h : Formula a b c)
    (hx : X.rank = 1) (hw : wt a X = 3) (hy : Y.rank = 1) (hu : wt b Y = 3) :
    X * Y ≠ 0 := by
  intro he
  exact hd ⟨_,_,_,_,_,h,hx,hw,hy,hu,Set.disjoint_left.mpr fun _ hi =>
    h.zero_on_independent (Set.Subset.refl _) he (Near.independent h hx hw) hi⟩

theorem universal (hd : ¬ DisjointPair I) (h : Formula a b c) (hX : Attains a 3)
    (hz : Z.rank = 1) (hw : wt c Z = 3) :
    ∃ i ∈ seen c Z, ∀ Y : M F₃, Y.rank = 1 → wt b Y = 3 → i ∈ seen b Y := by
  obtain ⟨X,hx,hx3⟩ := hX
  obtain ⟨i,hi,hj⟩ := Set.not_disjoint_iff.mp
    (show ¬ Disjoint (seen c Z) (seen a X) from fun he => hd ⟨_,_,_,_,_,h.cycle.cycle,hz,hw,hx,hx3,he⟩)
  refine ⟨i,hi,fun Y hy hy3 hn => ?_⟩
  apply Near.triple hx hy hz (product hd h hx hx3 hy hy3)
    (product hd h.cycle hy hy3 hz hw) (product hd h.cycle.cycle hz hw hx hx3)
  rw [h X Y Z]
  apply Finset.sum_eq_zero
  intro j _
  by_cases ha : j ∈ seen a X
  · by_cases hc : j ∈ seen c Z
    · have he := (Set.ncard_le_one).mp (Near.atom_meet h.cycle.cycle hz hw hx hx3)
        _ ⟨hc,ha⟩ _ ⟨hi,hj⟩
      rw [he,hn,mul_zero,zero_mul]
    rw [not_not.mp hc,mul_zero]
  rw [not_not.mp ha,zero_mul,zero_mul]

theorem select (hd : ¬ DisjointPair I) (h : Formula a b c)
    (hz : Z.rank = 1) (hw : wt c Z = 3) :
    ∃ (d e f : I → M F₃) (V : M F₃), Formula d e f ∧ V.rank = 1 ∧ wt f V = 3 ∧
      ∃ i ∈ seen f V, ∀ Y : M F₃, Y.rank = 1 → wt e Y = 3 → i ∈ seen e Y := by
  by_cases ha : Attains a 3
  · exact ⟨_,_,_,_,h,hz,hw,universal hd h ha hz hw⟩
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen c Z).ncard ≠ 0 by unfold wt at hw;omega)
  refine ⟨_,_,_,Zᵀ,h.cycle.flip,(rank_transpose _).trans hz,(wt_transpose c Z).trans hw,
    i,(seen_transpose c Z).ge hi,fun Y hy hy3 => False.elim (ha ⟨Yᵀ,(rank_transpose _).trans hy,?_⟩)⟩
  rw [← wt_transpose,transpose_transpose]
  exact hy3

end Residual

namespace TriangleData

theorem panel_margin (h : TriangleData c a b X Y Z) :
    width a (triPair c X Z) + 2 ≤ (triPair c X Z).ncard := by
  have hp := (cPart_dim _).trans h.center
  have hs := h.formula.panel_pencil_cols h.count hp h.side.2 h.side.1.dim.ge h.pair_scope.le
  have ht := h.common
  have hl := (h.formula.gives (show seen c X ⊆ triPair c X Z from Set.subset_union_left)).left_space
  by_contra! hsmall
  have hh := h.formula.cycle.cycle.flip.panel_cut h.count hp (s := triPair c X Z)
    (by rw [turn_hull,← turn_cols];exact flip_subset hl)
    (by rw [flip_width];omega)
  omega

theorem panel_lengths (h : TriangleData c a b X Y Z) :
    8 ≤ (triPair c X Z).ncard ∧ 8 ≤ (triPair c X Y).ncard := by
  have he := h.flip.panel_margin
  have hh := h.flip.varying
  rw [triPair_flip,flip_width] at he hh
  have := h.varying
  have := h.panel_margin
  omega

theorem panel_ten (h : TriangleData c a b X Y Z) :
    10 ≤ (triSupport c X Y Z).ncard := by
  by_contra! hsmall
  have hp := h.pure_nine (by omega)
  have he := h.flip.varying
  rw [triPair_flip,flip_width] at he
  have := h.varying
  have := (h.exact_of_size hp (by omega)).branches
  obtain ⟨hl,hr⟩ := h.panel_lengths
  rw [triPair_size] at hl hr
  have := hp.card
  omega

theorem panel_change_at (h : TriangleData c a b X Y Z)
    (hs : (triSupport c X Y Z).ncard ≤ 10) (hi : i ∈ triSupport c X Y Z)
    {c' b' : I → M F₃} (hf : Formula c' a b')
    (he : ∀ j, j ≠ i → c' j = c j)
    (hx : trace (c' i * X) = 0) (hy : trace (c' i * Y) = 0) (hz : trace (c' i * Z) = 0) :
    False := by
  have hh : TriangleData c' a b' X Y Z := ⟨hf,h.count,h.frame⟩
  have hl : triSupport c' X Y Z ⊆ triSupport c X Y Z \ {i} := by
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [triSupport,triPair,seen,hx,hy,hz] at hj
    refine ⟨?_,hji⟩
    simpa only [triSupport,triPair,Set.mem_union,seen,Set.mem_ofPred,he j hji] using hj
  have := hh.panel_ten.trans (Set.ncard_mono hl)
  have := delete_size hi
  omega

theorem panel_clean (h : TriangleData c a b X Y Z)
    (hs : (triSupport c X Y Z).ncard ≤ 10) (hi : i ∈ triSupport c X Y Z) :
    a i ≠ 0 := by
  intro hi'
  exact h.panel_change_at hs hi (h.formula.erase_zero hi')
    (fun j hj => by simp [hj]) (by simp) (by simp) (by simp)

theorem panel_pure_extra (h : TriangleData c a b X Y Z) (hp : triPure c X Y Z)
    (hs : (triSupport c X Y Z).ncard ≤ 10)
    (hi : i ∈ triExtra c X Z) : a i ∉ hull a (triExtra c X Z \ {i}) := by
  intro hi'
  have hc := (h.panel_lengths).2
  rw [triPair_size] at hc
  have := hp.card
  have hh := delete_size hi
  have his : i ∈ triSupport c X Y Z := Or.inr (Or.inr hi.1)
  obtain ⟨j,hj,hji⟩ : ∃ j ∈ triExtra c X Z, j ≠ i := by
    by_contra! hsmall
    have hl : hull a (triExtra c X Z \ {i}) ≤ ⊥ :=
      hull_le.mpr fun k hk => False.elim (hk.2 (hsmall k hk.1))
    exact h.panel_clean hs his (hl hi')
  have hl : hull a (triExtra c X Z \ {i}) ≤ F₃ ∙ a j := by
    refine hull_le.mpr fun k hk => ?_
    have he := (Set.ncard_le_one (s := triExtra c X Z \ {i})).mp (by omega)
      k hk j ⟨hj,hji⟩
    rw [he];exact mem_span_singleton_self _
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (hl hi')
  have hv (l) (hl : l ∈ triExtra c X Z) : trace (c l * Y) = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hp ⟨hn,hl.2⟩ hl
  let d := trace (c i * Z) / trace (c j * Z)
  refine h.panel_change_at hs his (h.formula.pair_move hji.symm hr.symm d)
    (fun k hk => by simp [hk]) ?_ ?_ ?_
  · rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
      not_not.mp hi.2,not_not.mp hj.2,smul_zero,sub_zero]
  · rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
      hv _ hi,hv _ hj,smul_zero,sub_zero]
  rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
    smul_eq_mul,show d = _ from rfl,div_mul_cancel₀ _ hj.1,sub_self]

theorem panel_pure_full (h : TriangleData c a b X Y Z) (hp : triPure c X Y Z)
    (hs : (triSupport c X Y Z).ncard ≤ 10) :
    width b (triPair c X Y) = width b (triSupport c X Y Z) := by
  refine le_antisymm (width_mono _ Set.subset_union_left) (finrank_mono (hull_le.mpr ?_))
  intro i hi
  by_contra hn
  obtain ⟨D,hD,hdi⟩ := separator hn
  have hie : i ∈ triExtra c X Z := by
    have ht : i ∉ triPair c X Y := fun he => hn (mem_hull _ he)
    have hxi : i ∉ seen c X := fun he => ht (Or.inl he)
    exact ⟨(hi.resolve_left ht).resolve_left hxi,hxi⟩
  obtain ⟨E,hE,hei⟩ := separator (h.panel_pure_extra hp hs hie)
  have he : D * Z = 0 :=
    perp_cols_mul (perp_anti (h.formula.gives
      (show seen c X ⊆ triPair c X Y from Set.subset_union_left)).left_space hD)
      (h.side.2 in_triPencil')
  have hm := h.formula.cycle.cycle D Z E
  rw [he,Matrix.zero_mul,trace_zero,Finset.sum_eq_single i] at hm
  · exact mul_ne_zero (mul_ne_zero hdi hie.1) hei hm.symm
  · intro j _ hji
    by_cases hj : j ∈ triPair c X Y
    · rw [mem_perp_hull.mp hD _ hj,zero_mul,zero_mul]
    by_cases hj' : trace (c j * Z) = 0
    · rw [hj',mul_zero,zero_mul]
    rw [mem_perp_hull.mp hE _ ⟨⟨hj',fun h => hj (Or.inl h)⟩,hji⟩,mul_zero]
  simp

end TriangleData

def HeavyOn (c : I → M F₃) (s : Set I) :=
  ∀ X, seen c X ⊆ s → X.rank = 1 → 5 ≤ wt c X

omit [Fintype I] in
theorem HeavyOn.flip (h : HeavyOn c s) : HeavyOn (flipList c) s := by
  intro X hx hr
  rw [← wt_transpose,show flipList (flipList c) = c by ext;simp [flipList]]
  apply h _ _ ((rank_transpose _).trans hr)
  rwa [← seen_transpose,transpose_transpose]

namespace ExactTriangle

theorem local_private_exists (h : ExactTriangle c a b X Y Z) (hu : HeavyOn c (triPair c X Z))
    (ht : T ≤ triPencil X Z) (hd : 0 < finrank F₃ T) :
    ∃ i ∈ active c T, i ∈ active b (perp (byCols (cPart X))) := by
  by_contra! hn
  obtain ⟨U,hU,hu'⟩ := nonzero_of_dim hd
  have hr := hu U ((seen_active c (ht hU)).trans h.pair_scope.le) (pure_cols ((cPart_dim _).trans h.center) h.side.2 _ (ht hU) hu')
  have he : hull b (seen c U) ≤ byCols (cPart X) := by
    refine hull_le.mpr fun i hi => ?_
    have hm := inactive.mp (hn i (seen_active c hU hi))
    rwa [perp_perp] at hm
  have := h.formula.cycle.cycle.ruling_capacity' h.count ((cPart_dim _).trans h.center) he
  have := ncard_parts (seen c U)
  have := h.count
  unfold wt at hr;omega

theorem local_two_words (h : ExactTriangle c a b X Y Z) (hu : HeavyOn c (triPair c X Z)) :
    ∃ s t, Disjoint s t ∧ TriWord c b X Z s ∧ TriWord c b X Z t := by
  obtain ⟨i,hi,hi'⟩ := h.local_private_exists hu le_rfl (by rw [h.side.1.dim];decide)
  obtain ⟨s,hs,hsi⟩ := h.private_word (h.pair_scope.le hi) hi'
  have hh := h.side.1.dim
  have ht : 0 < finrank F₃ (cut c (triPencil X Z) i) := by
    have := dim_cut c _ hi
    unfold cut triPencil at *;omega
  obtain ⟨j,hj,hj'⟩ := h.local_private_exists hu cut_le ht
  obtain ⟨t,ht,htj⟩ := h.private_word (h.pair_scope.le (active_mono _ cut_le hj)) hj'
  exact ⟨s,t,(distinct_cells (show j ∉ cell c (triPencil X Z) i from fun h => h.2 hj)).mono
    hsi htj,hs,ht⟩

theorem panel_sizes (h : ExactTriangle c a b X Y Z)
    (hs : (triSupport c X Y Z).ncard ≤ 10) (hb : width b (triPair c X Y) = 7) :
    (triExtra c X Y).ncard = 2 ∧ (triExtra c X Z).ncard = 1 ∧
    (seen c X).ncard = 7 ∧ (triPair c X Z).ncard = 8 ∧ (triPair c X Y).ncard = 9 := by
  have he := h.flip.panel_margin
  rw [triPair_flip,flip_width] at he
  have := (h.panel_lengths).1
  have := h.pure.card
  have := h.branches
  have := triPair_size c X Y
  have := triPair_size c X Z
  omega

theorem panel_least_eight (h : ExactTriangle c a b X Y Z)
    (hs : (triPair c X Z).ncard = 8) : LeastSupport c (triPencil X Z) := by
  intro c' a' b' h'
  have he : TriangleData c' a' b' X Y Z := ⟨h',h.count,h.frame⟩
  rw [h.pair_scope,he.pair_scope,hs]
  exact (he.panel_lengths).1

theorem local_triple_word (h : ExactTriangle c a b X Y Z)
    (hs : (triPair c X Z).ncard = 8) (hu : HeavyOn c (triPair c X Z)) (hw : TriWord c b X Z s) :
    s.ncard = 3 := by
  have := hw.three h.toTriangleData (h.panel_least_eight hs)
  obtain ⟨U,hU,hxu,hh⟩ := hw.pencil_cut h.toTriangleData
  have he := hu U ((seen_active c hU).trans h.pair_scope.le)
    (pure_cols ((cPart_dim _).trans h.center) h.side.2 _ hU hxu.ne)
  have := Set.ncard_mono hh
  have := Set.ncard_sdiff_add_ncard_of_subset
    (hw.subset.trans (show seen c X ⊆ triPair c X Z from Set.subset_union_left))
  unfold wt at he;omega

end ExactTriangle

theorem ExactTriangle.local_impossible (h : ExactTriangle c a b X Y Z) (hu : HeavyOn c (triSupport c X Y Z))
    (hs : (triSupport c X Y Z).ncard ≤ 10) (hb : width b (triPair c X Y) = 7) : False := by
  have hc : HeavyOn c (triPair c X Z) := fun _ h => hu _ (h.trans Set.subset_union_right)
  have hc' : HeavyOn (flipList c) (triPair (flipList c) Xᵀ Yᵀ) := by
    rw [triPair_flip]
    exact HeavyOn.flip (fun _ h => hu _ (h.trans Set.subset_union_left))
  obtain ⟨_,_,hm,hs',_⟩ := h.panel_sizes hs hb
  have ha := h.panel_margin
  rw [hs'] at ha
  have ha' : width a (triPair c X Z) ≤ 6 := by omega
  obtain ⟨A,B,hab,hA,hB⟩ := h.local_two_words hc
  obtain ⟨C,D,hcd,hC,hD⟩ := h.dual.local_two_words hc'
  have hL : C ⊆ seen c X := by rw [← seen_transpose];exact hC.subset
  have hR : D ⊆ seen c X := by rw [← seen_transpose];exact hD.subset
  have he : ∀ i ∈ seen (flipList c) Xᵀ, flipList b i ≠ 0 := by
    intro i hi
    apply h.dual.panel_clean _ (Or.inl (Or.inl hi))
    rwa [triSupport_flip]
  exact seven_intersections hm hA.subset hB.subset hL hR hab hcd
    (h.local_triple_word hs' hc hA) (h.local_triple_word hs' hc hB)
    (hC.two h.formula.flip he) (hD.two h.formula.flip he)
    (hA.escape hC h ha') (hB.escape hC h ha')
    (hA.escape hD h ha') (hB.escape hD h ha')
    (fun _ hi => hA.meet hC h.formula hi) (fun _ hi => hA.meet hD h.formula hi)
    (fun _ hi => hB.meet hC h.formula hi) (fun _ hi => hB.meet hD h.formula hi)

theorem NarrowBlock.local_no_triangle (h : NarrowBlock c a b s Q P S)
    (hu : HeavyOn c s) (hf : TriangleFrame S p x q y) : False := by
  have ht : TriangleData c a b (dy p q) (dy x q) (dy p y) :=
    ⟨h.formula,h.count,p,x,q,y,hf.px,hf.qy,rfl,rfl,rfl⟩
  have hl : triSupport c (dy p q) (dy x q) (dy p y) ⊆ s := by
    apply Set.Subset.trans _ h.scope
    exact Set.union_subset (Set.union_subset (seen_active _ hf.center) (seen_active _ hf.hor))
      (Set.union_subset (seen_active _ hf.center) (seen_active _ hf.ver))
  have hs := (Set.ncard_mono hl).trans h.size.le
  have hp := ht.pure_ten h hf.hor hf.ver hl (fun _ hi => ht.panel_clean hs hi)
  have he := Set.eq_of_subset_of_ncard_le hl (h.size.le.trans ht.panel_ten)
  have hb := ht.panel_pure_full hp hs
  rw [he,h.wide] at hb
  have := ht.varying
  exact (ht.exact_of_size hp (by omega)).local_impossible (fun _ hh => hu _ (hh.trans hl)) hs hb

omit [Fintype I] in
theorem rows_of_kill {K : Type} [Field K] {X : M K} {y : V K} (h : X *ᵥ y = 0) :
    X ∈ byRows (normal (K ∙ y)) := by
  refine mem_rows.mpr fun i => normal_mem.mpr ?_
  intro v hv
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  rw [dotProduct_smul,show X i ⬝ᵥ y = 0 from congrFun h i,smul_zero]

theorem Formula.live22 (h : Formula a b c) (hn : Fintype.card I ≤ 22) (i : I) : a i ≠ 0 := by
  intro hi
  generalize heq : (Set.univ : Set I) \ {i} = t
  have hh : Formula (fun j : t => a j) (fun j : t => b j) (fun j : t => c j) := by
    intro X Y Z
    rw [h X Y Z]
    have he := sum_subtype (F := inferInstanceAs (Fintype t)) (p := (· ∈ t)) t.toFinset
      (fun j => Set.mem_toFinset)
      (fun j => trace (a j * X) * trace (b j * Y) * trace (c j * Z))
    refine Eq.symm (he.symm.trans (Fintype.sum_subset ?_))
    intro j hj
    apply Set.mem_toFinset.mpr
    rw [← heq]
    exact ⟨Set.mem_univ _,fun he => hj
      (by rw [show j = i from he,hi,Matrix.zero_mul,trace_zero,zero_mul,zero_mul])⟩
  have ht := Near.twenty_two hh
  rw [Set.fintypeCard_eq_ncard] at ht
  have := delete_size (Set.mem_univ i)
  rw [heq,Set.ncard_univ,Nat.card_eq_fintype_card] at this
  omega

section

variable {W : M F₃}

/-- Only the weights supported on the ten positions enter the conic argument. -/
structure LocalConic (c a b : I → M F₃) (s : Set I) (Q P : Lines F₃)
    (S : Family F₃) (X Y Z W : M F₃) : Prop
    extends NarrowBlock c a b s Q P S, FourVertices S X Y Z W where
  clean : ∀ i ∈ active c S, a i ≠ 0
  heavy : HeavyOn c s

namespace LocalConic

theorem numbers (h : LocalConic c a b s Q P S X Y Z W) (i : I) :
    degreeAt c X Y Z W i ≤ 2 ∧
    edgeBit (trace (c i * (X+Y))) + edgeBit (trace (c i * (X+Z))) +
      edgeBit (trace (c i * (X+W))) = degreeAt c X Y Z W i ∧
    edgeBit (trace (c i * (X+Y))) + 2 * (edgeBit (trace (c i * X)) * edgeBit (trace (c i * Y))) =
      edgeBit (trace (c i * X)) + edgeBit (trace (c i * Y)) ∧
    edgeBit (trace (c i * (X+Z))) + 2 * (edgeBit (trace (c i * X)) * edgeBit (trace (c i * Z))) =
      edgeBit (trace (c i * X)) + edgeBit (trace (c i * Z)) ∧
    edgeBit (trace (c i * (X+W))) + 2 * (edgeBit (trace (c i * X)) * edgeBit (trace (c i * W))) =
      edgeBit (trace (c i * X)) + edgeBit (trace (c i * W)) := by
  simp only [Matrix.mul_add,trace_add]
  exact edge_numbers (h.two_vanish h.toFourVertices h.clean i) (h.total_read (c i))

theorem exact_degree (h : LocalConic c a b s Q P S X Y Z W) :
    wt c X = 5 ∧ wt c Y = 5 ∧ wt c Z = 5 ∧ wt c W = 5 ∧
    ∀ i ∈ s, degreeAt c X Y Z W i = 2 := by
  have hh : (∑ i, 2 * (if i ∈ s then 1 else 0 : ℕ)) = 20 := by
    rw [← Finset.mul_sum,ncardSum,h.size];decide
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.toFourVertices.degree_bound h.scope (h.two_vanish h.toFourVertices h.clean) i)
  rw [hh,degree_sum] at hu
  obtain ⟨hx,hy,hz,hw⟩ := h.ranks
  obtain ⟨hX,hY,hZ,hW⟩ := h.inside
  have := h.heavy _ ((seen_active c hX).trans h.scope) hx
  have := h.heavy _ ((seen_active c hY).trans h.scope) hy
  have := h.heavy _ ((seen_active c hZ).trans h.scope) hz
  have := h.heavy _ ((seen_active c hW).trans h.scope) hw
  refine ⟨by omega,by omega,by omega,by omega,fun i hi => ?_⟩
  have hlt : ¬degreeAt c X Y Z W i < 2 * (if i ∈ s then 1 else 0) := by
    intro he
    have hu := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h.toFourVertices.degree_bound h.scope (h.two_vanish h.toFourVertices h.clean) i)
      ⟨i,Finset.mem_univ _,he⟩
    rw [hh,degree_sum] at hu
    omega
  have he := le_antisymm (h.toFourVertices.degree_bound h.scope (h.two_vanish h.toFourVertices h.clean) i) (not_lt.mp hlt)
  simpa [hi] using he

theorem pair_weight (h : LocalConic c a b s Q P S X Y Z W)
    (hi : b i ∉ byCols Q) {U : M F₃} (hu : U ∈ S)
    (hr : (X + U).rank = 2) (hw : wt c U = 5)
    (hc : ∀ i, edgeBit (trace (c i * (X+U))) +
      2 * (edgeBit (trace (c i * X)) * edgeBit (trace (c i * U))) =
      edgeBit (trace (c i * X)) + edgeBit (trace (c i * U))) :
    6 + 2 * edgeBit (trace (c i * (X+U))) ≤ wt c (X+U) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hc i)
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← weight_bits,← weight_bits,
    ← weight_bits,h.exact_degree.1,hw] at he
  have ht := h.formula.weight (X+U)
  rw [hr] at ht
  unfold edgeBit
  split
  next hxi =>
    have hn : wt c (X+U) ≠ 6 := fun h₆ => hi
      ((h.rank_two_six (add_mem h.inside.1 hu) hr h₆).le (mem_hull b hxi))
    omega
  omega

theorem impossible (h : LocalConic c a b s Q P S X Y Z W) : False := by
  obtain ⟨i,hi,hi'⟩ := h.outside
  obtain ⟨_,hY,hZ,hW⟩ := h.inside
  obtain ⟨hy,hz,hw⟩ := h.pairs
  obtain ⟨hx',hy',hz',hw',hdeg⟩ := h.exact_degree
  have hb := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (h.numbers i).2.1)
  rw [sum_add_distrib,sum_add_distrib,← weight_bits,← weight_bits,← weight_bits,degree_sum] at hb
  have h₁ := (h.numbers i).2.1
  rw [hdeg _ hi] at h₁
  have := h.pair_weight hi' hY hy hy' (fun j => (h.numbers j).2.2.1)
  have := h.pair_weight hi' hZ hz hz' (fun j => (h.numbers j).2.2.2.1)
  have := h.pair_weight hi' hW hw hw' (fun j => (h.numbers j).2.2.2.2)
  omega

end LocalConic

theorem NarrowBlock.local_impossible (h : NarrowBlock c a b s Q P S)
    (hu : HeavyOn c s) : False := by
  rcases rectangle_section h.cols h.rows h.sub h.dim with ⟨_,_,_,_,hf⟩|⟨X,Y,Z,W,hv⟩
  · exact h.local_no_triangle hu hf
  exact LocalConic.impossible (a := a) (b := b) (c := c) (s := s) (Q := Q) (P := P)
    (S := S) (X := X) (Y := Y) (Z := Z) (W := W)
    ⟨h,hv,fun i _ => h.formula.cycle.live22 h.count i,hu⟩

end

namespace Residual

theorem any_weight (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X ≠ 0) (hnx : ¬ (X.rank = 1 ∧ wt a X = 3)) : 5 ≤ wt a X := by
  by_cases hr : X.rank = 1
  · exact ((dyad h hn hr).resolve_left (fun hw => hnx ⟨hr,hw⟩)).1
  have := rank_nonzero hx
  have := h.weight X
  omega

end Residual

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

theorem Formula.product_disjoint (h : Formula a b c) (hx : seen a X ⊆ s)
    (hy : seen b Y ⊆ sᶜ) : X * Y = 0 := by
  have he := h.inter_product hx hy
  simpa [hull] using he

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

theorem Border.opposite_atom (h : Border a b c s P) :
    ∃ Z ∈ byRows (normal P), Z.rank = 1 ∧ wt c Z = 3 ∧ seen c Z ⊆ sᶜ := by
  by_contra hn
  have hc : HeavyOn c sᶜ := by
    intro X hx hr
    refine ((Residual.dyad h.formula.cycle.cycle h.count hr).resolve_left ?_).1
    have hh := h.row_block (show X ∈ perp (hull c s) from
      mem_perp_hull.mpr fun _ hi => by_contra fun he => hx he hi)
    exact fun hX => hn ⟨_,hh,hr,hX,hx⟩
  obtain ⟨_,hh⟩ := h.local_narrow (fun X hX => hc X
    ((seen_active _ hX).trans (perp_scope c s)))
  exact hh.local_impossible hc

/- Four-word argument of PhysicalFiveWeight with an internal weight hypothesis. -/

theorem Formula.local_eight (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hd : finrank F₃ S = 2) (ha : active a S ⊆ s)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X) :
    8 ≤ s.ncard := by
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  by_cases hp : Pure S
  · rcases dyad_sum (hp _ hx hxy.1) (hp _ hy hxy.ne)
      (hp _ (add_mem hx hy) hxy.add_nonzero) with ⟨L,hL,h₁,h₂⟩|⟨L,hL,h₁,h₂⟩
    · have hL' : S ≤ byCols L := by
        rw [← hxy.basis hd hx hy]
        exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
          ((span_singleton_le_iff_mem _ _).mpr h₂)
      exact h.panel_pencil_cols hn hL hL' hd.ge ha
    have hL' : S ≤ byRows L := by
      rw [← hxy.basis hd hx hy]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
        ((span_singleton_le_iff_mem _ _).mpr h₂)
    exact h.panel_pencil hn hL hL' hd.ge ha
  by_contra! hsmall
  have hs := Set.ncard_mono ha
  obtain ⟨X,hx,hr,hx0⟩ : ∃ X ∈ S, X.rank ≠ 1 ∧ X ≠ 0 := by
    unfold Pure at hp;push Not at hp
    obtain ⟨X,hx,hx0,hr⟩ := hp
    exact ⟨X,hx,hr,hx0⟩
  obtain ⟨Y,hy,hxy⟩ := pair_inside hd.ge hx hx0
  have he := four_weights a X Y
  rw [hxy.seen_union hd hx hy] at he
  have := hu X hx hx0
  have := hu Y hy hxy.ne
  have := hu _ (add_mem hx hy) hxy.add_nonzero
  have := hu _ (sub_mem hx hy) hxy.sub_nonzero
  have := h.weight X
  have := h.weight Y
  have := h.weight (X+Y)
  have := rank_nonzero hx0
  have := rank_nonzero hxy.ne
  have := rank_nonzero hxy.add_nonzero
  have hh := High.split_ranks hp hy (add_mem hy hx) hd hxy.symm.plus (by omega)
    (by rw [add_comm];omega)
  have he := four_weights a Y (Y+X)
  rw [hxy.symm.plus.seen_union hd hy (add_mem hy hx)] at he
  have := h.weight (Y+(Y+X))
  have := h.weight (Y-(Y+X))
  have := hu _ (add_mem hy hx) hxy.symm.add_nonzero
  omega

namespace Residual

theorem square_ruling (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hs : S ≤ byCols P) (hd : finrank F₃ S = 5) (hh : rectangle P Q ≤ S) :
    ∃ L ≤ P, finrank F₃ L = 1 ∧ byCols L ≤ S := by
  obtain ⟨d,hd0,he⟩ := line_shape (normal_line hq)
  have heq : Q = normal (F₃ ∙ d) := by rw [← he,normal_normal]
  have clear (X : M F₃) (hx : X *ᵥ d = 0) : X ∈ byRows Q := by
    rw [heq]
    intro i y hy
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    rw [dotProduct_smul,show X i ⬝ᵥ d = 0 from congrFun hx i,smul_zero]
  obtain ⟨X,hx,hx'⟩ := outside (A := S) (B := rectangle P Q) (by rw [hd,rect_dim hp,hq];decide)
  have hx0 : X *ᵥ d ≠ 0 := fun h => hx' ⟨hs hx,clear _ h⟩
  have hl := (span_singleton_le_iff_mem _ _).mpr (column_value (hs hx) d)
  refine ⟨_,hl,finrank_span_singleton hx0,fun Y hy => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (column_value hy d)
  have hv : Y - r • X ∈ S := hh
    ⟨sub_mem (cols_sub hl hy) (smul_mem _ _ (hs hx)),clear _ (by rw [sub_mulVec,smul_mulVec,hr,sub_self])⟩
  simpa using add_mem hv (smul_mem S r hx)

end Residual

end

/-- Support estimates used at an atom. -/
structure AtCaps (I : Type) [Fintype I] : Prop where
  physical : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard ≤ 7
  block : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → active a S ⊆ s →
    (3 ≤ finrank F₃ S → 11 ≤ s.ncard) ∧ (4 ≤ finrank F₃ S → 15 ≤ s.ncard) ∧
    (5 ≤ finrank F₃ S → 17 ≤ s.ncard)
  pencil : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 1 → S ≤ byCols P → 2 ≤ finrank F₃ S →
    active a S = s → 10 ≤ s.ncard ∧
      (s.ncard = 10 → width c s = 6 ∧ width b s = 7) ∧
      (∀ Z ∈ S, wt a Z = 3 → 11 ≤ s.ncard ∧ (s.ncard = 11 → width c s = 6))

/-- The selected atom need only meet all atoms in the other two slots,
with the meetings with b occurring at a single position. -/
def AtPin (I : Type) [Fintype I] : Prop :=
  ∃ (a b c : I → M F₃) (Z : M F₃) (i : I),
    Formula a b c ∧ Z.rank = 1 ∧ wt c Z = 3 ∧ i ∈ seen c Z ∧
    (∀ X : M F₃, X.rank = 1 → wt a X = 3 → ¬ Disjoint (seen a X) (seen c Z)) ∧
    ∀ Y : M F₃, Y.rank = 1 → wt b Y = 3 → i ∈ seen b Y

end

end Lemmata.MatmulRank23.Ternary
