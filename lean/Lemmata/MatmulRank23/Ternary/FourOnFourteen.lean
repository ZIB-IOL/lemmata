module

public import Lemmata.MatmulRank23.Ternary.Fourteen3
public import Lemmata.MatmulRank23.Ternary.PhysicalSeven

/-!
# Four block tests on fourteen positions
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Rt

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Oc FiveOuter FyArray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L R U V' : Lines F₃} {X Y Z : M F₃}
    {s t u v g G H D E F w : Set I} {γ η ξ f x y z p q r m n o : V F₃} {i j k l : I}
    {S T W J : Family F₃}
variable {x' y' z' p' q' r' d u' v' : V F₃} {A B C X' Y' Z' : M F₃} {P' Q' L' O : Lines F₃}
variable {t₁ t₂ t₃ : Set I} {α β δ : F₃} {S₁ S₂ S₃ : Family F₃}

structure Eight (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃)
    (Q : Lines F₃) (z r : V F₃) : Prop extends Full a b c s P γ x y p q Q z r where
  independent_b : (width b (sᶜ) = 8)

structure Pick (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃)
    (Q : Lines F₃) (z r : V F₃) (i j : I) (m : V F₃) : Prop
    extends Eight a b c s P γ x y p q Q z r where
  left_hit : i ∈ (seen c (dy x p))
  right_hit : j ∈ (seen c (dy y q))
  chosen : toEight.toFull.patch ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))) = {i,j}
  rep : m ≠ 0
  left_in : a i ∈ (byCols (F₃ ∙ m))
  right_in : a j ∈ (byCols (F₃ ∙ m))

structure EmptyAt (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ x y p q : V F₃)
    (Q : Lines F₃) (z r : V F₃) : Prop
    extends Eight a b c s P γ x y p q Q z r where
  empty_eq : toEight.toFull.patch = ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))

namespace Eight

variable (h : (Eight a b c s P γ x y p q Q z r))
include h

theorem turn_over : Eight a b c s P γ y x q p Q z r := ⟨h.swap,h.independent_b⟩
theorem weight_x : (wt c (dy x p) = 3) := h.upper_eight h.independent_b
theorem weight_y : (wt c (dy y q) = 3) := h.turn_over.weight_x
theorem extra_count : ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))).ncard = 2 := h.spare_two h.weight_x h.weight_y

theorem split : (EmptyAt a b c s P γ x y p q Q z r) ∨ ∃ i j m, (Pick a b c s P γ x y p q Q z r i j m) := by
  rcases h.choices h.weight_x h.weight_y with he|⟨i,hi,j,hj,he⟩
  · exact .inl ⟨h,he⟩
  obtain ⟨m,hm,ha,hb⟩ := h.marked h.weight_x h.weight_y hi hj he
  exact .inr ⟨i,j,m,h,hi,hj,he,hm,by rw [ha];exact dy_cols (mem_span_singleton_self _) _,hb⟩

theorem width_exact (ht : t ⊆ (sᶜ)) : width b t = t.ncard := by
  have := width_drop b ht
  have := h.independent_b
  have := h.spare
  exact le_antisymm (width_le _ _) (by omega)

theorem extras_dim : finrank F₃ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) = 2 :=
  (h.width_exact Set.sdiff_subset).trans h.extra_count

theorem dual (hi : i ∈ (seen c (dy x p))) (hm : m ≠ 0) (ha : a i ∈ (byCols (F₃ ∙ m)))
    (hk : k ∈ (seen c (dy x p))) : b k *ᵥ m = 0 ↔ k ≠ i := by
  obtain ⟨Y,hy,hY⟩ := alone_input (h.left_sub hi)
    (no_circuit (h.independent_b.trans h.spare.symm) i)
  obtain ⟨hx,ha',_⟩ := h.isolate_x hi hy hY
  have hline : Y *ᵥ x ∈ F₃ ∙ m := by
    by_contra hn
    exact h.formula.live22 h.count i (away_cols ⟨hm,hn⟩ ha ha')
  obtain ⟨α,hα⟩ := mem_span_singleton.mp hline
  have hα' : α ≠ 0 := by
    intro he;rw [he,zero_smul] at hα;exact hx hα.symm
  obtain ⟨u,_,hu⟩ := cols_repr (h.b_at h.weight_x hk) (h.formula.cycle.live22 h.count k)
  have he : b k *ᵥ m = 0 ↔ trace (b k * Y) = 0 := by
    rw [hu,dy,vecMulVec_mulVec,op_smul_eq_smul,smul_eq_zero,
      or_iff_left h.long.1,trace_mul_comm,mul_vecMulVec,trace_vecMulVec,
      ← hα,smul_dotProduct,smul_eq_mul,mul_eq_zero,or_iff_right hα',dotProduct_comm]
  rw [he]
  exact ⟨fun hz he => hy (he ▸ hz),fun hn => not_ne_iff.mp (hY k (h.left_sub hk) hn)⟩

end Eight

namespace Full

variable (h : (Full a b c s P γ x y p q Q z r))
include h

theorem wide_long (k' : (Full a b c s P γ x y p q R z' r')) (hne : Q ≠ R) (he : z' ∈ (F₃ ∙ z)) :
    6 ≤ width b ((seen c (dy z r)) ∪ (seen c (dy z' r'))) := by
  let T : Family F₃ := F₃ ∙ (dy z r) ⊔ F₃ ∙ (dy z' r')
  have hl : T ≤ (byCols (F₃ ∙ z)) := pair_in (dy_cols (mem_span_singleton_self z) _) (dy_cols he _)
  have hd : finrank F₃ T = 2 := (h.fresh k'.toBud hne).dim
  have hu := (h.strong.pencil10 h.formula.cycle.cycle (finrank_span_singleton h.long0) hl hd.ge rfl).1
  rw [← (h.fresh k'.toBud hne).seen_union hd (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _))] at hu
  by_contra! hsmall
  have := (through_cols h.caps h.formula.cycle h.count (finrank_span_singleton h.long0)
    (h.true_extra.trans (hull_mono b (show (seen c (dy z r)) ⊆ (seen c (dy z r)) ∪ (seen c (dy z' r')) from Set.subset_union_left)))).2
    (Nat.le_of_lt_succ hsmall)
  omega

theorem no_three_long (k' : (Full a b c s P γ x y p q R z' r')) (l' : (Full a b c s P γ x y p q L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L)
    (hz : z' ∈ (F₃ ∙ z)) (hu : u' ∈ (F₃ ∙ z)) : False := by
  let T : Family F₃ := F₃ ∙ (dy z r) ⊔ F₃ ∙ (dy z' r')
  have hl : T ≤ (byCols (F₃ ∙ z)) := pair_in (dy_cols (mem_span_singleton_self z) _) (dy_cols hz _)
  have hr : T ≤ (byRows (normal P)) := pair_in (dy_rows h.lies _) (dy_rows k'.lies _)
  have hd : finrank F₃ T = 2 := (h.fresh k'.toBud h1).dim
  have he := Submodule.eq_of_le_of_finrank_eq (show turn T ≤ rectangle (normal P) (F₃ ∙ z) from
    le_inf (flip_subset hr) (flip_subset hl))
    (by rw [turn_dim,hd,rect_dim h.plane,finrank_span_singleton h.long0])
  have ht : (dy u' v') ∈ T := by
    have hh : (dy u' v')ᵀ ∈ turn T := by
      rw [he]
      have hp : (dy u' v')ᵀ ∈ turn (byRows (normal P)) := turn_mem.mpr (by rw [transpose_transpose];exact dy_rows l'.lies _)
      have hq : (dy u' v')ᵀ ∈ turn (byCols (F₃ ∙ z)) := turn_mem.mpr (by rw [transpose_transpose];exact dy_cols hu _)
      rw [turn_rows] at hp;rw [turn_cols] at hq;exact ⟨hp,hq⟩
    rwa [turn_mem,transpose_transpose] at hh
  obtain ⟨i,hi⟩ := l'.grid.point_nonempty l'.live
  have hv := seen_active c ht (l'.lit hi)
  rw [← (h.fresh k'.toBud h1).seen_union hd (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _))] at hv
  exact hv.elim (fun hc => Set.disjoint_left.mp (h.away l'.toPort h2) (h.trace_s.le ⟨hc,hi.1⟩) hi)
    (fun hc => Set.disjoint_left.mp (k'.away l'.toPort h3) (k'.trace_s.le ⟨hc,hi.1⟩) hi)

end Full

namespace EmptyAt

variable (h : (EmptyAt a b c s P γ x y p q Q z r))
include h

theorem patch_two : (h.patch).ncard = 2 := by rw [h.empty_eq,h.extra_count]
theorem four_b : width b (seen c (dy z r)) = 4 := (h.exact_two (h.patch_two.le.trans (by decide))).2.2

theorem pure (hi : i ∈ ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) : a i ∈ (byRows (F₃ ∙ r)) := by
  have hp := h.empty_eq.ge hi
  refine h.own.free hp.2 (fun hn => ?_) hp.2
  have hu := h.chosen_upper (show (seen c (dy z r)) \ {i} ⊆ (seen c (dy z r)) from Set.sdiff_subset)
  have ht : ((seen c (dy z r)) \ {i}) ∩ (h.patch) ⊆ (h.patch) \ {i} := fun _ hz => ⟨hz.2,hz.1.2⟩
  have he := Set.ncard_mono ht
  rw [Set.ncard_sdiff_singleton_of_mem hp,h.patch_two] at he
  rw [width,circuit_eq hn,← width,h.four_b] at hu;omega

theorem only (k' : (EmptyAt a b c s P γ x y p q R z' r')) (hne : Q ≠ R) : False := by
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))).mp (by rw [h.extra_count];decide)
  have he : r' ∈ (F₃ ∙ r) := by_contra fun hn =>
    h.formula.live22 h.count i (away_rows ⟨h.short0,hn⟩ (h.pure hi) (k'.pure hi))
  have := h.two k'.toBud hne he
  rw [h.empty_eq,k'.empty_eq,Set.union_self,h.extra_count] at this;omega

theorem true_hit : ∃ A ∈ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))), A ∈ (byCols (F₃ ∙ z)) ∧ A ≠ 0 := by
  have hl := finrank_mono (sup_le h.true_extra (hull_mono b (h.extras h.toAxes)))
  rw [← width,h.four_b] at hl
  have ht := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ z)) (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))
  rw [cols_dim,finrank_span_singleton h.long0,h.extras_dim] at ht
  obtain ⟨A,⟨ha,hb⟩,hne⟩ := nonzero_of_dim (A := (byCols (F₃ ∙ z)) ⊓ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))) (by omega)
  exact ⟨A,hb,ha,hne⟩

end EmptyAt

namespace Pick

variable (h : (Pick a b c s P γ x y p q Q z r i j m))
include h

theorem left_live : b i *ᵥ m ≠ 0 :=
  fun he => (h.dual h.left_hit h.rep h.left_in h.left_hit).mp he rfl

theorem right_live : b j *ᵥ m ≠ 0 :=
  fun he => (h.turn_over.dual h.right_hit h.rep h.right_in h.right_hit).mp he rfl

theorem inside_left : b i ∈ (byCols (F₃ ∙ x)) := h.b_at h.weight_x h.left_hit
theorem inside_right : b j ∈ (byCols (F₃ ∙ y)) := h.flip.b_at h.weight_y h.right_hit

theorem index_ne : i ≠ j := fun he =>
  Set.disjoint_left.mp (h.separate h.weight_x h.weight_y) h.left_hit (he.symm ▸ h.right_hit)

theorem chosen_hull : (hull b ((h.patch) ∩ ((seen c (dy x p)) ∪ (seen c (dy y q))))) = (F₃ ∙ b i ⊔ F₃ ∙ b j : Family F₃) := by
  rw [h.chosen]
  refine le_antisymm (hull_le.mpr ?_) (pair_in (mem_hull _ (by simp)) (mem_hull _ (by simp)))
  rintro k (rfl|hk)
  · exact mem_sup_left (mem_span_singleton_self _)
  rw [Set.mem_singleton_iff.mp hk];exact mem_sup_right (mem_span_singleton_self _)

theorem selected_span : (hull b (seen c (dy z r))) = (byCols (F₃ ∙ z)) ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j : Family F₃) := by
  rw [← h.chosen_hull]
  exact h.tight h.weight_x h.weight_y (i := i) (by rw [h.chosen];simp)

theorem five_b : width b (seen c (dy z r)) = 5 := by
  have he := h.chosen_lower h.weight_x h.weight_y
  rw [← h.tight h.weight_x h.weight_y (i := i) (by rw [h.chosen];simp),
    ← width,h.chosen,Set.ncard_pair h.index_ne] at he
  exact he

theorem extra_le : (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ (byCols (F₃ ∙ z)) ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j : Family F₃) := h.matching h.weight_x h.weight_y h.chosen

theorem expand (ha : A ∈ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))) :
    ∃ B ∈ (byCols (F₃ ∙ z)), ∃ α β : F₃, B + (α • b i + β • b j) = A := by
  obtain ⟨B,hb,C,hc,he⟩ := Submodule.mem_sup.mp (h.extra_le ha)
  obtain ⟨X,hx,Y,hy,rfl⟩ := Submodule.mem_sup.mp hc
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hy
  exact ⟨B,hb,α,β,he⟩

theorem detect (ha : A ∈ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))) (hm : A *ᵥ m ∈ (F₃ ∙ z)) : A ∈ (byCols (F₃ ∙ z)) := by
  obtain ⟨B,hb,α,β,rfl⟩ := h.expand ha
  rw [add_mulVec,add_mulVec,smul_mulVec,smul_mulVec] at hm
  have hx := (F₃ ∙ x).smul_mem α (cols_get h.inside_left m)
  have hy := (F₃ ∙ y).smul_mem β (cols_get h.inside_right m)
  have hv := ((F₃ ∙ z).add_mem_iff_right (cols_get hb m)).mp hm
  have he := mem_sup.mpr ⟨_,hx,_,hy,rfl⟩
  have hz : α • (b i *ᵥ m) + β • (b j *ᵥ m) = 0 := by
    by_contra hn
    exact h.beyond (Twin.line_of_mem (finrank_span_singleton h.long0).le hv hn
      (mem_span_singleton_self z) |> (span_singleton_le_iff_mem _ _).mpr he)
  have heq := eq_neg_of_add_eq_zero_left hz
  have ha0 := away_lines h.long hx (heq.symm ▸ neg_mem hy)
  have hα := (smul_eq_zero.mp ha0).resolve_right h.left_live
  rw [hα,zero_smul,zero_add] at hz
  have hβ := (smul_eq_zero.mp hz).resolve_right h.right_live
  rw [hα,hβ,zero_smul,zero_smul,zero_add,add_zero];exact hb

theorem vanish_others (ha : A ∈ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))) (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (hi : i ≠ k) (hj : j ≠ l) :
    A *ᵥ m ∈ (F₃ ∙ z') := by
  obtain ⟨B,hb,α,β,rfl⟩ := k'.expand ha
  rw [add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,
    (h.dual h.left_hit h.rep h.left_in k'.left_hit).mpr hi.symm,
    (h.turn_over.dual h.right_hit h.rep h.right_in k'.right_hit).mpr hj.symm,
    smul_zero,smul_zero,zero_add,add_zero]
  exact cols_get hb _

end Pick

namespace Eight

variable (h : (Eight a b c s P γ x y p q Q z r))
include h

theorem forced (hu : d ≠ 0) (ht : (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ byCols (F₃ ∙ d)) : z ∈ F₃ ∙ d := by
  by_contra hn
  have ha : Apart F₃ d z := ⟨hu,hn⟩
  rcases h.split with he|⟨i,j,m,hp⟩
  · obtain ⟨A,hA,hz,h0⟩ := he.true_hit
    exact h0 (away_cols ha (ht hA) hz)
  let f : M F₃ →ₗ[F₃] V F₃ :=
    ⟨⟨fun A => A *ᵥ m,fun A B => add_mulVec _ _ _⟩,fun α A => smul_mulVec α A m⟩
  have hl : (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))).map f ≤ F₃ ∙ d := by
    rintro _ ⟨A,hA,rfl⟩
    exact cols_get (ht hA) _
  have hd := dim_map f (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))))
  have hv := finrank_mono hl
  rw [h.extras_dim] at hd
  rw [finrank_span_singleton hu] at hv
  obtain ⟨A,⟨hA,hf⟩,h0⟩ := nonzero_of_dim (A := (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ⊓ f.ker) (by omega)
  have he : A *ᵥ m = 0 := hf
  exact h0 (away_cols ha (ht hA) (hp.detect hA (by rw [he];exact zero_mem _)))

theorem no_fixed (k' : (Eight a b c s P γ x y p q R z' r')) (l' : (Eight a b c s P γ x y p q L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L)
    (ht : (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) ≤ (byCols (F₃ ∙ z))) : False :=
  h.no_three_long k'.toFull l'.toFull h1 h2 h3 (k'.forced h.long0 ht) (l'.forced h.long0 ht)

end Eight

namespace Pick

variable (h : (Pick a b c s P γ x y p q Q z r i j m))
include h

theorem coincide (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (hs : i = k ∨ j = l) : i = k ∧ j = l := by
  have hu : n ∈ F₃ ∙ m := by
    by_contra hn
    rcases hs with rfl|rfl
    · exact h.formula.live22 h.count _ (away_cols ⟨h.rep,hn⟩ h.left_in k'.left_in)
    exact h.formula.live22 h.count _ (away_cols ⟨h.rep,hn⟩ h.right_in k'.right_in)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hu
  constructor
  · by_contra hn
    exact k'.left_live (by rw [mulVec_smul,
      (h.dual h.left_hit h.rep h.left_in k'.left_hit).mpr (Ne.symm hn),smul_zero])
  by_contra hn
  exact k'.right_live (by rw [mulVec_smul,
    (h.turn_over.dual h.right_hit h.rep h.right_in k'.right_hit).mpr (Ne.symm hn),smul_zero])

set_option maxHeartbeats 600000 in
theorem spread (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (hz : z' ∉ (F₃ ∙ z)) : 7 ≤ width b ((seen c (dy z r)) ∪ (seen c (dy z' r'))) := by
  let L : Lines F₃ := (F₃ ∙ z) ⊔ (F₃ ∙ z')
  have hd : finrank F₃ L = 2 := (show Apart F₃ z z' from ⟨h.long0,hz⟩).dim
  have hp : byCols L ≤ hull b ((seen c (dy z r)) ∪ (seen c (dy z' r'))) := by
    unfold L;rw [hull_union_eq,cols_sup]
    exact sup_le_sup h.true_extra k'.true_extra
  by_contra! hsmall
  have he := Submodule.eq_of_le_of_finrank_le hp
    (by rw [cols_dim,hd];exact Nat.le_of_lt_succ hsmall)
  have hu : (F₃ ∙ b i ⊔ F₃ ∙ b j : Family F₃) ≤ byCols L :=
    le_sup_right.trans (h.selected_span.ge.trans
      ((hull_mono b Set.subset_union_left).trans he.ge))
  have hi := hu (mem_sup_left (mem_span_singleton_self (b i)))
  have hj := hu (mem_sup_right (mem_span_singleton_self (b j)))
  have hx : x ∈ L := Twin.line_of_mem (finrank_span_singleton h.long.1).le
    (cols_get h.inside_left m) h.left_live (mem_span_singleton_self x)
    |> (span_singleton_le_iff_mem _ _).mpr (cols_get hi m)
  have hy : y ∈ L := Twin.line_of_mem (finrank_span_singleton h.long.ne).le
    (cols_get h.inside_right m) h.right_live (mem_span_singleton_self y)
    |> (span_singleton_le_iff_mem _ _).mpr (cols_get hj m)
  exact h.beyond ((Submodule.eq_of_le_of_finrank_eq (pair_in hx hy)
    (h.long.dim.trans hd.symm)).ge (mem_sup_left (mem_span_singleton_self z)))

theorem common_four (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (hi : i = k) (hj : j = l) : 4 ≤ finrank F₃ ((hull b (seen c (dy z r))) ⊓ (hull b (seen c (dy z' r'))) : Family F₃) := by
  subst k;subst l
  let D := ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q)))) ∪ {i,j}
  have hl : D ⊆ (seen c (dy z r)) := by
    refine Set.union_subset (h.extras h.toAxes) ?_
    have he := h.chosen.ge
    exact fun _ ht => (he ht).1.2
  have hr : D ⊆ (seen c (dy z' r')) := Set.union_subset (k'.extras k'.toAxes) fun _ ht => (k'.chosen.ge ht).1.2
  have hu : D ⊆ (sᶜ) := (show D ⊆ (h.patch) by
    unfold D;rw [Set.union_comm,← h.chosen,← h.partition]).trans Set.inter_subset_left
  have hd : D.ncard = 4 := by
    unfold D;rw [Set.union_comm,← h.chosen,Set.ncard_union_eq h.chosen_disjoint,h.chosen,
      Set.ncard_pair h.index_ne,h.extra_count]
  exact ((h.width_exact hu).trans hd).ge.trans
    (finrank_mono (le_inf (hull_mono b hl) (hull_mono b hr)))

theorem different_picks (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (hne : Q ≠ R) : i ≠ k ∧ j ≠ l := by
  by_contra! he
  obtain ⟨hi,hj⟩ := h.coincide k' (or_iff_not_imp_left.mpr he)
  have hv := h.common_four k' hi hj
  have hd := finrank_sup_add_finrank_inf_eq (hull b (seen c (dy z r))) (hull b (seen c (dy z' r')))
  rw [← hull_union_eq,← width,← width,← width,h.five_b,k'.five_b] at hd
  by_cases hn : z' ∈ (F₃ ∙ z)
  · have := h.wide_long k'.toFull hne hn
    subst k;subst l
    have hu : (hull b (seen c (dy z' r'))) ≤ (hull b (seen c (dy z r))) := by
      rw [k'.selected_span,h.selected_span]
      exact sup_le_sup (cols_sub ((span_singleton_le_iff_mem _ _).mpr hn)) le_rfl
    have heq : width b ((seen c (dy z r)) ∪ (seen c (dy z' r'))) = 5 := by rw [width,hull_union_eq,sup_eq_left.mpr hu,← width,h.five_b]
    omega
  have := h.spread k' hn;omega

theorem different_empty (k' : (EmptyAt a b c s P γ x y p q R z' r')) (l' : (Eight a b c s P γ x y p q L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) :
    z' ∉ (F₃ ∙ z) := by
  intro he
  have heq : (F₃ ∙ z') = (F₃ ∙ z) :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr he)
      ((finrank_span_singleton k'.long0).trans (finrank_span_singleton h.long0).symm)
  have ht := h.no_fixed k'.toEight l' h1 h2 h3
  have hl : (byCols (F₃ ∙ z)) < (byCols (F₃ ∙ z)) ⊔ (hull b ((sᶜ) \ ((seen c (dy x p)) ∪ (seen c (dy y q))))) := ⟨le_sup_left,fun hu => ht (le_sup_right.trans hu)⟩
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  rw [cols_dim,finrank_span_singleton h.long0] at hd
  have hz := k'.true_extra
  rw [heq] at hz
  have hv : (hull b (seen c (dy z' r'))) ≤ (hull b (seen c (dy z r))) := by
    refine le_trans ?_ (sup_le h.true_extra (hull_mono b (h.extras h.toAxes)))
    exact (Submodule.eq_of_le_of_finrank_le
      (sup_le hz (hull_mono b (k'.extras k'.toAxes))) (by rw [← width,k'.four_b];omega)).ge
  have hw := h.wide_long k'.toFull h1 he
  rw [width,hull_union_eq,sup_eq_left.mpr hv,← width,h.five_b] at hw;omega

theorem compare_empty (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (l' : (EmptyAt a b c s P γ x y p q L u' v')) (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) :
    False := by
  obtain ⟨A,ha,hA,hn⟩ := l'.true_hit
  obtain ⟨hi,hj⟩ := h.different_picks k' h1
  have hz : A *ᵥ m = 0 := away_lines
    ⟨k'.long0,k'.different_empty l' h.toEight h3 h1.symm h2.symm⟩
    (h.vanish_others ha k' hi hj) (cols_get hA m)
  exact hn (away_cols ⟨h.long0,h.different_empty l' k'.toEight h2 h1 h3.symm⟩
    (h.detect ha (by rw [hz];exact zero_mem _)) hA)

theorem compare_picks {i' j' : I} (k' : (Pick a b c s P γ x y p q R z' r' k l n)) (l' : (Pick a b c s P γ x y p q L u' v' i' j' o))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  obtain ⟨hi,hj⟩ := h.different_picks k' h1
  obtain ⟨hi',hj'⟩ := h.different_picks l' h2
  by_cases hu : u' ∈ (F₃ ∙ z')
  · obtain ⟨hk,hl⟩ := k'.different_picks l' h3
    refine k'.no_fixed l'.toEight h.toEight h3 h1.symm h2.symm fun A ha =>
      k'.detect ha ?_
    exact (span_singleton_le_iff_mem _ _).mpr hu (k'.vanish_others ha l' hk hl)
  refine h.no_fixed k'.toEight l'.toEight h1 h2 h3 fun A ha => h.detect ha ?_
  rw [away_lines ⟨k'.long0,hu⟩ (h.vanish_others ha k' hi hj) (h.vanish_others ha l' hi' hj')]
  exact zero_mem _

end Pick

theorem EmptyAt.impossible (h : (EmptyAt a b c s P γ x y p q Q z r)) (k' : (Eight a b c s P γ x y p q R z' r')) (l' : (Eight a b c s P γ x y p q L u' v'))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  rcases k'.split with hk|⟨k,l,n,hk⟩
  · exact h.only hk h1
  rcases l'.split with hl|⟨i,j,o,hl⟩
  · exact h.only hl h2
  exact hk.compare_empty hl h h3 h1.symm h2.symm

theorem Eight.impossible (h : (Eight a b c s P γ x y p q Q z r)) (k' : (Eight a b c s P γ x y p q R z' r')) (l' : (Eight a b c s P γ x y p q L u' v'))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  rcases h.split with hh|⟨i,j,m,hh⟩
  · exact hh.impossible k' l' h1 h2 h3
  rcases k'.split with hk|⟨k,l,n,hk⟩
  · exact hk.impossible h l' h1.symm h3 h2
  rcases l'.split with hl|⟨i',j',o,hl⟩
  · exact hl.impossible h k' h2.symm h3.symm h1
  exact hh.compare_picks hk hl h1 h2 h3

theorem Full.impossible (h : (Full a b c s P γ x y p q Q z r)) (k' : (Full a b c s P γ x y p q R z' r')) (l' : (Full a b c s P γ x y p q L u' v'))
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  have hw := (h.all_eight k' l' h1 h2 h3).1
  exact Eight.impossible ⟨h,hw⟩ ⟨k',hw⟩ ⟨l',hw⟩ h1 h2 h3

theorem Flat.impossible (h : (Flat a b c s P γ x y p q Q)) (k' : Port a b c s P γ R) (l' : Port a b c s P γ L)
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  obtain ⟨_,_,hk⟩ := h.other k' h1
  obtain ⟨_,_,hl⟩ := h.other l' h2
  exact hk.square_free hl h3 h

theorem Port.no_three (h : (Port a b c s P γ Q)) (k' : Port a b c s P γ R) (l' : Port a b c s P γ L)
    (h1 : Q ≠ R) (h2 : Q ≠ L) (h3 : R ≠ L) : False := by
  obtain ⟨x,y,p,q,H⟩ := h.axes
  rcases H.either h with he|⟨z,r,he⟩
  · exact he.impossible k' l' h1 h2 h3
  rcases H.either k' with hk|⟨z',r',hk⟩
  · exact hk.impossible h l' h1.symm h3 h2
  rcases H.either l' with hl|⟨u,v,hl⟩
  · exact hl.impossible h k' h2.symm h3.symm h1
  exact he.impossible hk hl h1 h2 h3

namespace Frame

variable (h : (Frame a b c s P γ))
include h

omit h in
theorem price_port {ρ : Set (Lines F₃)} (ht : ∀ Q ∈ ρ, (Port a b c s P γ Q)) : ρ.ncard ≤ 2 := by
  by_contra! hh
  obtain ⟨Q,R,L,hQ,hR,hL,h₁,h₂,h₃⟩ := (Set.two_lt_ncard_iff (Set.toFinite ρ)).mp hh
  exact (ht Q hQ).no_three (ht R hR) (ht L hL) h₁ h₂ h₃

theorem direct_sizes (hQ : Q ∈ (h.grid.points)) (he : h.grid.k ≤ h.grid.r) :
    h.grid.a Q = 1 ∧ h.grid.p Q = 1 ∧ 3 ≤ h.grid.m Q ∧ h.grid.m Q ≤ 4 := by
  have := h.grid.minimal he Q
  have := h.sub_bound hQ
  have := h.point_bounds hQ
  have := h.four
  omega

theorem four_once (hk : h.grid.k = 4) (hQ : Q ∈ (h.grid.points)) (hR : R ∈ (h.grid.points))
    (hne : Q ≠ R) (hm : h.grid.m Q = 4) (hm' : h.grid.m R = 4) : False := by
  have hh : h.grid.k ≤ h.grid.r := hk.le.trans h.four.ge
  have hu := (h.direct_sizes hQ hh).1
  have hv := (h.direct_sizes hR hh).1
  have he := FyArray.join_dim (h.grid.point_dim hQ) (h.grid.point_dim hR) hne
  let G := (h.grid.g Q) ∪ (h.grid.g R)
  have hG : G ⊆ h.grid.band (Q ⊔ R) :=
    Set.union_subset (h.grid.in_band le_sup_left) (h.grid.in_band le_sup_right)
  have hn : G.ncard = 8 := by
    unfold G;rw [Set.ncard_union_eq (h.grid.g_disj hne),← FyArray.m,← FyArray.m,hm,hm']
  have hd : h.grid.d G ≤ 2 := by
    have := h.grid.dadd (h.grid.g Q) (h.grid.g R)
    rw [h.grid.g_rank,h.grid.g_rank,hu,hv] at this
    exact this
  have ht := (h.band_short he hG).2.1
  have := (h.costs (hG.trans (h.grid.band_in _))).2.1
  have := h.size
  omega

theorem five : h.grid.k = 5 := by
  have := h.range
  have := h.four
  by_contra hn
  have hk : h.grid.k = 4 := by omega
  have hh : h.grid.k ≤ h.grid.r := by omega
  have hv := h.grid.k_exact fun R _ => (h.grid.minimal hh R).2
  have he := total_eq (ρ := (h.grid.points)) (f := h.grid.a) (g' := fun _ => 1)
    fun _ hR => (h.direct_sizes hR hh).1
  rw [he,total_const,mul_one] at hv
  let ρ := {R ∈ (h.grid.points) | h.grid.m R = 4}
  have hs : ρ.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite ρ)).mpr fun _ hR _ hL =>
    by_contra fun hm => h.four_once hk hR.1 hL.1 hm hR.2 hL.2
  have ht : ((h.grid.points) \ ρ).ncard ≤ 2 := by
    apply price_port (a := a) (b := b) (c := c) (s := s) (P := P) (γ := γ)
    intro R hR
    have hm : h.grid.m R ≠ 4 := fun he => hR.2 ⟨hR.1,he⟩
    have := h.direct_sizes hR.1 hh
    exact ⟨h,hR.1,by omega,this.2.1⟩
  rw [Set.ncard_sdiff (show ρ ⊆ (h.grid.points) from fun _ hi => hi.1)] at ht
  omega

theorem line_result :
    ∃ L : Lines F₃, finrank F₃ L = 2 ∧ (∀ Q ∈ (h.grid.points), Q ≤ L) ∧
      h.grid.off = s \ h.grid.band L ∧ h.grid.off.ncard = 3 := by
  obtain ⟨L,hl,ha⟩ := h.line_of_high h.five
  exact ⟨L,hl,ha,h.on_line hl ha⟩

end Frame

theorem physical_eight (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 4)
    (hs : active a S = s) (ht : s.ncard = 14) :
    ∃ D ⊆ s, D.ncard = 8 ∧ hull c D ≤ byCols P := by
  obtain ⟨i,_,j,_,_,hi,hj,he⟩ := Cq.two_marks hc hn hf hp hl hd hs ht
  refine ⟨_,Set.sdiff_subset.trans Set.sdiff_subset,?_,he⟩
  have ha := Set.ncard_sdiff_add_ncard s (cell a S i)
  have hb := Set.ncard_sdiff_add_ncard (s \ cell a S i) (cell a S j)
  have := Set.ncard_mono (show s ⊆ s ∪ cell a S i from Set.subset_union_left)
  have := Set.ncard_mono (show s \ cell a S i ⊆ (s \ cell a S i) ∪ cell a S j from Set.subset_union_left)
  have := (triangles hc).physical_col hf.cycle.cycle hp he
  omega

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem quiet_label (hi : i ∈ h.grid.off) : c i ∈ (byCols P) :=
  (Submodule.Quotient.mk_eq_zero _).mp (h.grid.discard hi)

theorem several (hG : G ⊆ s) (ht : 5 ≤ G.ncard) (i : I) (hi : i ∈ G) :
    ∃ j ∈ G, h.grid.atPt i ≠ h.grid.atPt j := by
  by_contra! hno
  have hs : G ⊆ h.grid.g (h.grid.atPt i) := fun j hj => ⟨hG hj,(hno _ hj).symm⟩
  have := Set.ncard_mono (hs.trans (h.g_le_group (hG hi)))
  have := h.toRay.small i (hG hi);omega

theorem single_band (ht : wt a (dy γ x) = 8)
    (hh : h.grid.off ⊆ seen a (dy γ x)) : False := by
  obtain ⟨L,hl,ha,ho,hd⟩ := h.line_result
  let G := s \ seen a (dy γ x)
  have hs : seen a (dy γ x) ⊆ s := (seen_active a (dy_cols h.basis x)).trans h.scope.le
  have hg : G.ncard = 6 := by rw [show G = _ from rfl,Set.ncard_sdiff hs,h.size,← wt,ht]
  have hu : ∀ i ∈ G, h.grid.atPt i ≤ L ⊓ normal (F₃ ∙ x) := by
    intro i hi
    have he : i ∈ h.grid.band L := by_contra fun hn =>
      hi.2 (hh (ho.ge ⟨hi.1,hn⟩))
    refine le_inf ((h.grid.band_pt hi.1).mpr he) ((h.grid.band_pt hi.1).mpr ⟨hi.1,?_⟩)
    refine normal_mem.mpr ?_
    rintro _ hw
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp hw
    rw [dotProduct_smul,show h.grid.l i ⬝ᵥ x = 0 from
      not_ne_iff.mp (fun hn => hi.2 ((h.tests x i).mpr hn)),smul_zero]
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := G)).mp (by omega)
  obtain ⟨j,hj,hij⟩ := h.several (show G ⊆ s from Set.sdiff_subset) (by omega) i hi
  have hjn := FyArray.join_dim (h.grid.pt_dim hi.1) (h.grid.pt_dim hj.1) hij
  have he : L ≤ normal (F₃ ∙ x) := by
    have hm := sup_le (hu i hi) (hu j hj)
    exact (Submodule.eq_of_le_of_finrank_eq (hm.trans inf_le_left) (hjn.trans hl.symm)).ge.trans
      (hm.trans inf_le_right)
  have hm : seen a (dy γ x) ⊆ h.grid.off := by
    rw [ho]
    exact fun i hi => ⟨hs hi,fun hn => (h.tests _ _).mp hi
      (normal_mem.mp (he hn.2) x (mem_span_singleton_self _))⟩
  have := Set.ncard_mono hm;unfold wt at ht;omega

end Frame

theorem right_eight (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hr : X.rank = 1) (ht : wt a X = 8) (hw : width c (seen a X) ≤ 5) : False := by
  obtain ⟨γ,x,hγ,hx,rfl⟩ := as_dy hr
  let P := F₃ ∙ γ
  let t := seen a (dy γ x)
  have hp : finrank F₃ P = 1 := finrank_span_singleton hγ
  have he := (hf.gives (Set.Subset.refl t)).left_space
  rw [cPart_dy hx] at he
  have hm := (through_cols (small hc).toCqMiddle hf.cycle.cycle hn hp he).1
  have ht' : t.ncard = 8 := ht
  change width c t ≤ 5 at hw
  let S := perp (hull c t)
  have hd : finrank F₃ S = 4 := by
    have := dim_perp_hull c t;unfold S;omega
  have hs : S ≤ byRows (normal P) := perp_hull_le_rows he
  have ha := hc.four14 hf.cycle.cycle.flip (plane_normal hp) (flip_subset hs)
    (by rw [turn_dim,hd]) (Set.Subset.refl _)
  rw [flip_active] at ha
  have hb : tᶜ.ncard = 14 := by have := Near.twenty_two hf;have := ncard_parts t;omega
  have heq : active c S = tᶜ := Set.eq_of_subset_of_ncard_le (perp_scope _ _) (by omega)
  obtain ⟨D,hD,h8,hb'⟩ := physical_eight hc hn hf.cycle.cycle.flip (plane_normal hp)
    (flip_subset hs) (by rw [turn_dim,hd]) (by rw [flip_active,heq]) hb
  have hh := flip_subset hb'
  rw [turn_hull,turn_twice,turn_cols] at hh
  obtain ⟨_,h₀⟩ := framed hc hn hf (plane_normal hp) hh h8
  rw [normal_normal] at h₀
  have h : Frame a b c Dᶜ P γ :=
    ⟨⟨h₀.toRay,mem_span_singleton_self _,hγ⟩,hc⟩
  apply h.single_band ht
  intro i hi
  by_contra ht
  obtain ⟨Z,hZ,hz⟩ := heq.ge (show i ∈ tᶜ from ht)
  exact hz (mem_perp'.mp hZ _ (he (h.quiet_label hi)))

theorem no_eight (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hr : X.rank = 1) : wt a X ≠ 8 := by
  intro ht
  by_cases hw : width c (seen a X) ≤ 5
  · exact right_eight hc hn hf hr ht hw
  have := hf.factor_rank X
  apply right_eight hc hn hf.flip (X := Xᵀ)
  · rw [rank_transpose,hr]
  · rw [wt_transpose,ht]
  rw [seen_transpose,flip_width];omega

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem quiet_scope : (h.grid.off) ⊆ s := fun _ hi => hi.1

theorem three_quiet : (h.grid.off).ncard = 3 := by
  obtain ⟨_,_,_,_,hd⟩ := h.line_result
  exact hd

theorem base_atom : ∃ p ≠ 0, (h.grid.off) = seen a (dy γ p) := by
  obtain ⟨L,hl,_,he,_⟩ := h.line_result
  obtain ⟨p,hp,hp'⟩ := h.band_eq hl
  exact ⟨p,hp,he.trans hp'⟩

theorem quiet_span : hull c (h.grid.off) = (byCols P) := by
  obtain ⟨p,hp,he⟩ := h.base_atom
  have hh := (h.formula.gives he.ge).left_space
  rw [cPart_dy hp,show F₃ ∙ γ = P from h.regular] at hh
  exact le_antisymm (hull_le.mpr fun _ hi => h.quiet_label hi) hh

theorem quiet_dim (ht : t ⊆ (h.grid.off)) : fyDim b s t = t.ncard := by
  have he := h.cost_five h.five (ht.trans h.quiet_scope)
  have := h.grid.dmono ht
  rw [h.grid.d_off] at this;omega

theorem quiet_focus (hi : i ∈ (h.grid.off)) :
    ∃ Y ∈ (focus b s {i}), i ∈ seen b Y ∧ Y ∈ byCols (h.grid.atPt i) := by
  have he := h.quiet_dim (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at he
  obtain ⟨Y,hY,hY'⟩ := nonzero_of_dim (A := (focus b s {i})) he.ge
  refine ⟨Y,hY,?_,h.in_col (G := {i}) (h.grid.pt_dim hi.1)
    (Set.singleton_subset_iff.mpr ⟨hi.1,rfl⟩) hY⟩
  intro hn
  have hu : Y ∈ perp (hull b s) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    by_cases hh : j = i
    · rw [hh];exact hn
    exact mem_perp_hull.mp hY j ⟨hj,hh⟩
  have := dim_perp_hull b s
  rw [h.full] at this
  exact hY' ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp (by omega)) _ hu)

theorem quiet_lift (hi : i ∈ (h.grid.off)) :
    ∃ Y ∈ (focus b s (h.grid.off)), i ∈ seen b Y ∧ Y ∈ byCols (h.grid.atPt i) ∧ s ∩ seen b Y ⊆ {i} := by
  obtain ⟨Y,hY,hy,hu⟩ := h.quiet_focus hi
  refine ⟨Y,perp_anti (hull_mono b ?_) hY,hy,hu,fun _ hj =>
    by_contra fun hn => hj.2 (mem_perp_hull.mp hY _ ⟨hj.1,hn⟩)⟩
  exact fun _ hj => ⟨hj.1,fun hn => hj.2 ((Set.singleton_subset_iff.mpr hi) hn)⟩

theorem quiet_input (hi : i ∈ (h.grid.off)) :
    ∃ u ≠ 0, dy (h.grid.l i) u ∈ (focus b s {i}) ∧ i ∈ seen b (dy (h.grid.l i) u) ∧ c i ∈ byRows (F₃ ∙ u) := by
  obtain ⟨Y,hY,hy,hu⟩ := h.quiet_focus hi
  have hy0 : Y ≠ 0 := by
    intro he;exact hy (by rw [he,mul_zero,trace_zero])
  obtain ⟨u,hu',he⟩ := cols_repr hu hy0
  subst Y
  obtain ⟨X,hx,hX⟩ := h.scope.ge hi.1
  have hv := Formula.single_test h.formula (show seen a X ∩ seen b (dy (h.grid.l i) u) ⊆ {i} from
    fun _ hj => by_contra fun hn => hj.2 (mem_perp_hull.mp hY _
      ⟨h.scope.le (seen_active a hx hj.1),hn⟩))
  refine ⟨u,hu',hY,hy,?_⟩
  apply (Submodule.smul_mem_iff _ (mul_ne_zero
    (show trace (a i * X) ≠ 0 from hX) (show trace (b i * dy (h.grid.l i) u) ≠ 0 from hy))).mp
  rw [← hv,dy_product];exact dy_rows (mem_span_singleton_self _) _

theorem quiet_right : rightDirs (focus b s (h.grid.off)) = ⊤ := by
  have ht : (byCols P) ≤ byRows (rightDirs (focus b s (h.grid.off))) := by
    refine h.quiet_span.ge.trans ?_
    refine hull_le.mpr fun i hi => ?_
    obtain ⟨u,hu,hY,_,hc⟩ := h.quiet_input hi
    have hm : dy (h.grid.l i) u ∈ (focus b s (h.grid.off)) := perp_anti (hull_mono b
      (show s \ (h.grid.off) ⊆ s \ {i} from fun _ hj =>
        ⟨hj.1,fun hn => hj.2 ((Set.singleton_subset_iff.mpr hi) hn)⟩)) hY
    have hs := (dy_rows_iff (h.grid.live _ hi.1)).mp ((right_min.mp le_rfl) hm)
    exact rows_sub ((span_singleton_le_iff_mem _ _).mpr hs) hc
  exact top_unique fun u _ => (dy_rows_iff h.basis0).mp (ht (dy_cols h.basis u))

theorem quiet_width : width c (active b (focus b s (h.grid.off))) = 9 := (h.formula.cycle.computes (Set.Subset.refl _)).right_full
  (by rw [h.quiet_right,finrank_top,dimV])

theorem quiet_size : ((sᶜ) ∪ (h.grid.off)).ncard = 11 := by
  rw [Set.ncard_union_eq (s := (sᶜ)) (t := (h.grid.off)) (Set.disjoint_left.mpr fun _ hi hj => hi hj.1),h.spare,h.three_quiet]

end Frame

def atVec (d : V F₃) : M F₃ →ₗ[F₃] V F₃ :=
  ⟨⟨fun A => A *ᵥ d,fun _ _ => add_mulVec _ _ _⟩,fun α A => smul_mulVec α A d⟩

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem ker_gamma : (atVec γ).ker = (byRows (normal P)) := by
  ext A
  change A *ᵥ γ = 0 ↔ _
  constructor
  · intro hm
    refine mem_rows.mpr fun i => normal_mem.mpr ?_
    intro u hu
    rw [← h.regular] at hu
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp hu
    rw [dotProduct_smul,show A i ⬝ᵥ γ = 0 from congrFun hm i,smul_zero]
  exact fun ha => rows_killed ha
    (by rw [normal_normal];exact h.basis)

theorem a_proj (G : Set I) : width a ((sᶜ) ∪ G) = finrank F₃ ((hull a ((sᶜ) ∪ G)).map (atVec γ)) + 6 := by
  have he := dim_map (atVec γ) (hull a ((sᶜ) ∪ G))
  rw [h.ker_gamma,inf_eq_right.mpr (h.row_space.ge.trans (hull_mono _ Set.subset_union_left)),
    rows_dim,h.plane,← width] at he
  exact he.symm

theorem a_band (hg : G ⊆ h.grid.band L) :
    width a ((sᶜ) ∪ G) ≤ finrank F₃ L + 6 := by
  rw [h.a_proj]
  refine Nat.add_le_add_right (finrank_mono (Submodule.map_le_iff_le_comap.mpr ?_)) _
  rw [hull_union_eq,h.row_space,← h.ker_gamma]
  exact sup_le (fun _ hx => show _ ∈ L from (LinearMap.mem_ker.mp hx).symm ▸ zero_mem _)
    (hull_le.mpr fun _ hi => (hg hi).2)

theorem a_two (hi : i ∈ G) (hj : j ∈ G) (ha : Apart F₃ (h.grid.l i) (h.grid.l j)) :
    8 ≤ width a ((sᶜ) ∪ G) := by
  rw [h.a_proj]
  have hu : (h.grid.l i) ∈ ((hull a ((sᶜ) ∪ G)).map (atVec γ)) := ⟨a i,mem_hull a (Or.inr hi),rfl⟩
  have hv : (h.grid.l j) ∈ ((hull a ((sᶜ) ∪ G)).map (atVec γ)) := ⟨a j,mem_hull a (Or.inr hj),rfl⟩
  have := finrank_mono (pair_in hu hv)
  rw [ha.dim] at this;omega

theorem pair_quiet (hi : i ∈ (h.grid.off)) (hj : j ∈ (h.grid.off)) (hne : i ≠ j) : Apart F₃ (h.grid.l i) (h.grid.l j) := by
  refine ⟨h.grid.live _ hi.1,fun hn => ?_⟩
  let G : Set I := {i,j}
  have hg : G ⊆ (h.grid.off) := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
  have he : G ⊆ h.grid.band (h.grid.atPt i) := by
    refine Set.insert_subset ⟨hi.1,mem_span_singleton_self _⟩ (Set.singleton_subset_iff.mpr ⟨hj.1,hn⟩)
  have hd := h.quiet_dim hg
  have hu : G.ncard = 2 := Set.ncard_pair hne
  have ht := h.grid.pt_dim hi.1
  obtain ⟨hx,hp⟩ := h.strong.pencil10 h.formula.cycle ht (h.band_scope he) (hd.ge.trans' hu.ge) rfl
  have ha : active b (focus b s G) ⊆ (sᶜ) ∪ G := focus_scope _ _ _
  have hv := (Set.ncard_mono ha).trans (Set.ncard_union_le _ _)
  have := h.spare
  have hh := (hp (by omega)).1
  have hs : active b (focus b s G) = (sᶜ) ∪ G :=
    Set.eq_of_subset_of_ncard_le ha ((Set.ncard_union_le _ _).trans (by omega))
  rw [hs,h.a_proj] at hh
  have hi' : (h.grid.l i) ∈ ((hull a ((sᶜ) ∪ G)).map (atVec γ)) := ⟨a i,mem_hull a (Or.inr (Set.mem_insert _ _)),rfl⟩
  have hl := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hi')
  rw [finrank_span_singleton (h.grid.live _ hi.1)] at hl;omega

theorem quiet_triple : finrank F₃ (focus b s (h.grid.off)) = 3 :=
  (h.quiet_dim (Set.Subset.refl _)).trans h.three_quiet

theorem collinear_scope (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) : (active b (focus b s (h.grid.off))) = ((sᶜ) ∪ (h.grid.off)) := by
  have ha : (active b (focus b s (h.grid.off))) ⊆ ((sᶜ) ∪ (h.grid.off)) := focus_scope _ _ _
  have := h.strong.triple11 h.formula.cycle hl (h.band_scope hg) h.quiet_triple.ge (Set.Subset.refl _)
  exact Set.eq_of_subset_of_ncard_le ha (h.quiet_size.le.trans this)

theorem true_dir (hi : i ∈ (h.grid.off)) : (h.grid.atPt i) ≤ leftDirs (focus b s (h.grid.off)) := by
  obtain ⟨Y,hY,hy,hc,_⟩ := h.quiet_lift hi
  have hy0 : Y ≠ 0 := by
    intro he;exact hy (by rw [he,mul_zero,trace_zero])
  obtain ⟨u,hu,he⟩ := cols_repr hc hy0
  have hh := (left_min.mp (le_refl (leftDirs (focus b s (h.grid.off))))) hY
  rw [he] at hh
  exact (span_singleton_le_iff_mem _ _).mpr ((dy_cols_iff hu).mp hh)

theorem collinear_tight (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) :
    width c (active b (focus b s (h.grid.off))) + readWidth a (perp (byCols L)) (active b (focus b s (h.grid.off))) = (active b (focus b s (h.grid.off))).ncard := by
  obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (s := (h.grid.off))).mp (by rw [h.three_quiet];decide)
  have he := h.pair_quiet hi hj hij
  have ht := Submodule.eq_of_le_of_finrank_eq (sup_le ((h.grid.band_pt hi.1).mpr (hg hi))
    ((h.grid.band_pt hj.1).mpr (hg hj))) (he.dim.trans hl.symm)
  have hw : byCols L ≤ hull a (active b (focus b s (h.grid.off))) :=
    (cols_sub (ht.ge.trans (sup_le (h.true_dir hi) (h.true_dir hj)))).trans
      (h.formula.cycle.computes (Set.Subset.refl _)).left_dirs
  have hv : readWidth a (perp (byCols L)) (active b (focus b s (h.grid.off))) + 3 * finrank F₃ L = width a (active b (focus b s (h.grid.off))) :=
    exteriorTests_dim hw
  rw [h.collinear_scope hl hg] at hv
  rw [h.quiet_width,h.collinear_scope hl hg,h.quiet_size]
  have := h.a_band hg
  have := h.a_two hi hj he;omega

theorem cut_price (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) (hi : i ∈ (active b (focus b s (h.grid.off)))) :
    width c (cell b (focus b s (h.grid.off)) i) + 3 * finrank F₃ (rightDirs (cut b (focus b s (h.grid.off)) i)) ≤ 9 := by
  have hh := (Diag.tight h.formula.cycle rfl (h.band_scope hg) (h.collinear_tight hl hg) hi).1
  have ha : active b (cut b (focus b s (h.grid.off)) i) ⊆ (active b (focus b s (h.grid.off))) \ (cell b (focus b s (h.grid.off)) i) :=
    fun i hi => ⟨active_mono _ cut_le hi,fun he => he.2 hi⟩
  have := (h.formula.cycle.computes ha).right_dim
  rw [h.quiet_width] at hh;omega

theorem quiet_cut (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) (hi : i ∈ (active b (focus b s (h.grid.off))))
    (hY : Y ∈ (focus b s (h.grid.off))) (hy : i ∈ seen b Y) :
    Y ∉ byRows (rightDirs (cut b (focus b s (h.grid.off)) i)) := by
  intro hn
  have hm := dim_cut b (focus b s (h.grid.off)) hi
  have ht : (cut b (focus b s (h.grid.off)) i) ⊔ F₃ ∙ Y = (focus b s (h.grid.off)) := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le cut_le ((span_singleton_le_iff_mem _ _).mpr hY)) ?_
    have := Submodule.finrank_lt_finrank_of_lt (show (cut b (focus b s (h.grid.off)) i) < (cut b (focus b s (h.grid.off)) i) ⊔ F₃ ∙ Y from
      ⟨le_sup_left,fun he => hy (he (mem_sup_right (mem_span_singleton_self Y))).2⟩)
    unfold cut at *;omega
  have he : rightDirs (focus b s (h.grid.off)) ≤ rightDirs (cut b (focus b s (h.grid.off)) i) :=
    right_min.mpr (ht.ge.trans (sup_le (right_min.mp le_rfl) ((span_singleton_le_iff_mem _ _).mpr hn)))
  have hh := finrank_mono he
  rw [h.quiet_right,finrank_top,dimV] at hh
  have hx := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (in_cell hi)))
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.count i),← width] at hx
  have := h.cut_price hl hg hi;omega

theorem no_double (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) (hi : i ∈ (h.grid.off)) (hj : j ∈ (h.grid.off)) (hne : i ≠ j)
    (hY : Y ∈ (focus b s (h.grid.off))) (hy : Y ∈ byCols (h.grid.atPt i)) (hZ : Z ∈ (focus b s (h.grid.off))) (hz : Z ∈ byCols (h.grid.atPt j))
    (h₁ : l ∈ seen b Y) (h₂ : l ∈ seen b Z) : False := by
  obtain ⟨u,_,hu⟩ := cols_repr hy (fun he => h₁ (by rw [he,mul_zero,trace_zero]))
  obtain ⟨v,_,hv⟩ := cols_repr hz (fun he => h₂ (by rw [he,mul_zero,trace_zero]))
  let α := trace (b l * Y) / trace (b l * Z)
  have hc : Y - α • Z ∈ (cut b (focus b s (h.grid.off)) l) :=
    ⟨sub_mem hY ((focus b s (h.grid.off)).smul_mem _ hZ),by
      change trace (b l * (Y - α • Z)) = 0
      rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero]
      exact (div_mul_cancel₀ _ (show trace (b l * Z) ≠ 0 from h₂)).symm⟩
  obtain ⟨w,hw,hw'⟩ := (h.pair_quiet hi hj hne).dual_first
  have hh := rows_get ((right_min.mp (le_refl (rightDirs (cut b (focus b s (h.grid.off)) l)))) hc) w
  rw [vecMul_sub,vecMul_smul,hu,hv,dy,dy,vecMul_vecMulVec,vecMul_vecMulVec,
    dotProduct_comm w,dotProduct_comm w,hw,hw',one_smul,zero_smul,smul_zero,sub_zero] at hh
  exact h.quiet_cut hl hg (seen_active b hY h₁) hY h₁ (hu.symm ▸ dy_rows hh _)

end Frame

structure SeedAt (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (i : I) (X : M F₃) : Prop extends Frame a b c s P γ where
  quiet : i ∈ toFrame.grid.off
  input : X ∈ focus b s toFrame.grid.off
  hit : i ∈ seen b X
  col : X ∈ byCols (toFrame.grid.atPt i)
  isolated : s ∩ seen b X ⊆ {i}

theorem Frame.seed (h : (Frame a b c s P γ)) (hi : i ∈ (h.grid.off)) : ∃ X, (SeedAt a b c s P γ i X) := by
  obtain ⟨X,hx,he,hc,hs⟩ := h.quiet_lift hi
  exact ⟨X,h,hi,hx,he,hc,hs⟩

namespace SeedAt

variable (h : (SeedAt a b c s P γ i X))
include h

theorem nonzero : X ≠ 0 := fun he => h.hit (by rw [he,mul_zero,trace_zero])
theorem rank : X.rank = 1 := pure_cols (h.grid.pt_dim h.quiet.1) le_rfl _ h.col h.nonzero

theorem away (k' : (SeedAt a b c s P γ j Y)) (he : i ≠ j) : Y ∈ (cut b (focus b s (h.grid.off)) i) :=
  ⟨k'.input,not_ne_iff.mp (fun hn => he (k'.isolated ⟨h.quiet.1,hn⟩))⟩

theorem indep (k' : (SeedAt a b c s P γ j Y)) (he : i ≠ j) : Apart F₃ X Y :=
  ⟨h.nonzero,fun hn => k'.hit (show trace (b j * Y) = 0 from
    ((span_singleton_le_iff_mem _ _).mpr (k'.away h he.symm) hn).2)⟩

theorem cut_dim : finrank F₃ (cut b (focus b s (h.grid.off)) i) = 2 := by
  have := dim_cut b _ (seen_active b h.input h.hit)
  rw [h.quiet_triple] at this;unfold cut;omega

theorem sup_cut : (cut b (focus b s (h.grid.off)) i) ⊔ F₃ ∙ X = (focus b s (h.grid.off)) := by
  refine Submodule.eq_of_le_of_finrank_le
    (sup_le cut_le ((span_singleton_le_iff_mem _ _).mpr h.input)) ?_
  have := Submodule.finrank_lt_finrank_of_lt (show (cut b (focus b s (h.grid.off)) i) < (cut b (focus b s (h.grid.off)) i) ⊔ F₃ ∙ X from
    ⟨le_sup_left,fun he => h.hit (he (mem_sup_right (mem_span_singleton_self X))).2⟩)
  rw [h.cut_dim] at this;rw [h.quiet_triple];omega

theorem cut_right : 2 ≤ finrank F₃ (rightDirs (cut b (focus b s (h.grid.off)) i)) := by
  have hu : rightDirs (focus b s (h.grid.off)) ≤ rightDirs (cut b (focus b s (h.grid.off)) i) ⊔ rPart X := by
    refine right_min.mpr (h.sup_cut.ge.trans (sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr ?_)))
    · exact (right_min.mp le_rfl).trans (rows_sub le_sup_left)
    exact rows_sub le_sup_right (rPart_le.mp le_rfl)
  have he := finrank_mono hu
  rw [h.quiet_right,finrank_top,dimV] at he
  have ht := dim_join (rightDirs (cut b (focus b s (h.grid.off)) i)) (rPart X)
  rw [rPart_dim,h.rank] at ht;omega

theorem passive_cell (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L))
    (k' : (SeedAt a b c s P γ j Y)) (l' : (SeedAt a b c s P γ k Z)) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    seen b X ⊆ (cell b (focus b s (h.grid.off)) i) := by
  intro l hx
  refine ⟨seen_active b h.input hx,fun hn => ?_⟩
  rw [← (k'.indep l' h3).seen_union h.cut_dim (h.away k' h1) (h.away l' h2)] at hn
  exact hn.elim (h.no_double hl hg h.quiet k'.quiet h1 h.input h.col k'.input k'.col hx)
    (h.no_double hl hg h.quiet l'.quiet h2 h.input h.col l'.input l'.col hx)

theorem passive_atom (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L))
    (k' : (SeedAt a b c s P γ j Y)) (l' : (SeedAt a b c s P γ k Z)) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    (seen b X).ncard ≤ 3 := by
  have := h.cut_price hl hg (seen_active b h.input h.hit)
  have := h.cut_right
  have he := width_mono c (h.passive_cell hl hg k' l' h1 h2 h3)
  have hv := (h.formula.cycle.gives (Set.Subset.refl (seen b X))).right_space
  exact Residual.row_cap h.formula.cycle.cycle h.count
    ((rPart_dim _).trans h.rank)
    (Submodule.eq_of_le_of_finrank_le hv (by
      rw [rows_dim,rPart_dim,h.rank];change width c _ ≤ 3 * 1;omega)).ge

theorem no_band (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L))
    (k' : (SeedAt a b c s P γ j Y)) (l' : (SeedAt a b c s P γ k Z)) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : False := by
  have ht : ((sᶜ) ∪ (h.grid.off)) ⊆ (seen b Y ∪ seen b Z) ∪ seen b X := by
    refine (h.collinear_scope hl hg).ge.trans ?_
    conv => lhs;rw [← h.sup_cut]
    refine (active_join b _ _).trans ?_
    rw [(k'.indep l' h3).seen_union h.cut_dim (h.away k' h1) (h.away l' h2),active_line]
  have := h.passive_atom hl hg k' l' h1 h2 h3
  have := k'.passive_atom hl hg h l' h1.symm h3 h2
  have := l'.passive_atom hl hg h k' h2.symm h3.symm h1
  have := (Set.ncard_mono ht).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (seen b Y) (seen b Z)
  have := h.quiet_size;omega

end SeedAt

theorem Frame.quiet_independent (h : (Frame a b c s P γ)) (hl : (finrank F₃ L = 2)) (hg : ((h.grid.off) ⊆ h.grid.band L)) : False := by
  obtain ⟨i,j,k,h1,h2,h3,he⟩ := Set.ncard_eq_three.mp h.three_quiet
  obtain ⟨X,hx⟩ := h.seed (show i ∈ (h.grid.off) by rw [he];simp)
  obtain ⟨Y,hy⟩ := h.seed (show j ∈ (h.grid.off) by rw [he];simp)
  obtain ⟨Z,hz⟩ := h.seed (show k ∈ (h.grid.off) by rw [he];simp)
  exact hx.no_band hl hg hy hz h1 h2 h3

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem quiet_disjoint (hQ : Q ∈ (h.grid.points)) : Disjoint (h.grid.g Q) (h.grid.off) := by
  exact Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.grid.marks_g hQ hi)

theorem low_marks (hG : Disjoint G (h.grid.off)) (he : h.grid.b G ≤ 1) : G.ncard ≤ 2 := by
  have hh := h.grid.badd G (h.grid.off)
  rw [h.grid.b_off] at hh
  have hm := h.mark_cap (G := G ∪ (h.grid.off)) (by omega)
  rw [Set.ncard_union_eq hG, h.three_quiet] at hm;omega

theorem heavy (hQ : Q ∈ (h.grid.points)) (hm : 3 ≤ h.grid.m Q) :
    h.grid.a Q = 2 ∧ h.grid.p Q = 1 := by
  have ha : 1 < h.grid.a Q :=
    lt_of_not_ge fun hn => Nat.not_le.mpr hm (h.low_marks (h.quiet_disjoint hQ) hn)
  have he := h.grid.point_project (h.grid.point_dim hQ) (Set.Subset.refl _) (h.grid.g_in Q)
  change h.grid.a Q + h.grid.b (h.grid.s \ (h.grid.g Q)) ≤ h.grid.k at he
  have := h.sub_bound hQ
  have := h.four
  have := h.five
  have := h.grid.p_eq Q
  omega

theorem eleven : total (h.grid.points) h.grid.m = 11 := by
  have ht := h.grid.population
  rw [h.three_quiet] at ht
  change _ + 3 = s.ncard at ht
  have := h.size;omega

theorem at_most_four : (h.grid.points).ncard ≤ 4 := by
  obtain ⟨L,hl,ha,_⟩ := h.line_result
  exact (Set.ncard_mono (show (h.grid.points) ⊆ lanes L from
    fun Q hQ => ⟨h.grid.point_dim hQ,ha Q hQ⟩)).trans (FyArray.four hl).le

theorem has_four : ∃ Q ∈ (h.grid.points), h.grid.m Q = 4 := by
  by_contra! hn
  let ρ := {Q ∈ (h.grid.points) | h.grid.m Q = 3}
  have ht : ρ ⊆ (h.grid.points) := fun _ hQ => hQ.1
  have hm : ρ.ncard ≤ 2 := price_port (a := a) (b := b) (c := c) (s := s) (P := P)
    (γ := γ) fun Q hQ => ⟨h,hQ.1,hQ.2,(h.heavy hQ.1 hQ.2.ge).2⟩
  have he := h.eleven
  rw [← Set.union_sdiff_cancel ht,concat Set.disjoint_sdiff_right] at he
  have ha := each_le (ρ := ρ) (f := h.grid.m) (n := 3) fun _ hQ => hQ.2.le
  have hb : total ((h.grid.points) \ ρ) h.grid.m ≤ ((h.grid.points) \ ρ).ncard * 2 := by
    apply each_le
    intro Q hQ
    have := hn _ hQ.1
    have := h.sub_bound hQ.1
    have : h.grid.m Q ≠ 3 := fun hh => hQ.2 ⟨hQ.1,hh⟩
    omega
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.at_most_four
  omega

theorem meets_quiet (hl : (finrank F₃ L = 2)) (hQ : Q ∈ (h.grid.points)) (hm : h.grid.m Q = 4) (hle : Q ≤ L) :
    ((h.grid.off) ∩ (h.grid.band L)).ncard ≤ 1 := by
  by_contra! h₂
  have hh : ((h.grid.off) ∩ (h.grid.band L)).ncard < 3 := by
    refine lt_of_lt_of_eq ?_ h.three_quiet
    refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun hn => h.quiet_independent hl ?_⟩
    exact hn.trans Set.inter_subset_right
  obtain ⟨R,hr,ha,ho,hq⟩ := h.line_result
  have hn : R ≠ L := by
    rintro rfl
    have hz : (h.grid.off) ∩ h.grid.band R = ∅ := by rw [ho];exact Set.eq_empty_of_forall_notMem fun _ hi => hi.1.2 hi.2
    rw [hz,Set.ncard_empty] at h₂;omega
  have he : (h.grid.band L) = (h.grid.g Q) ∪ ((h.grid.off) ∩ (h.grid.band L)) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (h.grid.in_band hle) Set.inter_subset_right)
    intro i hi
    by_cases hw : i ∈ (h.grid.off)
    · exact Or.inr ⟨hw,hi⟩
    have hp : (h.grid.atPt i) ∈ (h.grid.points) := by_contra fun hp => hw ⟨hi.1,fun hh => hp hh.2⟩
    have hs : ∀ X ∈ (h.grid.points), X ≤ L → X = R ⊓ L := by
      intro X hx hx'
      have hxl : X ∈ lanes R ∩ lanes L :=
        ⟨⟨h.grid.point_dim hx,ha X hx⟩,h.grid.point_dim hx,hx'⟩
      rwa [lanes_inter hr hl hn, Set.mem_singleton_iff] at hxl
    exact Or.inl ⟨hi.1,(hs _ hp ((h.grid.band_pt hi.1).mpr hi)).trans (hs _ hQ hle).symm⟩
  obtain ⟨x,hx,hx'⟩ := h.band_eq hl
  apply no_eight h.strong h.count h.formula (dy_rank h.basis0 hx)
  unfold wt
  rw [← hx', Set.ncard_sdiff (show (h.grid.band L) ⊆ s from h.grid.band_in L), h.size,he,
    Set.ncard_union_eq ((h.quiet_disjoint hQ).mono_right Set.inter_subset_left),← FyArray.m,hm]
  omega

theorem no_secant (hQ : Q ∈ (h.grid.points)) (hm : h.grid.m Q = 4) (hi : i ∈ (h.grid.off))
    (hj : j ∈ (h.grid.off)) (hne : i ≠ j) : ¬ Q ≤ (h.grid.atPt i) ⊔ (h.grid.atPt j) := by
  intro hn
  have hb : finrank F₃ (↑((h.grid.atPt i) ⊔ (h.grid.atPt j))) = 2 := (h.pair_quiet hi hj hne).dim
  have := Set.ncard_le_one (Set.toFinite _) |>.mp (h.meets_quiet hb hQ hm hn)
  exact hne (this i ⟨hi,(h.grid.band_pt hi.1).mp le_sup_left⟩
    j ⟨hj,(h.grid.band_pt hj.1).mp le_sup_right⟩)

end Frame

omit [Fintype I] in
theorem line_cross (hx : x ≠ 0) (hp : p ≠ 0) : finrank F₃ ((byCols (F₃ ∙ x)) ⊓ (byRows (F₃ ∙ p)) : Family F₃) = 1 := by
  have he : ((byCols (F₃ ∙ x)) ⊓ (byRows (F₃ ∙ p)) : Family F₃) = F₃ ∙ (dy x p) := by
    refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr
      ⟨dy_cols (mem_span_singleton_self _) _,dy_rows (mem_span_singleton_self _) _⟩)
    intro A hA
    by_cases hz : A = 0
    · exact hz.symm ▸ zero_mem _
    obtain ⟨u,_,rfl⟩ := cols_repr hA.1 hz
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp ((dy_rows_iff hx).mp hA.2)
    rw [dy,dy,vecMulVec_smul];exact smul_mem _ _ (mem_span_singleton_self _)
  rw [he,finrank_span_singleton (dy_ne hx hp)]

omit [Fintype I] in
theorem cross_price (hx : x ≠ 0) (hp : p ≠ 0) (hs : (byCols (F₃ ∙ x)) ≤ S) (ht : (byRows (F₃ ∙ p)) ≤ S) :
    5 ≤ finrank F₃ S := by
  have he := finrank_sup_add_finrank_inf_eq (byCols (F₃ ∙ x)) (byRows (F₃ ∙ p))
  rw [line_cross hx hp,cols_dim,rows_dim,finrank_span_singleton hx,finrank_span_singleton hp] at he
  exact le_trans (by omega) (finrank_mono (sup_le hs ht))

namespace Frame

variable (h : (Frame a b c s P γ))
include h

theorem quiet_rows : ∃ p ≠ 0, hull b (h.grid.off) = (byRows (F₃ ∙ p)) := by
  obtain ⟨p,hp,he⟩ := h.base_atom
  have hs := (h.formula.gives he.ge).right_space
  rw [rPart_dy h.basis0] at hs
  refine ⟨p,hp,(Submodule.eq_of_le_of_finrank_le hs ?_).symm⟩
  rw [rows_dim,finrank_span_singleton hp,← width]
  exact (width_le _ _).trans h.three_quiet.le

theorem touches (hs : seen c Z ∩ s ⊆ G) :
    byCols (F₃ ∙ (Z *ᵥ γ)) ≤ hull b G := by
  intro A hA
  by_cases hn : A = 0
  · rw [hn];exact zero_mem _
  obtain ⟨u,_,rfl⟩ := cols_repr hA hn
  have hh : seen a (dy γ u) ⊆ s := (seen_active a (dy_cols h.basis u)).trans h.scope.le
  have ht := hull_mono _ hs (h.formula.cycle.cycle.inter_product (Set.Subset.refl (seen c Z)) hh)
  rwa [dy,mul_vecMulVec] at ht

theorem quiet_miss (hs : seen c Z ∩ s ⊆ G) (hg : (h.grid.off) ⊆ G) (hn : G.ncard ≤ 4) :
    Disjoint (seen c Z) (h.grid.off) := by
  have hz : Z *ᵥ γ = 0 := by
    by_contra he
    obtain ⟨p,hp,he'⟩ := h.quiet_rows
    have := cross_price he hp (h.touches hs) (he'.ge.trans (hull_mono b hg))
    exact Nat.not_succ_le_self 4 (this.trans ((width_le _ _).trans hn))
  apply Set.disjoint_left.mpr
  intro i hi hj
  apply hi
  rw [trace_mul_comm]
  have hc := h.quiet_label hj
  rw [← h.regular] at hc
  by_cases hc0 : c i = 0
  · rw [hc0,mul_zero,trace_zero]
  obtain ⟨u,_,he⟩ := cols_repr hc hc0
  rw [he,dy,mul_vecMulVec,hz,zero_vecMulVec,trace_zero]

theorem reflection_group (k' : (Frame (flipList b) (flipList a) (flipList c) s R d)) : ∃ Q ∈ (h.grid.points), (k'.grid.off) ⊆ (h.grid.g Q) := by
  obtain ⟨p,hp,he⟩ := k'.quiet_rows
  rw [turn_hull] at he
  have ha := congrArg turn he
  rw [turn_twice,turn_rows] at ha
  have hg : (k'.grid.off) ⊆ h.grid.g (F₃ ∙ p) := by
    rw [h.grid.g_band (finrank_span_singleton hp)]
    intro i hi
    refine ⟨hi.1,?_⟩
    change a i *ᵥ γ ∈ (F₃ ∙ p)
    have hu := ha.le (mem_hull a hi)
    by_cases hz : a i = 0
    · rw [hz,zero_mulVec];exact zero_mem _
    obtain ⟨u,_,hx⟩ := cols_repr hu hz
    rw [hx,dy,vecMulVec_mulVec,op_smul_eq_smul]
    exact smul_mem _ _ (mem_span_singleton_self _)
  refine ⟨_,?_,hg⟩
  by_contra hn
  have hh : (k'.grid.off) ⊆ (h.grid.off) := by
    intro i hi
    refine ⟨hi.1,fun hh => hn ?_⟩
    exact (hg hi).2 ▸ (show (h.grid.atPt i) ∈ (h.grid.points) from hh.2)
  have hc := k'.quiet_span
  rw [turn_hull] at hc
  have hc' := congrArg turn hc
  rw [turn_twice,turn_cols] at hc'
  have hu : byRows R ≤ (byCols P) := hc'.ge.trans ((hull_mono c hh).trans h.quiet_span.le)
  rw [← k'.regular,← h.regular] at hu
  have hv := line_cross h.basis0 k'.basis0
  rw [inf_eq_right.mpr hu,rows_dim,finrank_span_singleton k'.basis0] at hv
  omega

theorem no_reflection (k' : (Frame (flipList b) (flipList a) (flipList c) s R d)) : False := by
  obtain ⟨Q,hQ,hg⟩ := h.reflection_group k'
  have h₃ : 3 ≤ h.grid.m Q := k'.three_quiet.ge.trans (Set.ncard_mono hg)
  have h₄ : (h.grid.g Q).ncard ≤ 4 := (h.sub_bound hQ).1
  have ha : active c (perp (byCols P) ⊓ perp (hull c (s \ (h.grid.g Q))) : Family F₃) ⊆ (sᶜ) ∪ ((h.grid.g Q) \ (k'.grid.off)) := by
    rintro i ⟨Z,hz,hi⟩
    have hs : seen c Z ∩ s ⊆ (h.grid.g Q) := fun j hj => by_contra fun hn =>
      hj.1 (mem_perp_hull.mp hz.2 j ⟨hj.2,hn⟩)
    have hm := k'.quiet_miss (Z := Zᵀ) (by rw [seen_transpose];exact hs) hg h₄
    rw [seen_transpose] at hm
    by_cases hu : i ∈ s
    · exact .inr ⟨hs ⟨hi,hu⟩,fun hh => Set.disjoint_left.mp hm hi hh⟩
    exact .inl hu
  have hq := h.grid.p_eq Q
  rw [(h.heavy hQ h₃).2,h.four] at hq
  change 1 + h.grid.b (s \ (h.grid.g Q)) = 4 at hq
  have hd : 3 ≤ finrank F₃ (turn (perp (byCols P) ⊓ perp (hull c (s \ (h.grid.g Q))) : Family F₃)) := by
    have hh := read_sum c (perp (byCols P)) (s \ (h.grid.g Q))
    have hw := perp_dim (byCols P)
    rw [cols_dim,h.line] at hw
    rw [h.Wrank] at hq
    unfold vRank at hq
    rw [turn_dim];omega
  have hl : (perp (byCols P) ⊓ perp (hull c (s \ (h.grid.g Q))) : Family F₃) ≤ (byRows (normal P)) := by rw [← perp_cols];exact inf_le_left
  have ht := h.strong.triple11 h.formula.cycle.cycle.flip h.plane (flip_subset hl)
    hd (by rw [flip_active];exact ha : active (flipList c) (turn (perp (byCols P) ⊓ perp (hull c (s \ (h.grid.g Q))) : Family F₃)) ⊆ (sᶜ) ∪ ((h.grid.g Q) \ (k'.grid.off)))
  have := Set.ncard_union_le (sᶜ) ((h.grid.g Q) \ (k'.grid.off))
  have := Set.ncard_sdiff_add_ncard_of_subset hg
  have := h.spare;have := k'.three_quiet;omega

theorem long_width : 7 ≤ width b (sᶜ) := by
  obtain ⟨x,y,p,q,H⟩ := h.axes
  by_contra! hh
  have he : (hull b (sᶜ)) ≤ (byCols ((F₃ ∙ x) ⊔ (F₃ ∙ y) : Lines F₃)) :=
    (Submodule.eq_of_le_of_finrank_le H.true_space
      (by rw [cols_dim,H.long.dim,← width];omega)).ge
  have hu := flip_subset he
  rw [← turn_hull,turn_cols] at hu
  obtain ⟨d,k'⟩ := framed h.strong h.count h.formula.cycle.flip H.long.dim hu h.spare
  rw [compl_compl] at k'
  exact h.no_reflection k'

theorem axis_atom : ∃ x y p q, (Axes a b c s P γ x y p q) ∧ (wt c (dy x p) = 3) := by
  obtain ⟨x,y,p,q,H⟩ := h.axes
  rcases H.weight_atom h.long_width with hh | hh
  · exact ⟨_,_,_,_,H,hh⟩
  exact ⟨_,_,_,_,H.flip,hh⟩

end Frame

/-- Three inputs giving prescribed images on a two-dimensional quotient.
The test matrices for the first slot vanish on Q. Outputs in byCols P
are ignored. -/
structure Recovery (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) where
  formula : Formula a b c
  line : finrank F₃ P = 1
  axis : finrank F₃ Q = 1
  fixed : (rectangle P (normal Q)) ≤ perp (hull a s)
  E : Set I
  three : E.ncard = 3
  v : I → V F₃
  u : I → V F₃
  test : I → M F₃
  independent : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Q ⊔ (F₃ ∙ v i ⊔ F₃ ∙ v j) = ⊤
  separate : ∀ i ∈ E, ∃ d : V F₃, u i ⬝ᵥ d = 1 ∧ ∀ j ∈ E, i ≠ j → u j ⬝ᵥ d = 0
  response : ∀ i ∈ E, ∀ X ∈ (byRows (normal Q)), X * test i = dy (X *ᵥ v i) (u i)
  outside : ∀ i ∈ E, ∀ j ∈ seen b (test i) \ s, c j ∈ (byCols P)

omit [Fintype I] in
theorem rows_ker : X ∈ (byRows (normal Q)) ↔ Q ≤ X.mulVecLin.ker := by
  constructor
  · intro hx u hu
    exact funext fun i => normal_mem.mp (mem_rows.mp hx i) _ hu
  intro he
  exact mem_rows.mpr fun i => normal_mem.mpr fun u hu => congrFun
    (show X *ᵥ u = 0 from he hu) i

omit [Fintype I] in
theorem cols_image : X ∈ byCols U ↔ X.mulVecLin.range ≤ U := by
  constructor
  · intro hx
    rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply,mulVec_eq_sum]
    exact sum_mem fun i _ => by rw [op_smul_eq_smul];exact smul_mem _ _ (mem_cols.mp hx i)
  intro he
  apply mem_cols.mpr
  intro i
  exact he ⟨Pi.single i 1,by rw [mulVecLin_apply,mulVec_single_one];rfl⟩

namespace Recovery

variable (h : (Recovery a b c s P Q))
include h

abbrev image (S : Family F₃) (i : I) := S.map (atVec (h.v i))
abbrev zero (S : Family F₃) (i : I) := S ⊓ (atVec (h.v i)).ker
abbrev group (S : Family F₃) (i : I) := rectangle (h.image S i) (F₃ ∙ h.u i)

theorem another (i : I) : ∃ j ∈ (h.E), i ≠ j := by
  by_contra! hh
  have := Set.ncard_mono (show (h.E) ⊆ {i} from fun _ hi => (hh _ hi).symm)
  rw [h.three,Set.ncard_singleton] at this;omega

theorem beyond (hi : i ∈ (h.E)) : h.v i ∉ Q := by
  obtain ⟨j,hj,hne⟩ := h.another i
  intro hv
  have he := h.independent i hi j hj hne
  rw [← sup_assoc,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hv)] at he
  have := dim_join Q (F₃ ∙ (h.v j))
  rw [he,finrank_top,dimV,h.axis] at this
  by_cases hz : h.v j = 0
  · rw [hz,span_singleton_eq_bot.mpr rfl,finrank_bot] at this;omega
  rw [finrank_span_singleton hz] at this;omega

theorem dual_exists (hi : i ∈ (h.E)) : ∃ w ∈ normal Q, w ⬝ᵥ h.v i = 1 := by
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ normal Q, w ⬝ᵥ h.v i ≠ 0 := by
    by_contra! hn
    have hu : h.v i ∈ normal (normal Q) := normal_mem.mpr fun w hw =>
      (dotProduct_comm _ _).trans (hn w hw)
    rw [normal_normal] at hu;exact h.beyond hi hu
  exact ⟨_,smul_mem _ (w ⬝ᵥ h.v i)⁻¹ hw,by rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hn]⟩

theorem image_has (hi : i ∈ (h.E)) (hs : (rectangle P (normal Q)) ≤ S) : P ≤ (h.image S i) := by
  obtain ⟨w,hw,he⟩ := h.dual_exists hi
  intro v hv
  refine ⟨dy v w,hs (dy_rect hv hw),?_⟩
  change dy v w *ᵥ h.v i = v
  rw [dy,vecMulVec_mulVec,op_smul_eq_smul,he,one_smul]

theorem detect (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hne : i ≠ j)
    (hx : X ∈ (byRows (normal Q))) (hy : X *ᵥ h.v i ∈ U) (hz : X *ᵥ h.v j ∈ U) : X ∈ byCols U := by
  rw [cols_image]
  have hu : ⊤ ≤ U.comap X.mulVecLin := by
    rw [← h.independent _ hi _ hj hne]
    refine sup_le ?_ (sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
      ((span_singleton_le_iff_mem _ _).mpr hz))
    intro w hw
    exact mem_comap.mpr ((show X.mulVecLin w = 0 from rows_ker.mp hx hw).symm ▸ zero_mem _)
  exact LinearMap.range_le_iff_comap.mpr (top_unique hu)

theorem shadow_dim (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hne : i ≠ j) (hs : S ≤ (byRows (normal Q))) :
    finrank F₃ (h.image S i) + finrank F₃ ((h.zero S i).map (atVec (h.v j))) = finrank F₃ S := by
  have he : (h.zero S i) ⊓ (atVec (h.v j)).ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro X hx
    have hu := h.detect (U := ⊥) hi hj hne (hs hx.1.1) hx.1.2 hx.2
    exact Matrix.ext_of_mulVec_single fun l => by rw [zero_mulVec];exact
      (cols_image.mp hu ⟨_,rfl⟩ : X.mulVecLin (Pi.single l 1) = 0)
  have ht := dim_map (atVec (h.v j)) (h.zero S i)
  rw [he,finrank_bot,add_zero] at ht
  rw [ht]
  exact dim_map (atVec (h.v i)) S

theorem pair_dim (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hne : i ≠ j) (hs : S ≤ (byRows (normal Q))) :
    finrank F₃ S ≤ finrank F₃ (h.image S i) + finrank F₃ (h.image S j) := by
  rw [← h.shadow_dim hi hj hne hs]
  exact Nat.add_le_add_left (finrank_mono (Submodule.map_mono inf_le_left)) _

theorem eq_image_le (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E))
    (hj' : i ≠ j) (hk' : i ≠ k) (hs : S ≤ (byRows (normal Q)))
    (he : finrank F₃ (h.image S i) + finrank F₃ (h.image S j) = finrank F₃ S) : (h.image S j) ≤ (h.image S k) := by
  have hm : (h.zero S i).map (atVec (h.v j)) = (h.image S j) := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono inf_le_left) (by have := h.shadow_dim hi hj hj' hs;omega)
  rw [← hm]
  rintro _ ⟨X,hx,rfl⟩
  have hv : X *ᵥ h.v k ∈ (h.image S k) := ⟨X,hx.1,rfl⟩
  have hu := h.detect hi hk hk' (hs hx.1) (by
    rw [show X *ᵥ h.v i = 0 from hx.2];exact zero_mem _) hv
  exact cols_image.mp hu ⟨h.v j,rfl⟩

theorem equal_images (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E))
    (hj' : i ≠ j) (hk' : i ≠ k) (hjk : j ≠ k) (hs : S ≤ (byRows (normal Q)))
    (hd : finrank F₃ S = 4) (he : finrank F₃ (h.image S i) + finrank F₃ (h.image S j) + finrank F₃ (h.image S k) ≤ 6) :
    finrank F₃ (h.image S i) = 2 ∧ (h.image S i) = (h.image S j) ∧ (h.image S i) = (h.image S k) := by
  have := h.pair_dim hi hj hj' hs
  have := h.pair_dim hi hk hk' hs
  have := h.pair_dim hj hk hjk hs
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_eq
    (h.eq_image_le hk hi hj hk'.symm hjk.symm hs (by omega)) (by omega),
    Submodule.eq_of_le_of_finrank_eq
      (h.eq_image_le hj hi hk hj'.symm hjk hs (by omega)) (by omega)⟩

end Recovery

omit [Fintype I] in
theorem col_read (hX : X ∈ (byRows (F₃ ∙ p))) (hd : p ⬝ᵥ d = 0) : X *ᵥ d = 0 := by
  by_cases hx : X = 0
  · rw [hx,zero_mulVec]
  obtain ⟨y,_,rfl⟩ := rows_repr hX hx
  rw [dy,vecMulVec_mulVec,op_smul_eq_smul,hd,zero_smul]

omit [Fintype I] in
theorem col_keep (hX : X ∈ (byRows (F₃ ∙ p))) (hd : p ⬝ᵥ d = 1) (hx : X *ᵥ d = 0) : X = 0 := by
  by_contra hn
  obtain ⟨y,hy,rfl⟩ := rows_repr hX hn
  rw [dy,vecMulVec_mulVec,op_smul_eq_smul,hd,one_smul] at hx
  exact hy hx

namespace Recovery

variable (h : (Recovery a b c s P Q))
include h

theorem u_live (hi : i ∈ (h.E)) : h.u i ≠ 0 := by
  obtain ⟨d,hd,_⟩ := h.separate i hi
  intro he;rw [he,zero_dotProduct] at hd;exact zero_ne_one hd

theorem group_dim (hi : i ∈ (h.E)) (S : Family F₃) :
    finrank F₃ (h.group S i) = finrank F₃ (h.image S i) := rect_line _ (finrank_span_singleton (h.u_live hi))

theorem direct (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E)) (h1 : k ≠ i) (h2 : k ≠ j)
    (S : Family F₃) : ((h.group S i) ⊔ (h.group S j) : Family F₃) ⊓ (h.group S k) = ⊥ := by
  obtain ⟨d,hd,he⟩ := h.separate k hk
  apply (Submodule.eq_bot_iff _).mpr
  rintro X ⟨hx,hx'⟩
  apply col_keep hx'.2 hd
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp hx
  rw [add_mulVec,col_read hy.2 (he i hi h1),col_read hz.2 (he j hj h2),add_zero]

theorem sum_dim (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E))
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (S : Family F₃) :
    finrank F₃ ((h.group S i) ⊔ (h.group S j) ⊔ (h.group S k) : Family F₃) = (finrank F₃ (h.image S i) + finrank F₃ (h.image S j) + finrank F₃ (h.image S k)) := by
  have he := h.direct hi hi hj h1.symm h1.symm S
  rw [sup_idem] at he
  have ht := finrank_sup_add_finrank_inf_eq (h.group S i) (h.group S j)
  rw [he,finrank_bot,add_zero,h.group_dim hi,h.group_dim hj] at ht
  have hu := finrank_sup_add_finrank_inf_eq ((h.group S i) ⊔ (h.group S j)) (h.group S k)
  rwa [h.direct hi hj hk h2.symm h3.symm,finrank_bot,add_zero,ht,h.group_dim hk] at hu

theorem response_le (hi : i ∈ (h.E)) (hs : S ≤ (byRows (normal Q)))
    (he : active a S ∩ seen b (h.test i) ∩ s ⊆ G) :
    (h.group S i) ≤ (hull c G ⊔ byCols P : Family F₃) := by
  intro Z hz
  by_cases hn : Z = 0
  · rw [hn];exact zero_mem _
  obtain ⟨w,hw,rfl⟩ := rows_repr hz.2 hn
  obtain ⟨X,hx,rfl⟩ := (dy_cols_iff (h.u_live hi)).mp hz.1
  change dy (X *ᵥ h.v i) (h.u i) ∈ _
  rw [← h.response _ hi _ (hs hx)]
  refine (show hull c (active a S ∩ seen b (h.test i)) ≤ (hull c G ⊔ byCols P : Family F₃) from ?_)
    (h.formula.inter_product (seen_active a hx) (Set.Subset.refl _))
  refine hull_le.mpr fun j hj => ?_
  by_cases h' : j ∈ s
  · exact mem_sup_left (mem_hull c (he ⟨hj,h'⟩))
  exact mem_sup_right (h.outside _ hi _ ⟨hj.2,h'⟩)

theorem scope_le (hi : i ∈ (h.E)) (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G) :
    (h.group S i) ≤ (hull c G ⊔ byCols P : Family F₃) :=
  h.response_le hi hs fun _ hj => he ⟨hj.1.1,hj.2⟩

theorem sum_le (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E))
    (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G) : ((h.group S i) ⊔ (h.group S j) ⊔ (h.group S k) : Family F₃) ≤ (hull c G ⊔ byCols P : Family F₃) :=
  sup_le (sup_le (h.scope_le hi hs he) (h.scope_le hj hs he)) (h.scope_le hk hs he)

theorem three_indices :
    ∃ i j k, i ∈ (h.E) ∧ j ∈ (h.E) ∧ k ∈ (h.E) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,j,k,h1,h2,h3,he⟩ := Set.ncard_eq_three.mp h.three
  exact ⟨i,j,k,by rw [he];simp,by rw [he];simp,by rw [he];simp,h1,h2,h3⟩

theorem two_more (_hi : i ∈ (h.E)) : ∃ j k, j ∈ (h.E) ∧ k ∈ (h.E) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨j,hj,hij⟩ := h.another i
  have he : ¬ (h.E) ⊆ {i,j} := by
    intro hn
    have := Set.ncard_mono hn
    rw [h.three,Set.ncard_pair hij] at this;omega
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp he
  simp at hk'
  exact ⟨j,k,hj,hk,hij,Ne.symm hk'.1,Ne.symm hk'.2⟩

theorem estimate (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G) :
    3 * finrank F₃ S ≤ 2 * finrank F₃ (hull c G ⊔ byCols P : Family F₃) := by
  obtain ⟨i,j,k,hi,hj,hk,h1,h2,h3⟩ := h.three_indices
  have hh := finrank_mono (h.sum_le hi hj hk hs he)
  rw [h.sum_dim hi hj hk h1 h2 h3] at hh
  have := h.pair_dim hi hj h1 hs
  have := h.pair_dim hi hk h2 hs
  have := h.pair_dim hj hk h3 hs
  omega

theorem estimate_width (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G) :
    3 * finrank F₃ S ≤ 2 * (width c G + 3) := by
  have hh := dim_join (hull c G) (byCols P)
  rw [cols_dim,h.line,← width] at hh
  have := h.estimate hs he;omega

theorem missed (ht : (rectangle P (normal Q)) ≤ S) (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G)
    (hu : finrank F₃ (hull c G ⊔ byCols P : Family F₃) ≤ 5) : ∃ i ∈ (h.E), (h.image S i) = P := by
  by_contra! hn
  obtain ⟨i,j,k,hi,hj,hk,h1,h2,h3⟩ := h.three_indices
  have hh := finrank_mono (h.sum_le hi hj hk hs he)
  rw [h.sum_dim hi hj hk h1 h2 h3] at hh
  have ha (l) (hl : l ∈ (h.E)) : 1 < finrank F₃ (h.image S l) := by
    exact lt_of_not_ge fun hm => hn l hl
      (Submodule.eq_of_le_of_finrank_le (h.image_has hl ht) (hm.trans h.line.ge)).symm
  have := ha i hi;have := ha j hj;have := ha k hk;omega

theorem plane_of_images (hi : i ∈ (h.E)) (hj : j ∈ (h.E)) (hk : k ∈ (h.E))
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k)
    (ht : (rectangle P (normal Q)) ≤ S) (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G)
    (hu : finrank F₃ (hull c G ⊔ byCols P : Family F₃) ≤ (finrank F₃ (h.image S i) + finrank F₃ (h.image S j) + finrank F₃ (h.image S k)))
    (_hU : finrank F₃ U = 2) (ha : (h.image S i) ≤ U) (hb : (h.image S j) ≤ U) (hc : (h.image S k) ≤ U) :
    P ≤ U ∧ S ≤ byCols U ∧ (hull c G ⊔ byCols P : Family F₃) ≤ byCols U := by
  have hm := Submodule.eq_of_le_of_finrank_le (h.sum_le hi hj hk hs he)
    (by rw [h.sum_dim hi hj hk h1 h2 h3];exact hu)
  refine ⟨(h.image_has hi ht).trans ha,?_,hm.ge.trans ?_⟩
  · intro X hx
    exact h.detect hi hj h1 (hs hx) (ha ⟨X,hx,rfl⟩) (hb ⟨X,hx,rfl⟩)
  exact sup_le (sup_le (inf_le_left.trans (cols_sub ha)) (inf_le_left.trans (cols_sub hb)))
    (inf_le_left.trans (cols_sub hc))

theorem plane (ht : (rectangle P (normal Q)) ≤ S) (hs : S ≤ (byRows (normal Q))) (he : active a S ∩ s ⊆ G)
    (hd : 3 ≤ finrank F₃ S) (hu : finrank F₃ (hull c G ⊔ byCols P : Family F₃) ≤ finrank F₃ S + 2) :
    ∃ U : Lines F₃, finrank F₃ U = 2 ∧ P ≤ U ∧ S ≤ byCols U ∧ (hull c G ⊔ byCols P : Family F₃) ≤ byCols U := by
  have := h.estimate hs he
  by_cases hx : finrank F₃ S = 4
  · obtain ⟨i,j,k,hi,hj,hk,h1,h2,h3⟩ := h.three_indices
    have hh := finrank_mono (h.sum_le hi hj hk hs he)
    rw [h.sum_dim hi hj hk h1 h2 h3] at hh
    obtain ⟨hm,hj',hk'⟩ := h.equal_images hi hj hk h1 h2 h3 hs hx (by omega)
    have hh' : (finrank F₃ (h.image S i) + finrank F₃ (h.image S j) + finrank F₃ (h.image S k)) = 6 := by rw [← hj',← hk',hm]
    exact ⟨_,hm,h.plane_of_images hi hj hk h1 h2 h3 ht hs he (by omega) hm
      le_rfl hj'.ge hk'.ge⟩
  obtain ⟨i,hi,hi'⟩ := h.missed ht hs he (by omega)
  obtain ⟨j,k,hj,hk,h1,h2,h3⟩ := h.two_more hi
  have hh := finrank_mono (h.sum_le hi hj hk hs he)
  rw [h.sum_dim hi hj hk h1 h2 h3] at hh
  have := h.pair_dim hi hj h1 hs
  have := h.pair_dim hi hk h2 hs
  have hm := congrArg (fun U : Lines F₃ => finrank F₃ U) hi'
  change finrank F₃ (h.image S i) = finrank F₃ P at hm
  rw [h.line] at hm
  have hj' : finrank F₃ (h.image S j) = 2 := by omega
  exact ⟨_,hj',h.plane_of_images hi hj hk h1 h2 h3 ht hs he (by omega) hj'
    (hi'.le.trans (h.image_has hj ht)) le_rfl (h.eq_image_le hi hk hj h2 h1 hs (by omega))⟩

end Recovery

/-- Data common to the two uses of the count on at most twelve positions.
The support of the ruling pencil in b is t, inside s. -/
structure PencilData (a b c : I → M F₃) (s t : Set I) (P Q L : Lines F₃)
    extends Recovery a b c s P Q where
  caps : CqCaps I
  count : Fintype.card I ≤ 22
  plane : finrank F₃ L = 2
  support : active b (rectangle Q L) = t
  scope : t ⊆ s
  size : s.ncard ≤ 12
  varying : 8 ≤ width c s
  live : ∀ i ∈ s, c i ∉ byCols P

namespace PencilData

variable (h : (PencilData a b c s t P Q L))
include h

theorem dim : finrank F₃ (rectangle Q L) = 2 := pencil_dim_rows h.axis h.plane

theorem ten : 10 ≤ t.ncard :=
  (h.caps.pencil10 h.formula.cycle h.axis inf_le_left h.dim.ge h.support).1

theorem ranks_ten (he : t.ncard = 10) : width a t = 6 ∧ width c t = 7 :=
  (h.caps.pencil10 h.formula.cycle h.axis inf_le_left h.dim.ge h.support).2 he

theorem costs : 6 ≤ width a t ∧ width c t + width a t ≤ t.ncard + 3 ∧ (byCols Q) ≤ (hull a t) := by
  obtain ⟨hl,_,hw,_,hc⟩ := Oc.pencil_cost (small h.caps).toCqMiddle
    h.formula.cycle h.count h.axis inf_le_left h.dim h.support (by have := h.ten;omega)
  exact ⟨hl,hw,hc⟩

theorem common : (byCols Q) ≤ (hull a t) := h.costs.2.2

theorem vary_space : byRows L ≤ (hull c t) := by
  have he := h.formula.cycle.flip.computes (show active (flipList b) (rectangle L Q) ⊆ t
    by rw [← turn_box,flip_active,h.support])
  have ht := flip_subset (he.rect_cols h.axis)
  rwa [turn_hull,turn_twice,turn_cols] at ht

theorem limit : t.ncard ≤ 12 := (Set.ncard_mono h.scope).trans h.size

theorem missed_fixed : (rectangle P (normal Q)) ≤ (perp (hull a t)) :=
  h.fixed.trans (perp_anti (hull_mono a h.scope))

theorem fixed_dim : finrank F₃ (rectangle P (normal Q)) = 2 := (line_rect h.line _).trans (plane_normal h.axis)

theorem kernel : (perp (hull a t)) ≤ (byRows (normal Q)) := by
  rw [← perp_cols];exact perp_anti h.common

theorem rank_cap : width a t ≤ 7 := by
  have := finrank_mono h.missed_fixed
  have := h.fixed_dim
  have := dim_perp_hull a t
  omega

omit [Fintype I] h in
theorem omit_set : active a (perp (hull a t)) ∩ s ⊆ (s \ t) :=
  fun _ hi => ⟨hi.2,perp_scope _ _ hi.1⟩

theorem omitted_cost : 3 * finrank F₃ (perp (hull a t)) ≤ 2 * ((s \ t).ncard + 3) :=
  (h.estimate_width h.kernel omit_set).trans (by have := width_le c (s \ t);omega)

theorem ten_scope (hh : t.ncard = 10) : s.ncard = 12 ∧ (s \ t).ncard = 2 ∧ finrank F₃ (perp (hull a t)) = 3 := by
  have := h.omitted_cost
  have := dim_perp_hull a t
  have := h.ranks_ten hh
  have := Set.ncard_sdiff_add_ncard_of_subset h.scope
  have := h.size
  omega

theorem above (hh : 11 ≤ t.ncard) : width a t = 7 ∧ width c t + 4 = t.ncard := by
  have := h.omitted_cost
  have := dim_perp_hull a t
  have := Set.ncard_sdiff_add_ncard_of_subset h.scope
  have := h.size
  have := h.rank_cap
  have := h.costs
  have := h.varying
  have hw := width_union c (s \ t) t
  rw [Set.sdiff_union_of_subset h.scope] at hw
  have := width_le c (s \ t)
  omega

theorem whole (hh : 11 ≤ t.ncard) : s.ncard = 12 ∧ width c s = 8 := by
  have := h.above hh
  have := Set.ncard_sdiff_add_ncard_of_subset h.scope
  have := h.size
  have := h.varying
  have hw := width_union c (s \ t) t
  rw [Set.sdiff_union_of_subset h.scope] at hw
  have := width_le c (s \ t);omega

theorem read_all (hh : 11 ≤ t.ncard) : (readWidth a (perp (byCols Q)) t) = 4 := by
  have he := Panel.read_extra a (byCols Q) t
  rw [inf_eq_right.mpr h.common,cols_dim,h.axis,(h.above hh).1] at he
  omega

theorem tight (hh : 11 ≤ t.ncard) (hi : i ∈ t) :
    width c (cell b (rectangle Q L) i) + width c (t \ (cell b (rectangle Q L) i)) ≤ width c t ∧ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + (readWidth a (perp (byCols Q)) (t \ (cell b (rectangle Q L) i))) ≤ (readWidth a (perp (byCols Q)) t) :=
  Diag.tight h.formula.cycle h.support inf_le_left
    (by rw [h.read_all hh];exact (h.above hh).2) hi

end PencilData

omit [Fintype I] in
theorem isolate (ht : G ⊆ t) (hh : readWidth a S G + readWidth a S (t \ G) ≤ readWidth a S t)
    (X : M F₃) (hx : X ∈ S) :
    ∃ V ∈ S, seen a V ∩ t ⊆ G ∧ ∀ j ∈ G, trace (a j * V) = trace (a j * X) := by
  let T := S ⊓ perp (hull a (t \ G))
  have he := Panel.read_shorten a S (show t \ G ⊆ t from Set.sdiff_subset)
  have ht' : readWidth a T t = readWidth a T G := by
    have hh : T ⊓ perp (hull a G) = T ⊓ perp (hull a t) := by
      refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (perp_anti (hull_mono _ ht)))
      intro Y hy
      exact mem_perp_hull.mpr fun i hi => by
        by_cases hg : i ∈ G
        · exact mem_perp_hull.mp hy.2 i hg
        exact mem_perp_hull.mp hy.1.2 i ⟨hi,hg⟩
    have hf := read_sum a T G
    rw [hh] at hf
    have := read_sum a T t;omega
  change readWidth a T t + _ = _ at he
  have hm : T.map (words a G) = S.map (words a G) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_mono inf_le_left) (show
      readWidth a S G ≤ readWidth a T G from by omega)
  obtain ⟨V,hV,hv⟩ := hm.ge (show words a G X ∈ S.map (words a G) from ⟨_,hx,rfl⟩)
  exact ⟨V,hV.1,fun i hi => by_contra fun hn => hi.1 (mem_perp_hull.mp hV.2 i ⟨hi.2,hn⟩),
    fun j hj => congrFun hv ⟨j,hj⟩⟩

namespace PencilData

variable (h : (PencilData a b c s t P Q L))
include h

theorem inside (i : I) : (cell b (rectangle Q L) i) ⊆ t := cell_sub_active.trans h.support.le

theorem self (hi : i ∈ t) : i ∈ (cell b (rectangle Q L) i) :=
  ⟨h.support.ge hi,fun ⟨_,hx,hh⟩ => hh hx.2⟩

theorem cost_cell (hh : 11 ≤ t.ncard) (hi : i ∈ t) : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + width c (cell b (rectangle Q L) i) ≤ (cell b (rectangle Q L) i).ncard := by
  obtain ⟨Y,hy,hy'⟩ := h.support.ge hi
  have he : Yᵀ ∈ byRows Q := by
    rw [← turn_cols,turn_mem,transpose_transpose];exact hy.1
  have hr := (h.tight hh hi).2
  rw [← turn_read,← turn_read a (perp (byCols Q)) (t \ (cell b (rectangle Q L) i)),← turn_read a (perp (byCols Q)) t,perp_cols,turn_rows] at hr
  have hv := Panel.read_cost (h.formula.cycle.flip.gives
    (show seen (flipList b) Yᵀ ⊆ t by rw [seen_transpose];exact (seen_active b hy).trans h.support.le))
    he (h.inside i) (by rw [seen_transpose];exact cell_seen hy hy') (isolate (h.inside i) hr)
  rwa [← turn_rows,← perp_cols,turn_read,flip_width] at hv

theorem cutting (hi : i ∈ t) :
    ∃ Y ∈ (rectangle Q L), Y.rank = 1 ∧ seen b Y = (t \ (cell b (rectangle Q L) i)) := by
  have hd : finrank F₃ (cut b (rectangle Q L) i) = 1 := by
    have := dim_cut b _ (h.support.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim hd.ge
  refine ⟨Y,hy.1,pure_cols h.axis inf_le_left _ hy.1 hy0,?_⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hy)
    ((finrank_span_singleton hy0).trans hd.symm)
  rw [← h.support,cell,Set.sdiff_sdiff_cancel_left (active_mono _ cut_le),← active_line,he]

theorem through_rest (hi : i ∈ t) : (byCols Q) ≤ (hull a (t \ (cell b (rectangle Q L) i))) := by
  obtain ⟨Y,hy,hr,he⟩ := h.cutting hi
  have hc : cPart Y = Q := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy.1)
    ((cPart_dim _).trans (hr.trans h.axis.symm))
  have hm := (h.formula.cycle.gives he.le).left_space
  rwa [hc] at hm

theorem read_rest (hh : 11 ≤ t.ncard) (hi : i ∈ t) : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + width a (t \ (cell b (rectangle Q L) i)) = 7 := by
  have ht := (h.tight hh hi).2
  have he := read_union a (perp (byCols Q)) (cell b (rectangle Q L) i) (t \ (cell b (rectangle Q L) i))
  rw [Set.union_sdiff_cancel (h.inside i)] at he
  have hf := Panel.read_extra a (byCols Q) (t \ (cell b (rectangle Q L) i))
  rw [inf_eq_right.mpr (h.through_rest hi),cols_dim,h.axis] at hf
  have := h.read_all hh;omega

theorem width_cell (hh : 11 ≤ t.ncard) (hi : i ∈ t) :
    width c (cell b (rectangle Q L) i) + (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) = (cell b (rectangle Q L) i).ncard := by
  obtain ⟨Y,hy,hr,he⟩ := h.cutting hi
  have hf := h.formula.cycle.factor_rank Y
  unfold wt at hf;rw [hr,he] at hf
  have hl := width_union c (cell b (rectangle Q L) i) (t \ (cell b (rectangle Q L) i))
  rw [Set.union_sdiff_cancel (h.inside i)] at hl
  have := h.cost_cell hh hi
  have := h.above hh
  have := h.read_rest hh hi
  have := Set.ncard_sdiff_add_ncard_of_subset (h.inside i);omega

theorem price_dyad (hr : Y.rank = 1) (hw : width a (seen b Y) ≤ 6) :
    2 * width a (seen b Y) ≤ wt b Y + 3 := by
  have hc := (small h.caps).toCqMiddle
  have hz := Oc.dyad hc h.formula.cycle h.count hr
  rcases hz with h₃|⟨h₅,hc',ha⟩|h₇
  · have := width_le a (seen b Y);unfold wt at *;omega
  · omega
  have hn := no_eight h.caps h.count h.formula.cycle hr
  have hr' := (h.formula.cycle.gives (Set.Subset.refl (seen b Y))).right_space
  have he := (Oc.through_rows hc h.formula.cycle.cycle h.count ((rPart_dim Y).trans hr) hr').1
  have ht := h.formula.cycle.factor_rank Y
  rw [hr] at ht;unfold wt at *;omega

theorem upper (hh : 11 ≤ t.ncard) (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) :
    (cell b (rectangle Q L) i).ncard + 11 ≤ t.ncard + 2 * (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) := by
  obtain ⟨Y,_,hr,he⟩ := h.cutting hi
  have := h.read_rest hh hi
  have := Set.ncard_sdiff_add_ncard_of_subset (h.inside i)
  have ht := h.price_dyad hr (by rw [he];omega)
  unfold wt at ht;rw [he] at ht;omega

theorem cell_sub (hi : i ∈ t) : (perp (hull a (t \ (cell b (rectangle Q L) i)))) ≤ (byRows (normal Q)) := by
  rw [← perp_cols];exact perp_anti (h.through_rest hi)

theorem cell_has (i : I) : (rectangle P (normal Q)) ≤ (perp (hull a (t \ (cell b (rectangle Q L) i)))) :=
  h.missed_fixed.trans (perp_anti (hull_mono _ Set.sdiff_subset))

omit [Fintype I] h in
theorem cell_scope : active a (perp (hull a (t \ (cell b (rectangle Q L) i)))) ∩ s ⊆ ((cell b (rectangle Q L) i) ∪ (s \ t)) := by
  intro j hj
  by_cases ht : j ∈ t
  · exact .inl (by_contra fun hn => perp_scope _ _ hj.1 ⟨ht,hn⟩)
  exact .inr ⟨hj.2,ht⟩

theorem cell_level (hh : 11 ≤ t.ncard) (hi : i ∈ t) :
    finrank F₃ (perp (hull a (t \ (cell b (rectangle Q L) i)))) = (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + 2 := by
  have := h.read_rest hh hi
  have := dim_perp_hull a (t \ (cell b (rectangle Q L) i));omega

theorem space_bound (hh : 11 ≤ t.ncard) (hi : i ∈ t) :
    finrank F₃ ((hull c ((cell b (rectangle Q L) i) ∪ (s \ t))) ⊔ (byCols P) : Family F₃) + (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + t.ncard ≤ (cell b (rectangle Q L) i).ncard + 15 := by
  have he := dim_join (hull c ((cell b (rectangle Q L) i) ∪ (s \ t))) (byCols P)
  rw [cols_dim,h.line,← width] at he
  have := h.width_cell hh hi
  have := width_union c (cell b (rectangle Q L) i) (s \ t)
  have := width_le c (s \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset h.scope
  have := h.size;omega

theorem sizes (hh : 11 ≤ t.ncard) (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) :
    (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) ≤ 2 ∧ (cell b (rectangle Q L) i).ncard + 11 = t.ncard + 2 * (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) ∧
    finrank F₃ ((hull c ((cell b (rectangle Q L) i) ∪ (s \ t))) ⊔ (byCols P) : Family F₃) = (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + 4 := by
  have := h.upper hh hi ha
  have := h.space_bound hh hi
  have := h.estimate (h.cell_sub hi) cell_scope
  have := h.cell_level hh hi
  omega

theorem recovered_plane (hh : 11 ≤ t.ncard) (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) :
    ∃ U : Lines F₃, finrank F₃ U = 2 ∧ P ≤ U ∧ (perp (hull a (t \ (cell b (rectangle Q L) i)))) ≤ byCols U ∧
      ((hull c ((cell b (rectangle Q L) i) ∪ (s \ t))) ⊔ (byCols P) : Family F₃) ≤ byCols U := by
  have := h.cell_level hh hi
  have := h.sizes hh hi ha
  exact h.toRecovery.plane (h.cell_has i) (h.cell_sub hi) cell_scope (by omega) (by omega)

theorem projected_full (he : active a (byRows (normal Q)) ∩ s ⊆ G) :
    (hull c G ⊔ byCols P : Family F₃) = ⊤ := by
  have hh := h.estimate (S := (byRows (normal Q))) le_rfl he
  rw [rows_dim,plane_normal h.axis] at hh
  refine Submodule.eq_top_of_finrank_eq ?_
  have hi := (hull c G ⊔ byCols P : Family F₃).finrank_le
  rw [dimM] at hi ⊢;omega

theorem positive (hi : i ∈ t) (ha : i ∈ active a (byRows (normal Q))) : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) := by
  rw [perp_cols]
  exact Nat.one_le_iff_ne_zero.mpr fun hn => (read_zero _ _ _).mp hn (h.self hi) ha

theorem join_plane (hj : j ∈ s) (hU : finrank F₃ U = 2)
    (hp : P ≤ U) (hc : c j ∈ byCols U) : P ⊔ cPart (c j) = U := by
  have he : P < P ⊔ cPart (c j) :=
    ⟨le_sup_left,fun hn => h.live j hj (cPart_le.mp (le_sup_right.trans hn))⟩
  have := Submodule.finrank_lt_finrank_of_lt he
  have := h.line
  exact Submodule.eq_of_le_of_finrank_le (sup_le hp (cPart_le.mpr hc)) (by omega)

theorem locate (hh : 11 ≤ t.ncard) (hj : j ∈ (s \ t))
    (hi : i ∈ t) (ha : i ∈ active a (byRows (normal Q))) :
    c i ∈ byCols (P ⊔ cPart (c j)) ∧ finrank F₃ (P ⊔ cPart (c j) : Lines F₃) = 2 := by
  obtain ⟨U,hu,hp,_,hc⟩ := h.recovered_plane hh hi (h.positive hi ha)
  have he : (hull c ((cell b (rectangle Q L) i) ∪ (s \ t))) ≤ byCols U := le_sup_left.trans hc
  rw [h.join_plane hj.1 hu hp (he (mem_hull c (.inr hj)))]
  exact ⟨he (mem_hull c (.inl (h.self hi))),hu⟩

theorem no_eleven (hn : t.ncard = 11) : False := by
  have hs := (h.whole hn.ge).1
  obtain ⟨j,hj,hj'⟩ := Set.sdiff_nonempty.mpr (show ¬ s ⊆ t from
    fun he => by have := Set.ncard_mono he;omega)
  have hm : s \ t = {j} := by
    refine (Set.eq_of_subset_of_ncard_le (show {j} ⊆ (s \ t) from Set.singleton_subset_iff.mpr ⟨hj,hj'⟩) ?_).symm
    rw [Set.ncard_singleton,Set.ncard_sdiff h.scope];omega
  let U := P ⊔ cPart (c j)
  have hl : hull c (active a (byRows (normal Q)) ∩ s) ≤ byCols U := by
    apply hull_le.mpr
    intro i hi
    by_cases ht : i ∈ t
    · exact (h.locate hn.ge ⟨hj,hj'⟩ ht hi.1).1
    have hh : i ∈ s \ t := ⟨hi.2,ht⟩
    rw [hm, Set.mem_singleton_iff] at hh
    rw [hh];exact cPart_le.mp le_sup_right
  have hd : finrank F₃ U = 2 := by
    obtain ⟨i,hi,ha⟩ := Set.not_subset.mp (show ¬ t ⊆ (active a (perp (byCols Q)))ᶜ by
      rw [← read_zero,h.read_all hn.ge];decide)
    rw [perp_cols,Set.mem_compl_iff,not_not] at ha
    exact (h.locate hn.ge ⟨hj,hj'⟩ hi ha).2
  have hh : ⊤ ≤ byCols U := (h.projected_full (Set.Subset.refl _)).ge.trans
    (sup_le hl (cols_sub le_sup_left))
  have := finrank_mono hh
  rw [finrank_top,dimM,cols_dim,hd] at this;omega

theorem cases : t.ncard = 10 ∨ t.ncard = 12 := by
  have := h.ten;have := h.limit
  have : t.ncard ≠ 11 := h.no_eleven;omega

end PencilData

theorem contribution (hf : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y)
    (hz : X * Y ∈ S) (ht : ∀ j ∈ seen a X ∩ seen b Y, j ≠ i → c j ∈ S) :
    c i ∈ S := by
  by_contra hn
  obtain ⟨Z,hZ,hz'⟩ := separator hn
  have he := hf X Y Z
  rw [mem_perp'.mp hZ _ hz, Finset.sum_eq_single_of_mem i (mem_univ i)] at he
  · exact mul_ne_zero (mul_ne_zero hi.1 hi.2) hz' he.symm
  intro j _ hj
  by_cases hh : trace (a j * X) * trace (b j * Y) = 0
  · rw [hh,zero_mul]
  have hv : j ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr hh)
  rw [mem_perp'.mp hZ _ (ht j hv hj),mul_zero]

theorem Recovery.image_full (h : (Recovery a b c s P Q)) (hi : i ∈ (h.E)) : h.image (byRows (normal Q)) i = ⊤ := by
  obtain ⟨w,hw,he⟩ := h.dual_exists hi
  refine top_unique fun v _ => ⟨dy v w,dy_rows hw v,?_⟩
  change dy v w *ᵥ h.v i = v
  rw [dy,vecMulVec_mulVec,op_smul_eq_smul,he,one_smul]

namespace PencilData

variable (h : (PencilData a b c s t P Q L))
include h

theorem pair_width (ht : t.ncard = 10) : finrank F₃ (hull c (s \ t) ⊔ (byCols P) : Family F₃) = 5 := by
  have he := dim_join (hull c (s \ t)) (byCols P)
  rw [cols_dim,h.line,← width] at he
  have := h.estimate h.kernel omit_set
  have := width_le c (s \ t)
  have := h.ten_scope ht;omega

theorem lit (ht : t.ncard = 10) (hj : j ∈ (s \ t)) : j ∈ active a (perp (hull a t)) := by
  by_contra hn
  have he := h.estimate_width h.kernel (show active a (perp (hull a t)) ∩ s ⊆ ((s \ t) \ {j}) from
    fun l hl => ⟨omit_set hl,fun he => hn ((show l = j from he) ▸ hl.1)⟩)
  have := width_le c ((s \ t) \ {j})
  have := Set.ncard_sdiff_singleton_of_mem hj
  have := h.ten_scope ht;omega

theorem outside_pair (ht : t.ncard = 10) (hj : j ∈ (s \ t)) : c j ∉ (hull c ((s \ t) \ {j}) ⊔ (byCols P) : Family F₃) := by
  intro hn
  have hh : (hull c (s \ t) ⊔ (byCols P) : Family F₃) ≤ (hull c ((s \ t) \ {j}) ⊔ (byCols P) : Family F₃) := by
    refine sup_le (hull_le.mpr fun l hl => ?_) le_sup_right
    by_cases he : l = j
    · rwa [he]
    exact mem_sup_left (mem_hull c ⟨hl,he⟩)
  have he := dim_join (hull c ((s \ t) \ {j})) (byCols P)
  rw [cols_dim,h.line,← width] at he
  have := finrank_mono hh
  have := h.pair_width ht
  have := width_le c ((s \ t) \ {j})
  have := Set.ncard_sdiff_singleton_of_mem hj
  have := h.ten_scope ht;omega

theorem inactive_pair (ht : t.ncard = 10) (hi : i ∈ (h.E)) (hm : (h.image (perp (hull a t)) i) = P) :
    seen b (h.test i) ∩ s ⊆ t := by
  intro j hj
  by_contra hn
  obtain ⟨X,hx,hx'⟩ := h.lit ht (show j ∈ (s \ t) from ⟨hj.2,hn⟩)
  apply h.outside_pair ht ⟨hj.2,hn⟩
  refine contribution h.formula ⟨hx',hj.1⟩ ?_ ?_
  · rw [h.response _ hi _ (h.kernel hx)]
    exact mem_sup_right (dy_cols (hm.le ⟨X,hx,rfl⟩) _)
  intro k hk hk'
  by_cases hs : k ∈ s
  · exact mem_sup_left (mem_hull c ⟨⟨hs,perp_scope _ _ (seen_active a hx hk.1)⟩,hk'⟩)
  exact mem_sup_right (h.outside _ hi _ ⟨hk.2,hs⟩)

theorem true_row (ht : t.ncard = 10) (hi : i ∈ (h.E)) (hm : seen b (h.test i) ∩ s ⊆ t) :
    h.u i ∈ L := by
  have he := h.response_le hi (S := (byRows (normal Q))) le_rfl
    (show active a (byRows (normal Q)) ∩ seen b (h.test i) ∩ s ⊆ t from fun _ hj => hm ⟨hj.1.2,hj.2⟩)
  have hu : byRows (F₃ ∙ (h.u i)) ≤ (hull c t ⊔ (byCols P) : Family F₃) := by
    refine le_trans (show byRows (F₃ ∙ (h.u i)) ≤ h.group (byRows (normal Q)) i from ?_) he
    unfold Recovery.group
    rw [h.image_full hi];exact le_inf (fun _ _ => mem_cols.mpr fun _ => trivial) le_rfl
  by_contra hn
  have ht' : L < L ⊔ (F₃ ∙ (h.u i)) := ⟨le_sup_left,
    fun he => hn (he (mem_sup_right (mem_span_singleton_self _)))⟩
  have hi' := Submodule.finrank_lt_finrank_of_lt ht'
  have hl : byRows (L ⊔ (F₃ ∙ (h.u i))) ≤ (hull c t ⊔ (byCols P) : Family F₃) := by
    rw [rows_sup];exact sup_le (h.vary_space.trans le_sup_left) hu
  have ha := finrank_mono hl
  rw [rows_dim] at ha
  have hb := finrank_mono (show rectangle P L ≤ (hull c t) ⊓ (byCols P) from
    le_inf (inf_le_right.trans h.vary_space) inf_le_left)
  rw [line_rect h.line] at hb
  have hc := finrank_sup_add_finrank_inf_eq (hull c t) (byCols P)
  rw [cols_dim,h.line,← width,(h.ranks_ten ht).2] at hc
  have := h.plane
  omega

theorem at_ten (ht : t.ncard = 10) :
    ∃ i ∈ (h.E), seen b (h.test i) ∩ s ⊆ t ∧ h.u i ∈ L := by
  obtain ⟨i,hi,hm⟩ := h.missed h.missed_fixed h.kernel omit_set (h.pair_width ht).le
  have hh := h.inactive_pair ht hi hm
  exact ⟨_,hi,hh,h.true_row ht hi hh⟩

end PencilData

/-- A four-position group in the frame of a physical eight. -/
structure Selected (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (Q : Lines F₃) : Prop extends Frame a b c s P γ where
  live : Q ∈ toFrame.grid.points
  large : toFrame.grid.m Q = 4

namespace Selected

variable (h : (Selected a b c s P γ Q))
include h

abbrev slab := (sᶜ) ∪ (h.grid.g Q)
abbrev carrier := rightDirs (focus b s (h.grid.g Q))
abbrev members := active b (focus b s (h.grid.g Q))
abbrev base := rectangle Q (h.carrier)

theorem qp : finrank F₃ Q = 1 := h.grid.point_dim h.live
theorem cardinal : (h.grid.g Q).ncard = 4 := h.large
theorem disjoint_part : Disjoint (sᶜ) (h.grid.g Q) := Set.disjoint_left.mpr fun _ hi hj => hi hj.1
theorem twelve : (h.slab).ncard = 12 := by
  rw [slab,Set.ncard_union_eq h.disjoint_part,h.spare,h.cardinal]

theorem outside : Disjoint (h.slab) (h.grid.off) := by
  refine Set.disjoint_left.mpr fun _ hi hj => ?_
  exact hi.elim (fun hn => hn hj.1) (fun hn => Set.disjoint_left.mp (h.quiet_disjoint h.live) hn hj)

theorem nonzero (hi : i ∈ (h.slab)) : c i ∉ (byCols P) := by
  intro hn
  have hc : hull c (insert i (h.grid.off)) ≤ (byCols P) :=
    hull_le.mpr fun j hj => hj.elim (fun he => (show j = i from he).symm ▸ hn) h.quiet_label
  have hm := Residual.col_cap h.formula.cycle.cycle h.count h.line hc
  rw [Set.ncard_insert_of_notMem (Set.disjoint_left.mp h.outside hi),h.three_quiet] at hm
  omega

theorem grade : h.grid.b (h.grid.g Q) = 2 := (h.heavy h.live (by rw [h.large];decide)).1

theorem free : width c (h.grid.g Q) = 4 :=
  (h.exact_c h.five h.qp (Set.Subset.refl _)).1.trans h.cardinal

theorem two : finrank F₃ (focus b s (h.grid.g Q)) = 2 := by
  have ht := h.point_count h.five h.live
  rw [h.large,show h.grid.a Q = 2 from h.grade] at ht
  change fyDim b s (h.grid.g Q) = 2;omega

theorem pencil : finrank F₃ (h.carrier) = 2 ∧ (focus b s (h.grid.g Q)) = (h.base) :=
  ruling_plane h.qp (h.in_col h.qp (Set.Subset.refl _)) h.two

theorem contained : (h.members) ⊆ (h.slab) := focus_scope _ _ _

theorem full_d : (hull c (sᶜ)) ⊔ (byCols P) = ⊤ := by
  have hm := width_mono c (focus_scope b s (h.grid.off))
  rw [h.quiet_width,width,hull_union_eq,h.quiet_span] at hm
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [dimM];exact le_antisymm (by simpa only [dimM] using (((hull c (sᶜ)) ⊔ (byCols P) : Family F₃).finrank_le)) hm

theorem wide : 8 ≤ width c (h.slab) := by
  have he := finrank_sup_add_finrank_inf_eq (hull c (h.slab)) (byCols P)
  have ht : (hull c (h.slab)) ⊔ (byCols P) = ⊤ := top_unique (h.full_d.ge.trans (sup_le_sup_right
    (hull_mono c Set.subset_union_left) _))
  rw [ht,finrank_top,dimM,← width,cols_dim,h.line] at he
  have hu := finrank_mono (inf_le_inf_left (byCols P)
    (hull_mono c (show (h.grid.g Q) ⊆ (h.slab) from Set.subset_union_right)))
  have hb := Panel.read_extra c (byCols P) (h.grid.g Q)
  have hg := h.grade
  rw [h.Wrank,vRank] at hg
  rw [h.free] at hb
  rw [inf_comm (byCols P)] at hu
  rw [inf_comm (byCols P)] at hu
  omega

end Selected

theorem three_dual {f : I → V F₃} (hn : E.ncard = 3)
    (hu : ∀ U : Lines F₃, (∀ i ∈ E, f i ∈ U) → U = ⊤)
    (i : I) (hi : i ∈ E) : ∃ d : V F₃, f i ⬝ᵥ d = 1 ∧ ∀ j ∈ E, i ≠ j → f j ⬝ᵥ d = 0 := by
  let L := Submodule.span F₃ (f '' (E \ {i}))
  have hL : ∀ j ∈ E, i ≠ j → f j ∈ L := fun j hj he =>
    Submodule.subset_span (Set.mem_image_of_mem f ⟨hj,he.symm⟩)
  have he : f i ∉ L := by
    intro hh
    have hl := hu L (fun j hj => by
      by_cases h : i = j
      · exact h ▸ hh
      exact hL j hj h)
    have ht := finrank_span_le_card (R := F₃) (f '' (E \ {i}))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at ht
    have hh := ht.trans Set.ncard_image_le
    rw [show Submodule.span F₃ (f '' (E \ {i})) = ⊤ from hl,finrank_top,dimV,
      Set.ncard_sdiff_singleton_of_mem hi,hn] at hh
    omega
  obtain ⟨w,hw,hv⟩ : ∃ w ∈ normal L, f i ⬝ᵥ w ≠ 0 := by
    by_contra! h
    exact he (by rw [← normal_normal L];exact normal_mem.mpr h)
  refine ⟨(f i ⬝ᵥ w)⁻¹ • w,by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hv],?_⟩
  intro j hj hj'
  rw [dotProduct_smul,dotProduct_comm (f j) w,normal_mem.mp hw _ (hL _ hj hj'),smul_zero]

namespace Selected

variable (h : (Selected a b c s P γ Q))
include h

theorem fixed : (rectangle P (normal Q)) ≤ perp (hull a (h.slab)) := by
  intro X hx
  by_cases hn : X = 0
  · rw [hn];exact zero_mem _
  have hx' := hx.1
  rw [← h.regular] at hx'
  obtain ⟨w,_,rfl⟩ := cols_repr hx' hn
  refine mem_perp_hull.mpr fun i hi => not_ne_iff.mp fun he => ?_
  rcases hi with hi | hi
  · exact hi (h.scope.le (seen_active a hx.1 he))
  have hw := (dy_rows_iff h.basis0).mp hx.2
  exact (h.tests _ _).mp he ((dotProduct_comm _ _).trans (normal_mem.mp hw _ (h.grid.g_le hi)))

theorem independent (hi : i ∈ (h.grid.off)) (hj : j ∈ (h.grid.off)) (hne : i ≠ j) :
    Q ⊔ ((h.grid.atPt i) ⊔ (h.grid.atPt j)) = ⊤ := by
  have he := h.no_secant h.live h.large hi hj hne
  have hl : (h.grid.atPt i) ⊔ (h.grid.atPt j) < Q ⊔ ((h.grid.atPt i) ⊔ (h.grid.atPt j)) := ⟨le_sup_right,fun hn => he (le_sup_left.trans hn)⟩
  have hm := Submodule.finrank_lt_finrank_of_lt hl
  have hd : finrank F₃ (↑((h.grid.atPt i) ⊔ (h.grid.atPt j))) = 2 := (h.pair_quiet hi hj hne).dim
  refine Submodule.eq_top_of_finrank_eq ?_
  have hn := (Q ⊔ ((h.grid.atPt i) ⊔ (h.grid.atPt j)) : Lines F₃).finrank_le
  rw [dimV] at hn ⊢;omega

def foot (i : I) := if hi : i ∈ (h.grid.off) then (h.quiet_input hi).choose else 0

theorem foot_property (hi : i ∈ (h.grid.off)) : (h.foot i) ≠ 0 ∧ (dy (h.grid.l i) (h.foot i)) ∈ (focus b s {i}) ∧
    i ∈ seen b (dy (h.grid.l i) (h.foot i)) ∧ c i ∈ byRows (F₃ ∙ (h.foot i)) := by
  rw [foot,dite_eq_left hi];exact (h.quiet_input hi).choose_spec

theorem foot_dual (i : I) (hi : i ∈ (h.grid.off)) :
    ∃ d, (h.foot i) ⬝ᵥ d = (1 : F₃) ∧ ∀ j ∈ (h.grid.off), i ≠ j → h.foot j ⬝ᵥ d = 0 := by
  apply three_dual h.three_quiet _ i hi
  intro U hu
  have hm : (byCols P) ≤ byRows U := by
    rw [← h.quiet_span]
    refine hull_le.mpr fun j hj => rows_sub ((span_singleton_le_iff_mem _ _).mpr (hu _ hj))
      (h.foot_property hj).2.2.2
  exact top_unique fun w _ => (dy_rows_iff h.basis0).mp (hm (dy_cols h.basis w))

def data : PencilData a b c (h.slab) (h.members) P Q (h.carrier) where
  formula := h.formula
  line := h.line
  axis := h.qp
  fixed := h.fixed
  E := (h.grid.off)
  three := h.three_quiet
  v := h.grid.l
  u := h.foot
  test := fun i => (dy (h.grid.l i) (h.foot i))
  independent := fun _ hi _ hj => h.independent hi hj
  separate := h.foot_dual
  response := fun _ _ _ _ => mul_vecMulVec _ _ _
  outside := by
    intro i hi j hj
    have hm : j ∈ s := by_contra fun hn => hj.2 (.inl hn)
    have he : j = i := by_contra fun hn => hj.1
      (mem_perp_hull.mp (h.foot_property hi).2.1 j ⟨hm,hn⟩)
    exact he.symm ▸ h.quiet_label hi
  caps := h.strong
  count := h.count
  plane := h.pencil.1
  support := congrArg (active b) h.pencil.2.symm
  scope := h.contained
  size := h.twelve.le
  varying := h.wide
  live := fun _ => h.nonzero

end Selected

namespace Recovery

variable (h : (Recovery a b c s P Q))
include h

theorem test_mod (hi : i ∈ (h.E)) : (h.test i) - dy (h.v i) (h.u i) ∈ (byCols Q) := by
  rw [show (byCols Q) = perp (byRows (normal Q)) by rw [perp_rows,normal_normal]]
  apply mem_perp'.mpr
  intro X hx
  rw [Matrix.mul_sub,h.response _ hi _ hx,dy,dy,mul_vecMulVec,sub_self,trace_zero]

theorem test_cols (hi : i ∈ (h.E)) : (h.test i) ∈ byCols (Q ⊔ (F₃ ∙ (h.v i))) := by
  have he := add_mem (cols_sub (show Q ≤ Q ⊔ (F₃ ∙ (h.v i)) from le_sup_left) (h.test_mod hi))
    (dy_cols (mem_sup_right (mem_span_singleton_self _)) (h.u i))
  rwa [sub_add_cancel] at he

theorem test_out (hi : i ∈ (h.E)) : (h.test i) ∉ (byCols Q) := by
  intro hn
  have hh := sub_mem hn (h.test_mod hi)
  rw [sub_sub_cancel] at hh
  exact h.beyond hi ((dy_cols_iff (h.u_live hi)).mp hh)

theorem test_plane (hi : i ∈ (h.E)) : finrank F₃ (Q ⊔ (F₃ ∙ (h.v i)) : Lines F₃) = 2 := by
  have hv : h.v i ≠ 0 := fun he => h.beyond hi (he.symm ▸ zero_mem Q)
  exact FyArray.join_dim h.axis (finrank_span_singleton hv)
    (fun he => h.beyond hi (he.ge (mem_span_singleton_self _)))

end Recovery

namespace PencilData

variable (h : (PencilData a b c s t P Q L))
include h

theorem extension (hi : i ∈ (h.E)) (hs : seen b (h.test i) ⊆ insert j t)
    (ht : t.ncard = 10) : False := by
  let S := (rectangle Q L) ⊔ F₃ ∙ (h.test i)
  have hl : S ≤ byCols (Q ⊔ (F₃ ∙ (h.v i))) := sup_le
    (inf_le_left.trans (cols_sub le_sup_left)) ((span_singleton_le_iff_mem _ _).mpr (h.test_cols hi))
  have hd : finrank F₃ S = 3 := by
    have hh := Submodule.finrank_lt_finrank_of_lt (show (rectangle Q L) < S from
      ⟨le_sup_left,fun hn => h.test_out hi (hn (mem_sup_right (mem_span_singleton_self _))).1⟩)
    have hm : (h.test i) ≠ 0 := fun he => h.test_out hi (he.symm ▸ zero_mem _)
    have he := dim_join (rectangle Q L) (F₃ ∙ (h.test i))
    rw [finrank_span_singleton hm,h.dim] at he
    rw [h.dim] at hh
    unfold S at *;omega
  have ha : active b S ⊆ insert j t := by
    refine (active_join b _ _).trans ?_
    rw [h.support,active_line];exact Set.union_subset (Set.subset_insert _ _) hs
  exact no_pencil h.caps h.count h.formula.cycle (h.test_plane hi) hl hd ha
    ((Set.ncard_insert_le _ _).trans (by omega)) le_sup_left inf_le_left h.dim h.axis

theorem twelve (ho : ∀ i ∈ (h.E), seen b (h.test i) ⊆ insert i s) : t.ncard = 12 := by
  refine h.cases.resolve_left fun ht => ?_
  obtain ⟨i,hi,he,_⟩ := h.at_ten ht
  exact h.extension hi (j := i) (fun j hj => (ho i hi hj).imp_right fun hj' => he ⟨hj,hj'⟩) ht

end PencilData

namespace Selected

variable (h : (Selected a b c s P γ Q))
include h

theorem all : (h.members) = (h.slab) := by
  refine Set.eq_of_subset_of_ncard_le h.contained (h.twelve.le.trans ?_)
  apply (h.data.twelve ?_).ge
  intro i hi j hj
  change j ∈ seen b (dy (h.grid.l i) (h.foot i)) at hj
  by_cases hs : j ∈ s
  · exact Or.inl (by_contra fun hn => hj (mem_perp_hull.mp (h.foot_property hi).2.1 j ⟨hs,hn⟩))
  exact Or.inr (Or.inl hs)

end Selected

omit [Fintype I] in
theorem disjoint_cells (hi : j ∈ active a S) (hj : j ∉ cell a S i) :
    Disjoint (cell a S i) (cell a S j) := by
  refine Set.disjoint_left.mpr fun k hi' hj' => hj ?_
  rw [cell_eq hi',← cell_eq hj']
  exact ⟨hi,fun ⟨_,hx,hh⟩ => hh hx.2⟩

omit [Fintype I] in
theorem plane_rigidity (hp : finrank F₃ P = 1)
    (hu : finrank F₃ U = 2) (hv : finrank F₃ V' = 2)
    (hp' : P ≤ U) (hp'' : P ≤ V') (hUV : U ≠ V') : U ⊓ V' = P := by
  refine (Submodule.eq_of_le_of_finrank_le (le_inf hp' hp'') ?_).symm
  by_contra! hh
  have he : U ⊓ V' = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact hUV (Submodule.eq_of_le_of_finrank_eq (he.ge.trans inf_le_right) (hu.trans hv.symm))

namespace PencilData

variable (h : (PencilData a b c t t P Q L)) (ht : (t.ncard = 12))
include h ht

theorem cell_profile (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) :
    (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) ≤ 2 ∧ (cell b (rectangle Q L) i).ncard = 2 * (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + 1 ∧ width c (cell b (rectangle Q L) i) = (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + 1 ∧
    finrank F₃ (hull c (cell b (rectangle Q L) i) ⊔ (byCols P) : Family F₃) = (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) + 4 := by
  have hh : 11 ≤ t.ncard := by omega
  have hu := h.sizes hh hi ha
  rw [Set.sdiff_self,Set.union_empty] at hu
  have := h.width_cell hh hi
  omega

theorem c_clear (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) : Disjoint (hull c (cell b (rectangle Q L) i)) (byCols P) := by
  have he := finrank_sup_add_finrank_inf_eq (hull c (cell b (rectangle Q L) i)) (byCols P)
  rw [cols_dim,h.line,← width] at he
  have := h.cell_profile ht hi ha
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

theorem c_plane (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) :
    ∃ U : Lines F₃, finrank F₃ U = 2 ∧ P ≤ U ∧ (perp (hull a (t \ (cell b (rectangle Q L) i)))) ≤ byCols U ∧ (hull c (cell b (rectangle Q L) i)) ≤ byCols U := by
  obtain ⟨U,hu,hp,hm,hc⟩ := h.recovered_plane (by omega) hi ha
  rw [Set.sdiff_self,Set.union_empty] at hc
  exact ⟨_,hu,hp,hm,le_sup_left.trans hc⟩

theorem identify_plane (hi : i ∈ t) (ha : 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i))) (hv : finrank F₃ V' = 2)
    (hp : P ≤ V') (hm : (perp (hull a (t \ (cell b (rectangle Q L) i)))) ≤ byCols V') : (hull c (cell b (rectangle Q L) i)) ≤ byCols V' := by
  obtain ⟨U,hu,hp',hm',hc⟩ := h.c_plane ht hi ha
  by_cases hn : U = V'
  · rwa [← hn]
  have he : (perp (hull a (t \ (cell b (rectangle Q L) i)))) ≤ (rectangle P (normal Q)) := by
    refine le_inf (fun X hx => mem_cols.mpr fun j => ?_) (h.cell_sub hi)
    rw [← plane_rigidity h.line hu hv hp' hp hn]
    exact ⟨mem_cols.mp (hm' hx) j,mem_cols.mp (hm hx) j⟩
  have := finrank_mono he
  have := h.cell_level (by omega) hi
  have := h.fixed_dim;omega

theorem supported_read (hi : i ∈ t) (hG : G ⊆ (cell b (rectangle Q L) i)) :
    readWidth a (perp (byCols Q)) G ≤ readWidth a (perp (hull a (t \ (cell b (rectangle Q L) i)))) G := by
  refine finrank_mono (show (perp (byCols Q)).map (words a G) ≤ (perp (hull a (t \ (cell b (rectangle Q L) i)))).map (words a G) from ?_)
  rintro _ ⟨X,hx,rfl⟩
  obtain ⟨V,_,hv,hv'⟩ := isolate (h.inside i) (h.tight (by omega) hi).2 X hx
  exact ⟨V,mem_perp_hull.mpr (fun j hj => not_ne_iff.mp fun hn => hj.2 (hv ⟨hn,hj.1⟩)),
    funext fun j => hv' j (hG j.property)⟩

theorem complementary_rank (hi : i ∈ t) (hG : G ⊆ (cell b (rectangle Q L) i)) :
    width c (cell b (rectangle Q L) i) + readWidth a (perp (byCols Q)) G ≤ G.ncard + width c ((cell b (rectangle Q L) i) \ G) := by
  obtain ⟨Y,hy,hy'⟩ := h.support.ge hi
  have hh : t \ (t \ G) = G := Set.sdiff_sdiff_cancel_left (hG.trans (h.inside i))
  have hl := h.formula.cycle.read_orth hy (cols_sends (show (rectangle Q L) ≤ (byCols Q) from inf_le_left))
    ((seen_active _ hy).trans h.support.le) (hh.le.trans (hG.trans (cell_seen hy hy')))
    (B := perp (hull c ((cell b (rectangle Q L) i) \ G))) (perp_anti (h.through_rest hi)) (by
      intro Z hz X hx j hj
      by_cases hg : j ∈ (cell b (rectangle Q L) i)
      · rw [mem_perp_hull.mp hz j ⟨hg,hj.2⟩,zero_mul]
      rw [mem_perp_hull.mp hx j ⟨hj.1,hg⟩,mul_zero])
  rw [hh] at hl
  have hm := dim_shortened c (cell b (rectangle Q L) i) ((cell b (rectangle Q L) i) \ G)
  rw [Set.sdiff_sdiff_cancel_left hG,← readWidth] at hm
  have := h.supported_read ht hi hG;omega

theorem rest_excess (hi : i ∈ t) (ha : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) = 2) : (readWidth a (perp (byCols Q)) (t \ (cell b (rectangle Q L) i))) = 2 := by
  have he := Panel.read_extra a (byCols Q) (t \ (cell b (rectangle Q L) i))
  rw [inf_eq_right.mpr (h.through_rest hi),cols_dim,h.axis] at he
  have := h.read_rest (by omega) hi;omega

theorem rest_point (hi : i ∈ t) (ha : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) = 2) :
    ∃ j ∈ (t \ (cell b (rectangle Q L) i)), 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) j)) := by
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (show ¬ (t \ (cell b (rectangle Q L) i)) ⊆ (active a (perp (byCols Q)))ᶜ by
    rw [← read_zero,h.rest_excess ht hi ha];decide)
  rw [Set.mem_compl_iff,not_not,perp_cols] at hj'
  exact ⟨_,hj,h.positive hj.1 hj'⟩

theorem second_point (hi : i ∈ t) (ha : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) i)) = 2) (hj : j ∈ (t \ (cell b (rectangle Q L) i))) (hb : (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) j)) = 1) :
    ∃ k ∈ (t \ ((cell b (rectangle Q L) i) ∪ (cell b (rectangle Q L) j))), 1 ≤ (readWidth a (perp (byCols Q)) (cell b (rectangle Q L) k)) := by
  have hd := disjoint_cells (h.support.ge hj.1) hj.2
  have hg : (cell b (rectangle Q L) j) ⊆ (t \ (cell b (rectangle Q L) i)) := fun _ hk => ⟨h.inside _ hk,Set.disjoint_right.mp hd hk⟩
  have he := read_union a (perp (byCols Q)) (cell b (rectangle Q L) j) ((t \ (cell b (rectangle Q L) i)) \ (cell b (rectangle Q L) j))
  rw [Set.union_sdiff_cancel hg,Set.sdiff_sdiff, h.rest_excess ht hi ha,hb] at he
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp (show ¬ (t \ ((cell b (rectangle Q L) i) ∪ (cell b (rectangle Q L) j))) ⊆ (active a (perp (byCols Q)))ᶜ by rw [← read_zero];omega)
  rw [Set.mem_compl_iff,not_not,perp_cols] at hk'
  exact ⟨_,hk,h.positive hk.1 hk'⟩

end PencilData

namespace Selected

variable (h : (Selected a b c s P γ Q))
include h

def sheet : PencilData a b c (h.slab) (h.slab) P Q (h.carrier) where
  toRecovery := h.data.toRecovery
  caps := h.strong
  count := h.count
  plane := h.pencil.1
  support := h.data.support.trans h.all
  scope := Set.Subset.refl _
  size := h.twelve.le
  varying := h.wide
  live := fun _ => h.nonzero

abbrev bunch (i : I) := cell b (h.base) i
abbrev toll (i : I) := readWidth a (perp (byCols Q)) (h.bunch i)

theorem inside (i : I) : (h.bunch i) ⊆ (h.slab) := h.sheet.inside i
theorem self (hi : i ∈ (h.slab)) : i ∈ (h.bunch i) := h.sheet.self hi
theorem apart_cells (hj : j ∈ ((h.slab) \ (h.bunch i))) : Disjoint (h.bunch i) (h.bunch j) := disjoint_cells (h.sheet.support.ge hj.1) hj.2

theorem profile (hi : i ∈ (h.slab)) (ha : 1 ≤ (h.toll i)) :
    (h.toll i) ≤ 2 ∧ (h.bunch i).ncard = 2 * (h.toll i) + 1 ∧ width c (h.bunch i) = (h.toll i) + 1 ∧
    finrank F₃ ((hull c (h.bunch i)) ⊔ (byCols P) : Family F₃) = (h.toll i) + 4 :=
  h.sheet.cell_profile h.twelve hi ha

theorem five_size (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) : (h.bunch i).ncard = 5 :=
  (h.profile hi (by omega)).2.1.trans (by rw [ha])

theorem choose_plane (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) :
    ∃ U : Lines F₃, (finrank F₃ U = 2) ∧ (P ≤ U) ∧ ((hull c (h.bunch i)) ≤ byCols U) := by
  obtain ⟨U,hu,hp,_,hc⟩ := h.sheet.c_plane h.twelve hi (show 1 ≤ (h.toll i) by omega)
  exact ⟨_,hu,hp,hc⟩

theorem capacity (hu : (finrank F₃ U = 2)) (hp : (P ≤ U)) (hg : G ⊆ (h.slab)) (hc : hull c G ≤ (byCols U)) :
    G.ncard ≤ 5 := by
  have he : hull (flipList c) (G ∪ (h.grid.off)) ≤ byRows U := by
    rw [turn_hull,← turn_cols];apply flip_subset
    rw [hull_union_eq,h.quiet_span];exact sup_le hc (cols_sub hp)
  have := h.strong.physical8 h.formula.cycle.cycle.flip hu he
  rw [Set.ncard_union_eq (h.outside.mono_left hg),h.three_quiet] at this
  omega

theorem exhaust (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) (hu : (finrank F₃ U = 2))
    (hp : (P ≤ U)) (hc : ((hull c (h.bunch i)) ≤ byCols U)) (hj : j ∈ (h.slab)) (hz : c j ∈ (byCols U)) : j ∈ (h.bunch i) := by
  by_contra hn
  have ht := h.capacity hu hp (Set.insert_subset hj (h.inside i))
    (hull_le.mpr fun k hk => hk.elim (fun he => (show k = j from he).symm ▸ hz)
      (fun he => hc (mem_hull c he)))
  rw [Set.ncard_insert_of_notMem hn, h.five_size hi ha] at ht;omega

theorem residual_dim : finrank F₃ (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃) = 2 := by
  have hh := Panel.read_extra c (byCols P) (h.grid.g Q)
  have he := h.grade
  rw [h.Wrank,vRank] at he;rw [h.free] at hh
  omega

theorem spread (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) : ((h.bunch i) ∩ (h.grid.g Q)).ncard ≤ 1 := by
  obtain ⟨U,hu,hp,hc⟩ := h.choose_plane hi ha
  have hg : ((h.bunch i) ∩ (h.grid.g Q)) ⊆ (h.grid.g Q) := Set.inter_subset_right
  have ht := h.exact_c h.five h.qp hg
  have hw : (hull c ((h.bunch i) ∩ (h.grid.g Q))) ≤ (hull c (h.bunch i)) := hull_mono _ Set.inter_subset_left
  have hd : (hull c ((h.bunch i) ∩ (h.grid.g Q))) ⊓ (byCols P) = ⊥ :=
    disjoint_iff.mp ((h.sheet.c_clear h.twelve hi (show 1 ≤ (h.toll i) by omega)).mono_left hw)
  have hm : (hull c ((h.bunch i) ∩ (h.grid.g Q))) ⊔ (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃) ≤ (hull c (h.grid.g Q)) := sup_le (hull_mono c hg) inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (hull c ((h.bunch i) ∩ (h.grid.g Q))) (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃)
  have he : (hull c ((h.bunch i) ∩ (h.grid.g Q))) ⊓ (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃) = ⊥ := le_bot_iff.mp (le_trans (inf_le_inf_left _ inf_le_right) hd.le)
  rw [he,finrank_bot,h.residual_dim,← width,ht.1] at hh
  by_contra! h2
  have hy : (hull c (h.grid.g Q)) ≤ (byCols U) := by
    have := h.free
    exact (Submodule.eq_of_le_of_finrank_le hm (by rw [← width];omega)).ge.trans
      (sup_le (hw.trans hc) (inf_le_right.trans (cols_sub hp)))
  have ht' : (h.grid.g Q) ⊆ (h.bunch i) := fun j hj => h.exhaust hi ha hu hp hc (.inr hj) (hy (mem_hull _ hj))
  have hz : (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃) ≤ (hull c (h.bunch i)) ⊓ (byCols P) := inf_le_inf_right _ (hull_mono c ht')
  have hf := finrank_mono hz
  rw [h.residual_dim,disjoint_iff.mp (h.sheet.c_clear h.twelve hi (show 1 ≤ (h.toll i) by omega)),finrank_bot] at hf
  omega

theorem paired (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) (hj : j ∈ ((h.slab) \ (h.bunch i))) (hb : (h.toll j) = 2) :
    ((h.bunch i) ∩ (h.grid.g Q)).ncard = 1 ∧ ((h.bunch j) ∩ (h.grid.g Q)).ncard = 1 ∧ (sᶜ) ⊆ ((h.bunch i) ∪ (h.bunch j)) := by
  have hh : ((h.bunch i) ∪ (h.bunch j)).ncard = 10 := by
    rw [Set.ncard_union_eq (h.apart_cells hj),h.five_size hi ha,h.five_size hj.1 hb]
  have he := Set.ncard_union_add_ncard_inter ((h.bunch i) ∪ (h.bunch j)) (h.grid.g Q)
  rw [Set.union_inter_distrib_right] at he
  have ht := Set.ncard_union_le ((h.bunch i) ∩ (h.grid.g Q)) ((h.bunch j) ∩ (h.grid.g Q))
  have := h.spread hi ha
  have := h.spread hj.1 hb
  have hl : ((h.bunch i) ∪ (h.bunch j)) ∪ (h.grid.g Q) ⊆ (h.slab) :=
    Set.union_subset (Set.union_subset (h.inside _) (h.inside _)) Set.subset_union_right
  have := Set.ncard_mono hl;have := h.twelve;have := h.cardinal
  have hm := Set.eq_of_subset_of_ncard_le hl (by omega)
  exact ⟨by omega,by omega,fun _ hd => (hm.ge (.inl hd)).resolve_right fun hn => hd hn.1⟩

theorem single_out (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) (hj : j ∈ ((h.slab) \ (h.bunch i)))
    (hu : (finrank F₃ U = 2)) (hp : (P ≤ U)) (hc : ((hull c (h.bunch i)) ≤ byCols U)) : c j ∉ (byCols U) :=
  fun hn => hj.2 (h.exhaust hi ha hu hp hc hj.1 hn)

theorem split_direct (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) (hj : j ∈ ((h.slab) \ (h.bunch i))) (_hb : (h.toll j) = 2)
    (hv : finrank F₃ V' = 2) (hp : P ≤ V') (hc : (hull c (h.bunch j)) ≤ (byCols V')) :
    Disjoint (hull c (h.bunch i)) (byCols V') := by
  obtain ⟨U,hu,hp',hc'⟩ := h.choose_plane hi ha
  have hn : U ≠ V' := by
    intro he
    rw [he] at hc'
    exact h.single_out hi ha hj hv hp hc' (hc (mem_hull c (h.self hj.1)))
  have he := plane_rigidity h.line hu hv hp' hp hn
  have hd := h.sheet.c_clear h.twelve hi (show 1 ≤ (h.toll i) by omega)
  apply Submodule.disjoint_def.mpr
  intro X hx hx'
  refine Submodule.disjoint_def.mp hd X hx (mem_cols.mpr fun m => ?_)
  rw [← he];exact ⟨mem_cols.mp (hc' hx) m,mem_cols.mp hx' m⟩

theorem four_span (hi : i ∈ (h.slab)) (ha : (h.toll i) = 2) (hj : j ∈ ((h.slab) \ (h.bunch i))) (hb : (h.toll j) = 2)
    (hv : finrank F₃ V' = 2) (hp : P ≤ V') (hc : (hull c (h.bunch j)) ≤ (byCols V'))
    (hk : k ∈ ((h.bunch i) ∩ (h.grid.g Q))) : (hull c (h.grid.g Q)) ≤ F₃ ∙ c k ⊔ (byCols V') := by
  obtain ⟨l,hl⟩ := (Set.ncard_pos (s := ((h.bunch j) ∩ (h.grid.g Q)))).mp (show 0 < ((h.bunch j) ∩ (h.grid.g Q)).ncard by rw [(h.paired hi ha hj hb).2.1];decide)
  have he := h.split_direct hi ha hj hb hv hp hc
  have hn : c k ∉ (byCols V') := fun hn => h.nonzero (h.inside _ hk.1)
    ((Submodule.disjoint_def.mp he _ (mem_hull _ hk.1) hn).symm ▸ zero_mem _)
  have hh : (hull c (h.grid.g Q) ⊓ (byCols P) : Family F₃) < (hull c (h.grid.g Q)) ⊓ (byCols V') := ⟨inf_le_inf_left _ (cols_sub hp),
    fun he => h.nonzero (h.inside _ hl.1) (he ⟨mem_hull _ hl.2,hc (mem_hull _ hl.1)⟩).2⟩
  have hl' : (hull c (h.grid.g Q)) ⊓ (byCols V') < F₃ ∙ c k ⊔ ((hull c (h.grid.g Q)) ⊓ (byCols V')) := by
    refine ⟨le_sup_right,fun he => hn (he (mem_sup_left (mem_span_singleton_self _))).2⟩
  have hh' := Submodule.finrank_lt_finrank_of_lt hh
  have hh'' := Submodule.finrank_lt_finrank_of_lt hl'
  have := h.residual_dim
  have hu : F₃ ∙ c k ⊔ ((hull c (h.grid.g Q)) ⊓ (byCols V')) = (hull c (h.grid.g Q)) := Submodule.eq_of_le_of_finrank_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull _ hk.2)) inf_le_left)
    (by rw [← width,h.free];omega)
  exact hu.ge.trans (sup_le_sup_left inf_le_right (F₃ ∙ c k))

end Selected

structure Marked (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (γ : V F₃)
    (Q : Lines F₃) (p : V F₃) (i : I) (A : Set I) : Prop extends Selected a b c s P γ Q where
  p0 : p ≠ 0
  perpendicular : p ∈ normal P
  index : i ∈ A
  sizeA : A.ncard = 3
  atomic : hull a A = byRows (F₃ ∙ p)
  inD : A ⊆ sᶜ
  same : A ⊆ toSelected.bunch i

namespace Selected

variable (h : (Selected a b c s P γ Q))
include h

theorem single_atom (H : (Axes a b c s P γ x y p q)) (hw : (wt c (dy x p) = 3)) (hi : i ∈ (seen c (dy x p))) : (seen c (dy x p)) ⊆ (h.bunch i) := by
  have he : (hull b (seen c (dy x p))) = (byCols (F₃ ∙ x)) := (Submodule.eq_of_le_of_finrank_le H.true_left
    (by rw [cols_dim,finrank_span_singleton H.long.1,← width]
        exact (width_le _ _).trans hw.le)).symm
  have hu : readWidth b (h.base) (seen c (dy x p)) ≤ 1 := by
    refine (read_subspace b (seen c (dy x p)) (show (h.base) ≤ (byCols Q) from inf_le_left)).trans ?_
    have ht := Panel.read_extra b (perp (byCols Q)) (seen c (dy x p))
    rw [perp_perp,he,perp_cols,← rectangle,line_rect (finrank_span_singleton H.long.1),plane_normal h.qp] at ht
    have := width_le b (seen c (dy x p))
    unfold wt at hw;omega
  have hl : (seen c (dy x p)) ⊆ active b (h.base) := (H.left_sub.trans Set.subset_union_left).trans h.sheet.support.ge
  exact fun _ hj => Panel.read_single (hl hi) hi hu ⟨hj,hl hj⟩

theorem marked : ∃ p i A, Marked a b c s P γ Q p i A := by
  obtain ⟨x,y,p,q,H,hw⟩ := h.axis_atom
  have hm : (hull a (seen c (dy x p))) = (byRows (F₃ ∙ p)) := (Submodule.eq_of_le_of_finrank_le H.true_right
    (by rw [rows_dim,finrank_span_singleton H.short.1,← width]
        exact (width_le _ _).trans hw.le)).symm
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := (seen c (dy x p)))).mp (by change 0 < wt c (dy x p);omega)
  exact ⟨p,i,_,h,H.short.1,H.on_left,hi,hw,hm,H.left_sub,h.single_atom H hw hi⟩

end Selected

namespace Marked

variable (h : (Marked a b c s P γ Q p i G))
include h

theorem vertex : i ∈ (h.slab) := .inl (h.inD h.index)

theorem p_plane : finrank F₃ (normal (F₃ ∙ p)) = 2 := plane_normal (finrank_span_singleton h.p0)

theorem p_le : P ≤ (normal (F₃ ∙ p)) := by
  intro u hu
  refine normal_mem.mpr ?_
  rintro _ hw
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hw
  rw [dotProduct_smul,dotProduct_comm u p,normal_mem.mp h.perpendicular _ hu,smul_zero]

theorem atomic_read : (readWidth a (perp (byCols Q)) G) = 2 := by
  have he := Panel.read_extra a (byCols Q) G
  obtain ⟨q,hq,hq'⟩ := axis h.qp
  have hd : finrank F₃ ((byCols Q) ⊓ (byRows (F₃ ∙ p)) : Family F₃) = 1 := by rw [hq'];exact line_cross hq h.p0
  rw [h.atomic,inf_comm,hd] at he
  have := width_le a G;have := h.sizeA
  have hh : width a G = 3 := by rw [width,h.atomic,rows_dim,finrank_span_singleton h.p0]
  omega

theorem high : (h.toll i) = 2 := by
  have ht : 2 ≤ (h.toll i) := h.atomic_read.ge.trans (read_mono _ _ h.same)
  exact ((h.profile h.vertex (by omega)).1).antisymm ht

theorem spare_rank : 2 ≤ width c ((h.bunch i) \ G) := by
  have he := h.sheet.complementary_rank h.twelve h.vertex h.same
  change width c (h.bunch i) + (readWidth a (perp (byCols Q)) G) ≤ G.ncard + width c ((h.bunch i) \ G) at he
  have hh := h.high
  have := h.profile h.vertex (by omega)
  have := h.sizeA
  have := h.atomic_read;omega

theorem other (hj : j ∈ ((h.slab) \ (h.bunch i))) (ha : 1 ≤ (h.toll j)) : (hull c (h.bunch j)) ≤ (byCols (normal (F₃ ∙ p))) := by
  have ht : G ⊆ ((h.slab) \ (h.bunch j)) := fun _ hg => ⟨.inl (h.inD hg),Set.disjoint_left.mp (h.apart_cells hj) (h.same hg)⟩
  have hu : (perp (hull a ((h.slab) \ (h.bunch j)))) ≤ (byCols (normal (F₃ ∙ p))) := by
    rw [← perp_rows,← h.atomic]
    exact perp_anti (hull_mono a ht)
  exact h.sheet.identify_plane h.twelve hj.1 ha h.p_plane h.p_le hu

theorem second : ∃ j ∈ ((h.slab) \ (h.bunch i)), (h.toll j) = 2 := by
  obtain ⟨j,hj,hj'⟩ := h.sheet.rest_point h.twelve h.vertex h.high
  change j ∈ ((h.slab) \ (h.bunch i)) at hj
  change 1 ≤ (h.toll j) at hj'
  have hu := h.profile hj.1 hj'
  by_cases hh : (h.toll j) = 2
  · exact ⟨_,hj,hh⟩
  obtain ⟨k,hk,hk'⟩ := h.sheet.second_point h.twelve h.vertex h.high hj
    (show (h.toll j) = 1 by omega)
  change k ∈ (h.slab) \ ((h.bunch i) ∪ (h.bunch j)) at hk
  change 1 ≤ (h.toll k) at hk'
  have hk₁ : k ∈ ((h.slab) \ (h.bunch i)) := ⟨hk.1,fun hn => hk.2 (.inl hn)⟩
  have hk₂ : k ∈ ((h.slab) \ (h.bunch j)) := ⟨hk.1,fun hn => hk.2 (.inr hn)⟩
  have hc : hull c ((h.bunch j) ∪ (h.bunch k)) ≤ (byCols (normal (F₃ ∙ p))) := by
    rw [hull_union_eq];exact sup_le (h.other hj hj') (h.other hk₁ hk')
  have ht := h.capacity h.p_plane h.p_le (Set.union_subset (h.inside _) (h.inside _)) hc
  rw [Set.ncard_union_eq (h.apart_cells hk₂)] at ht
  have := h.profile hk.1 hk'
  omega

theorem unique_spare {m : I} (hk : k ∈ ((h.bunch i) ∩ (h.grid.g Q))) (hl : l ∈ ((h.bunch i) \ G)) (hlk : l ≠ k)
    (hm : m ∈ ((h.bunch i) \ G)) (hml : m ≠ l) : m = k := by
  have hk' : k ∈ ((h.bunch i) \ G) := ⟨hk.1,fun hn => h.inD hn hk.2.1⟩
  have he : ((h.bunch i) \ G).ncard = 2 := by rw [Set.ncard_sdiff h.same,h.five_size h.vertex h.high,h.sizeA]
  have hh : ((h.bunch i) \ G) = {l,k} := (Set.eq_of_subset_of_ncard_le (Set.insert_subset hl
    (Set.singleton_subset_iff.mpr hk')) (by rw [Set.ncard_pair hlk,he])).symm
  rw [hh] at hm
  exact hm.resolve_left hml

theorem hits (hl : l ∈ ((h.bunch i) \ G)) : ∃ X ∈ (byCols (normal (F₃ ∙ p))), l ∈ seen a X := by
  by_contra! hno
  have hu : a l ∈ perp (byCols (normal (F₃ ∙ p))) := mem_perp.mpr fun X hx => not_ne_iff.mp (hno _ hx)
  rw [perp_cols,normal_normal] at hu
  have he : hull a (insert l G) ≤ (byRows (F₃ ∙ p)) := by
    refine hull_le.mpr fun m hm => hm.elim ?_ (fun hg => h.atomic.le (mem_hull _ hg))
    exact fun h => (show m = l from h).symm ▸ hu
  have ht := Residual.row_cap h.formula h.count
    (finrank_span_singleton h.p0) he
  rw [Set.ncard_insert_of_notMem hl.2,h.sizeA] at ht;omega

theorem last_label (hj : j ∈ ((h.slab) \ (h.bunch i))) (hb : (h.toll j) = 2) (hk : k ∈ ((h.bunch i) ∩ (h.grid.g Q)))
    (hl : l ∈ ((h.bunch i) \ G)) : c l ∈ F₃ ∙ c k := by
  by_cases hn : l = k
  · rw [hn];exact mem_span_singleton_self _
  have hc := h.other hj (by omega)
  have he := h.split_direct h.vertex h.high hj hb h.p_plane h.p_le hc
  have hf := h.four_span h.vertex h.high hj hb h.p_plane h.p_le hc hk
  obtain ⟨X,hx,hx'⟩ := h.hits hl
  obtain ⟨Y,hy,hy'⟩ := h.sheet.support.ge (h.inside i hl.1)
  have hv : c l ∈ F₃ ∙ c k ⊔ (byCols (normal (F₃ ∙ p))) := by
    refine contribution h.formula ⟨hx',hy'⟩ (mem_sup_right (cols_sends le_rfl hx _)) ?_
    intro m hm hm'
    rcases h.sheet.support.le (seen_active b hy hm.2) with hd|hg
    · rcases (h.paired h.vertex h.high hj hb).2.2 hd with hu | hu
      · have ht : m ∉ G := by
          intro hmG
          have hp : X ∈ perp (hull a G) := by rw [h.atomic,perp_rows];exact hx
          exact hm.1 (mem_perp_hull.mp hp _ hmG)
        rw [h.unique_spare hk hl hn ⟨hu,ht⟩ hm']
        exact mem_sup_left (mem_span_singleton_self _)
      exact mem_sup_right (hc (mem_hull _ hu))
    exact hf (mem_hull _ hg)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_sup.mp hv
  have ha : A ∈ (hull c (h.bunch i)) := (span_singleton_le_iff_mem _ _).mpr (mem_hull c hk.1) hA
  have hb' : B ∈ (hull c (h.bunch i)) := by
    have := sub_mem (mem_hull c hl.1) ha
    rwa [← hAB,add_sub_cancel_left] at this
  rw [Submodule.disjoint_def.mp he _ hb' hB,add_zero] at hAB
  rwa [← hAB]

theorem impossible : False := by
  obtain ⟨j,hj,hb⟩ := h.second
  obtain ⟨k,hk⟩ := (Set.ncard_pos (s := ((h.bunch i) ∩ (h.grid.g Q)))).mp (by
    rw [(h.paired h.vertex h.high hj hb).1];decide)
  have he := finrank_mono (show (hull c ((h.bunch i) \ G)) ≤ F₃ ∙ c k from
    hull_le.mpr fun _ hl => h.last_label hj hb hk hl)
  have hc : c k ≠ 0 := fun he => h.nonzero (h.inside i hk.1) (he.symm ▸ zero_mem _)
  rw [finrank_span_singleton hc,← width] at he
  have := h.spare_rank;omega

end Marked

theorem Frame.impossible (h : (Frame a b c s P γ)) : False := by
  obtain ⟨Q,hQ,hg⟩ := h.has_four
  have H : (Selected a b c s P γ Q) := ⟨h,hQ,hg⟩
  obtain ⟨_,_,_,ha⟩ := H.marked
  exact ha.impossible

theorem seven (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (ht : hull a t ≤ byRows P) : t.ncard ≤ 7 := by
  have := hc.physical8 hf hp ht
  by_contra! hh
  obtain ⟨_,h⟩ := framed hc hn hf hp ht (by omega)
  exact h.impossible

theorem fifteen (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (hf : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S)
    (hs : active a S ⊆ s) : 15 ≤ s.ncard := by
  by_contra! hh
  have := hc.four14 hf hp hl hd (Set.Subset.refl _)
  have := Set.ncard_mono hs
  have he : finrank F₃ S = 4 := by
    by_contra hn
    have := hc.five17 hf hp hl (by omega) hs;omega
  obtain ⟨D,_,hv,hD⟩ := physical_eight hc hn hf hp hl he rfl (by omega)
  have ht := flip_subset hD
  rw [← turn_hull,turn_cols] at ht
  have := seven hc hn hf.cycle.cycle.flip hp ht;omega

/-- All estimates required from the analysis of a physical eight. -/
theorem limits (hc : CqCaps I) (hn : Fintype.card I ≤ 22) : RtCaps I where
  toCqCaps := hc
  physical := seven hc hn
  four15 := fifteen hc hn

end

end Lemmata.MatmulRank23.Ternary.Rt
