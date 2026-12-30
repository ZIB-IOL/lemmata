module

public import Lemmata.MatmulRank23.Ternary.RulingExtension2
public import Lemmata.MatmulRank23.Ternary.RulingPairs

/-!
# A ruling with one extra direction (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Panel

open Five Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I} {i j k : I}
variable {d e : I → M K} {v w f m n l g : Set I}

namespace Three

variable (D : Three a b c d e u s t v w f n m l P Q L)
include D

theorem finish : False := by
  obtain ⟨i,hi,hif⟩ := D.active_mark
  obtain ⟨B,hB,hu,hb⟩ := D.beta
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [D.outer.right];decide)
  have he := D.aligned hB hb hx hx'
  let H := hull d (f ∪ l) ⊓ perp (byRows B)
  have hid : hull id (H : Set (M K)) = H := le_antisymm
    (hull_le.mpr fun _ h => h) (fun _ h => mem_hull id h)
  have hh (Y : M K) (hY : Y ∈ perp (hull id (H : Set (M K)))) (r : V K) (hr : r ∈ Q) :
      r ᵥ* Y ∈ B := by
    have hg : perp H = perp (hull d (f ∪ l)) ⊔ byRows B := by
      conv_rhs => rw [← perp_perp (_ ⊔ _),perp_join,perp_perp]
    rw [hid,hg] at hY
    obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp hY
    rw [vecMul_add]
    refine add_mem (he.le (D.shadow_moving hx hU hr)) ?_
    rw [vecMul_eq_sum]
    exact sum_mem fun j _ => smul_mem _ _ (hV j)
  have ht := row_measure id (H : Set (M K)) D.outer.right hq hq0
    (fun Y h => hh Y h q hq) (fun Y h _ => hh Y h)
  rw [width,hid,hB] at ht
  have hf := D.beta_spread hB hu hi (fun _ => D.quiet_cells hi hif)
  have hw := read_extra d (perp (byRows B)) (f ∪ l)
  rw [perp_perp] at hw
  have := D.stiff
  have := width_union d f l
  unfold H at ht
  omega

end Three

theorem Collected.no_three (D : Collected a b c d e u s t P Q L)
    (h : (t ∩ {j | e j ∈ byCols L}).ncard = 3) : False := by
  let v := off e t L
  let w := t \ v
  let f := flags e t P
  let n := v \ f
  let m := n ∩ active a (rectangle L Q)
  have he : w = t ∩ {j | e j ∈ byCols L} := by ext;simp [w,v]
  exact Three.finish (show Three a b c d e u s t v w f n m (n \ m) P Q L from
    ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,by rw [he,h]⟩)

theorem Collected.two_special (D : Collected a b c d e u s t P Q L) :
    (t ∩ {j | e j ∈ byCols L}).ncard = 2 := by
  have := D.special_bound
  exact by_contra fun hn => D.no_three (by omega)

end

end Lemmata.MatmulRank23.Ternary.Panel

namespace Lemmata.MatmulRank23.Ternary.Twin.Chart

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype I]
    {i j d e : I} {x y : K} {u v : V K}
    (C : Chart K I E)

namespace Narrow

variable {C : Chart K I E} {φ : V K →ₗ[K] K} (H : Narrow C φ)
include H

variable [FiniteDimensional K E]

omit [FiniteDimensional K E] in
theorem compare (hi : C.ordinary i) (hj : C.ordinary j) :
    ∃ x : K, C.k j • C.c j = x • C.k i • C.c i ∧
      C.l j • C.c j = x • C.l i • C.c i ∧ C.l j * C.q j = x * (C.l i * C.q i) := by
  obtain ⟨x,hx⟩ := mem_span_singleton.mp
    (line_of_mem H.range.le (smul_mem _ (C.k i) (C.onB hi.1))
      (smul_ne_zero hi.1 hi.2) (smul_mem _ (C.k j) (C.onB hj.1)))
  have hw : C.w j - x • C.w i ∈ C.B.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,← C.first,← C.first,hx,sub_self]
  have hD : C.shiftedD φ (C.w j - x • C.w i) = 0 := (H.flat hw).1.2
  have hQ : C.shiftedQ φ (C.w j - x • C.w i) = 0 := (H.flat hw).2
  rw [map_sub,map_smul,← H.flat_D hi.1,← H.flat_D hj.1] at hD
  rw [map_sub,map_smul,← H.flat_Q hi.1,← H.flat_Q hj.1,smul_eq_mul] at hQ
  exact ⟨x,hx.symm,sub_eq_zero.mp hD,sub_eq_zero.mp hQ⟩

theorem scalar :
    ∃ z : K, z ≠ 0 ∧ ∀ j, C.ordinary j → C.l j = z * C.k j := by
  obtain ⟨i,hi,hl⟩ := H.mixed
  refine ⟨C.l i / C.k i,div_ne_zero hl hi.1,fun j hj => ?_⟩
  obtain ⟨x,hx,hy,_⟩ := H.compare hi hj
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_right hj.2
  rw [sub_smul,hy,← smul_smul,hx,smul_comm (C.l i / C.k i),smul_smul
    (C.l i / C.k i),div_mul_cancel₀ _ hi.1,sub_self]

theorem second (hi : C.ordinary i) : C.l i ≠ 0 := by
  obtain ⟨z,hz,he⟩ := H.scalar
  rw [he i hi]
  exact mul_ne_zero hz hi.1

theorem ratio_q (hi : C.ordinary i) (hj : C.ordinary j) :
    C.q i • C.c j = C.q j • C.c i := by
  obtain ⟨x,_,hy,hq⟩ := H.compare hi hj
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left (H.second hj)
  rw [smul_sub,smul_comm (C.l j) (C.q i),hy,smul_smul (C.l j),hq]
  module

theorem ordinary_clear (hi : C.ordinary i) : C.q i = 0 := by
  by_contra hn
  let y := (C.q i)⁻¹ • C.c i
  let F := (C.Uq.smulRight y).prod ((C.Tq.smulRight y).prod LinearMap.id)
  have he := H.triple (S := F.range) (fun j hj => by
    have hc : C.c j = C.q j • y := by
      unfold y
      rw [smul_comm,← H.ratio_q hi hj,inv_smul_smul₀ hn]
    refine ⟨C.w j,?_⟩
    change (C.Uq (C.w j) • y,C.Tq (C.w j) • y,C.w j) = C.col j
    rw [col,hc,← C.left_q,← C.right_q,smul_smul (C.r j),smul_smul (C.s j)])
  have := F.finrank_range_le
  rw [C.plane] at this
  omega

end Narrow

def silent := C.Uq.ker ⊓ C.Tq.ker

def sheet := C.B.range.prod (C.B.range.prod C.silent)

def goal := K ∙ C.f ⊔ K ∙ C.h

def rule (φ : V K →ₗ[K] K) (z : K) : V K × V K × E →ₗ[K] V K :=
  LinearMap.coprod (-z • LinearMap.id)
    (LinearMap.coprod LinearMap.id (z • C.X - C.shiftedY φ))

namespace Narrow

variable {C : Chart K I E} {φ : V K →ₗ[K] K} (H : Narrow C φ)
include H

variable [FiniteDimensional K E]

theorem silent_proper : finrank K C.silent ≤ 1 := by
  obtain ⟨i,hi⟩ := C.flag
  have he : C.w i ∉ C.silent := by
    intro hn
    have hr : C.r i = 0 := (mul_eq_zero.mp ((C.left_q i).trans hn.1)).resolve_right hi
    have hs : C.s i = 0 := (mul_eq_zero.mp ((C.right_q i).trans hn.2)).resolve_right hi
    obtain ⟨hk,hl⟩ := C.marked i hr hs
    have hc : C.c i ≠ 0 := fun h => hl (H.left (i := i) ⟨hk,h⟩).2.1
    exact hi (H.ordinary_clear ⟨hk,hc⟩)
  have := Submodule.finrank_le (C.silent ⊔ K ∙ C.w i)
  rw [dim_extend he,C.plane] at this
  omega

theorem sheet_dim : finrank K C.sheet ≤ 3 := by
  rw [sheet,prod_dim,prod_dim,H.range]
  have := H.silent_proper
  omega

theorem sheet_col (hi : C.ordinary i) : C.col i ∈ C.sheet := by
  have hc := C.onB hi.1
  have hr : C.Uq (C.w i) = 0 := by rw [← C.left_q,H.ordinary_clear hi,mul_zero]
  have hs : C.Tq (C.w i) = 0 := by rw [← C.right_q,H.ordinary_clear hi,mul_zero]
  exact ⟨smul_mem _ _ hc,smul_mem _ _ hc,hr,hs⟩

omit [FiniteDimensional K E] in
theorem rule_mem (hi : C.ordinary i) (hl : C.l i = x * C.k i) :
    C.rule φ x (C.col i) ∈ C.goal := by
  have he := sub_mem (H := C.goal) (mem_sup_right (H.flat_Y hi.1))
    (mem_sup_left (smul_mem _ x (C.reach i)))
  convert he using 1
  change (-x) • (C.r i • C.c i) + (C.s i • C.c i + (x • C.X (C.w i) - C.shiftedY φ (C.w i))) = _
  rw [hl]
  module

theorem goal_range : C.B.range ≤ C.goal := by
  obtain ⟨z,_,hz⟩ := H.scalar
  let S := C.sheet ⊓ C.goal.comap (C.rule φ z)
  have hd := H.triple (S := S) fun i hi => ⟨H.sheet_col hi,H.rule_mem hi (hz i hi)⟩
  have he : S = C.sheet := Submodule.eq_of_le_of_finrank_le inf_le_left (H.sheet_dim.trans hd)
  intro x hx
  have hm : (0,x,0) ∈ C.sheet := ⟨zero_mem _,hx,zero_mem _⟩
  have hh : C.rule φ z (0,x,0) ∈ C.goal := (he.ge hm).2
  simpa [rule] using hh

theorem off_second (hi : C.off i) : C.s i • C.c i ∈ K ∙ C.h := by
  obtain ⟨j,hj⟩ := H.left_present (fun _ => H.sheet_col) H.sheet_dim
  obtain ⟨hw,hl,hw'⟩ := H.left hj
  have hh := C.pure_y H.mark hl
  have hz : C.shiftedY φ (C.w j) ∈ K ∙ C.h := by simpa [hj.2] using hh
  have he : C.shiftedY φ (C.w i) ∈ K ∙ C.h := by
    obtain ⟨x,hx⟩ := mem_span_singleton.mp (line_of_mem H.ker.le hw hw' (C.onW hi.1))
    rw [← hx,map_smul]
    exact smul_mem _ _ hz
  simpa using add_mem (C.pure_y H.mark hi.2) he

theorem second_live : ∃ j, C.rightOnly j ∧ C.s j ≠ 0 := by
  by_contra! h
  have he := C.axis' 0 C.goal fun i => by
    rw [LinearMap.zero_apply,sub_zero]
    rcases C.categories i with hi|hi|hi|hi
    · exact H.goal_range (smul_mem _ _ (C.onB hi.1))
    · exact H.goal_range (smul_mem _ _ (C.onB hi.1))
    · rw [h _ hi,zero_smul];exact zero_mem _
    exact mem_sup_right (H.off_second hi)
  have := two (K := K) C.f C.h
  unfold goal at he
  omega

theorem right_flag (hi : C.rightOnly i) : C.q i ≠ 0 := by
  intro hn
  obtain ⟨j,hj⟩ := C.flag
  have hw : C.w j ∈ C.B.ker := by
    rcases C.categories j with h|h|h|h
    · exact False.elim (hj (H.ordinary_clear h))
    · exact (H.left h).1
    · exact C.onW h.1
    exact C.onW h.1
  obtain ⟨x,hx⟩ := mem_span_singleton.mp
    (line_of_mem H.ker.le (C.onW hi.1) (H.right_live hi) hw)
  have hh : C.w i ∈ C.silent := by
    unfold silent
    simp only [Submodule.mem_inf,LinearMap.mem_ker,← C.left_q,← C.right_q,hn,mul_zero,and_self]
  have hw' : C.w j ∈ C.silent := hx ▸ smul_mem _ _ hh
  have hr : C.r j = 0 := (mul_eq_zero.mp ((C.left_q j).trans hw'.1)).resolve_right hj
  have hs : C.s j = 0 := (mul_eq_zero.mp ((C.right_q j).trans hw'.2)).resolve_right hj
  have hk := C.marked j hr hs
  have hc : C.c j ≠ 0 := fun h => hk.2 (H.left (i := j) ⟨hk.1,h⟩).2.1
  exact hj (H.ordinary_clear ⟨hk.1,hc⟩)

theorem off_first (hi : C.off i) : C.r i • C.c i ∈ C.goal := by
  by_cases hw : C.w i = 0
  · exact mem_sup_left (C.wings hi.1 hi.2 hw).1
  obtain ⟨j,hj,hs⟩ := H.second_live
  obtain ⟨x,hx⟩ := H.scale hi.1 hw hj.1
  have he := C.right_q j
  rw [hx,map_smul,← C.right_q] at he
  have hs' : C.s i ≠ 0 := by
    intro hn
    rw [hn,zero_mul,smul_zero] at he
    exact mul_ne_zero hs (H.right_flag hj) he
  exact mem_sup_right (smul_mem _ _ (((K ∙ C.h).smul_mem_iff hs').mp (H.off_second hi)))

end Narrow

theorem Narrow.impossible {C : Chart K I E} [FiniteDimensional K E]
    {φ : V K →ₗ[K] K} (H : Narrow C φ) : False := by
  obtain ⟨z,hz⟩ := H.right_line
  have he := C.both 0 (C.goal.prod C.goal ⊔ K ∙ (z.1,z.2.1)) fun i => by
    rw [LinearMap.zero_apply,sub_zero]
    by_cases hr : C.rightOnly i
    · obtain ⟨x,hx⟩ := mem_span_singleton.mp (hz _ hr)
      exact mem_sup_right (mem_span_singleton.mpr
        ⟨x,congrArg (fun y => (y.1,y.2.1)) hx⟩)
    apply mem_sup_left
    by_cases hk : C.k i = 0
    · have hi : C.off i := ⟨hk,by_contra fun hn => hr ⟨hk,hn⟩⟩
      exact ⟨H.off_first hi,mem_sup_right (H.off_second hi)⟩
    exact ⟨H.goal_range (smul_mem _ _ (C.onB hk)),H.goal_range (smul_mem _ _ (C.onB hk))⟩
  have hh := dim_join (C.goal.prod C.goal) (K ∙ (z.1,z.2.1))
  rw [prod_dim] at hh
  have := one K (z.1,z.2.1)
  have : finrank K C.goal ≤ 2 := two _ _
  omega

/-- The noninjective first relation cannot occur in a chart. -/
theorem low [FiniteDimensional K E] (hn : ¬ Function.Injective C.B) : False := by
  obtain ⟨φ,H⟩ := C.line hn
  by_cases h : C.null φ = ⊥
  · exact H.two_case h
  have hu : C.null φ ≤ C.B.ker := inf_le_left.trans inf_le_left
  have hh : finrank K (C.null φ) ≠ 0 := Submodule.finrank_eq_zero.not.mpr h
  have he := Submodule.eq_of_le_of_finrank_le hu (by rw [H.ker];omega)
  exact (show Narrow C φ from ⟨H,he.ge⟩).impossible

end

end Lemmata.MatmulRank23.Ternary.Twin.Chart

namespace Lemmata.MatmulRank23.Ternary.Panel

open Five Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I} {i j k : I}

/-- Partial output, holding the first test fixed. -/
def patch (a b c : I → M K) (X : M K) (v : Set I) : M K →ₗ[K] M K where
  toFun Y := ∑ i ∈ v.toFinset, (trace (a i * X)*trace (b i * Y)) • c i
  map_add' _ _ := by simp [mul_add,add_smul,sum_add_distrib]
  map_smul' r Y := by
    simp only [Matrix.mul_smul,trace_smul,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_smul_comm,smul_assoc]

theorem patch_add (hv : Disjoint s t) :
    patch a b c X (s ∪ t) Y = patch a b c X s Y + patch a b c X t Y := by
  simp only [patch,LinearMap.coe_mk,AddHom.coe_mk,Set.toFinset_union]
  exact sum_union (by
    simp only [Finset.disjoint_left,Set.mem_toFinset]
    exact Set.disjoint_left.mp hv)

theorem patch_close (h : Formula a b c)
    (hy : ∀ i ∈ seen b Y, i ∉ s → c i ∈ S) :
    X * Y - patch a b c X s Y ∈ S := by
  rw [h.output]
  simp only [patch,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← sum_sdiff_eq_sub (subset_univ s.toFinset)]
  refine sum_mem fun i hi => ?_
  by_cases h0 : trace (b i*Y) = 0
  · rw [h0,mul_zero,zero_smul];exact zero_mem _
  exact smul_mem _ _ (hy _ h0 (fun h => (mem_sdiff.mp hi).2 (idx_in h)))

theorem patch_range (a b c : I → M K) (X : M K) (s : Set I) (Y : M K) :
    patch a b c X s Y ∈ hull c s :=
  sum_mem fun _ h => smul_mem _ _ (mem_hull c (Set.mem_toFinset.mp h))

theorem patch_zero (hy : Y ∈ perp (hull b s)) :
    patch a b c X s Y = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [mem_perp_hull.mp hy _ (Set.mem_toFinset.mp hi),mul_zero,zero_smul]

omit [Fintype I] in
theorem separate_double (b : I → M K) (hs : readWidth b T s ≤ 1) (ht : readWidth b T t ≤ 1)
    (hd : 2 ≤ finrank K T) (he : readWidth b T (s ∪ t) = finrank K T) :
    T ≤ (T ⊓ perp (hull b s)) ⊔ (T ⊓ perp (hull b t)) := by
  apply (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_).ge
  have hh : T ⊓ perp (hull b s) ⊓ (T ⊓ perp (hull b t)) ≤ T ⊓ perp (hull b (s ∪ t)) := by
    rintro Y ⟨⟨hy,hys⟩,_,hyt⟩
    exact ⟨hy,mem_perp_hull.mpr fun i hi =>
      hi.elim (mem_perp_hull.mp hys _) (mem_perp_hull.mp hyt _)⟩
  have := finrank_mono hh
  have := finrank_sup_add_finrank_inf_eq (T ⊓ perp (hull b s)) (T ⊓ perp (hull b t))
  have := read_sum b T s
  have := read_sum b T t
  have := read_sum b T (s ∪ t)
  omega

section

variable {d e : I → M K} {v w : Set I} {B : Lines K}

namespace Collected

variable (D : Collected a b c d e u s t P Q L)
include D

theorem flag_where (hf : ∀j∈flags e t P, t∩cell a (rectangle P Q) j ⊆ v)
    (hy : Y ∈ perp (hull d v)) (hk : k ∈ flags c uᶜ P) (hky : k ∈ seen b Y) :
    ∃ i ∈ marked a e t P Q L, i ∈ flags e t P ∧ k ∈ cell a (rectangle P Q) i := by
  obtain ⟨hs,i,hi,hi'⟩ := D.carries_flag hk
  have he : i ∈ marked a e t P Q L := by
    refine ⟨hi.1,fun h => hi.2 (cols_sub D.line h),?_⟩
    by_contra! hno
    have hu : t ∩ cell a (rectangle P Q) i ⊆ off e t L := fun _ h => ⟨h.1,hno _ h⟩
    rw [← cell_eq hi'] at hu
    have h' := hf i hi
    rw [← cell_eq hi'] at h'
    have hb := (D.unmarked_cell hs hu).le.trans (hull_mono d h')
    exact hky (mem_perp'.mp hy _ (hb (mem_hull b (in_cell (D.outer.scope.ge hs)))))
  exact ⟨i,he,hi,(cell_eq hi').le (in_cell (D.outer.scope.ge hs))⟩

theorem flag_cell (hi : i ∈ marked a e t P Q L) (hi' : i ∈ flags e t P) :
    hull c (cell a (rectangle P Q) i) ⊓ byCols P ≤ byCols L := by
  let G := cell a (rectangle P Q) i
  have hc : hull c G ⊓ byCols L ≤ hull c G ⊓ byCols P :=
    inf_le_inf le_rfl (cols_sub D.line)
  have he : hull c G ⊓ byCols P < hull c G := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    have hiG : i ∈ t ∩ cell a (rectangle P Q) i := ⟨hi.1,in_cell (D.square.present hi.1)⟩
    exact hi'.2 (h (D.basis_hit (D.sub hi.1) hiG).1).2
  have hh : finrank K (hull c G ⊓ byCols P : Family K) < width c G :=
    Submodule.finrank_lt_finrank_of_lt he
  have h₁ : width c G ≤ 2 := D.outer.cell_width (D.sub hi.1)
  exact (Submodule.eq_of_le_of_finrank_le hc (by
    rw [(D.at_mark hi).2];omega)).ge.trans inf_le_right

theorem flag_low (hi : i ∈ marked a e t P Q L)
    (hv : t ∩ cell a (rectangle P Q) i ⊆ v) (ht : T ≤ perp (hull d v)) :
    readWidth b T (cell a (rectangle P Q) i) ≤ 1 := by
  let G := cell a (rectangle P Q) i
  have hh : T ≤ perp (hull b G ⊓ byRows Q) := by
    rw [← D.physical (D.sub hi.1)]
    exact ht.trans (perp_anti (hull_mono _ hv))
  refine (read_subspace _ _ hh).trans ?_
  have he := read_extra b (hull b G ⊓ byRows Q) G
  rw [inf_eq_right.mpr inf_le_left] at he
  have hw := read_extra b (byRows Q) G
  rw [perp_rows] at hw
  have ha : readWidth b (byCols (normal Q)) G + 1 ≤ 2 := by
    have hp := D.outer.cell_loss D.special (D.sub hi.1)
    rwa [(D.at_mark hi).1] at hp
  unfold G at *
  omega

theorem beta_visible (hy : Y ∈ byCols (normal Q)) (hu : Y ∈ perp (hull b u))
    (hk : k ∈ seen b Y) (hkL : c k ∉ byCols L) :
    ∃ i ∈ marked a e t P Q L, k ∈ cell a (rectangle P Q) i := by
  have hs : k ∈ s := by
    by_contra hn
    have hh := D.outer.special_only D.special
    have he := Lemmata.MatmulRank23.Ternary.inactive.mp
      ((read_zero _ _ _).mp hh (show k ∈ uᶜ \ s from ⟨fun h => hk (mem_perp_hull.mp hu _ h),hn⟩))
    rw [perp_perp] at he
    exact hkL he
  let G := cell a (rectangle P Q) k
  have hkG : k ∈ G := in_cell (D.outer.scope.ge hs)
  have hp : 0 < readWidth b (byCols (normal Q)) (cell a (rectangle P Q) k) :=
    Nat.pos_of_ne_zero fun h0 => (read_zero _ _ _).mp h0 hkG (seen_active b hy hk)
  obtain ⟨j,hj,hjL⟩ := (Set.ncard_pos).mp (hp.trans_le (D.marks hs))
  obtain ⟨i,hi,hiL⟩ : ∃ i ∈ t ∩ cell a (rectangle P Q) k, e i ∉ byCols L := by
    by_contra! hno
    have hh := hull_le.mpr hno
    rw [(D.localBasis _ hs).cover] at hh
    exact hkL (hh (mem_hull c hkG))
  exact ⟨i,⟨hi.1,hiL,j,⟨hj.1,(cell_eq hi.2).le hj.2⟩,hjL⟩,(cell_eq hi.2).le hkG⟩

theorem flag_patch (hi : i ∈ marked a e t P Q L) (hi' : i ∈ flags e t P)
    (hu : T ≤ perp (hull b u))
    (hs : T ≤ (T ⊓ perp (hull b (cell a (rectangle P Q) i))) ⊔ (T ⊓ perp (hull b w)))
    (hf : ∀ Y ∈ T, seen b Y ∩ flags c uᶜ P ⊆ cell a (rectangle P Q) i ∪ w)
    (hx : X ∈ byCols P) (hy : Y ∈ T) :
    patch a b c X (cell a (rectangle P Q) i) Y ∈ byCols L := by
  let G := cell a (rectangle P Q) i
  obtain ⟨U,hU,V,hV,rfl⟩ := mem_sup.mp (hs hy)
  rw [map_add,patch_zero hU.2,zero_add]
  have he : X*V - patch a b c X G V ∈ byCols P := by
    refine patch_close D.outer.formula fun k hk hk' => by_contra fun hn => ?_
    have hkw := (hf _ hV.1 (show k ∈ seen b V ∩ flags c uᶜ P from
      ⟨hk,fun h => hk (mem_perp_hull.mp (hu hV.1) _ h),hn⟩)).resolve_left hk'
    exact hk (mem_perp_hull.mp hV.2 _ hkw)
  have hh := sub_mem (cols_sends le_rfl hx V) he
  rw [sub_sub_cancel] at hh
  exact D.flag_cell hi hi' ⟨patch_range _ _ _ _ _ _,hh⟩

theorem beta_both (hB : finrank K B = 1) (hu : byRows B ≤ perp (hull b u))
    (hq : v ⊆ t) (hf : ∀j∈flags e t P, t∩cell a (rectangle P Q) j ⊆ v)
    (hi : i ∈ marked a e t P Q L) (hi' : i ∈ flags e t P)
    (hj : j ∈ marked a e t P Q L) (hj' : j ∈ flags e t P) (hij : i ≠ j)
    (hm : marked a e t P Q L ⊆ {i,j}) :
    2 ≤ readWidth d (byRows B) v := by
  let T := byRows B ⊓ perp (hull d v)
  let G := cell a (rectangle P Q) i
  let H := cell a (rectangle P Q) j
  have he : T ≤ perp (hull b u) := inf_le_left.trans hu
  have hc : ∀ Y ∈ T, seen b Y ∩ flags c uᶜ P ⊆ G ∪ H := by
    intro Y hy k hk
    obtain ⟨l,hl,_,hkl⟩ := D.flag_where hf hy.2 hk.2 hk.1
    rcases hm hl with h|h
    · exact Or.inl (by rwa [show l = i from h] at hkl)
    exact Or.inr (by rwa [show l = j from h] at hkl)
  have hl : readWidth b T G ≤ 1 := D.flag_low hi (hf i hi') inf_le_right
  have hr : readWidth b T H ≤ 1 := D.flag_low hj (hf j hj') inf_le_right
  by_contra! hsmall
  have hd : 2 ≤ finrank K T := by
    have hh := read_sum d (byRows B) v
    rw [rows_dim,hB] at hh
    unfold T
    omega
  have hv := separate_double b hl hr hd (D.outer.flag_column he hc)
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line D.outer.right];decide)
  obtain ⟨r,hr'⟩ := dual_vector hy'
  obtain ⟨z,hz,hz'⟩ := nonzero_of_dim (A := B) (by rw [hB];decide)
  let X := dy x r
  let Y := dy y z
  have hY : Y ∈ T := by
    refine ⟨dy_rows hz _,?_⟩
    have hh : hull d v ≤ byRows Q := (hull_mono d hq).trans D.rows.le
    exact perp_anti hh ((perp_rows Q).ge (dy_cols hy _))
  have hX : X ∈ byCols P := dy_cols hx r
  have hiL := D.flag_patch hi hi' he hv hc hX hY
  have hjL := D.flag_patch hj hj' he (by rwa [sup_comm])
    (fun Y h => by rw [Set.union_comm];exact hc _ h) hX hY (w := G)
  have hh : X*Y - patch a b c X (G ∪ H) Y ∈ byCols L := by
    refine patch_close D.outer.formula fun k hk hk' => by_contra fun hn => ?_
    obtain ⟨l,hl,hkl⟩ := D.beta_visible (dy_cols hy _) (he hY) hk hn
    rcases hm hl with h|h
    · exact hk' (Or.inl (by rwa [show l = i from h] at hkl))
    exact hk' (Or.inr (by rwa [show l = j from h] at hkl))
  have hdis : Disjoint G H := distinct_cells (fun h => hij (D.mark_sep hi hj h))
  rw [patch_add hdis] at hh
  have hxy := add_mem hh (add_mem hiL hjL)
  rw [sub_add_cancel] at hxy
  unfold X Y dy at hxy
  rw [mul_vecMulVec,vecMulVec_mulVec,dotProduct_comm,hr'] at hxy
  exact hx' ((dy_cols_iff hz').mp (by simpa [dy] using hxy))

end Collected

theorem Collected.beta_double (D : Collected a b c d e u s t P Q L)
    (hB : finrank K B = 1) (hu : byRows B ≤ perp (hull b u))
    (hm : (marked a e t P Q L).ncard ≤ 2)
    (hf : ∀j∈flags e t P, t∩cell a (rectangle P Q) j ⊆ v) :
    2 ≤ readWidth d (byRows B) v := by
  obtain ⟨i,hi,hi'⟩ := D.active_mark
  by_cases hh : ∃ j ∈ marked a e t P Q L, j ∈ flags e t P ∧ i ≠ j
  · obtain ⟨j,hj,hj',hij⟩ := hh
    have hs : {i,j} ⊆ marked a e t P Q L := Set.pair_subset_iff.mpr ⟨hi,hj⟩
    have he := (Set.eq_of_subset_of_ncard_le hs (by rw [Set.ncard_pair hij];exact hm)).ge
    refine le_trans (D.beta_both hB hu (v := v ∩ t) Set.inter_subset_right ?_
      hi hi' hj hj' hij he) (read_mono _ _ Set.inter_subset_left)
    exact fun k hk l hl => ⟨hf _ hk hl,hl.1⟩
  refine D.beta_spread hB hu hi fun j hj hji k hk => ⟨hf _ hj hk,hk.1,fun h => ?_⟩
  exact hh ⟨j,⟨hj.1,fun h => hj.2 (cols_sub D.line h),k,hk,h⟩,hj,hji.symm⟩

end

structure Couple (a b c d e : I → M K) (u s t : Set I) (P Q L : Lines K)
    (i j k l : I) : Prop extends Collected a b c d e u s t P Q L where
  m₁ : i ∈ marked a e t P Q L
  m₂ : j ∈ marked a e t P Q L
  marked_at : marked a e t P Q L = {i,j}
  flag₁ : i ∈ flags e t P
  diff : i ≠ j
  s₁ : k ∈ t ∩ cell a (rectangle P Q) i
  s₂ : l ∈ t ∩ cell a (rectangle P Q) j
  L₁ : e k ∈ byCols L
  L₂ : e l ∈ byCols L
  special_at : t ∩ {j | e j ∈ byCols L} = {k,l}
  sep : k ≠ l

section

variable {d e : I → M K} {l o w : I}

theorem Collected.couple (D : Collected a b c d e u s t P Q L)
    (ht : (t ∩ {j | e j ∈ byCols L}).ncard = 2) :
    ∃ i j k l : I, Couple a b c d e u s t P Q L i j k l := by
  obtain ⟨i,hi,hf⟩ := D.active_mark
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ marked a e t P Q L, i ≠ j := by
    by_contra! hno
    have hh : marked a e t P Q L ⊆ {i} := fun _ h => (hno _ h).symm
    have := Set.ncard_mono hh
    rw [Set.ncard_singleton] at this
    have := D.mark_count
    omega
  obtain ⟨k,hk,hk'⟩ := hi.2.2
  obtain ⟨l,hl,hl'⟩ := hj.2.2
  have hkl : k ≠ l := by
    intro h
    apply hij
    apply D.mark_sep hi hj
    rw [cell_eq hk.2,h,← cell_eq hl.2]
    exact in_cell (D.square.present hj.1)
  refine ⟨i,j,k,l,D,hi,hj,?_,hf,hij,hk,hl,hk',hl',?_,hkl⟩
  · exact (Set.eq_of_subset_of_ncard_le (Set.pair_subset_iff.mpr ⟨hi,hj⟩)
      (by rw [Set.ncard_pair hij];exact D.special_count.trans ht.le)).symm
  exact (Set.eq_of_subset_of_ncard_le (show ({k,l} : Set I) ⊆ t ∩ {j | e j ∈ byCols L} from Set.pair_subset_iff.mpr ⟨⟨hk.1,hk'⟩,⟨hl.1,hl'⟩⟩)
    (by rw [Set.ncard_pair hkl,ht])).symm

def others (t : Set I) (i j k l : I) := t \ {i,j,k,l}

namespace Couple

variable (D : Couple a b c d e u s t P Q L i j k l)
include D

theorem mt : (marked a e t P Q L).ncard ≤ 2 := by rw [D.marked_at,Set.ncard_pair D.diff]

theorem ist : i ∈ t := D.m₁.1
theorem jst : j ∈ t := D.m₂.1
theorem ik : i ≠ k := fun h => D.m₁.2.1 (h.symm ▸ D.L₁)
theorem il : i ≠ l := fun h => D.m₁.2.1 (h.symm ▸ D.L₂)
theorem jk : j ≠ k := fun h => D.m₂.2.1 (h.symm ▸ D.L₁)
theorem jl : j ≠ l := fun h => D.m₂.2.1 (h.symm ▸ D.L₂)

theorem index_sub : ({i,j,k,l} : Set I) ⊆ t := by
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨D.ist,D.jst,D.s₁.1,D.s₂.1⟩

theorem eight : Fintype.card (others t i j k l) = 8 := by
  have he := Set.ncard_sdiff_add_ncard_of_subset D.index_sub
  rw [Set.ncard_insert_of_notMem (by simp [D.diff,D.ik,D.il]),
    Set.ncard_insert_of_notMem (by simp [D.jk,D.jl]),Set.ncard_pair D.sep,D.count] at he
  rw [Set.fintypeCard_eq_ncard]
  unfold others
  omega

end Couple

end

section

variable {d e : I → M K} {l o w h : I} {B : Lines K}

namespace Couple

variable (D : Couple a b c d e u s t P Q L i j k l)
include D

theorem carrier (h₁ : o ∈ marked a e t P Q L) (h₂ : w ∈ t ∩ cell a (rectangle P Q) o)
    (h₃ : e w ∈ byCols L) (hx : X ∈ perp (hull a u)) (hχ : ∀ Y ∈ byCols (normal Q), X*Y ∈ byCols L) :
    ∃ V ∈ byCols (normal Q), V ≠ 0 ∧ seen b V ∩ uᶜ ⊆ cell a (rectangle P Q) o ∧
      X*V ∈ K ∙ e w := by
  obtain ⟨Y,hY,r,hr,hr'⟩ := D.mark_visible D.mt h₁
  obtain ⟨V,hV,hv,hv'⟩ := D.outer.cutSquare.full_piece hY o
  have hv0 : V ≠ 0 := by
    intro h
    apply hr'
    rw [← hv' r hr,h,Matrix.mul_zero,trace_zero]
  let G := cell a (rectangle P Q) o
  obtain ⟨hw',hw0⟩ := D.basis_hit (D.sub h₁.1) h₂
  have hh : K ∙ e w = hull c G ⊓ byCols L := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr ⟨hw',h₃⟩)
    ((D.at_mark h₁).2.le.trans (finrank_span_singleton hw0).ge)
  have he : X * V ∈ hull c G :=
    supported_output D.outer.formula fun _ h => hv ⟨h.2,D.outer.full.le (seen_active a hx h.1)⟩
  exact ⟨V,hV,hv0,hv,hh.ge ⟨he,hχ _ hV⟩⟩

theorem distinct : Apart K (e k) (e l) := by
  obtain ⟨hl,X,hx,hxl⟩ := D.special
  let T := byCols (normal Q)
  let f := LinearMap.mulLeft K X
  have he : byCols L = T.map f := Submodule.eq_of_le_of_finrank_le hxl
    ((Submodule.finrank_map_le f T).trans (by
      unfold T;rw [cols_dim,cols_dim,hl,normal_line D.outer.right]))
  have hk : finrank K (T ⊓ f.ker : Family K) = 0 := by
    have hh := dim_map f T
    rw [← he,cols_dim,hl,show finrank K T = 3 from by
      unfold T;rw [cols_dim,normal_line D.outer.right]] at hh
    omega
  have hχ : ∀ Y ∈ byCols (normal Q), X*Y ∈ byCols L := fun Y hY => he.ge ⟨Y,hY,rfl⟩
  have hk0 := (D.basis_hit (D.sub D.ist) D.s₁).2
  refine ⟨hk0,fun h => ?_⟩
  obtain ⟨U,hU,hU0,hu,hUX⟩ := D.carrier D.m₁ D.s₁ D.L₁ hx hχ
  obtain ⟨V,hV,hV0,hv,hVX⟩ := D.carrier D.m₂ D.s₂ D.L₂ hx hχ
  have hu0 : X * U ≠ 0 := fun h =>
    hU0 ((Submodule.finrank_eq_zero.mp hk).le ⟨hU,h⟩)
  have hh : K ∙ (X*U) = K ∙ e k := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hUX)
    ((finrank_span_singleton hk0).le.trans (finrank_span_singleton hu0).ge)
  have hh' : X * V ∈ K ∙ (X*U) := hh.ge (((span_singleton_le_iff_mem _ _).mpr h) hVX)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hh'
  have hvu : V = c • U := sub_eq_zero.mp ((Submodule.finrank_eq_zero.mp hk).le
    ⟨sub_mem hV (smul_mem _ _ hU),by
      change X*(V-c • U)=0;rw [Matrix.mul_sub,Matrix.mul_smul,hc,sub_self]⟩)
  have hb : V ∈ perp (hull b uᶜ) := by
    refine mem_perp_hull.mpr fun r hr => by_contra fun h' => ?_
    have hrV := hv ⟨h',hr⟩
    have hrU := hu (show r ∈ seen b U ∩ uᶜ from ⟨fun h0 => h'
      (by rw [hvu,Matrix.mul_smul,trace_smul,h0,smul_zero]),hr⟩)
    apply D.diff
    refine D.mark_sep D.m₁ D.m₂ ?_
    rw [cell_eq hrU,← cell_eq hrV]
    exact in_cell (D.square.present D.jst)
  have h₀ := dim_perp_hull b uᶜ
  rw [D.outer.b_full] at h₀
  exact hV0 ((Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (h₀.trans
    (Nat.add_zero 9).symm))).le hb)

end Couple

end

open Twin

structure Seat (P Q L : Lines K) where
  x : V K
  p : V K
  y : V K
  z : V K
  X : V K
  D : V K
  Y : V K
  Z : V K
  xp : Apart K x p
  yz : Apart K y z
  hx : x ∈ P
  hp : p ∈ P
  hy : y ∈ Q
  hz : z ∈ Q
  line : L = K ∙ p
  left : finrank K P = 2
  right : finrank K Q = 2
  xx : X ⬝ᵥ x = 1
  xp' : X ⬝ᵥ p = 0
  pp : D ⬝ᵥ p = 1
  px' : D ⬝ᵥ x = 0
  yy : y ⬝ᵥ Y = 1
  zy : z ⬝ᵥ Y = 0
  zz : z ⬝ᵥ Z = 1
  yz' : y ⬝ᵥ Z = 0

def action (A : M K) (x y z : V K) : K × K :=
  (trace (A*dy x y),trace (A*dy x z))

omit [Fintype I] in
theorem adapted_rows (A B : M K) (p : V K) (hQ : finrank K Q = 2) :
    ∃ y ∈ Q, ∃ z ∈ Q, Apart K y z ∧
      (action A p y z = (1,0) ∧ action B p y z = (0,1) ∨
       (action A p y z).2 = 0 ∧ (action B p y z).2 = 0) := by
  let f := ((pairing A).comp (fan p)).prod ((pairing B).comp (fan p))
  by_cases hh : 0 < finrank K (Q ⊓ f.ker : Lines K)
  · obtain ⟨z,hz,hz0⟩ := nonzero_of_dim hh
    obtain ⟨y,hy,hzy⟩ := pair_inside hQ.ge hz.1 hz0
    exact ⟨y,hy,z,hz.1,hzy.symm,Or.inr
      ⟨congrArg Prod.fst (LinearMap.mem_ker.mp hz.2),congrArg Prod.snd (LinearMap.mem_ker.mp hz.2)⟩⟩
  have he : Q.map f = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := dim_map f Q
    rw [finrank_prod,finrank_self]
    omega
  obtain ⟨y,hy,hy'⟩ := (show ((1,0) : K × K) ∈ Q.map f by rw [he];exact mem_top)
  obtain ⟨z,hz,hz'⟩ := (show ((0,1) : K × K) ∈ Q.map f by rw [he];exact mem_top)
  have h₁ := congrArg Prod.fst hy'
  have h₂ := congrArg Prod.snd hz'
  refine ⟨y,hy,z,hz,⟨?_,?_⟩,Or.inl ⟨Prod.ext h₁ (congrArg Prod.fst hz'),
    Prod.ext (congrArg Prod.snd hy') h₂⟩⟩
  · intro hn
    rw [hn,map_zero] at hy'
    exact zero_ne_one (congrArg Prod.fst hy')
  intro hn
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hn
  rw [map_smul,hy'] at hz'
  exact zero_ne_one ((smul_zero c).symm.trans (congrArg Prod.snd hz'))

omit [Fintype I] in
theorem seat_exists (A B : M K) (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hL : finrank K L = 1) (hl : L ≤ P) :
    ∃ R : Seat P Q L, (action A R.p R.y R.z = (1,0) ∧ action B R.p R.y R.z = (0,1) ∨
       (action A R.p R.y R.z).2 = 0 ∧ (action B R.p R.y R.z).2 = 0) := by
  obtain ⟨p,hp,rfl⟩ := line_shape hL
  have hp' := hl (mem_span_singleton_self p)
  obtain ⟨x,hx,hpx⟩ := pair_inside hP.ge hp' hp
  obtain ⟨y,hy,z,hz,hyz,he⟩ := adapted_rows A B p hQ
  obtain ⟨X,hX,hX'⟩ := hpx.symm.dual_first
  obtain ⟨D,hD,hD'⟩ := hpx.dual_first
  obtain ⟨Y,hY,hY'⟩ := hyz.dual_first
  obtain ⟨Z,hZ,hZ'⟩ := hyz.symm.dual_first
  exact ⟨⟨x,p,y,z,X,D,Y,Z,hpx.symm,hyz,hx,hp',hy,hz,rfl,hP,hQ,
    by rwa [dotProduct_comm],by rwa [dotProduct_comm],by rwa [dotProduct_comm],
    by rwa [dotProduct_comm],hY,hY',hZ,hZ'⟩,he⟩

variable {d e : I → M K} {l o w h : I} {B : Lines K}

namespace Seat

variable (R : Seat P Q L)

def lift : Rows K →ₗ[K] M K :=
  (fan R.Y).comp (.fst _ _ _) + (fan R.Z).comp (.snd _ _ _)

abbrev row (p : Bool) : V K := pick p (R.y,R.z)
abbrev top (A : M K) := action A R.x R.y R.z
abbrev low (A : M K) := action A R.p R.y R.z

theorem pick_lift (a : Bool) (W : Rows K) : R.row a ᵥ* R.lift W = pick a W := by
  change pick a (R.y,R.z) ᵥ* (dy R.Y W.1 + dy R.Z W.2) = _
  cases a <;> simp [dy,vecMul_add,vecMul_vecMulVec,R.yy,R.zy,R.zz,R.yz']

theorem pick_h (A : M K) (a : Bool) : pick a (R.top A) = trace (A * dy R.x (R.row a)) := by
  cases a <;> rfl

theorem pick_k (A : M K) (a : Bool) : pick a (R.low A) = trace (A * dy R.p (R.row a)) := by
  cases a <;> rfl

theorem mem (a : Bool) : R.row a ∈ Q := by cases a;exact R.hy;exact R.hz

theorem rows (W : Rows K) (h₁ : W.1 ∈ B) (h₂ : W.2 ∈ B) :
    R.lift W ∈ byRows B := add_mem (dy_rows h₁ _) (dy_rows h₂ _)

theorem row_zero (W : Rows K) (h : R.lift W ∈ byCols (normal Q)) : W = 0 := by
  exact Prod.ext
    ((R.pick_lift false W).symm.trans (normal_test.mp h _ R.hy))
    ((R.pick_lift true W).symm.trans (normal_test.mp h _ R.hz))

theorem reverse (A : M K) (h : A ∈ byCols P) :
    dy R.x (R.X ᵥ* A) + dy R.p (R.D ᵥ* A) = A := by
  ext i j
  have hc : A.col j ∈ P := h j
  obtain ⟨r,t,he⟩ := R.xp.expand R.left R.hx R.hp hc
  change R.x i * (R.X ⬝ᵥ A.col j) + R.p i * (R.D ⬝ᵥ A.col j) = A.col j i
  rw [he,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,R.xx,R.xp',R.pp,R.px',Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem special (A : M K) (h : A ∈ byCols L) :
    R.X ᵥ* A = 0 ∧ dy R.p (R.D ᵥ* A) = A := by
  have h₀ : R.X ᵥ* A = 0 := by
    funext j
    have hc : A.col j ∈ L := h j
    rw [R.line] at hc
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hc
    change R.X ⬝ᵥ A.col j = 0
    rw [← hr,dotProduct_smul,R.xp',smul_zero]
  have hl : L ≤ P := by rw [R.line,span_singleton_le_iff_mem];exact R.hp
  have he := R.reverse A (cols_sub hl h)
  rw [h₀,dy,vecMulVec_zero,zero_add] at he
  exact ⟨h₀,he⟩

omit [Fintype I] in
theorem test_zero (A : M K) (hh : R.top A = 0) (hk : R.low A = 0) :
    rectangle P Q ≤ (pairing A).ker := by
  refine rect_le R.left fun p hp q hq => ?_
  have h₁ : trace (A * dy R.x R.y) = 0 := congrArg Prod.fst hh
  have h₂ : trace (A * dy R.x R.z) = 0 := congrArg Prod.snd hh
  have h₃ : trace (A * dy R.p R.y) = 0 := congrArg Prod.fst hk
  have h₄ : trace (A * dy R.p R.z) = 0 := congrArg Prod.snd hk
  obtain ⟨r,t,rfl⟩ := R.xp.expand R.left R.hx R.hp hp
  obtain ⟨s,u,rfl⟩ := R.yz.expand R.right R.hy R.hz hq
  change trace (A*_) = 0
  unfold dy at *
  simp only [add_vecMulVec,vecMulVec_add,smul_vecMulVec,vecMulVec_smul,Matrix.mul_add,
    Matrix.mul_smul,trace_add,trace_smul,h₁,h₂,h₃,h₄,smul_zero,add_zero]

omit [Fintype I] in
theorem to_cell (hj : j ∈ active a (rectangle P Q)) (r : K)
    (hh : R.top (a j) = r • R.top (a i)) (hk : R.low (a j) = r • R.low (a i)) :
    j ∈ cell a (rectangle P Q) i := by
  have hz : rectangle P Q ≤ (pairing (a j-r • a i)).ker := by
    refine R.test_zero _ ?_ ?_
    · apply Prod.ext
      · simp only [top,action,Prod.fst_zero]
        rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul]
        exact sub_eq_zero.mpr (congrArg Prod.fst hh)
      simp only [top,action,Prod.snd_zero]
      rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul]
      exact sub_eq_zero.mpr (congrArg Prod.snd hh)
    apply Prod.ext
    · simp only [low,action,Prod.fst_zero]
      rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul]
      exact sub_eq_zero.mpr (congrArg Prod.fst hk)
    simp only [low,action,Prod.snd_zero]
    rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul]
    exact sub_eq_zero.mpr (congrArg Prod.snd hk)
  refine ⟨hj,?_⟩
  rintro ⟨X,hx,hxj⟩
  have he : trace ((a j-r • a i)*X) = 0 := hz hx.1
  rw [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,show trace (a i*X) = 0 from hx.2,
    smul_zero,sub_zero] at he
  exact hxj he

omit [Fintype I] in
theorem adjust (hi : i ∈ active a (rectangle P Q)) (hj : j ∈ cell a (rectangle P Q) i) :
    ∃ r : K, r ≠ 0 ∧ ∀ X ∈ rectangle P Q, trace (a j*X) = r * trace (a i*X) := by
  obtain ⟨r,hr⟩ := cell_ratio hj.1 ((cell_eq hj).le (in_cell hi))
  have he (X : M K) (hx : X ∈ rectangle P Q) : trace (a j*X) = r * trace (a i*X) := by
    have := hr X hx
    rwa [Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero] at this
  obtain ⟨X,hx,hxj⟩ := hj.1
  exact ⟨r,fun h => hxj (by rw [he _ hx,h,zero_mul]),he⟩

omit [Fintype I] in
theorem from_cell (hi : i ∈ active a (rectangle P Q)) (hj : j ∈ cell a (rectangle P Q) i) :
    ∃ r : K, r ≠ 0 ∧ R.top (a j) = r • R.top (a i) ∧ R.low (a j) = r • R.low (a i) := by
  obtain ⟨r,hr,he⟩ := adjust hi hj
  exact ⟨r,hr,Prod.ext (he _ (dy_rect R.hx R.hy)) (he _ (dy_rect R.hx R.hz)),
    Prod.ext (he _ (dy_rect R.hp R.hy)) (he _ (dy_rect R.hp R.hz))⟩

end Seat

structure Contact (a b c d e : I → M K) (u s t : Set I) (P Q L : Lines K)
    (i j k l : I) : Type extends Couple a b c d e u s t P Q L i j k l where
  R : Seat P Q L
  q : M K →ₗ[K] K
  tag : q (e i) = 1
  van : ∀ X ∈ byCols P, q X = 0
  r : K
  v : K
  r0 : r ≠ 0
  v0 : v ≠ 0
  rat : ∀ X ∈ rectangle P Q, trace (a k*X) = r * trace (a i*X)
  val : ∀ X ∈ rectangle P Q, trace (a l*X) = v * trace (a j*X)
  axes : (R.low (a i) = (1,0) ∧ R.low (a j) = (0,1) ∨
    (R.low (a i)).2 = 0 ∧ (R.low (a j)).2 = 0)

theorem Couple.contact (D : Couple a b c d e u s t P Q L i j k l) :
    Nonempty (Contact a b c d e u s t P Q L i j k l) := by
  obtain ⟨R,hR⟩ := seat_exists (a i) (a j) D.outer.left D.outer.right D.special.1 D.line
  obtain ⟨Z,hz,hi⟩ := separator D.flag₁.2
  obtain ⟨r,hr,he⟩ := Seat.adjust (D.square.present D.ist) D.s₁.2
  obtain ⟨v,hv,hv'⟩ := Seat.adjust (D.square.present D.jst) D.s₂.2
  refine ⟨D,R,(trace (e i*Z))⁻¹ • pairing Z,?_,?_,r,v,hr,hv,he,hv',hR⟩
  · change (trace (e i*Z))⁻¹ * trace (Z*e i) = 1
    rw [trace_mul_comm Z,inv_mul_cancel₀ hi]
  intro X hx
  change (trace (e i*Z))⁻¹ * trace (Z*X) = 0
  rw [mem_perp.mp hz _ hx,mul_zero]

namespace Contact

variable (D : Contact a b c d e u s t P Q L i j k l)

/-- Subtract the extra coordinate along the first marked term. -/
def adjust : M K →ₗ[K] M K :=
  LinearMap.id - D.q.smulRight (e i)

def first : M K →ₗ[K] V K := (viaRow D.R.X).comp D.adjust
def last : M K →ₗ[K] V K := (viaRow D.R.D).comp D.adjust
def read (r : I) : Rows K →ₗ[K] K := (pairing (d r)).comp D.R.lift
def readAll : Rows K →ₗ[K] (others t i j k l → K) :=
  LinearMap.pi fun r => D.read r.val

theorem adjusted (X : M K) (hx : X ∈ byCols P) : D.adjust X = X := by
  change X - D.q X • e i = X
  rw [D.van X hx,zero_smul,sub_zero]

theorem corrected (ho : o ∈ t) : D.adjust (e o) ∈ byCols P := by
  have he : byCols P ⊔ K ∙ e i ≤ hull e t :=
    sup_le D.cols ((span_singleton_le_iff_mem _ _).mpr (mem_hull e D.ist))
  have hs : hull e t ≤ byCols P ⊔ K ∙ e i := (Submodule.eq_of_le_of_finrank_le he (by
    change width e t ≤ _
    rw [D.left,dim_extend D.flag₁.2,cols_dim,D.outer.left])).ge
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_sup.mp (hs (mem_hull _ ho))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hV
  change e o - D.q (e o) • e i ∈ byCols P
  rw [← hUV,map_add,map_smul,D.tag,D.van _ hU,smul_eq_mul,mul_one,zero_add,add_sub_cancel_right]
  exact hU

theorem pivot : D.adjust (e i) = 0 := by
  change e i - D.q (e i) • e i = 0
  rw [D.tag,one_smul,sub_self]

theorem pivot₁ : D.first (e i) = 0 := by simp [first,D.pivot]
theorem pivot₂ : D.last (e i) = 0 := by simp [last,D.pivot]

theorem tagged (ho : o ∈ t) : D.q (e o) ≠ 0 ↔ o ∈ flags e t P := by
  refine ⟨fun h => ⟨ho,fun h' => h (D.van _ h')⟩,fun h he => h.2 ?_⟩
  have hh := D.corrected ho
  change e o - D.q (e o) • e i ∈ byCols P at hh
  rwa [he,zero_smul,sub_zero] at hh

theorem special_first (he : X ∈ byCols L) : D.first X = 0 := by
  rw [first,LinearMap.comp_apply,D.adjusted X (cols_sub D.line he)]
  exact (D.R.special _ he).1

theorem special_last (he : X ∈ byCols L) : dy D.R.p (D.last X) = X := by
  rw [last,LinearMap.comp_apply,D.adjusted X (cols_sub D.line he)]
  exact (D.R.special _ he).2

theorem basis_first (y : V K) : D.first (dy D.R.x y) = y := by
  rw [first,LinearMap.comp_apply,D.adjusted _ (dy_cols D.R.hx y)]
  change D.R.X ᵥ* vecMulVec D.R.x y = y
  rw [vecMul_vecMulVec,D.R.xx,one_smul]

theorem basis_second (y : V K) : D.last (dy D.R.x y) = 0 := by
  rw [last,LinearMap.comp_apply,D.adjusted _ (dy_cols D.R.hx y)]
  change D.R.D ᵥ* vecMulVec D.R.x y = 0
  rw [vecMul_vecMulVec,D.R.px',zero_smul]

theorem basis_last (y : V K) : D.last (dy D.R.p y) = y := by
  rw [last,LinearMap.comp_apply,D.adjusted _ (dy_cols D.R.hp y)]
  change D.R.D ᵥ* vecMulVec D.R.p y = y
  rw [vecMul_vecMulVec,D.R.pp,one_smul]

theorem first_zero (ho : o ∈ t) (hq : D.q (e o) = 0) (hh : D.first (e o) = 0) :
    e o ∈ byCols L := by
  have he : D.adjust (e o) = e o := by
    change e o - D.q (e o) • e i = _
    rw [hq,zero_smul,sub_zero]
  have hp := D.R.reverse _ (D.corrected ho)
  change dy D.R.x (D.first (e o)) + dy D.R.p (D.last (e o)) = _ at hp
  rw [hh,dy,vecMulVec_zero,zero_add,he] at hp
  rw [← hp]
  exact dy_cols (D.R.line.ge (mem_span_singleton_self _)) _

theorem active (o : others t i j k l) : D.first (e o) ≠ 0 ∨ D.q (e o) ≠ 0 := by
  by_contra! h
  have he := D.first_zero o.property.1 h.2 h.1
  have hl := D.special_at.le ⟨o.property.1,he⟩
  exact o.property.2 (Or.inr (Or.inr hl))

theorem spare : ∃ o : others t i j k l, D.q (e o) ≠ 0 := by
  have hh : ¬ flags e t P ⊆ {i,j} := by
    intro he
    have := Set.ncard_mono he
    rw [Set.ncard_pair D.diff] at this
    have := D.flag_count
    omega
  obtain ⟨o,ho,hno⟩ := Set.not_subset.mp hh
  have hon : o ∈ others t i j k l := by
    refine ⟨ho.1,?_⟩
    rintro (hi|hj|hk|hl)
    · exact hno (Or.inl hi)
    · exact hno (Or.inr hj)
    · exact ho.2 (cols_sub D.line ((show o = k from hk).symm ▸ D.L₁))
    exact ho.2 (cols_sub D.line ((show o = l from hl).symm ▸ D.L₂))
  exact ⟨⟨o,hon⟩,(D.tagged ho.1).mpr ho⟩

abbrev β := D.first (e j)

theorem beta_line : D.β ≠ 0 ∧ byRows (K ∙ D.β) ≤ perp (hull b u) := by
  obtain ⟨B,hB,hu,hm⟩ := D.beta
  have he : hull e (marked a e t P Q L) ⊔ byCols L ≤ (K ∙ D.β).comap D.first := by
    refine sup_le (hull_le.mpr ?_) ?_
    · rw [D.marked_at]
      rintro o (rfl|rfl)
      · rw [mem_comap,D.pivot₁]
        exact zero_mem _
      exact mem_span_singleton_self _
    intro X hx
    rw [mem_comap,D.special_first hx]
    exact zero_mem _
  have hh : B ≤ K ∙ D.β := by
    intro q hq
    rw [← D.basis_first q]
    exact he (hm (dy_rows hq _))
  have hz : D.β ≠ 0 := by
    intro hn
    have := Submodule.finrank_mono hh
    rw [hB,span_singleton_eq_bot.mpr hn,finrank_bot] at this
    omega
  have ht := Submodule.eq_of_le_of_finrank_le hh (by rw [hB,finrank_span_singleton hz])
  exact ⟨hz, (rows_sub ht.ge).trans hu⟩

theorem not_beta : D.last (e k) ∉ K ∙ D.β := by
  intro hm
  have hh := D.special_out (finrank_span_singleton D.beta_line.1) D.beta_line.2
    D.mt D.m₁ D.s₁ D.L₁
  apply hh
  rw [← D.special_last D.L₁]
  exact dy_rows hm _

theorem apart : Apart K (D.last (e k)) (D.last (e l)) := by
  refine ⟨?_,?_⟩
  · intro hn
    exact D.not_beta (hn.symm ▸ zero_mem _)
  intro hm
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hm
  have he : r • e k = e l := by
    rw [← D.special_last D.L₁, ← D.special_last D.L₂]
    exact (map_smul (fan D.R.p) r (D.last (e k))).symm.trans (congrArg (fan D.R.p) hr)
  exact D.distinct.2 (mem_span_singleton.mpr ⟨r,he⟩)

theorem guard_test (W : Rows K) (hn : W ≠ 0) (h₁ : W.1 ∈ K ∙ D.β) (h₂ : W.2 ∈ K ∙ D.β)
    (v : Set I) (hv : v ⊆ t) (hd : ∀ o ∈ v, D.read o W = 0) :
    ¬ 2 ≤ readWidth d (byRows (K ∙ D.β)) v := by
  intro hr
  have hw : D.R.lift W ∈ byRows (K ∙ D.β) ⊓ perp (hull d v) :=
    ⟨D.R.rows _ h₁ h₂,mem_perp_hull.mpr hd⟩
  have he : rectangle (normal Q) (K ∙ D.β) ≤ byRows (K ∙ D.β) ⊓ perp (hull d v) := by
    refine le_inf inf_le_right (le_trans inf_le_left ?_)
    rw [← perp_rows,← D.rows]
    exact perp_anti (hull_mono d hv)
  have hh := normal_dim Q
  obtain ⟨p,hp,hq⟩ := line_shape (show finrank K (normal Q) = 1 by
    rw [D.outer.right] at hh
    omega)
  have hb := finrank_span_singleton (K := K) D.beta_line.1
  have hl := read_sum d (byRows (K ∙ D.β)) v
  rw [rows_dim,hb] at hl
  have ht := Submodule.eq_of_le_of_finrank_le he (by
    rw [hq,ray_rectangle _ hp,dim_inj _ _ (dy_inj hp),hb]
    omega)
  exact hn (D.R.row_zero W (ht.ge hw).1)

include D in
theorem marks_exhaust (ho : o ∈ others t i j k l) (hn : o ∈ cell a (rectangle P Q) i) :
    False := by
  have hh : ({i,k} : Set I) ⊆ t ∩ cell a (rectangle P Q) i :=
    Set.pair_subset_iff.mpr ⟨⟨D.ist,in_cell (D.square.present D.ist)⟩,D.s₁⟩
  have he := Set.eq_of_subset_of_ncard_le hh (by rw [Set.ncard_pair D.ik];exact D.size (D.sub D.ist))
  rcases he.ge ⟨ho.1,hn⟩ with hi|hk
  · exact ho.2 (Or.inl hi)
  exact ho.2 (Or.inr (Or.inr (Or.inl hk)))

include D in
theorem marks_exhaust₂ (ho : o ∈ others t i j k l) (hn : o ∈ cell a (rectangle P Q) j) :
    False := by
  have hh : ({j,l} : Set I) ⊆ t ∩ cell a (rectangle P Q) j :=
    Set.pair_subset_iff.mpr ⟨⟨D.jst,in_cell (D.square.present D.jst)⟩,D.s₂⟩
  have he := Set.eq_of_subset_of_ncard_le hh (by rw [Set.ncard_pair D.jl];exact D.size (D.sub D.jst))
  rcases he.ge ⟨ho.1,hn⟩ with hj|hl
  · exact ho.2 (Or.inr (Or.inl hj))
  exact ho.2 (Or.inr (Or.inr (Or.inr hl)))

include D in
theorem flag_other (ho : o ∈ flags e t P) (hi : o ≠ i) (hj : o ≠ j) :
    o ∈ others t i j k l := by
  refine ⟨ho.1,?_⟩
  rintro (hi'|hj'|hk|hl)
  · exact hi hi'
  · exact hj hj'
  · exact ho.2 (cols_sub D.line ((show o = k from hk).symm ▸ D.L₁))
  exact ho.2 (cols_sub D.line ((show o = l from hl).symm ▸ D.L₂))

include D in
theorem other_cell (ho : o ∈ others t i j k l) :
    t ∩ cell a (rectangle P Q) o ⊆ others t i j k l ∩ off e t L := by
  intro r hr
  have hn : r ∈ others t i j k l := by
    refine ⟨hr.1,?_⟩
    have hc : o ∈ cell a (rectangle P Q) r := (cell_eq hr.2).le (in_cell (D.square.present ho.1))
    have hj : o ∉ cell a (rectangle P Q) j := D.marks_exhaust₂ ho
    have hi : o ∉ cell a (rectangle P Q) i := D.marks_exhaust ho
    rintro (rfl|rfl|rfl|rfl)
    · exact hi hc
    · exact hj hc
    · exact hi ((cell_eq D.s₁.2).ge hc)
    exact hj ((cell_eq D.s₂.2).ge hc)
  exact ⟨hn,hr.1,fun h => hn.2 (Or.inr (Or.inr (D.special_at.le ⟨hr.1,h⟩)))⟩

theorem guard (W : Rows K) (hn : W ≠ 0) (h₁ : W.1 ∈ K ∙ D.β) (h₂ : W.2 ∈ K ∙ D.β)
    (ht : D.q (e j) = 0 ∨ D.read i W = 0 ∧ D.read j W = 0 ∧
      (D.r • D.read k) W = 0 ∧ (D.v • D.read l) W = 0) :
    ∃ o w : others t i j k l, D.read o W ≠ 0 ∧ D.q (e w) ≠ 0 ∧
      ∃ r : K, r ≠ 0 ∧ D.R.top (a w) = r • D.R.top (a o) ∧ D.R.low (a w) = r • D.R.low (a o) := by
  let v : Set I := {o ∈ t | D.read o W = 0}
  by_contra hb
  have hh (w : I) (hw : w ∈ flags e t P) (hi : w ≠ i) (hj : w ≠ j) :
      t ∩ cell a (rectangle P Q) w ⊆ v ∩ off e t L := by
    intro o ho
    have hw' := D.flag_other hw hi hj
    have he := D.other_cell hw' ho
    refine ⟨⟨ho.1,?_⟩,he.2⟩
    by_contra hne
    have hc := (cell_eq ho.2).le (in_cell (D.square.present hw.1))
    exact hb ⟨⟨o,he.1⟩,⟨w,hw'⟩,hne,(D.tagged hw.1).mpr hw,
      D.R.from_cell (D.square.present ho.1) hc⟩
  apply D.guard_test W hn h₁ h₂ v (fun _ h => h.1) (fun _ h => h.2)
  rcases ht with hq|⟨hi,hj,hk,hl⟩
  · apply D.beta_spread (finrank_span_singleton D.beta_line.1) D.beta_line.2 D.m₁
    intro w hw hwi
    exact hh w hw hwi (fun h => (D.tagged D.jst).mpr (h ▸ hw) hq)
  apply D.beta_double (finrank_span_singleton D.beta_line.1) D.beta_line.2 D.mt
  intro w hw o ho
  by_cases hw' : w ≠ i ∧ w ≠ j
  · exact (hh w hw hw'.1 hw'.2 ho).1
  refine ⟨ho.1,?_⟩
  by_cases he : o ∈ ({i,j,k,l} : Set I)
  · rcases he with rfl|rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact (smul_eq_zero.mp hk).resolve_left D.r0
    exact (smul_eq_zero.mp hl).resolve_left D.v0
  have hd : o ∈ others t i j k l := ⟨ho.1,he⟩
  exact False.elim (hw' ⟨fun h => D.marks_exhaust hd (h ▸ ho.2),
    fun h => D.marks_exhaust₂ hd (h ▸ ho.2)⟩)

section

variable {E : Type} [AddCommGroup E] [Module K E]

omit [Module K E] in
include D in
theorem split_sum (f : I → E) :
    (∑ o : others t i j k l, f o) + f j + f i + f k + f l = ∑ o ∈ t.toFinset, f o := by
  rw [← sum_subtype (others t i j k l).toFinset (fun _ => Set.mem_toFinset) f]
  have he : ({i,j,k,l} : Set I).toFinset ⊆ t.toFinset :=
    Set.toFinset_subset_toFinset.mpr D.index_sub
  unfold others
  rw [Set.toFinset_sdiff,← sum_sdiff (f := f) he]
  generalize hg : ({i, j, k, l} : Set I).toFinset = g at *
  suffices hh : ∑ o ∈ g, f o = f i + (f j + (f k + f l)) by
    rw [hh]
    ac_rfl
  rw [← hg]
  simp [D.diff,D.ik,D.il,D.jk,D.jl,D.sep]

theorem output (F : M K →ₗ[K] E) (W : Rows K) (hx : X ∈ rectangle P Q) :
    (∑ o : others t i j k l, D.read o W • trace (a o*X) • F (e o)) +
    D.read j W • trace (a j*X) • F (e j) + D.read i W • trace (a i*X) • F (e i) +
    (D.r • D.read k) W • trace (a i*X) • F (e k) +
    (D.v • D.read l) W • trace (a j*X) • F (e l) = F (X*D.R.lift W) := by
  have he (o : I) : F ((trace (a o*X)*trace (d o*D.R.lift W)) • e o) =
      D.read o W • trace (a o*X) • F (e o) := by
    rw [map_smul,mul_comm,mul_smul]
    rfl
  rw [(D.computes hx).out,map_sum,← D.split_sum]
  simp only [he]
  simp only [D.rat X hx,D.val X hx,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  congr 2
  all_goals ring_nf

theorem top_output (F : M K →ₗ[K] E) (W : Rows K) (p : Bool) :
    (∑ o : others t i j k l, D.read o W • pick p (D.R.top (a o)) • F (e o)) +
    D.read j W • pick p (D.R.top (a j)) • F (e j) + D.read i W • pick p (D.R.top (a i)) • F (e i) +
    (D.r • D.read k) W • pick p (D.R.top (a i)) • F (e k) +
    (D.v • D.read l) W • pick p (D.R.top (a j)) • F (e l) = F (dy D.R.x (pick p W)) := by
  simp only [D.R.pick_h]
  rw [D.output F W (dy_rect D.R.hx (D.R.mem p)),dy,vecMulVec_mul,D.R.pick_lift]

theorem low_output (F : M K →ₗ[K] E) (W : Rows K) (p : Bool) :
    (∑ o : others t i j k l, D.read o W • pick p (D.R.low (a o)) • F (e o)) +
    D.read j W • pick p (D.R.low (a j)) • F (e j) + D.read i W • pick p (D.R.low (a i)) • F (e i) +
    (D.r • D.read k) W • pick p (D.R.low (a i)) • F (e k) +
    (D.v • D.read l) W • pick p (D.R.low (a j)) • F (e l) = F (dy D.R.p (pick p W)) := by
  simp only [D.R.pick_k]
  rw [D.output F W (dy_rect D.R.hp (D.R.mem p)),dy,vecMulVec_mul,D.R.pick_lift]

end

theorem basis_first' (y : V K) : D.first (dy D.R.p y) = 0 :=
  D.special_first (dy_cols (D.R.line.ge (mem_span_singleton_self _)) _)

def model : Data K (others t i j k l) where
  card := D.eight
  h o := D.R.top (a o)
  k o := D.R.low (a o)
  q o := D.q (e o)
  c o := D.first (e o)
  g o := D.last (e o)
  d := D.readAll
  h₁ := D.R.top (a i)
  h₂ := D.R.top (a j)
  k₁ := D.R.low (a i)
  k₂ := D.R.low (a j)
  m := D.read i
  n := D.read j
  u := D.r • D.read k
  v := D.v • D.read l
  f₁ := D.last (e k)
  f₂ := D.last (e l)
  b := D.β
  g₂ := D.last (e j)
  a := D.q (e j)
  beta := D.beta_line.1
  not_beta := D.not_beta
  firstH W p := by
    simpa only [readAll,LinearMap.pi_apply,D.pivot₁,D.special_first D.L₁,D.special_first D.L₂,D.basis_first,
      smul_zero,add_zero] using D.top_output D.first W p
  firstK W p := by
    simpa only [readAll,LinearMap.pi_apply,D.pivot₁,D.special_first D.L₁,D.special_first D.L₂,D.basis_first',
      smul_zero,add_zero] using D.low_output D.first W p
  secondH W p := by
    simpa only [readAll,LinearMap.pi_apply,D.pivot₂,D.basis_second,smul_zero,add_zero] using D.top_output D.last W p
  secondK W p := by
    simpa only [readAll,LinearMap.pi_apply,D.pivot₂,D.basis_last,smul_zero,add_zero] using D.low_output D.last W p
  extraH W p := by
    simpa only [readAll,LinearMap.pi_apply,D.tag,D.van _ (cols_sub D.line D.L₁),D.van _ (cols_sub D.line D.L₂),
      D.van _ (dy_cols D.R.hx (pick p W)),smul_eq_mul,mul_zero,mul_one,add_zero] using
      D.top_output D.q W p
  extraK W p := by
    simpa only [readAll,LinearMap.pi_apply,D.tag,D.van _ (cols_sub D.line D.L₁),D.van _ (cols_sub D.line D.L₂),
      D.van _ (dy_cols D.R.hp (pick p W)),smul_eq_mul,mul_zero,mul_one,add_zero] using
      D.low_output D.q W p
  present := D.active
  flag := D.spare
  sep₁ o r hh hk := D.marks_exhaust o.property
    (D.R.to_cell (D.square.present o.property.1) r hh hk)
  sep₂ o r hh hk := D.marks_exhaust₂ o.property
    (D.R.to_cell (D.square.present o.property.1) r hh hk)
  guard := D.guard
  apart := D.apart

end Contact

theorem Collected.data (D : Collected a b c d e u s t P Q L)
    (ht : (t ∩ {j | e j ∈ byCols L}).ncard = 2) :
    ∃ (N : Set I) (D : Data K N), (D.k₁ = (1,0) ∧ D.k₂ = (0,1)) ∨
      (D.k₁.2 = 0 ∧ D.k₂.2 = 0) := by
  obtain ⟨i,j,k,l,H⟩ := D.couple ht
  obtain ⟨C⟩ := H.contact
  exact ⟨others t i j k l,C.model,C.axes⟩

end

end Lemmata.MatmulRank23.Ternary.Panel

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c d e : I → M F₃}
    {P Q L : Lines F₃} {S T : Family F₃} {s t u : Set I}

theorem Twin.Data.impossible (D : Twin.Data F₃ I) (h : D.Axes ∨ D.Plain) : False := by
  rcases h with h | h
  · obtain ⟨C⟩ := D.realize h
    by_cases hi : Function.Injective C.B
    · exact C.high hi
    exact C.low hi
  exact Twin.Data.Plain.impossible h

theorem Panel.Collected.impossible (D : Panel.Collected a b c d e u s t P Q L) : False := by
  obtain ⟨N,E,h⟩ := D.data D.two_special
  exact E.impossible h

theorem Panel.Seven.impossible (H : Panel.Seven a b c u s P Q) : False := by
  obtain ⟨d,e,t,L,D⟩ := H.collect
  exact D.impossible

/-- At most six terms can occupy a four-dimensional subspace through a row ruling. -/
theorem Formula.panel_cut (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hs : byRows P ≤ hull a s)
    (hw : width a s ≤ 4) : s.ncard ≤ 6 := by
  by_contra! hsmall
  obtain ⟨t,Q,H⟩ := Panel.make h hn hp hs hw hsmall
  exact H.impossible

theorem Formula.panel_four (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hs : byRows P ≤ hull a s)
    (hw : width a s ≤ 4) : 16 ≤ sᶜ.ncard := by
  have := h.panel_cut hn hp hs hw
  rcases h.four_cut hn hp hs hw with he|he
  · exact he
  omega

theorem Formula.panel_pencil (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byRows P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 8 ≤ s.ncard := by
  obtain ⟨he,hw,_⟩ := (h.computes ha).on_pencil hp hl hd
  have := h.pencil_seven hn hp hl hd ha
  by_contra! hsmall
  have := h.cycle.panel_cut hn hp he (by omega)
  omega

theorem Formula.panel_pencil_cols (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 8 ≤ s.ncard := by
  apply h.flip.panel_pencil hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Formula.panel_five (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 16 ≤ s.ncard := by
  have hx := h.computes ha
  have ht := (five_lb I hp hl hd).output hx (cols_sends hl)
  rw [cols_dim,hp] at ht
  have hb := h.cycle.cycle.holds_left (hx.has_plane hp hl (by omega)) hp
  have hu := perp_hull_le_rows (hx.has_plane hp hl (by omega))
  have := dim_perp_hull c s
  by_contra! hsmall
  have := h.cycle.cycle.panel_pencil hn (normal_line hp) hu (by omega) (perp_scope _ _)
  have := ncard_parts s
  omega

end

end Lemmata.MatmulRank23.Ternary
