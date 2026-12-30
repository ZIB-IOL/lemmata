module

public import Lemmata.MatmulRank23.Ternary.SevenExterior3

/-!
# The exterior of a weight-seven test (4 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

section

variable {g v : Set I} {k l o : I}

/-- A ruling pencil using ten positions. -/
structure Decade (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop
    extends SmallRay a b c s P S where
  ten : s.ncard = 10

namespace Decade

theorem upper (h : Decade a b c s P S) (hi : i ∈ s) : (cell a S i).ncard ≤ 3 := by
  have := h.toSmallRay.bound hi
  rw [h.ten] at this;omega

theorem away (h : Decade a b c s P S) (hi : i ∈ s) :
    ∃ X ∈ S, X ≠ 0 ∧ seen a X = s \ cell a S i := by
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  refine ⟨Y,hy.1,hy0,?_⟩
  have hc : cut a S i = F₃ ∙ Y := (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hy) ((finrank_span_singleton hy0).trans he.symm)).symm
  rw [cell,h.scope,hc,active_line,Set.sdiff_sdiff_cancel_left ((seen_active a hy.1).trans h.scope.le)]

theorem avoid_three (h : Decade a b c s P S) (hi : i ∈ s) (hm : (cell a S i).ncard = 3) :
    ∃ X ∈ S, wt a X = 7 ∧ seen a X = s \ cell a S i := by
  obtain ⟨X,hx,_,he⟩ := h.away hi
  have := Set.ncard_sdiff_add_ncard_of_subset (show cell a S i ⊆ s from cell_sub_active.trans h.scope.le)
  have := h.ten
  exact ⟨_,hx,by rw [wt,he];omega,he⟩

theorem varying (h : Decade a b c s P S) (hi : i ∈ s) (hz : Z ∈ perp (byCols P))
    (hzi : i ∈ seen c Z) :
    cell a S i ⊆ seen c Z ∧ (cell a S i).ncard = 3 ∧ width b (cell a S i) = 2 := by
  let v := cell a S i ∩ seen c Z
  have hiv : i ∈ v := ⟨in_cell (h.scope.ge hi),hzi⟩
  have hb : width b v < v.ncard := by
    by_contra! hsmall
    have := width_le b (v \ {i})
    have := Set.ncard_sdiff_singleton_add_one hiv
    obtain ⟨Y,hY,hY'⟩ := Five.unit_input b (s := v) (i := i) (by omega)
    obtain ⟨A,hA⟩ := h.toSmallRay.split hi Y
    obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
    have hai := (hA _ hi).mpr ⟨hiv.1,hY⟩
    have he := h.formula X A Z
    have hz0 := mem_perp'.mp hz _ (cols_sends h.sub hx A)
    rw [hz0,Finset.sum_eq_single i] at he
    · exact mul_ne_zero (mul_ne_zero hxi hai) hzi he.symm
    · intro j _ hj
      by_contra hn
      simp only [mul_eq_zero,not_or] at hn
      obtain ⟨⟨hxj,haj⟩,hzj⟩ := hn
      have hh := (hA _ (h.scope.le (seen_active a hx hxj))).mp haj
      exact hj (hY' ⟨hh.2,hh.1,hzj⟩)
    simp
  have := h.toSmallRay.pair hi (show v ⊆ cell a S i from Set.inter_subset_left)
  have hn := h.toSmallRay.at_seven hi
  have hn' : 1 ≤ width b v := by
    obtain ⟨X,hx,hx7,hxi⟩ := hn
    have hl : LeastSupport a (F₃ ∙ X) := by
      intro a' b' c' h'
      rw [active_line,active_line,show (seen a X).ncard = 7 from hx7]
      exact (h.min h').fst _ (h.min.weight_seven_dyad h.formula h.length hx7)
    have hne := hl.nonzero h.formula ((active_line a X).ge hxi)
    have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hiv))
    rwa [finrank_span_singleton hne] at hh
  have hl : v ⊆ cell a S i := Set.inter_subset_left
  have := Set.ncard_mono hl
  have := h.upper hi
  have he := Set.eq_of_subset_of_ncard_le hl (by omega)
  exact ⟨he.ge.trans Set.inter_subset_right,by omega,by rw [← he];omega⟩

theorem nine (h : Decade a b c s P S) : ∃ X ∈ S, wt a X = 9 :=
  h.min.ten_nine h.formula h.length h.line h.sub h.dim h.scope.le h.ten.le

theorem split (h : Decade a b c s P S) (hx : X ∈ S) (hw : wt a X = 9)
    (hi : i ∈ seen a X) :
    (cell a S i).ncard = 3 ∧ width b (cell a S i) = 2 ∧
    ∃ Z ∈ perp (byCols P), s ∩ seen c Z = cell a S i := by
  obtain ⟨Z,hz,hiZ,hZ⟩ := h.min.full_private h.formula h.length h.line h.sub h.dim
    (by rw [h.scope,h.ten]) hx hw hi
  obtain ⟨hh,h3,hb⟩ := h.varying (h.scope.le (seen_active a hx hi)) hz hiZ
  exact ⟨h3,hb,Z,hz,Set.Subset.antisymm (fun _ hj => hZ ⟨hj.2,h.scope.ge hj.1⟩)
    (Set.subset_inter (cell_sub_active.trans h.scope.le) hh)⟩

theorem singleton (h : Decade a b c s P S) :
    ∃ o ∈ s, c o ∈ byCols P ∧ c o ≠ 0 ∧ cell a S o = {o} ∧
      ∀ i ∈ s, i ≠ o → (cell a S i).ncard = 3 ∧ width b (cell a S i) = 2 ∧
        ∃ Z ∈ perp (byCols P), s ∩ seen c Z = cell a S i := by
  obtain ⟨X,hx,hw⟩ := h.nine
  have hs := (seen_active a hx).trans h.scope.le
  have hv := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [h.ten,show (seen a X).ncard = 9 from hw] at hv
  obtain ⟨o,ho⟩ := Set.ncard_eq_one.mp (show (s \ seen a X).ncard = 1 by omega)
  have he := ho.ge (Set.mem_singleton o)
  have hl : cell a S o = {o} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (in_cell (h.scope.ge he.1)))
    rw [← ho]
    exact (avoids_cell hx he.2).trans (Set.sdiff_subset_sdiff_left h.scope.le)
  have hc : c o ∈ byCols P := by
    rw [← perp_perp (byCols P),mem_perp]
    intro Z hz
    by_contra hn
    have := (h.varying he.1 hz hn).2.1
    rw [hl,Set.ncard_singleton] at this
    omega
  have hn : c o ≠ 0 := by
    obtain ⟨Y,hy,hw',hoY⟩ := h.toSmallRay.at_seven he.1
    have hh : LeastSupport a (F₃ ∙ Y) := by
      intro a' b' c' h'
      rw [active_line,active_line,show (seen a Y).ncard = 7 from hw']
      exact (h.min h').fst _ (h.min.weight_seven_dyad h.formula h.length hw')
    exact hh.last_nonzero h.formula ((active_line a Y).ge hoY)
  refine ⟨o,he.1,hc,hn,hl,fun i hi hio => h.split hx hw ?_⟩
  exact by_contra fun hn => hio (ho.le ⟨hi,hn⟩)

theorem private_cell (h : Decade a b c s P S) (hi : i ∈ s) (hm : (cell a S i).ncard = 3) :
    ∃ Z ∈ perp (byCols P), s ∩ seen c Z = cell a S i := by
  obtain ⟨o,_,_,_,ho,hf⟩ := h.singleton
  by_cases he : i = o
  · rw [he,ho,Set.ncard_singleton] at hm
    contradiction
  exact (hf _ hi he).2.2

end Decade

theorem Decade.flat (h : Decade a b c s P S) (hi : i ∈ s) (hz : Z ∈ perp (byCols P))
    (hzi : i ∈ seen c Z) (hj : j ∈ cell a S i) :
    c j - (trace (c j * Z) / trace (c i * Z)) • c i ∈ byCols P := by
  rw [← perp_perp (byCols P),mem_perp]
  intro Y hy
  let d := trace (c i * Y) / trace (c i * Z)
  have he : i ∉ seen c (Y - d • Z) := by
    intro hn
    apply hn
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hzi,sub_self]
  have hv : trace (c j * (Y - d • Z)) = 0 := by
    by_contra hn
    have hh := h.varying (h.scope.le hj.1) (sub_mem hy (smul_mem _ _ hz)) hn
    exact he (hh.1 ((cell_eq hj).le (in_cell (h.scope.ge hi))))
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at hv
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero,
    sub_eq_zero.mp hv]
  unfold d
  ring

structure GridTen (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃)
    (S T : Family F₃) : Prop where
  left : Decade a b c s P S
  right : Decade (flipList b) (flipList a) (flipList c) s Q T

namespace GridTen

def out (c : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  s ∩ active c (rectangle (normal Q) (normal P))

theorem swap (h : GridTen a b c s P Q S T) :
    GridTen (flipList b) (flipList a) (flipList c) s Q P T S := by
  refine ⟨h.right,?_⟩
  have he (f : I → M F₃) : flipList (flipList f) = f := by ext;simp [flipList]
  rw [he,he,he]
  exact h.left

omit [Fintype I] in
theorem turn_out (c : I → M F₃) (s : Set I) (P Q : Lines F₃) :
    out (flipList c) s Q P = out c s P Q := by
  have he : rectangle (normal P) (normal Q) = turn (rectangle (normal Q) (normal P)) := by
    ext X
    rw [turn_mem]
    change X ∈ byCols _ ∧ X ∈ byRows _ ↔ Xᵀ ∈ byCols _ ∧ Xᵀ ∈ byRows _
    rw [← turn_mem,← turn_mem,turn_cols,turn_rows,and_comm]
  rw [out,he,flip_active,out]

theorem many (h : GridTen a b c s P Q S T) : 4 ≤ (out c s P Q).ncard := by
  let L := rectangle (normal Q) (normal P)
  have hh : 16 ≤ (active c L).ncard := h.left.min.square16 h.left.formula.cycle.cycle h.left.length
    (plane_normal h.right.line) (plane_normal h.left.line) rfl
  have he : active c L ⊆ sᶜ ∪ out c s P Q := by unfold out L;grind
  have := Set.ncard_mono he
  have := Set.ncard_union_le sᶜ (out c s P Q)
  have := ncard_parts s
  have := h.left.ten
  have := h.left.length
  omega

theorem triple (h : GridTen a b c s P Q S T) (hi : i ∈ out c s P Q) :
    cell a S i ⊆ out c s P Q ∧ (cell a S i).ncard = 3 ∧ width b (cell a S i) = 2 := by
  obtain ⟨Z,hz,hiZ⟩ := hi.2
  obtain ⟨hh,ht⟩ := h.left.varying hi.1 (Z := Z) (by rw [perp_cols];exact hz.2) hiZ
  exact ⟨fun _ hj => ⟨h.left.scope.le hj.1,_,hz,hh hj⟩,ht⟩

theorem same (h : GridTen a b c s P Q S T) (hi : i ∈ out c s P Q)
    (he : cell a S i ⊆ cell (flipList b) T i) :
    hull c (cell a S i) ≤ rectangle P Q ⊔ F₃ ∙ c i := by
  obtain ⟨Z,hz,hiZ⟩ := hi.2
  have hiZ' : i ∈ seen (flipList c) Zᵀ := (seen_transpose c Z).ge hiZ
  have hz' : Zᵀ ∈ perp (byCols Q) := by
    rw [perp_cols,← turn_cols,turn_mem,transpose_transpose]
    exact hz.1
  apply hull_le.mpr
  intro j hj
  let d := trace (c j * Z) / trace (c i * Z)
  have h₁ : c j - d • c i ∈ byCols P :=
    h.left.flat hi.1 (by rw [perp_cols];exact hz.2) hiZ hj
  have h₂ : c j - d • c i ∈ byRows Q := by
    have hm := h.right.flat hi.1 hz' hiZ' (he hj)
    rw [← turn_cols,turn_mem,transpose_sub,transpose_smul]
    simpa only [flipList,read_flip,transpose_transpose] using hm
  exact sub_add_cancel (c j) (d • c i) ▸ add_mem (mem_sup_left (show c j - d • c i ∈ rectangle P Q from
    ⟨h₁,h₂⟩)) (mem_sup_right (smul_mem _ d (mem_span_singleton_self (c i))))

end GridTen

theorem Decade.seven_through_two (h : Decade a b c s P S)
    (hi : i ∈ s) (hj : j ∈ s) :
    ∃ X ∈ S, wt a X = 7 ∧ cell a S i ∪ cell a S j ⊆ seen a X := by
  obtain ⟨o,ho,_,_,_,hf⟩ := h.singleton
  have hh := Set.ncard_union_le (cell a S i) (cell a S j)
  have := Set.ncard_insert_le o (cell a S i ∪ cell a S j)
  have := h.upper hi
  have := h.upper hj
  have := h.ten
  obtain ⟨k,hk,hk'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (insert o (cell a S i ∪ cell a S j)).ncard < s.ncard by omega)
  obtain ⟨X,hx,hw,hX⟩ := h.avoid_three hk (hf _ hk (by grind)).1
  refine ⟨X,hx,hw,?_⟩
  rw [hX]
  exact fun _ hh => hh.elim
    (fun h₁ => ⟨h.scope.le h₁.1,Set.disjoint_left.mp (distinct_cells
      (show k ∉ cell a S i by grind)) h₁⟩)
    (fun h₂ => ⟨h.scope.le h₂.1,Set.disjoint_left.mp (distinct_cells
      (show k ∉ cell a S j by grind)) h₂⟩)

namespace GridTen

theorem single_shared (h : GridTen a b c s P Q S T)
    (hi : i ∈ out c s P Q) (hj : j ∈ out c s P Q)
    (he : cell a S i ⊆ cell (flipList b) T i) (hf : cell a S j ⊆ cell (flipList b) T j) :
    j ∈ cell a S i := by
  by_contra hn
  obtain ⟨X,hx,hw,hX⟩ := h.left.seven_through_two hi.1 hj.1
  have hv := width_drop c hX
  rw [Set.ncard_union_eq (distinct_cells hn),(h.triple hi).2.1,(h.triple hj).2.1] at hv
  have hm := (h.left.min h.left.formula).small22 h.left.length
    (h.left.min.weight_seven_dyad h.left.formula h.left.length hw) (by omega)
  have hl : hull c (cell a S i ∪ cell a S j) ≤ (rectangle P Q ⊔ F₃ ∙ c i) ⊔ F₃ ∙ c j := by
    refine hull_le.mpr ?_
    rintro k (hk|hk)
    · exact mem_sup_left (h.same hi he (mem_hull c hk))
    exact (show rectangle P Q ⊔ F₃ ∙ c j ≤ (rectangle P Q ⊔ F₃ ∙ c i) ⊔ F₃ ∙ c j from sup_le (le_sup_left.trans le_sup_left) le_sup_right) (h.same hj hf (mem_hull c hk))
  have hs : finrank F₃ (rectangle P Q) ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := line_shape h.left.line
    rw [ray_rectangle _ hp,← h.right.line]
    exact finrank_map_le _ _
  have hu := finrank_mono hl
  have := dim_join (rectangle P Q ⊔ F₃ ∙ c i) (F₃ ∙ c j)
  have := dim_join (rectangle P Q) (F₃ ∙ c i)
  have := dim_line_le (K := F₃) (c i)
  have := dim_line_le (K := F₃) (c j)
  unfold wt width at *
  omega

theorem across (h : GridTen a b c s P Q S T)
    (hi : i ∈ out c s P Q) (he : ¬cell a S i ⊆ cell (flipList b) T i)
    (hj : j ∈ cell a S i) (hk : k ∈ cell a S i) (hjk : j ≠ k) :
    k ∉ cell (flipList b) T j := by
  intro hk'
  have hl := Set.insert_subset hj (Set.singleton_subset_iff.mpr hk)
  have hh : hull (flipList b) {j,k} = hull (flipList b) (cell a S i) := by
    apply Submodule.eq_of_le_of_finrank_le (hull_mono _ hl)
    change width _ _ ≤ width _ _
    rw [flip_width,flip_width,(h.triple hi).2.2]
    exact h.left.toSmallRay.pair hi.1 hl (by rw [Set.ncard_pair hjk])
  have ht : cell a S i ⊆ cell (flipList b) T j := by
    intro l hl'
    refine ⟨h.right.scope.ge (h.left.scope.le hl'.1),?_⟩
    rintro ⟨A,hA,hAl⟩
    have hm : A ∈ perp (hull (flipList b) {j,k}) := by
      refine mem_perp_hull.mpr ?_
      rintro _ (rfl|rfl)
      · exact hA.2
      exact by_contra fun hn => hk'.2 (seen_active _ hA hn)
    rw [hh] at hm
    exact hAl (mem_perp_hull.mp hm l hl')
  exact he ((cell_eq (ht (in_cell (h.left.scope.ge hi.1)))) ▸ ht)

theorem triple' (h : GridTen a b c s P Q S T) (hi : i ∈ out c s P Q) :
    cell (flipList b) T i ⊆ out c s P Q ∧ (cell (flipList b) T i).ncard = 3 := by
  obtain ⟨hl,hm,_⟩ := h.swap.triple ((turn_out _ _ _ _).ge hi)
  exact ⟨hl.trans (turn_out _ _ _ _).le,hm⟩

theorem out_limit (h : GridTen a b c s P Q S T) :
    (out c s P Q).ncard ≤ 9 := by
  obtain ⟨o,ho,hc,_⟩ := h.left.singleton
  have he : out c s P Q ⊆ s \ {o} := by
    refine fun i hi => ⟨hi.1,?_⟩
    rintro rfl
    obtain ⟨Z,hZ,hZi⟩ := hi.2
    exact hZi (mem_perp'.mp (show Z ∈ perp (byCols P) by rw [perp_cols];exact hZ.2) _ hc)
  have := Set.ncard_mono he
  have := Set.ncard_sdiff_singleton_add_one ho
  have := h.left.ten
  omega

theorem covers (h : GridTen a b c s P Q S T)
    (hi : i ∈ out c s P Q) (he : ¬cell a S i ⊆ cell (flipList b) T i) :
    (out c s P Q).ncard = 9 ∧ ∀ j ∈ out c s P Q, ∃ k ∈ cell a S i, j ∈ cell (flipList b) T k := by
  obtain ⟨ho,hh,_⟩ := h.triple hi
  obtain ⟨p,q,r,hpq,hpr,hqr,ht⟩ := Set.ncard_eq_three.mp hh
  have hp : p ∈ cell a S i := by simp [ht]
  have hq : q ∈ cell a S i := by simp [ht]
  have hr : r ∈ cell a S i := by simp [ht]
  obtain ⟨h₁,h₁'⟩ := h.triple' (ho hp)
  obtain ⟨h₂,h₂'⟩ := h.triple' (ho hq)
  obtain ⟨h₃,h₃'⟩ := h.triple' (ho hr)
  have hv := Set.union_subset (Set.union_subset h₁ h₂) h₃
  have hv' : (cell (flipList b) T p ∪ cell (flipList b) T q ∪ cell (flipList b) T r).ncard = 9 := by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨distinct_cells (h.across hi he hp hr hpr),distinct_cells (h.across hi he hq hr hqr)⟩),
      Set.ncard_union_eq (distinct_cells (h.across hi he hp hq hpq)),h₁',h₂',h₃']
  have hu := Set.eq_of_subset_of_ncard_le hv (h.out_limit.trans hv'.ge)
  refine ⟨hu ▸ hv',fun j hj => ?_⟩
  rcases hu.ge hj with (hj|hj)|hj
  · exact ⟨p,hp,hj⟩
  · exact ⟨q,hq,hj⟩
  exact ⟨r,hr,hj⟩

theorem spread (h : GridTen a b c s P Q S T) (hi : i ∈ out c s P Q) :
    ¬cell a S i ⊆ cell (flipList b) T i := by
  intro he
  have := h.many
  have := (h.triple hi).2.1
  obtain ⟨j,hj,hji⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (cell a S i).ncard < (out c s P Q).ncard by omega)
  have hj' : ¬cell a S j ⊆ cell (flipList b) T j := fun hj' => hji (h.single_shared hi hj he hj')
  obtain ⟨k,hk,hik⟩ := (h.covers hj hj').2 _ hi
  have he' := Set.eq_of_subset_of_ncard_le he (by rw [(h.triple hi).2.1,(h.triple' hi).2])
  have hki : k ∈ cell a S i := by
    rw [he',← cell_eq hik]
    exact in_cell (h.right.scope.ge (h.left.scope.le hk.1))
  exact Set.disjoint_left.mp (distinct_cells hji) hki hk

theorem positions (h : GridTen a b c s P Q S T) :
    ∃ o ∈ s, out c s P Q = s \ {o} ∧ c o ∈ byCols P ∧ c o ∈ byRows Q ∧ c o ≠ 0 ∧
      cell a S o = {o} ∧ cell (flipList b) T o = {o} := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (out c s P Q).ncard ≠ 0 by have := h.many;omega)
  have hm := (h.covers hi (h.spread hi)).1
  obtain ⟨o,ho,hc,hc0,ho',_⟩ := h.left.singleton
  have he : out c s P Q = s \ {o} := by
    refine Set.eq_of_subset_of_ncard_le (fun j hj => ⟨hj.1,?_⟩) ?_
    · rintro rfl
      have := (h.triple hj).2.1
      rw [ho',Set.ncard_singleton] at this
      contradiction
    have := Set.ncard_sdiff_singleton_add_one ho
    have := h.left.ten
    omega
  obtain ⟨k,hk,hck,_,hk',_⟩ := h.right.singleton
  have hko : k = o := by
    by_contra hn
    have := (h.triple' (he.ge ⟨hk,hn⟩)).2
    rw [hk',Set.ncard_singleton] at this
    contradiction
  subst k
  refine ⟨o,ho,he,hc,?_,hc0,ho',hk'⟩
  rw [← turn_cols,turn_mem]
  exact hck

end GridTen

end

variable {g v w : Set I} {k l o : I}

open GridTen

/-- A seven of the first pencil, meeting two triples and the singleton. -/
structure GridView (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) (S T : Family F₃)
    (X : M F₃) (o i j : I) : Prop extends GridTen a b c s P Q S T where
  mem : X ∈ S
  weight : wt a X = 7
  spot : o ∈ s
  off : out c s P Q = s \ {o}
  start : i ∈ out c s P Q
  last : j ∈ out c s P Q
  diff : j ∉ cell a S i
  scope : seen a X = insert o (cell a S i ∪ cell a S j)

theorem GridTen.view (h : GridTen a b c s P Q S T) (ho : o ∈ s)
    (hout : out c s P Q = s \ {o}) (hx : X ∈ S) (hw : wt a X = 7) :
    ∃ i j, GridView a b c s P Q S T X o i j := by
  let D := seen a X
  have hd : D.ncard = 7 := hw
  have hs : D ⊆ s := (seen_active a hx).trans h.left.scope.le
  have hv : D \ {o} ⊆ out c s P Q := by rw [hout];exact Set.sdiff_subset_sdiff_left hs
  obtain ⟨i,hi,hi'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({o} : Set I).ncard < D.ncard by rw [Set.ncard_singleton,hd];decide)
  have hi₀ := hv (show i ∈ D \ {o} from ⟨hi,hi'⟩)
  have h₁ := (h.triple hi₀).2.1
  obtain ⟨j,hj,hj'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (insert o (cell a S i)).ncard < D.ncard by have := Set.ncard_insert_le o (cell a S i);omega)
  have hj₀ := hv (show j ∈ D \ {o} from ⟨hj,fun he => hj' (.inl he)⟩)
  have hji : j ∉ cell a S i := fun he => hj' (.inr he)
  have hl := Set.union_subset (cell_seen hx hi) (cell_seen hx hj)
  have hh : (cell a S i ∪ cell a S j).ncard = 6 := by
    rw [Set.ncard_union_eq (distinct_cells hji),h₁,(h.triple hj₀).2.1]
  obtain ⟨k,hk,hk'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (cell a S i ∪ cell a S j).ncard < D.ncard by omega)
  have hko : k = o := by
    by_contra hn
    have hk₀ := hv (show k ∈ D \ {o} from ⟨hk,hn⟩)
    have he := Set.ncard_mono (Set.union_subset hl (cell_seen hx hk))
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨distinct_cells (fun h => hk' (.inl h)),distinct_cells (fun h => hk' (.inr h))⟩),
      (h.triple hk₀).2.1,hh,show (seen a X).ncard = 7 from hw] at he
    omega
  subst k
  refine ⟨i,j,h,hx,hw,ho,hout,hi₀,hj₀,hji,?_⟩
  apply Eq.symm
  exact Set.eq_of_subset_of_ncard_le (Set.insert_subset hk hl) (by
    rw [Set.ncard_insert_of_notMem hk',hh];exact hd.le)

namespace GridView

theorem swap (h : GridView a b c s P Q S T X o i j) :
    GridView a b c s P Q S T X o j i :=
  ⟨h.toGridTen,h.mem,h.weight,h.spot,h.off,h.last,h.start,
    Set.disjoint_left.mp (distinct_cells h.diff) (in_cell (h.left.scope.ge h.start.1)),
    by rw [h.scope,Set.union_comm]⟩

theorem triple (h : GridView a b c s P Q S T X o i j) :
    (cell a S i).ncard = 3 := (h.toGridTen.triple h.start).2.1

theorem inD (h : GridView a b c s P Q S T X o i j) :
    cell a S i ⊆ seen a X := fun _ hi => h.scope.ge (.inr (.inl hi))

theorem isolated (h : GridView a b c s P Q S T X o i j) (hk : k ∈ cell a S i) :
    ∃ Z ∈ perp (byRows Q), k ∈ seen c Z ∧ seen c Z ∩ cell a S i ⊆ {k} ∧ o ∉ seen c Z := by
  have hk' := (h.toGridTen.triple h.start).1 hk
  have hm := (h.toGridTen.triple' hk').2
  obtain ⟨Z,hz,he⟩ := h.right.private_cell hk'.1 hm
  have he' : s ∩ seen c Zᵀ = cell (flipList b) T k := by
    have hh := seen_transpose c Zᵀ
    rw [transpose_transpose] at hh
    rwa [← hh]
  refine ⟨Zᵀ,?_,(he'.ge (in_cell (h.right.scope.ge hk'.1))).2,?_,?_⟩
  · rw [← turn_cols,← turn_perp,turn_mem,transpose_transpose];exact hz
  · intro l hl
    by_contra hn
    exact h.toGridTen.across h.start (h.toGridTen.spread h.start) hk hl.2
      (Ne.symm hn) (he'.le ⟨h.left.scope.le hl.2.1,hl.1⟩)
  intro ho
  exact (h.off.le ((h.toGridTen.triple' hk').1 (he'.le ⟨h.spot,ho⟩))).2 rfl

end GridView

end

def NoSolo (c : I → M K) (t : Set I) :=
  ∀ Z i, i ∈ t ∩ seen c Z → ¬ t ∩ seen c Z ⊆ {i}

theorem Formula.noSolo (h : Formula a b c) (he : X * Y = 0) :
    NoSolo c (seen a X ∩ seen b Y) := by
  rintro Z i ⟨⟨hi,hj⟩,hk⟩ ht
  have hh := h X Y Z
  rw [he,zero_mul,trace_zero,Finset.sum_eq_single i] at hh
  · exact mul_ne_zero (mul_ne_zero hi hj) hk hh.symm
  · intro j _ hj
    by_contra hn
    simp only [mul_eq_zero,not_or] at hn
    exact hj (ht hn)
  simp

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace GridView

variable {o k : I}

theorem nz (h : GridView a b c s P Q S T X o i j) : c o ≠ 0 := by
  obtain ⟨l,hl,he,_,_,h0,_⟩ := h.toGridTen.positions
  have : o = l := by
    by_contra hn
    exact (h.off.le (he.ge ⟨h.spot,hn⟩)).2 rfl
  rwa [this]

theorem meet (h : GridView a b c s P Q S T X o i j) (ht : t ⊆ seen a X)
    (hne : t.Nonempty) (ns : NoSolo c t) : (t ∩ cell a S i).Nonempty := by
  by_contra hn
  have he : t ⊆ insert o (cell a S j) := by
    intro k hk
    rcases h.scope.le (ht hk) with ho|hi|hj
    · exact .inl ho
    · exact (hn ⟨k,hk,hi⟩).elim
    exact .inr hj
  have ho : t ⊆ {o} := by
    intro k hk
    refine (he hk).resolve_right fun hj => ?_
    obtain ⟨Z,_,hz,hs,hzo⟩ := h.swap.isolated hj
    refine ns Z k ⟨hk,hz⟩ ?_
    rintro l ⟨hl,hlz⟩
    exact hs ⟨hlz,(he hl).resolve_left (fun hl' => hzo ((show l = o from hl') ▸ hlz))⟩
  obtain ⟨Z,_,hz⟩ := separator (S := ⊥) (by rw [mem_bot];exact h.nz : c o ∉ (⊥ : Family F₃))
  obtain ⟨k,hk⟩ := hne
  have hko : k = o := ho hk
  subst k
  exact ns Z o ⟨hk,hz⟩ (Set.inter_subset_left.trans ho)

theorem two (h : GridView a b c s P Q S T X o i j) (ht : t ⊆ seen a X)
    (hne : t.Nonempty) (ns : NoSolo c t) : 2 ≤ (t ∩ cell a S i).ncard := by
  obtain ⟨k,hk,hg⟩ := h.meet ht hne ns
  obtain ⟨Z,_,he⟩ := h.left.private_cell h.start.1 h.triple
  by_contra! hn
  refine ns Z k ⟨hk,(he.ge hg).2⟩ ?_
  rintro l ⟨hl,hz⟩
  have hl' := h.left.scope.le (seen_active a h.mem (ht hl))
  exact (Set.ncard_le_one (s := t ∩ cell a S i) (by exact Set.toFinite _)).mp (Nat.le_of_lt_succ hn) l ⟨hl,he.le ⟨hl',hz⟩⟩ k ⟨hk,hg⟩

theorem four (h : GridView a b c s P Q S T X o i j) (ht : t ⊆ seen a X)
    (hne : t.Nonempty) (ns : NoSolo c t) : 4 ≤ t.ncard := by
  have := h.two ht hne ns
  have := h.swap.two ht hne ns
  have hl : t ∩ cell a S i ∪ t ∩ cell a S j ⊆ t :=
    Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hh := Set.ncard_mono hl
  rw [Set.ncard_union_eq ((distinct_cells h.diff).mono Set.inter_subset_right Set.inter_subset_right)] at hh
  omega

end GridView

section

variable {R : Lines F₃} {L : Family F₃} {o k : I} {e v : Set I}

structure GridSide (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) (S T : Family F₃)
    (X : M F₃) (o i j : I) (e : Set I) (R : Lines F₃) (L : Family F₃) : Prop
    extends GridView a b c s P Q S T X o i j where
  side : WideRay (flipList a) (flipList c) (flipList b) e R L
  base : Xᵀ ∈ L

namespace GridSide

theorem swap (h : GridSide a b c s P Q S T X o i j e R L) :
    GridSide a b c s P Q S T X o j i e R L := ⟨h.toGridView.swap,h.side,h.base⟩

theorem sub (h : GridSide a b c s P Q S T X o i j e R L) : seen a X ⊆ e :=
  (seen_transpose a X).ge.trans ((seen_active _ h.base).trans h.side.scope.le)

theorem ns (h : GridSide a b c s P Q S T X o i j e R L) (hy : Y ∈ L)
    (hz : Z ∈ perp (byCols R)) :
    NoSolo c (seen (flipList a) Y ∩ seen (flipList b) Z) := by
  rw [perp_cols] at hz
  have he := normal_product (h.side.sub hy) hz
  have he' : Yᵀ * Zᵀ = 0 := by rw [← transpose_mul,he,transpose_zero]
  have hh := h.left.formula.noSolo he'
  rw [← seen_transpose a Yᵀ,← seen_transpose b Zᵀ,transpose_transpose,transpose_transpose] at hh
  exact hh

theorem nsX (h : GridSide a b c s P Q S T X o i j e R L) (hz : Z ∈ perp (byCols R)) :
    NoSolo c (seen a X ∩ seen (flipList b) Z) := by
  rw [← seen_transpose a X]
  exact h.ns h.base hz

theorem width2 (h : GridSide a b c s P Q S T X o i j e R L) :
    readWidth (flipList b) (perp (byCols R)) (seen a X) = 2 := by
  rw [← seen_transpose a X]
  exact (h.side.seven h.base ((wt_transpose a X).trans h.weight)).2.2

theorem extra (h : GridSide a b c s P Q S T X o i j e R L) (k : I) :
    ∃ Z ∈ perp (byCols R), k ∉ seen (flipList b) Z ∧
      (seen a X ∩ seen (flipList b) Z).Nonempty := by
  let B := flipList b
  let C := perp (byCols R)
  have he : readWidth B (C ⊓ perp (hull B {k})) (seen a X \ {k}) ≠ 0 := by
    have := read_drop B C (seen a X) {k}
    have hh := read_le B C {k}
    rw [Set.ncard_singleton] at hh
    have : readWidth B C (seen a X) = 2 := h.width2
    omega
  rw [ne_eq,read_zero] at he
  obtain ⟨l,hl,hl'⟩ := Set.not_subset.mp he
  obtain ⟨Z,⟨hz,hz'⟩,hlZ⟩ := not_not.mp hl'
  exact ⟨Z,hz,fun hn => hn (mem_perp_hull.mp hz' k rfl),l,hl.1,hlZ⟩

theorem all (h : GridSide a b c s P Q S T X o i j e R L) :
    cell a S i ⊆ active (flipList b) (perp (byCols R)) := by
  let C := perp (byCols R)
  let B := flipList b
  let t := cell a S i ∩ active B C
  have ht (Z) (hz : Z ∈ C) (hn : (seen a X ∩ seen B Z).Nonempty) :
      2 ≤ ((seen a X ∩ seen B Z) ∩ cell a S i).ncard :=
    h.two Set.inter_subset_left hn (h.nsX hz)
  obtain ⟨Z,hz,_,hn⟩ := h.extra i
  obtain ⟨k,hk,hk'⟩ := h.meet Set.inter_subset_left hn (h.nsX hz)
  obtain ⟨Y,hy,hyk,hn'⟩ := h.extra k
  have hv : (seen a X ∩ seen B Y) ∩ cell a S i ⊆ t \ {k} := by
    rintro l ⟨⟨_,hl⟩,hl'⟩
    exact ⟨⟨hl',Y,hy,hl⟩,fun he => hyk ((show l = k from he) ▸ hl)⟩
  have he : t = cell a S i := by
    apply Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    have := Set.ncard_sdiff_singleton_add_one (show k ∈ t from ⟨hk',Z,hz,hk.2⟩)
    have := (ht Y hy hn').trans (Set.ncard_mono hv)
    rw [h.triple];change 3 ≤ t.ncard
    omega
  exact he.ge.trans Set.inter_subset_right

theorem hit (h : GridSide a b c s P Q S T X o i j e R L) (ht : t ⊆ seen a X)
    (ht' : t.Nonempty) (ns : NoSolo c t) (hy : Y ∈ L) (hy0 : Y ≠ 0) :
    (t ∩ seen (flipList a) Y).Nonempty := by
  refine h.side.hit h.base ((wt_transpose a X).trans h.weight) ?_
    (ht.trans (seen_transpose a X).ge) (h.four ht ht' ns) hy hy0
  rw [seen_transpose]
  have hl := Set.ncard_mono (Set.union_subset
    (Set.subset_inter h.inD h.all) (Set.subset_inter h.swap.inD h.swap.all))
  rw [Set.ncard_union_eq (distinct_cells h.diff),h.triple,h.swap.triple] at hl
  exact hl

theorem twice (h : GridSide a b c s P Q S T X o i j e R L) (hz : Z ∈ perp (byCols R))
    (hne : (e ∩ seen (flipList b) Z).Nonempty) (hv : e ∩ seen (flipList b) Z ⊆ seen a X)
    (hy : Y ∈ L) (hy0 : Y ≠ 0) :
    2 ≤ ((seen (flipList a) Y ∩ seen (flipList b) Z) ∩ cell a S i).ncard := by
  have he : e ∩ seen (flipList b) Z = seen a X ∩ seen (flipList b) Z :=
    Set.Subset.antisymm (Set.subset_inter hv Set.inter_subset_right)
      (Set.inter_subset_inter h.sub (Set.Subset.refl _))
  have hs : seen (flipList a) Y ∩ seen (flipList b) Z ⊆ seen a X :=
    fun k hk => hv ⟨h.side.scope.le (seen_active _ hy hk.1),hk.2⟩
  have hn := h.nsX hz
  rw [← he] at hn
  obtain ⟨k,⟨_,hk⟩,hky⟩ := h.hit hv hne hn hy hy0
  exact h.two hs ⟨k,hky,hk⟩ (h.ns hy hz)

theorem kills (h : GridSide a b c s P Q S T X o i j e R L) (hk : k ∈ cell a S i) :
    ∃ Y ∈ L, Y ≠ 0 ∧ k ∉ seen (flipList a) Y := by
  have hd : finrank F₃ (cut (flipList a) L k) = 1 := by
    have := dim_cut _ _ (h.side.scope.ge (h.sub (h.inD hk)))
    have := h.side.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim hd.ge
  exact ⟨Y,hy.1,hy0,fun h => h hy.2⟩

theorem fill (h : GridSide a b c s P Q S T X o i j e R L) (hz : Z ∈ perp (byCols R))
    (hne : (e ∩ seen (flipList b) Z).Nonempty) (hv : e ∩ seen (flipList b) Z ⊆ seen a X)
    (hk : k ∈ cell a S i) {l : I} (hl : l ∈ cell a S i) (hkl : k ≠ l) :
    l ∈ seen (flipList b) Z ∧ ∃ Y ∈ L, k ∉ seen (flipList a) Y ∧ l ∈ seen (flipList a) Y := by
  obtain ⟨Y,hy,hy0,hyk⟩ := h.kills hk
  have he : (seen (flipList a) Y ∩ seen (flipList b) Z) ∩ cell a S i = cell a S i \ {k} := by
    refine Set.eq_of_subset_of_ncard_le (fun _ hh => ⟨hh.2,fun hh' =>
      hyk ((Set.mem_singleton_iff.mp hh') ▸ hh.1.1)⟩) ?_
    have := h.triple
    have := Set.ncard_sdiff_singleton_add_one hk
    have := h.twice hz hne hv hy hy0
    omega
  have hh := he.ge (show l ∈ cell a S i \ {k} from ⟨hl,Ne.symm hkl⟩)
  exact ⟨hh.1.2,Y,hy,hyk,hh.1.1⟩

theorem full (h : GridSide a b c s P Q S T X o i j e R L) (hz : Z ∈ perp (byCols R))
    (hne : (e ∩ seen (flipList b) Z).Nonempty) (hv : e ∩ seen (flipList b) Z ⊆ seen a X) :
    cell a S i ⊆ seen (flipList b) Z := by
  intro l hl
  obtain ⟨k,hk,hkl⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({l} : Set I).ncard < (cell a S i).ncard by rw [Set.ncard_singleton,h.triple];decide)
  exact (h.fill hz hne hv hk hl hkl).1

theorem covers (h : GridSide a b c s P Q S T X o i j e R L) (hy : Y ∈ perp (byCols R))
    (hs : e ∩ seen (flipList b) Y ⊆ s) (hn : (seen a X ∩ seen (flipList b) Y).Nonempty) :
    cell a S i ⊆ seen (flipList b) Y := by
  obtain ⟨Z,hz,he,hv⟩ := h.side.alone h.base ((wt_transpose a X).trans h.weight)
  rw [seen_transpose] at hv
  obtain ⟨l,⟨_,hly⟩,hl⟩ := h.meet Set.inter_subset_left hn (h.nsX hy)
  intro k hk
  by_contra hk'
  have hkl : k ≠ l := fun h => hk' (h ▸ hly)
  obtain ⟨m,hm,hm'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({k,l} : Set I).ncard < (cell a S i).ncard by rw [h.triple,Set.ncard_pair hkl];decide)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hm'
  have hg : cell a S i = {k,l,m} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hk (Set.insert_subset hl
      (Set.singleton_subset_iff.mpr hm))) ?_).symm
    rw [Set.ncard_insert_of_notMem (by simp [hkl, Ne.symm hm'.1]),Set.ncard_pair (Ne.symm hm'.2),h.triple]
  obtain ⟨_,A,ha,ham,hal⟩ := h.fill hz he hv hm hl hm'.2
  obtain ⟨B,_,hb⟩ := h.left.private_cell h.start.1 h.triple
  refine h.ns ha hy B l ⟨⟨hal,hly⟩,(hb.ge hl).2⟩ ?_
  rintro r ⟨⟨hra,hry⟩,hrb⟩
  have hr := hb.le ⟨hs ⟨h.side.scope.le (seen_active _ ha hra),hry⟩,hrb⟩
  rw [hg] at hr
  rcases hr with rfl|rfl|rfl
  · contradiction
  · exact rfl
  contradiction

theorem special (h : GridSide a b c s P Q S T X o i j e R L) :
    ∃ Y ∈ perp (byCols R), i ∈ seen (flipList b) Y ∧ o ∉ seen (flipList b) Y ∧
      seen (flipList b) Y ⊆ s := by
  have hd : finrank F₃ (rectangle Q (normal R)) = 2 := by
    obtain ⟨q,hq,hq'⟩ := line_shape h.right.line
    rw [hq',ray_rectangle _ hq,dim_inj _ _ (dy_inj hq),plane_normal h.side.line]
  have hl : T ⊔ rectangle Q (normal R) ≤ byCols Q := sup_le h.right.sub inf_le_left
  have hh := finrank_mono hl
  rw [cols_dim,h.right.line] at hh
  have := finrank_sup_add_finrank_inf_eq T (rectangle Q (normal R))
  have := h.right.dim
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := T ⊓ rectangle Q (normal R)) (by omega)
  have hy' : Y ∈ perp (byCols R) := by rw [perp_cols];exact hy.2.2
  have hw : 7 ≤ (seen (flipList b) Y).ncard :=
    (h.right.min h.right.formula).fst Y (pure_cols h.right.line h.right.sub _ hy.1 hy0)
  have hs := (seen_active _ hy.1).trans h.right.scope.le
  have hn : (seen a X ∩ seen (flipList b) Y).Nonempty := by
    by_contra hh
    have := Set.ncard_mono (Set.union_subset ((seen_active _ h.mem).trans h.left.scope.le) hs)
    rw [Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hh)),
      h.left.ten,show (seen a X).ncard = 7 from h.weight] at this
    omega
  have hg := h.covers hy' (Set.inter_subset_right.trans hs) hn
  refine ⟨Y,hy',hg (in_cell (h.left.scope.ge h.start.1)),?_,hs⟩
  intro ho
  have he : s ⊆ seen (flipList b) Y := by
    intro l hl
    by_cases h₁ : l = o
    · rwa [h₁]
    obtain ⟨k,hk,hk'⟩ := (h.toGridTen.covers h.start (h.toGridTen.spread h.start)).2 l
      (h.off.ge ⟨hl,h₁⟩)
    exact cell_seen hy.1 (hg hk) hk'
  obtain ⟨A,ha,hA⟩ := pair_inside h.right.dim.ge hy.1 hy0
  have hpair := four_weights (flipList b) Y A
  rw [hA.seen_union h.right.dim hy.1 ha,h.right.scope,h.right.ten,wt,
    Set.Subset.antisymm hs he,h.right.ten] at hpair
  have hw' (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : 7 ≤ wt (flipList b) Z :=
    (h.right.min h.right.formula).fst Z (pure_cols h.right.line h.right.sub _ hz hz0)
  have := hw' _ ha hA.symm.1
  have := hw' _ (add_mem hy.1 ha) hA.add_nonzero
  have := hw' _ (sub_mem hy.1 ha) hA.sub_nonzero
  omega

end GridSide

theorem GridSide.misses (h : GridSide a b c s P Q S T X o i j e R L) (hz : Z ∈ perp (byCols R))
    (hv : e ∩ seen (flipList b) Z ⊆ seen a X) : o ∉ seen (flipList b) Z := by
  obtain ⟨Y,hy,hyi,hyo,hys⟩ := h.special
  let B := flipList b
  let d := trace (B i * Z) / trace (B i * Y)
  let W := Z - d • Y
  have hw : W ∈ perp (byCols R) := sub_mem hz (smul_mem _ _ hy)
  have he (k) : k ∈ seen B W ↔ trace (B k * Z) - d * trace (B k * Y) ≠ 0 := by
    change trace (B k * (Z - d • Y)) ≠ 0 ↔ _
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
  have hi : i ∉ seen B W := by
    rw [he];unfold d;rw [div_mul_cancel₀ _ hyi,sub_self];simp
  have hs : e ∩ seen B W ⊆ s := by
    rintro k ⟨hk,hwk⟩
    by_cases hky : k ∈ seen B Y
    · exact hys hky
    apply h.left.scope.le
    apply seen_active _ h.mem
    refine hv ⟨hk,?_⟩
    rw [he,not_not.mp hky,mul_zero,sub_zero] at hwk
    exact hwk
  intro ho
  have ho' : o ∈ seen B W := by
    rw [he,not_not.mp hyo,mul_zero,sub_zero]
    exact ho
  exact hi (h.covers hw hs ⟨o,h.scope.ge (.inl rfl),ho'⟩ (in_cell (h.left.scope.ge h.start.1)))

theorem GridSide.row (h : GridSide a b c s P Q S T X o i j e R L) : b o ∈ byRows (rPart X) := by
  obtain ⟨Z,hz,he,hv⟩ := h.side.alone h.base ((wt_transpose a X).trans h.weight)
  rw [seen_transpose] at hv
  let v := e ∩ seen (flipList b) Z
  have hh : v = seen a X \ {o} := by
    refine Set.Subset.antisymm (fun k hk =>
      ⟨hv hk,fun hk' => h.misses hz hv ((Set.mem_singleton_iff.mp hk') ▸ hk.2)⟩) ?_
    rintro k ⟨hk,hk'⟩
    exact ⟨h.sub hk,((h.scope.le hk).resolve_left hk').elim (fun hk => h.full hz he hv hk)
      (fun hk => h.swap.full hz he hv hk)⟩
  have hv' : v.ncard = 6 := by
    rw [hh]
    have := Set.ncard_sdiff_singleton_add_one (show o ∈ seen a X from h.scope.ge (.inl rfl))
    have : (seen a X).ncard = 7 := h.weight
    omega
  have hs : readWidth (flipList a) L v = 2 := by
    have hl : L ⊓ perp (hull (flipList a) v) = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro Y ⟨hy,hy'⟩
      rw [mem_bot]
      by_contra hn
      have ns : NoSolo c v := by
        have hg : v = seen a X ∩ seen (flipList b) Z :=
          Set.Subset.antisymm (Set.subset_inter hv Set.inter_subset_right)
            (Set.inter_subset_inter h.sub (Set.Subset.refl _))
        rw [hg]
        exact h.nsX hz
      obtain ⟨k,hk,hky⟩ := h.hit hv he ns hy hn
      exact hky (mem_perp_hull.mp hy' k hk)
    have hd := read_sum (flipList a) L v
    rwa [hl,finrank_bot,add_zero,h.side.dim] at hd
  have hw := h.side.formula.projected_relations (cols_sends h.side.sub) h.side.scope.le hz
    (u := v) (t := ∅) Set.inter_subset_right Set.subset_union_left Set.inter_subset_left
  rw [show perp (hull (flipList c) ∅) = ⊤ by simp [hull,perp],read_top,flip_width,hs,hv',hh] at hw
  have hd := (h.side.seven h.base ((wt_transpose a X).trans h.weight)).1
  rw [seen_transpose,flip_width] at hd
  obtain ⟨A,ha,ha'⟩ := Five.unit_input c (s := seen a X) (i := o) (by omega)
  exact single_row h.left.formula.cycle.cycle ha' ha (h.scope.ge (.inl rfl))

theorem GridTen.pinned (h : GridTen a b c s P Q S T)
    (ho : o ∈ s) (hout : GridTen.out c s P Q = s \ {o}) (hx : X ∈ S) (hw : wt a X = 7) :
    X ∈ rectangle P (rPart (b o)) ∧ finrank F₃ (rPart (b o)) = 1 := by
  have hr : finrank F₃ (rPart X) = 1 := (rPart_dim X).trans (h.left.min.weight_seven_dyad h.left.formula h.left.length hw)
  obtain ⟨i,j,hg⟩ := h.view ho hout hx hw
  obtain ⟨L,hl,hd,hx',hm⟩ := h.left.min.through_cols h.left.formula.flip h.left.length hr
    (show Xᵀ ∈ byCols (rPart X) by rw [← turn_rows,turn_mem,transpose_transpose];exact row_space X)
    ((wt_transpose a X).trans hw)
  have he : GridSide a b c s P Q S T X o i j (active (flipList a) L) (rPart X) L :=
    ⟨hg,⟨h.left.min,h.left.formula.flip,h.left.length,hr,hl,hd,rfl,hm⟩,hx'⟩
  have hn : b o ≠ 0 := by
    obtain ⟨A,_,ha⟩ := h.right.scope.ge ho
    intro hz
    apply ha
    simp [flipList,hz]
  have hh : rPart (b o) = rPart X := by
    have := rank_nonzero hn
    have he1 := rank_le_rows he.row
    rw [hr] at he1
    exact Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr he.row) (by rw [rPart_dim,hr];omega)
  rw [hh]
  exact ⟨⟨h.left.sub hx,row_space X⟩,hr⟩

theorem GridTen.impossible (h : GridTen a b c s P Q S T) : False := by
  obtain ⟨o,ho,hout,_⟩ := h.positions
  obtain ⟨X,hx,hw,_⟩ := h.left.at_seven ho
  obtain ⟨i,hi,hi'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (seen a X).ncard < s.ncard by rw [h.left.ten,show (seen a X).ncard = 7 from hw];decide)
  obtain ⟨Y,hy,hw',hiy⟩ := h.left.at_seven hi
  obtain ⟨hx',hd⟩ := h.pinned ho hout hx hw
  have hy' := (h.pinned ho hout hy hw').1
  have hm : finrank F₃ (rectangle P (rPart (b o))) = 1 := by
    obtain ⟨p,hp,hp'⟩ := line_shape h.left.line
    rw [hp',ray_rectangle _ hp,dim_inj _ _ (dy_inj hp),hd]
  have hx0 : X ≠ 0 := by intro h0;simp [wt,h0,seen] at hw
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx')
    ((finrank_span_singleton hx0).trans hm.symm)
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (he.ge hy')
  apply hiy
  rw [Matrix.mul_smul,trace_smul,not_not.mp hi',smul_zero]

end

namespace WideRay

theorem dual (h : WideRay a b c s P S) (ht : s.ncard = 12) (hb : width b s = 7) :
    ∃ Q T, Decade b c a sᶜ Q T := by
  let T := perp (hull b s)
  have hc := h.formula.computes h.scope.le
  have hd : finrank F₃ (rightDirs S) = 2 := by
    have := column_ruling_dim h.line h.sub
    have := h.dim
    have := hc.right_dim
    omega
  have hl := perp_hull_le_cols hc.right_dirs
  have he : finrank F₃ T = 2 := by unfold T;have := dim_perp_hull b s;omega
  have hv := h.min.varying7 h.formula.cycle h.length (normal_line hd) hl he
    (Set.Subset.refl _)
  have := ncard_parts s
  have := h.length
  have := Set.ncard_mono (perp_scope b s)
  unfold T at he
  have ha := Set.eq_of_subset_of_ncard_le (perp_scope b s) (by omega)
  exact ⟨_,_,⟨⟨h.min,h.formula.cycle,h.length,normal_line hd,hl,he,ha,by omega⟩,by omega⟩⟩

theorem tight (h : WideRay a b c s P S) :
    width b s + readWidth c (perp (byCols P)) s = s.ncard := by
  obtain ⟨hl,hb,hw,hh,hc,hc'⟩ := h.data
  have := h.size
  by_contra hn
  have ht : s.ncard = 12 := by omega
  obtain ⟨Q,T,ht'⟩ := h.dual ht (by omega)
  have ha : width a sᶜ = 6 := by have := ht'.data.2.2.1;have := ht'.ten;omega
  let U := perp (hull c s)
  have hd : finrank F₃ U = 2 := by unfold U;have := dim_perp_hull c s;omega
  have hr : finrank F₃ (rightDirs U) = 1 := by
    have hg := h.formula.cycle.cycle.computes (perp_scope c s)
    have hv : 3 * finrank F₃ (rightDirs U) ≤ width a sᶜ := hg.right_dim
    have hv' := finrank_mono (show U ≤ byRows (rightDirs U) from right_min.mp le_rfl)
    rw [rows_dim] at hv'
    change finrank F₃ U ≤ 3 * finrank F₃ (rightDirs U) at hv'
    by_contra h₁
    have h₂ : finrank F₃ (rightDirs U) = 2 := by omega
    have hj : byRows (rightDirs U) ≤ hull a sᶜ := hg.right_dirs
    have he := Submodule.eq_of_le_of_finrank_le hj (by rw [rows_dim,h₂];exact ha.le)
    have := h.min.cap7 h.formula h.length h₂ he.ge
    have := ht'.ten
    omega
  have hu : turn U ≤ byCols (rightDirs U) := by
    rw [← turn_rows]
    intro X hx
    exact turn_mem.mpr (right_min.mp le_rfl (turn_mem.mp hx))
  have he : active (flipList c) (turn U) = sᶜ := by
    have hh := h.min.varying7 h.formula.cycle.cycle.flip h.length hr hu
      ((turn_dim U).trans hd) (Set.Subset.refl _)
    rw [flip_active] at hh ⊢
    have := ht'.ten
    exact Set.eq_of_subset_of_ncard_le (perp_scope c s) (show sᶜ.ncard ≤ (active c U).ncard by omega)
  have hg : GridTen b c a sᶜ Q (rightDirs U) T (turn U) :=
    ⟨ht',⟨⟨h.min,h.formula.cycle.cycle.flip,h.length,hr,hu,(turn_dim U).trans hd,he,by
      rw [ht'.ten];decide⟩,ht'.ten⟩⟩
  exact hg.impossible

end WideRay

end

/-- Partial output on a subset of positions. -/
def chunk (a b c : I → M K) (t : Set I) (X Y : M K) : M K :=
  ∑ i, if i ∈ t then (trace (a i * X) * trace (b i * Y)) • c i else 0

theorem chunk_factor (hl : finrank K L ≤ 1) (hm : ∀ Y, chunk a b c t X Y ∈ L) :
    ∃ B C, ∀ Y Z, trace (chunk a b c t X Y * Z) = trace (B * Y) * trace (C * Z) := by
  by_cases he : L = ⊥
  · exact ⟨0,0,fun Y Z => by simp [(show chunk a b c t X Y = 0 by simpa [he] using hm Y)]⟩
  have hn := mt Submodule.finrank_eq_zero.mp he
  obtain ⟨C,hc,hc0⟩ := nonzero_of_dim (A := L) (by omega)
  have he' := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hc)
    (by rw [finrank_span_singleton hc0];exact hl)
  obtain ⟨U,_,hu⟩ := separator (show C ∉ (⊥ : Family K) by rwa [mem_bot])
  let B := ∑ i, if i ∈ t then (trace (a i * X) * trace (c i * U)) • b i else 0
  have hb (Y) : trace (B * Y) = trace (chunk a b c t X Y * U) := by
    unfold B chunk
    rw [Matrix.sum_mul,trace_sum,Matrix.sum_mul,trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ t
    · simp [hi];ring
    simp [hi]
  refine ⟨(trace (C * U))⁻¹ • B,C,?_⟩
  intro Y Z
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (he'.ge (hm Y))
  rw [Matrix.smul_mul,trace_smul,hb,← hr,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul]
  simp only [smul_eq_mul]
  rw [mul_left_comm _ r,inv_mul_cancel₀ hu,mul_one]

theorem LeastSupport.no_chunk (hmin : LeastSupport a (K ∙ X)) (h : Formula a b c)
    (ht : t ⊆ seen a X) (ht' : 2 ≤ t.ncard) (hl : finrank K L ≤ 1)
    (hm : ∀ Y, chunk a b c t X Y ∈ L) : False := by
  obtain ⟨B,C,hbc⟩ := chunk_factor hl hm
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  let A := (trace (a i * X))⁻¹ • a i
  have ha : trace (A * X) = 1 := by
    unfold A
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,inv_mul_cancel₀ (ht hi)]
  let d := fun k => if k = i then A else if k ∈ t then a k - trace (a k * X) • A else a k
  let e := fun k => if k = i then B else b k
  let f := fun k => if k = i then C else c k
  have hd : Formula d e f := by
    intro W Y Z
    have hv := hbc Y Z
    unfold chunk at hv
    rw [Matrix.sum_mul,trace_sum] at hv
    rw [h]
    let r := trace (A * W) * (trace (B * Y) * trace (C * Z))
    let g := fun k => trace ((if k ∈ t then (trace (a k * X) * trace (b k * Y)) • c k else 0) * Z)
    have he : (∑ k, trace (A * W) * g k) = r := by
      rw [← Finset.mul_sum];exact congrArg (trace (A * W) * ·) hv
    refine Eq.trans (b := ∑ k, (trace (a k*W)*trace (b k*Y)*trace (c k*Z) -
      trace (A * W) * g k + (if k = i then r else 0))) ?_ ?_
    · simp [sum_add_distrib,sum_sub_distrib,he]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = i
    · subst k
      simp [d,e,f,r,g,hi,A]
      field_simp [show trace (a i * X) ≠ 0 from ht hi]
      ring
    by_cases hkt : k ∈ t
    · simp [d,e,f,g,hk,hkt,Matrix.sub_mul]
      ring
    simp [d,e,f,g,hk,hkt]
  have hv : seen d X ⊆ insert i (seen a X \ t) := by
    intro k hk
    by_cases hki : k = i
    · exact .inl hki
    change trace (d k * X) ≠ 0 at hk
    by_cases hkt : k ∈ t
    · simp [d,hkt,hki,Matrix.sub_mul,ha] at hk
    exact .inr ⟨by simpa [d,hkt,hki,seen] using hk,hkt⟩
  have hh := hmin hd
  rw [active_line,active_line] at hh
  have := Set.ncard_mono hv
  have := Set.ncard_insert_le i (seen a X \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

omit [Fintype I] in
theorem read_ext (b : I → M K) (L : Family K) (t : Set I) :
    readWidth b (perp L) t + finrank K (L ⊓ hull b t : Family K) = width b t := by
  have hj : perp (L ⊔ hull b t) = perp L ⊓ perp (hull b t) := by
    refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_left) (le_perp.mp inf_le_right))
  have hr := read_sum b (perp L) t
  rw [← hj] at hr
  have := perp_dim (L ⊔ hull b t)
  have := perp_dim L
  have := finrank_sup_add_finrank_inf_eq L (hull b t)
  unfold width
  omega

omit [Fintype I] in
theorem split_test (ht : t ⊆ s)
    (hw : width b t + width b (s \ t) ≤ width b s) (Y : M K) :
    ∃ Z, ∀ i ∈ s, trace (b i * Z) = if i ∈ t then trace (b i * Y) else 0 := by
  have hh : width b s ≤ readWidth b (perp (hull b (s \ t))) t + width b (s \ t) := by
    have hd := dim_shortened b s (s \ t)
    rwa [Set.sdiff_sdiff_cancel_left ht] at hd
  have he : (perp (hull b (s \ t))).map (words b t) = (words b t).range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.map_le_range) (by
      rw [read_rank];change width b t ≤ readWidth _ _ _;omega)
  obtain ⟨Z,hZ,hz⟩ := he.ge (show words b t Y ∈ (words b t).range from ⟨Y,rfl⟩)

  refine ⟨Z,fun i hi => ?_⟩
  by_cases hit : i ∈ t
  · rw [ite_eq_left hit]
    exact congrFun hz ⟨i,hit⟩
  rw [ite_eq_right hit,mem_perp_hull.mp hZ i ⟨hi,hit⟩]

theorem LeastSupport.cell_width (hmin : LeastSupport a (K ∙ X)) (h : Formula a b c)
    (hx : X ∈ S) (hl : SendsTo S L) (hs : active a S = s) (ht : t ⊆ seen a X)
    (ht' : 2 ≤ t.ncard) (hw : width b t + width b (s \ t) ≤ width b s) :
    readWidth c (perp L) t + 2 ≤ width c t := by
  have hh := read_ext c L t
  by_contra! hsmall
  refine hmin.no_chunk h ht ht' (L := L ⊓ hull c t) (by omega) ?_
  intro Y
  have hy : seen a X ⊆ s := (seen_active _ hx).trans hs.le
  obtain ⟨Z,hz⟩ := split_test (ht.trans hy) hw Y
  refine ⟨?_,?_⟩
  · have he : chunk a b c t X Y = X * Z := by
      rw [chunk,h.output]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ seen a X
      · rw [hz i (hy hi)]
        split <;> simp
      simp [show trace (a i * X) = 0 from not_not.mp hi,show i ∉ t from fun he => hi (ht he)]
    rw [he]
    exact hl hx _
  unfold chunk
  apply sum_mem
  intro i _
  split
  · exact smul_mem _ _ (mem_hull c (by assumption))
  exact zero_mem _

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem Uniform.least_seven (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hw : wt a X = 7) : LeastSupport a (F₃ ∙ X) := by
  intro a' b' c' h'
  rw [active_line,active_line,show (seen a X).ncard = 7 from hw]
  exact (hu h').fst _ (hu.weight_seven_dyad h hn hw)

theorem SmallRay.wide (h : SmallRay a b c s P S) : WideRay a b c s P S :=
  ⟨h.min,h.formula,h.length,h.line,h.sub,h.dim,h.scope,h.size.trans (by decide)⟩

namespace WideRay

theorem limit (h : WideRay a b c s P S) (hi : i ∈ s) :
    (cell a S i).ncard + 7 ≤ s.ncard := by
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  have hv := (h.min h.formula).fst Y (pure_cols h.line h.sub _ hy.1 hy0)
  have := Set.ncard_sdiff_add_ncard_of_subset (show active a (cut a S i) ⊆ s from
    (active_mono _ cut_le).trans h.scope.le)
  have := Set.ncard_mono (seen_active a hy)
  rw [cell,h.scope]
  unfold wt at hv
  omega

theorem pieces (h : WideRay a b c s P S) (hi : i ∈ s) :
    width b (cell a S i) + readWidth c (perp (byCols P)) (cell a S i) = (cell a S i).ncard ∧
    width b s = width b (cell a S i) + width b (s \ cell a S i) ∧
    readWidth c (perp (byCols P)) s = readWidth c (perp (byCols P)) (cell a S i) +
      readWidth c (perp (byCols P)) (s \ cell a S i) := by
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  have hh := h.formula.split_count (cols_sends h.sub) rfl rfl cut_le
    (h.scope.symm ▸ h.tight) hx (cell_seen hx hxi)
  rw [← h.scope,cell,Set.sdiff_sdiff_cancel_left (active_mono a cut_le)]
  exact ⟨hh.1,hh.2.2⟩

theorem independent (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7)
    (hi : i ∈ seen a X) (hb : width b (cell a S i) = 2) :
    width c (cell a S i) = (cell a S i).ncard := by
  have ht := cell_seen hx hi
  have hp := h.pieces (h.scope.le (seen_active _ hx hi))
  have := (h.min.least_seven h.formula h.length hw).cell_width h.formula hx
    (cols_sends h.sub) h.scope ht (by omega) hp.2.1.ge
  have := width_le c (cell a S i)
  omega

end WideRay

end

end Lemmata.MatmulRank23.Ternary
