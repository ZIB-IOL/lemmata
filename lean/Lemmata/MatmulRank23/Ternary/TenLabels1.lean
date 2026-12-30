module

public import Lemmata.MatmulRank23.Ternary.ResidualAtoms

/-!
# Ten positions in a physical six-space (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule
open scoped Classical

noncomputable section

/-- Support estimates after excluding ten physical labels and nine positions
for three block tests. -/
structure CpCaps (I : Type) [Fintype I] : Prop where
  physical9 : ∀ {a b c : I → M F₃} {P : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → hull a s ≤ byRows P → s.ncard ≤ 9
  triple10 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 3 ≤ finrank F₃ S →
    active a S ⊆ s → 10 ≤ s.ncard
  square14 : ∀ {a b c : I → M F₃} {P Q : Lines F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → finrank F₃ Q = 2 →
    active a (rectangle P Q) ⊆ s → 14 ≤ s.ncard
  four13 : ∀ {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃} {s : Set I},
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 4 ≤ finrank F₃ S →
    active a S ⊆ s → 13 ≤ s.ncard

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

section

open Border

/-- A ruling supported at exactly twelve positions. -/
structure Wall (a b c : I → M F₃) (s : Set I) (P : Lines F₃) : Prop extends Border a b c s P where

def NoWall (I : Type) [Fintype I] : Prop :=
  ∀ {a b c : I → M F₃} {s : Set I} {P : Lines F₃}, ¬ Wall a b c s P

theorem physical_reduction (hw : NoWall I)
    (hn : Fintype.card I ≤ 22) (h : Formula a b c) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byRows P) : s.ncard ≤ 9 := by
  let t := active a (byCols (normal P))
  have hs : t ⊆ sᶜ := by
    unfold t
    rw [← perp_rows]
    exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)
  have := h.ruling_support hn (normal_line hp) (Set.Subset.refl t)
  have := Set.ncard_mono hs
  have := ncard_parts s
  by_contra! hh
  exact hw (a := a) (b := b) (c := c) (s := t) (P := normal P)
    ⟨⟨⟨h,normal_line hp,rfl⟩,hn,by omega⟩⟩

namespace Wall

variable (h : Wall a b c s P)
include h

theorem ten : sᶜ.ncard = 10 := by
  have := ncard_parts s
  have := Near.twenty_two h.formula
  have := h.size
  have := h.count
  omega

theorem atom : ∃ Z ∈ perp (hull c s), Z.rank = 1 ∧ wt c Z = 3 := by
  obtain ⟨Z,_,hr,hw,hs⟩ := h.opposite_atom
  exact ⟨Z,mem_perp_hull.mpr (fun _ hi => by_contra fun hz => hs hz hi),hr,hw⟩

theorem either : WideBlock a b c sᶜ (normal P) (perp (hull c s)) ∨
    ∃ Q, NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s)) := by
  exact h.toBorder.split_block

theorem eq_sum : width b s + readWidth c (perp (byCols P)) s = s.ncard := by
  rw [h.width_b,h.excess,h.size]

theorem sub (i : I) : part a P i ⊆ s := Set.sdiff_subset.trans h.scope.le

theorem point (hi : i ∈ s) : i ∈ part a P i := in_cell (h.scope.ge hi)

theorem split (hi : i ∈ s) :
    width b (part a P i) + readWidth c (perp (byCols P)) (part a P i) = (part a P i).ncard ∧
    width b (part a P i) + width b (s \ part a P i) = 9 := by
  let t := active a (cut a (byCols P) i)
  have he : part a P i = s \ t := by rw [part,cell,h.scope]
  have hl : t ⊆ s := (active_mono _ cut_le).trans h.scope.le
  obtain ⟨X,hx,hx'⟩ := h.scope.ge hi
  obtain ⟨h₁,_,h₂,_⟩ := h.formula.split_count (cols_sends le_rfl) h.scope
    (show active a (cut a (byCols P) i) = t from rfl) cut_le h.eq_sum hx
    (he ▸ cell_seen hx hx')
  rw [he,Set.sdiff_sdiff_cancel_left hl]
  exact ⟨h₁,h₂.symm.trans h.width_b⟩

theorem nonzero_read (hi : i ∈ live c P s) :
    1 ≤ readWidth c (perp (byCols P)) (part a P i) :=
  Nat.pos_of_ne_zero fun hn => (read_zero _ _ _).mp hn (h.point hi.1) hi.2

theorem minimal : LeastSupport a (byCols P) := by
  intro a' b' c' h'
  rw [h.scope,h.size]
  exact h'.ruling_support h.count h.line (.refl _)

theorem at_least (hi : i ∈ live c P s) : 2 ≤ width b (part a P i) := by
  have hh : 2 + readWidth c (perp (byCols P)) (part a P i) ≤ (part a P i).ncard :=
    h.minimal.cell_bound h.formula (cols_sends le_rfl) h.scope h.eq_sum
      (h.scope.ge hi.1) (h.nonzero_read hi)
  have := (h.split hi.1).1
  omega

theorem at_most (hi : i ∈ live c P s) : width b (part a P i) ≤ 3 := by
  have := h.cap_four hi.1
  have := (h.split hi.1).1
  have := h.nonzero_read hi
  omega

end Wall

/-- A section of the block with exterior evaluations confined to one cell. -/
structure SectionAt (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (i : I) (Z : M F₃) :
    Prop extends Wall a b c s P where
  live : i ∈ Border.live c P s
  rows : Z ∈ byRows (normal P)
  outer : Z ∉ perp (hull c s)
  subset : s ∩ seen c Z ⊆ part a P i

/-- Three independent sections, at least two with exterior width two. -/
structure Trio (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (J : Axis → I)
    (D : Axis → M F₃) : Prop extends Wall a b c s P where
  lift : ∀ i, SectionAt a b c s P (J i) (D i)
  disjoint : ∀ i j, i ≠ j → Disjoint (part a P (J i)) (part a P (J j))

namespace Wall

variable (h : Wall a b c s P)
include h

theorem section_at (hi : i ∈ live c P s) :
    ∃ Z, SectionAt a b c s P i Z := by
  obtain ⟨_,Z,hz,ho,hs⟩ := h.private_section hi
  exact ⟨Z,h,hi,hz,ho,hs⟩

theorem trio : ∃ J D, Trio a b c s P J D := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := h.three_parts
  obtain ⟨X,hx⟩ := h.section_at hi
  obtain ⟨Y,hy⟩ := h.section_at hj
  obtain ⟨Z,hz⟩ := h.section_at hk
  let J : Axis → I := ![i,j,k]
  let D : Axis → M F₃ := ![X,Y,Z]
  have hl (g) : SectionAt a b c s P (J g) (D g) := by
    fin_cases g
    · exact hx
    · exact hy
    exact hz
  have hd (g l : Axis) (hgl : g < l) :
      Disjoint (part a P (J g)) (part a P (J l)) := by
    fin_cases g <;> fin_cases l <;> try contradiction
    · exact distinct_cells hij
    · exact distinct_cells hik
    exact distinct_cells hjk
  refine ⟨J,D,h,hl,fun g l hn => ?_⟩
  rcases lt_or_gt_of_ne hn with he|he
  · exact hd _ _ he
  exact (hd _ _ he).symm

end Wall

namespace Trio

variable {J : Axis → I} {A : Axis → M F₃} (h : Trio a b c s P J A)
    {m n o : Axis}
include h

theorem pivot (m : Axis) : ∃ i ∈ s, i ∈ seen c (A m) ∧ ∀ n : Axis, n ≠ m →
    trace (c i * A n) = 0 := by
  have hh : ¬∀ i ∈ s, trace (c i * A m) = 0 :=
    fun ht => (h.lift m).outer (mem_perp_hull.mpr ht)
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  exact ⟨i,hi,he,fun n hn => by_contra fun hp => Set.disjoint_left.mp (h.disjoint _ _ hn)
    ((h.lift n).subset ⟨hi,hp⟩) ((h.lift m).subset ⟨hi,he⟩)⟩

theorem independent (hh : Fintype.linearCombination F₃ A p ∈ perp (hull c s)) : p = 0 := by
  funext m
  obtain ⟨i,hi,he,ht⟩ := h.pivot m
  have hm := mem_perp_hull.mp hh _ hi
  rw [Fintype.linearCombination_apply,Matrix.mul_sum,trace_sum,Finset.sum_eq_single m] at hm
  · rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_right he
  · intro j _ hj
    rw [Matrix.mul_smul,trace_smul,ht j hj,smul_zero]
  simp

end Trio

end

structure Evaluator (B C : Family F₃) (x : V F₃) : Prop where
  nonzero : x ≠ 0
  disjoint : Disjoint B C
  full : B ⊔ C = ⊤
  kernel : (evalColumn x).ker ≤ C

section

variable {B C : Family F₃}

namespace Evaluator

variable (h : Evaluator B C x)
include h

theorem clear (hy : Y ∈ B) (hz : Z ∈ C) (he : Y *ᵥ x = Z *ᵥ x) : Y = 0 := by
  have hh : Y-Z ∈ C := h.kernel (LinearMap.mem_ker.mpr (sub_mulVec Y Z x |>.trans
    (sub_eq_zero.mpr he)))
  exact Submodule.disjoint_def.mp h.disjoint _ hy ((Submodule.sub_mem_iff_left C hz).mp hh)

theorem faithful (hy : Y ∈ B) (he : Y *ᵥ x = 0) : Y = 0 :=
  h.clear hy (zero_mem _) (he.trans (zero_mulVec _).symm)

theorem rank : finrank F₃ (B.map (evalColumn x)) = finrank F₃ B := by
  have hm := dim_map (evalColumn x) B
  rw [disjoint_iff.mp (Disjoint.mono_right h.kernel h.disjoint),finrank_bot,add_zero] at hm
  exact hm

theorem opposite :
    finrank F₃ B + finrank F₃ (C.map (evalColumn x)) ≤ 3 := by
  have hh := finrank_sup_add_finrank_inf_eq B C
  rw [h.full,disjoint_iff.mp h.disjoint,finrank_bot,add_zero,finrank_top,dimM] at hh
  have he := dim_map (evalColumn x) C
  rw [inf_eq_right.mpr h.kernel] at he
  have hr := LinearMap.finrank_range_add_finrank_ker (evalColumn x)
  rw [dimM] at hr
  have ht := (evalColumn x).range.finrank_le
  rw [dimV] at ht
  omega

theorem vanish (hd : finrank F₃ B = 3) (hz : Z ∈ C) : Z *ᵥ x = 0 := by
  have := h.opposite
  have he : C.map (evalColumn x) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (mem_bot _).mp (he.le ⟨_,hz,rfl⟩)

end Evaluator

end

section

open Border

namespace SectionAt

variable (h : SectionAt a b c s P i Z)
include h

theorem span : hull b (part a P i) ⊔ hull b (s \ part a P i) = ⊤ := by
  apply top_unique
  have he : hull b s = ⊤ := Submodule.eq_top_of_finrank_eq (h.width_b.trans dimM.symm)
  rw [← he]
  exact hull_le.mpr fun j hj => by
    by_cases hn : j ∈ part a P i
    · exact mem_sup_left (mem_hull _ hn)
    exact mem_sup_right (mem_hull _ ⟨hj,hn⟩)

theorem direct : Disjoint (hull b (part a P i)) (hull b (s \ part a P i)) := by
  have hh := finrank_sup_add_finrank_inf_eq (hull b (part a P i)) (hull b (s \ part a P i))
  rw [h.span,finrank_top,dimM] at hh
  have := (h.split h.live.1).2
  unfold width at this
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

theorem remaining : ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ byRows Q ≤ hull b (s \ part a P i) := by
  let T := cut a (byCols P) i
  have ha : active a T ⊆ s \ part a P i :=
    fun j hj => ⟨h.scope.le (active_mono _ cut_le hj),fun hn => hn.2 hj⟩
  have hc := h.formula.computes ha
  have ht := dim_cut a _ (h.scope.ge h.live.1)
  rw [cols_dim,h.line] at ht
  have hd : finrank F₃ T = 2 := by unfold T cut;omega
  have hl := column_ruling_dim h.line (show T ≤ byCols P from cut_le)
  have hh : 3 * finrank F₃ (rightDirs T) ≤ width b (s \ part a P i) := hc.right_dim
  have := (h.split h.live.1).2
  have := h.at_least h.live
  have h₂ : finrank F₃ (rightDirs T) ≤ 2 := by omega
  exact ⟨rightDirs T,le_antisymm h₂ (hd.ge.trans hl),hc.right_dirs⟩

theorem evaluator :
    ∃ x, Evaluator (hull b (part a P i)) (hull b (s \ part a P i)) x := by
  obtain ⟨Q,hq,hl⟩ := h.remaining
  obtain ⟨x,hx,hx'⟩ := line_shape (normal_line hq)
  refine ⟨x,hx,h.direct,h.span,?_⟩
  refine le_trans ?_ hl
  intro Y hy
  have hi : Y *ᵥ x = 0 := hy
  rw [← normal_normal Q,hx']
  refine mem_rows.mpr fun j => normal_mem.mpr ?_
  intro v hv
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  rw [dotProduct_smul,show Y j ⬝ᵥ x = 0 from congrFun hi j,smul_zero]

end SectionAt

end

/-- The selected trace evaluations followed by contraction on two axes. -/
def slice (a b c : I → M F₃) (s : Set I) (Z : M F₃) (r q : V F₃) : M F₃ :=
  ∑ i ∈ s.toFinset, trace (c i * Z) • dy (r ᵥ* b i) (a i *ᵥ q)

theorem slice_union (hd : Disjoint s t) :
    slice a b c (s ∪ t) Z r q = slice a b c s Z r q + slice a b c t Z r q := by
  unfold slice
  rw [Set.toFinset_union,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp hd (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)

theorem slice_product (h : Formula a b c) (Z : M F₃) (r q : V F₃) :
    slice a b c Set.univ Z r q = (r ⬝ᵥ Z *ᵥ q) • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have hh := congrArg (fun D : M F₃ => r ᵥ* D) (h.cycle.cycle.output Z (dy q (Pi.single i 1)))
  simp only [dy,mul_vecMulVec,vecMul_vecMulVec,trace_vecMulVec,vecMul_sum,
    vecMul_smul,mul_smul,dotProduct_single_one] at hh
  rw [slice,Matrix.sum_mulVec,smul_mulVec,one_mulVec,hh]
  exact Finset.sum_congr (by ext j;simp) fun j _ => by
    rw [smul_mulVec,dy,vecMulVec_mulVec,dotProduct_single_one,op_smul_eq_smul]

theorem slice_pair (h : Formula a b c) (s : Set I) (Z : M F₃) (r q : V F₃) :
    slice a b c s Z r q + slice a b c sᶜ Z r q = (r ⬝ᵥ Z *ᵥ q) • 1 := by
  rw [← slice_union disjoint_compl_right,Set.union_compl_self,slice_product h]

theorem slice_of_subset (ht : t ⊆ s)
    (he : ∀ i ∈ s, i ∉ t → trace (c i * Z) = 0 ∨ r ᵥ* b i = 0 ∨ a i *ᵥ q = 0) :
    slice a b c s Z r q = slice a b c t Z r q := by
  symm
  apply Finset.sum_subset (fun _ hi => Set.mem_toFinset.mpr (ht (Set.mem_toFinset.mp hi)))
  intro i hi hj
  rcases he _ (Set.mem_toFinset.mp hi) (fun hp => hj (Set.mem_toFinset.mpr hp)) with hz|hb|ha
  · rw [hz,zero_smul]
  · rw [hb,dy,zero_vecMulVec,smul_zero]
  rw [ha,dy,vecMulVec_zero,smul_zero]

theorem slice_add :
    slice a b c s (X+Y) r q = slice a b c s X r q + slice a b c s Y r q := by
  simp only [slice,Matrix.mul_add,trace_add,add_smul,Finset.sum_add_distrib]

theorem slice_scale (d : F₃) :
    slice a b c s (d • X) r q = d • slice a b c s X r q := by
  simp only [slice,Matrix.mul_smul,trace_smul,smul_assoc,Finset.smul_sum]

theorem slice_single (a b c : I → M F₃) (i : I) (Z : M F₃) (r q : V F₃) :
    slice a b c {i} Z r q = trace (c i * Z) • dy (r ᵥ* b i) (a i *ᵥ q) := by
  unfold slice
  refine Finset.sum_eq_single i ?_ ?_
  · intro j hj hji
    exact False.elim (hji (by simpa using hj))
  simp

theorem slice_zero
    (he : ∀ i ∈ s, trace (c i * Z) = 0 ∨ r ᵥ* b i = 0 ∨ a i *ᵥ q = 0) :
    slice a b c s Z r q = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases he _ (Set.mem_toFinset.mp hi) with hz|hb|ha
  · rw [hz,zero_smul]
  · rw [hb,dy,zero_vecMulVec,smul_zero]
  rw [ha,dy,vecMulVec_zero,smul_zero]

theorem slice_vanish (hx : ∀ i ∈ s, i ∈ seen c Z → b i *ᵥ x = 0) :
    x ᵥ* slice a b c s Z r q = 0 := by
  rw [slice,vecMul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hn : trace (c i * Z) = 0
  · rw [hn,zero_smul,vecMul_zero]
  rw [vecMul_smul,dy,vecMul_vecMulVec,dotProduct_comm,← dotProduct_mulVec,
    hx _ (Set.mem_toFinset.mp hi) hn,dotProduct_zero,zero_smul,smul_zero]

theorem slice_other
    (ht : s ∩ seen c X ⊆ Border.part a P j) (hd : j ∉ Border.part a P i)
    (he : Evaluator (hull b (Border.part a P i)) (hull b (s \ Border.part a P i)) x)
    (hw : width b (Border.part a P i) = 3) : x ᵥ* slice a b c s X r q = 0 := by
  apply slice_vanish
  intro l hl hl'
  exact he.vanish hw (mem_hull _ ⟨hl,fun hm =>
    Set.disjoint_left.mp (distinct_cells hd) hm (ht ⟨hl,hl'⟩)⟩)

theorem dy_sum {J : Type} (t : Finset J) (u : V F₃) (v : J → V F₃) :
    dy u (∑ i ∈ t, v i) = ∑ i ∈ t, dy u (v i) := by
  ext j k
  simp only [dy,vecMulVec_apply,Finset.sum_apply,Finset.mul_sum,Matrix.sum_apply]

theorem slice_decompose (ht : ∀ i ∈ s, b i ∈ S) (hd : finrank F₃ S = 2)
    (a c : I → M F₃) (Z : M F₃) :
    ∃ B ∈ S, ∃ C ∈ S, Apart F₃ B C ∧ ∃ (L R : M F₃), ∀ r q,
      slice a b c s Z r q = dy (r ᵥ* B) (L *ᵥ q) + dy (r ᵥ* C) (R *ᵥ q) := by
  obtain ⟨B,hb,C,hc,ha⟩ := some_pair hd.ge
  have he (i) : ∃ α β : F₃, i ∈ s → b i = α • B + β • C := by
    by_cases hi : i ∈ s
    · obtain ⟨α,β,h⟩ := ha.expand hd hb hc (ht _ hi)
      exact ⟨α,β,fun _ => h⟩
    exact ⟨0,0,fun h => False.elim (hi h)⟩
  choose α β h using he
  let L (w : I → F₃) := ∑ i ∈ s.toFinset, (trace (c i * Z) * w i) • a i
  refine ⟨B,hb,C,hc,ha,L α,L β,?_⟩
  intro r q
  unfold L slice
  rw [Matrix.sum_mulVec,Matrix.sum_mulVec,dy_sum,dy_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Set.mem_toFinset.mp hi),vecMul_add,vecMul_smul,vecMul_smul,smul_mulVec,smul_mulVec]
  simp only [dy,add_vecMulVec,smul_vecMulVec,vecMulVec_smul,smul_add,mul_smul]

theorem SectionAt.factor (h : SectionAt a b c s P i Z)
    (hd : width b (Border.part a P i) = 2) :
    ∃ B ∈ hull b (Border.part a P i), ∃ C ∈ hull b (Border.part a P i),
      Apart F₃ B C ∧ ∃ (L R : M F₃), ∀ r q,
      slice a b c s Z r q = dy (r ᵥ* B) (L *ᵥ q) + dy (r ᵥ* C) (R *ᵥ q) := by
  obtain ⟨B,hb,C,hc,ha,L,R,he⟩ :=
    slice_decompose (s := Border.part a P i) (fun _ hi => mem_hull b hi) hd a c Z
  exact ⟨B,hb,C,hc,ha,L,R,fun r q =>
    (slice_of_subset (h.sub i) (fun i hi hn => Or.inl (by_contra fun hp =>
      hn (h.subset ⟨hi,hp⟩)))).trans (he r q)⟩

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

structure Sep (i j k : Axis) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k

theorem Sep.flip (s : Sep i j k) : Sep j i k := ⟨s.ij.symm,s.ik,s.jk⟩

theorem Sep.rot (s : Sep i j k) : Sep j k i := ⟨s.jk,s.ik.symm,s.ij.symm⟩

theorem Sep.last (s : Sep i j k) : Sep i k j := ⟨s.ik,s.jk.symm,s.ij⟩

theorem Sep.all (s : Sep i j k) (l : Axis) : l = i ∨ l = j ∨ l = k := by
  obtain ⟨_,_,_⟩ := s
  unfold Axis at *
  omega

theorem Sep.exists (i : Axis) : ∃ j k, Sep i j k := by
  fin_cases i
  · exact ⟨1,2,by constructor <;> decide⟩
  · exact ⟨0,2,by constructor <;> decide⟩
  · exact ⟨0,1,by constructor <;> decide⟩

theorem Sep.third (h : i ≠ j) : ∃ k, Sep i j k := by
  obtain ⟨a,b,s⟩ := Sep.exists i
  rcases s.all j with e | e | e
  · exact (h e.symm).elim
  · exact ⟨b,e.symm ▸ s⟩
  · exact ⟨a,e.symm ▸ s.last⟩

theorem Sep.total {A : Type} [AddCommMonoid A] (s : Sep i j k) (f : Axis → A) :
    ∑ l, f l = f i + f j + f k := by
  have he : (univ : Finset Axis) = {i,j,k} := by
    ext l
    simp [s.all l]
  rw [he,sum_insert (by simp [s.ij,s.ik]),sum_insert (by simp [s.jk]),sum_singleton,add_assoc]

theorem line_of_mem (hp : x ∈ P) (hx : x ≠ 0) (hd : finrank F₃ P ≤ 1) :
    P = F₃ ∙ x := by
  apply Eq.symm
  exact eq_of_le_of_finrank_le ((span_singleton_le_iff_mem x P).mpr hp)
    ((finrank_span_singleton (K := F₃) hx).symm ▸ hd)

theorem at_least_two (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ 0)
    (hyx : ∀ a : F₃, y ≠ a • x) : 2 ≤ finrank F₃ P := by
  by_contra! h
  rw [line_of_mem hx hne (by omega)] at hy
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hy
  exact hyx a ha.symm

theorem col_sum (h : X + Y + Z = 0) : X.rank ≤ Y.rank + Z.rank := by
  have ht : cPart X ≤ cPart Y ⊔ cPart Z := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,eq_neg_of_add_eq_zero_left (by rwa [← add_assoc] : X + (Y + Z) = 0),
      neg_mulVec,add_mulVec]
    exact neg_mem (mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩)
  have he := finrank_sup_add_finrank_inf_eq (cPart Y) (cPart Z)
  rw [← show finrank F₃ (cPart Y) = Y.rank from rfl,
    ← show finrank F₃ (cPart Z) = Z.rank from rfl,← he]
  exact (finrank_mono ht).trans (Nat.le_add_right _ _)

theorem rank_total (h : X * Y = 0) : X.rank + Y.rank ≤ 3 :=
  Matrix.rank_add_rank_le_card_of_mul_eq_zero h

theorem rank_pos_of_row (h : x ᵥ* X ≠ 0) : 1 ≤ X.rank := by
  rw [← Matrix.rank_transpose,Matrix.rank]
  have hx : x ᵥ* X ∈ cPart Xᵀ := ⟨x,by rw [mulVecLin_apply,mulVec_transpose]⟩
  rw [← finrank_span_singleton (K := F₃) h]
  exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr hx)

end

structure Prism (R L : Axis → Axis → M F₃) (d g v : Axis → V F₃) (e : V F₃) : Prop where
  diag (m i) : R m i * L m i = d m i • (1 : M F₃)
  both (m i) : d m i = 0 ∨ d m i = 1
  has (m) : ∃ i, d m i = 1
  onto (i) : ∃ m, d m i = 1
  sep : Function.Injective d
  zero (m) : ∑ i, L m i = 0
  col (m i) : R m i *ᵥ e = v i
  row (m i) : e ᵥ* L m i = g i
  unit (i) : g i ⬝ᵥ v i = 1
  comm (m n i j k) : R m i * L m j * (R n i * L n k) = R n i * L n k * (R m i * L m j)
  cube (m i j) : R m i * L m j * (R m i * L m j) * (R m i * L m j) = R m i * L m j
  varied (m) : ¬ ∀ i j, R m i = R m j

namespace Prism

variable {R L : Axis → Axis → M F₃} {d g v : Axis → V F₃} {e : V F₃}
    (h : Prism R L d g v e) {m n o i j k l : Axis} {x y z u w : V F₃}
include h

theorem left (hmi : d m i = 1) : R m i * L m i = 1 := by rw [h.diag,hmi,one_smul]

theorem right (hmi : d m i = 1) : L m i * R m i = 1 :=
  mul_eq_one_comm.mp (h.left hmi)

theorem vanish (hmi : d m i = 0) : R m i * L m i = 0 := by rw [h.diag,hmi,zero_smul]

theorem eval (hmi : d m i = 1) (j : Axis) : (R m j * L m i) *ᵥ v i = v j := by
  rw [← h.col m i,mulVec_mulVec,mul_assoc,h.right hmi,mul_one,h.col]

theorem transfer (hmi : d m i = 1) (j : Axis) : g i ᵥ* (R m i * L m j) = g j := by
  rw [← h.row m i,vecMul_vecMul,← mul_assoc,h.right hmi,one_mul,h.row]

theorem gnz (i : Axis) : g i ≠ 0 := by
  intro hi
  simpa [hi] using h.unit i

theorem vnz (i : Axis) : v i ≠ 0 := by
  intro hi
  simpa [hi] using h.unit i

theorem small (hmi : d m i = 0) : (R m i).rank ≤ 2 := by
  have hr := rank_total (h.vanish hmi)
  have he := rank_pos_of_row (show e ᵥ* L m i ≠ 0 by rw [h.row]; exact h.gnz _)
  omega

theorem add (s : Sep i j k) (m : Axis) : L m i + L m j + L m k = 0 :=
  (s.total (L m)).symm.trans (h.zero m)

theorem negate (s : Sep i j k) (m : Axis) : L m k = -(L m i + L m j) :=
  eq_neg_of_add_eq_zero_right (h.add s m)

theorem g_total (s : Sep i j k) : g i + g j + g k = 0 := by
  rw [← h.row 0 i,← h.row 0 j,← h.row 0 k,← vecMul_add,← vecMul_add,h.add s,vecMul_zero]

theorem sum (s : Sep i j k) (hmi : d m i = 1) :
    R m i * L m k = -(1 + R m i * L m j) := by
  rw [h.negate s,mul_neg,mul_add,h.left hmi]

theorem cancel (hmi : d m i = 1) (j : Axis) :
    R m j * L m i * (R m i * L m j) = R m j * L m j := by
  rw [← mul_assoc,mul_assoc (R m j),h.right hmi,mul_one]

theorem inv (hmi : d m i = 1) (hmj : d m j = 1) :
    R m j * L m i * (R m i * L m j) = 1 := by
  rw [h.cancel hmi,h.left hmj]

theorem squared (hi : d m i = 1) (hj : d m j = 1) :
    R m i * L m j * (R m i * L m j) = 1 := by
  have he := congrArg (· * (R m j * L m i)) (h.cube m i j)
  rwa [mul_assoc (_ * _),h.inv hj hi,mul_one] at he

theorem swap (hi : d m i = 1) (hj : d m j = 1) :
    R m i * L m j = R m j * L m i := by
  calc
    _ = (R m j * L m i * (R m i * L m j)) * (R m i * L m j) := by rw [h.inv hi hj,one_mul]
    _ = _ := by rw [mul_assoc (R m j * _),h.squared hi hj,mul_one]

theorem same (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1) (hk : d m k = 1) :
    R m i = R m j := by
  have he : R m i * L m k * (1 - R m i * L m j) = 0 := by
    rw [h.sum s hi,neg_mul,add_mul,mul_sub (1 : M F₃),mul_sub,one_mul,one_mul,
      mul_one,h.squared hi hj]
    abel
  replace he := congrArg ((R m k * L m i) * ·) he
  rw [← mul_assoc,h.inv hi hk,one_mul,mul_zero,sub_eq_zero] at he
  calc
    _ = (R m i * L m j) * R m j := by rw [mul_assoc,h.right hj,mul_one]
    _ = _ := by rw [← he,one_mul]

theorem missing (m : Axis) : ∃ k, d m k = 0 := by
  by_contra! hne
  have ho : ∀ i, d m i = 1 := fun i => (h.both _ _).resolve_left (hne i)
  apply h.varied m
  intro i j
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k,s⟩ := Sep.third hij
  exact h.same s (ho i) (ho j) (ho k)

theorem nontrivial (s : Sep i j k) (hi : d m i = 1) (hk : d m k = 0) :
    R m i * L m j ≠ 1 := by
  intro he
  have ht := h.sum s hi
  rw [he,← eq_neg_of_add_eq_zero_right (Scalar.triple (1 : M F₃))] at ht
  have hz : R m k = 0 := by
    calc
      _ = R m k * L m k * R m i := by rw [mul_assoc,mul_eq_one_comm.mp ht,mul_one]
      _ = _ := by rw [h.vanish hk,zero_mul]
  exact h.vnz k (by rw [← h.col m k,hz,zero_mulVec])

theorem kill (hi : d m i = 1) (hj : d m j = 0) (x : V F₃) :
    (R m j * L m i) *ᵥ (R m i * L m j) *ᵥ x = 0 := by
  rw [mulVec_mulVec,h.cancel hi,h.vanish hj,zero_mulVec]

theorem minus (s : Sep i j k) (hi : d m i = 1) (hk : d m k = 0) (x : V F₃) :
    (R m k * L m i) *ᵥ (R m i * L m j) *ᵥ x = -((R m k * L m i) *ᵥ x) := by
  have he := h.kill hi hk x
  rw [h.sum s hi,neg_mulVec,add_mulVec,one_mulVec,mulVec_neg,mulVec_add,neg_eq_zero] at he
  exact eq_neg_of_add_eq_zero_right he

theorem axis_off (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0)
    (a : F₃) : (R m i * L m j) *ᵥ v i ≠ a • v i := by
  intro he
  have ha := h.kill hi hj (v i)
  rw [he,mulVec_smul,h.eval hi,smul_eq_zero] at ha
  have hz := ha.resolve_right (h.vnz j)
  have hc := h.minus s hi hk (v i)
  rw [he,hz,zero_smul,mulVec_zero,h.eval hi,eq_comm,neg_eq_zero] at hc
  exact h.vnz k hc

theorem invariant (hx : x ∈ cPart (R n i)) (m j : Axis) :
    (R m i * L m j) *ᵥ x ∈ cPart (R n i) := by
  obtain ⟨k,hk⟩ := h.has n
  obtain ⟨u,rfl⟩ := hx
  have he : (R n i).mulVecLin u = (R n i * L n k) *ᵥ (R n k *ᵥ u) := by
    rw [mulVec_mulVec,mul_assoc,h.right hk,mul_one,mulVecLin_apply]
  rw [he,mulVec_mulVec,h.comm,← mulVec_mulVec,← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem col_in (m i : Axis) : v i ∈ cPart (R m i) := ⟨e,h.col m i⟩

theorem wide (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0)
    (n : Axis) : 2 ≤ (R n i).rank :=
  at_least_two (h.col_in n i) (h.invariant (h.col_in n i) m j) (h.vnz i) (h.axis_off s hi hj hk)

theorem thin (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0)
    (hn : d n i = 0) : (L n i).rank ≤ 1 := by
  have hw := h.wide s hi hj hk n
  have hr := rank_total (h.vanish hn)
  omega

theorem singles (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0)
    (hi' : d n i = 0) (hj' : d n j = 1) (hk' : d n k = 0)
    (hi'' : d o i = 0) (hj'' : d o j = 0) (hk'' : d o k = 1) : False := by
  have hw := h.thin s.rot hj' hk' hi' hj
  have hv := h.thin s.rot.rot hk'' hi'' hj'' hk
  have he := col_sum (h.add s m)
  have hr := rank_mul_le_right (R m i) (L m i)
  rw [h.left hi,rank_one] at hr
  change 3 ≤ _ at hr
  omega

theorem pair : ∃ m i j, i ≠ j ∧ d m i = 1 ∧ d m j = 1 := by
  by_contra! hne
  have ho : ∀ {m i}, d m i = 1 → ∀ {j}, i ≠ j → d m j = 0 :=
    fun {m i} hi {j} hij => (h.both _ _).resolve_right (hne m i j hij hi)
  obtain ⟨m,hi⟩ := h.onto 0
  obtain ⟨n,hj⟩ := h.onto 1
  obtain ⟨o,hk⟩ := h.onto 2
  have s : Sep 0 1 2 := by constructor <;> decide
  exact h.singles s hi (ho hi s.ij) (ho hi s.ik) (ho hj s.ij.symm) hj
    (ho hj s.jk) (ho hk s.ik.symm) (ho hk s.jk.symm) hk

theorem absent (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1) : d m k = 0 := by
  obtain ⟨l,hl⟩ := h.missing m
  rcases s.all l with rfl | rfl | rfl
  · exact (one_ne_zero (hi.symm.trans hl)).elim
  · exact (one_ne_zero (hj.symm.trans hl)).elim
  · exact hl

theorem diff (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1) (hne : n ≠ m) :
    d n i = 0 ∨ d n j = 0 := by
  by_contra! hn
  obtain ⟨hni,hnj⟩ := hn
  have hi' := (h.both _ _).resolve_left hni
  have hj' := (h.both _ _).resolve_left hnj
  apply hne
  apply h.sep
  funext l
  rcases s.all l with rfl | rfl | rfl
  · exact hi'.trans hi.symm
  · exact hj'.trans hj.symm
  · exact (h.absent s hi' hj').trans (h.absent s hi hj).symm

theorem cross (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1) :
    g k ᵥ* (R m i * L m j) = g k := by
  rw [eq_neg_of_add_eq_zero_right (h.g_total s),neg_vecMul,add_vecMul,h.transfer hi,
    h.swap hi hj,h.transfer hj,add_comm]

theorem coincidence (s : Sep i j k) (he : g j = g k) : ∀ a b, g a = g b := by
  have hf : g i = g k := by
    have hu := h.g_total s.rot
    rw [he] at hu
    exact (eq_neg_of_add_eq_zero_right hu).trans
      (eq_neg_of_add_eq_zero_right (Scalar.triple (g k))).symm
  have hc : ∀ a, g a = g k := by
    intro a
    rcases s.all a with rfl | rfl | rfl
    · exact hf
    · exact he
    · rfl
  exact fun a b => (hc a).trans (hc b).symm

theorem equal (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1)
    (hi' : d n i = 1) (hk' : d n k = 1) : ∀ a b, g a = g b := by
  apply h.coincidence s
  have he := congrArg (g i ᵥ* ·) (h.comm m n i j k)
  rwa [← vecMul_vecMul,h.transfer hi,h.cross s.last hi' hk',← vecMul_vecMul,h.transfer hi',
    h.cross s hi hj] at he

theorem special (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1)
    (hc : ¬ ∀ a b, g a = g b) (hk' : d n k = 1) : d n i = 0 ∧ d n j = 0 :=
  ⟨(h.both _ _).resolve_right (fun hei => hc (h.equal s hi hj hei hk')),
    (h.both _ _).resolve_right (fun hej => hc (h.equal s.flip hj hi hej hk'))⟩

end Prism

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem row_fixed {f : Axis → V F₃}
    (h : ∀ i, ∃ X : M F₃, x ᵥ* X = x ∧ f i ᵥ* X ≠ f i ∧ ∀ j, j ≠ i → f j ᵥ* X = f j) :
    x = 0 := by
  have he : ∀ (a : Axis → F₃) (y : V F₃), (∑ i, a i • f i) = y →
      (∀ X : M F₃, x ᵥ* X = x → y ᵥ* X = y) → ∀ i, a i = 0 := by
    intro a y ha hy i
    obtain ⟨X,hx,hi,hj⟩ := h i
    have hu : (∑ j, a j • (f j ᵥ* X - f j)) = 0 := by
      simp only [smul_sub,sum_sub_distrib,← smul_vecMul,← sum_vecMul,ha,hy X hx,sub_self]
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hn => by rw [hj j hn,sub_self,smul_zero]),
      smul_eq_zero_iff_left (sub_ne_zero.mpr hi)] at hu
    exact hu
  have hl : LinearIndependent F₃ f := Fintype.linearIndependent_iff.mpr fun a ha =>
    he a 0 ha (fun _ _ => zero_vecMul _)
  have ht := hl.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun F₃).mp (show x ∈ span F₃ (Set.range f) by
    rw [ht]; exact mem_top)
  have hc := he a x ha (fun _ hX => hX)
  rw [← ha]
  simp [hc]

end

namespace Prism

variable {R L : Axis → Axis → M F₃} {d g v : Axis → V F₃} {e : V F₃}
    (h : Prism R L d g v e) {m n o i j k l : Axis} {x y z u w : V F₃}
include h

theorem fixed (hg : ∀ a b, g a = g b) (hi : d m i = 1) (j : Axis) :
    g 0 ᵥ* (R m i * L m j) = g 0 := by
  rw [hg 0 i,h.transfer hi,hg j i]

theorem moved (hg : ∀ a b, g a = g b) (s : Sep i j k)
    (hi : d m i = 0) (hj : d m j = 1) :
    g 0 ᵥ* (R m i * L m j) ᵥ* (R m j * L m k) ≠ g 0 ᵥ* (R m i * L m j) := by
  have he := h.minus s.rot hj hi (v j)
  intro hc
  replace hc := congrArg (· ⬝ᵥ v j) hc
  rw [← dotProduct_mulVec,← dotProduct_mulVec,he,h.eval hj,dotProduct_neg,← dotProduct_mulVec,
    h.eval hj,hg 0 i,h.unit] at hc
  exact (by decide : -(1 : F₃) ≠ 1) hc

theorem fixed_other (hg : ∀ a b, g a = g b) (hi : d m i = 1)
    (n j k : Axis) : g 0 ᵥ* (R n i * L n j) ᵥ* (R m i * L m k) = g 0 ᵥ* (R n i * L n j) := by
  rw [vecMul_vecMul,h.comm,← vecMul_vecMul,h.fixed hg hi]

theorem circle (hg : ∀ a b, g a = g b) (s : Sep i j k)
    (hi : d m i = 0) (hj : d m j = 1) (hk : d m k = 1) (hl : d m l = 1) :
    g 0 ᵥ* (R m i * L m l) ᵥ* (R m j * L m k) ≠ g 0 ᵥ* (R m i * L m l) := by
  rcases s.all l with rfl | rfl | rfl
  · exact (one_ne_zero (hl.symm.trans hi)).elim
  · exact h.moved hg s hi hj
  · rw [h.swap hj hk]
    exact h.moved hg s.last hi hk

theorem triples (hg : ∀ a b, g a = g b) (t : Axis → Axis)
    (ht : ∀ i, d (t i) i = 0) (ho : ∀ i j, i ≠ j → d (t i) j = 1) : False := by
  choose p hp using fun i => h.has (t i)
  apply h.gnz 0
  apply row_fixed (f := fun i => g 0 ᵥ* (R (t i) i * L (t i) (p i)))
  intro i
  obtain ⟨j,k,s⟩ := Sep.exists i
  have hj := ho i j s.ij
  have hk := ho i k s.ik
  refine ⟨R (t i) j * L (t i) k,h.fixed hg hj _,h.circle hg s (ht i) hj hk (hp i),?_⟩
  intro l hl
  rcases s.all l with rfl | rfl | rfl
  · exact (hl rfl).elim
  · exact h.fixed_other hg hj _ _ _
  · rw [h.swap hj hk]
    exact h.fixed_other hg hk _ _ _

theorem single (hg : ∀ a b, g a = g b) :
    ∃ m i j k, Sep i j k ∧ d m i = 1 ∧ d m j = 0 ∧ d m k = 0 := by
  by_contra! hne
  choose p hp using h.missing
  have he : ∀ m j, p m ≠ j → d m j = 1 := by
    intro m j hj
    obtain ⟨k,s⟩ := Sep.third hj
    obtain ⟨i,hi⟩ := h.has m
    rcases s.all i with hpi | rfl | rfl
    · exact (one_ne_zero (hi.symm.trans (hpi.symm ▸ hp m))).elim
    · exact hi
    · exact (h.both _ _).resolve_left (hne m _ _ _ s.rot.rot hi (hp m))
  have hs : Function.Surjective p := by
    apply Finite.surjective_of_injective
    intro m n hm
    apply h.sep
    funext j
    by_cases hj : p m = j
    · rw [← hj,hp,hm,hp]
    · rw [he _ _ hj,he n j (hm ▸ hj)]
  choose t ht using hs
  exact h.triples hg t (fun i => (congrArg (d (t i)) (ht i)).symm.trans (hp (t i)))
    (fun i j hij => he _ _ (by rwa [ht]))

end Prism

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem span_three
    (h : ∀ a b c : F₃, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (u : V F₃) : ∃ a b c : F₃, u = a • x + b • y + c • z := by
  let f : Axis → V F₃ := ![x,y,z]
  have hl : LinearIndependent F₃ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨ha,hb,hc⟩ := h (g 0) (g 1) (g 2) hg
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have ht := hl.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun F₃).mp (show u ∈ span F₃ (Set.range f) by
    rw [ht]; exact mem_top)
  rw [Fin.sum_univ_three] at ha
  exact ⟨a 0,a 1,a 2,ha.symm⟩

end

namespace Prism

variable {R L : Axis → Axis → M F₃} {d g v : Axis → V F₃} {e : V F₃}
    (h : Prism R L d g v e) {m n o i j k l : Axis} {x y z u w : V F₃}
include h

theorem orbit (hg : ∀ a b, g a = g b) (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0) (u : V F₃) :
    ∃ a b c : F₃, u = a • v i + b • (R m i * L m j) *ᵥ v i +
      c • (R m i * L m j) *ᵥ (R m i * L m j) *ᵥ v i := by
  apply span_three
  intro a b c he
  have ha := congrArg ((R m j * L m i) *ᵥ ·) he
  simp only [mulVec_add,mulVec_smul,h.kill hi hj,h.eval hi,mulVec_zero,smul_zero,
    add_zero,smul_eq_zero_iff_left (h.vnz j)] at ha
  rw [ha,zero_smul,zero_add] at he
  have hm := congrArg ((R m k * L m i) *ᵥ ·) he
  simp only [mulVec_add,mulVec_smul,h.minus s hi hk,h.eval hi,mulVec_zero,
    neg_neg,smul_neg,← neg_smul,← add_smul,smul_eq_zero_iff_left (h.vnz k)] at hm
  have hp := congrArg (g 0 ⬝ᵥ ·) he
  simp only [dotProduct_add,dotProduct_smul,dotProduct_mulVec,h.fixed hg hi,dotProduct_zero] at hp
  rw [hg 0 i,h.unit,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hp
  exact ⟨ha,(by decide : ∀ b c : F₃, -b+c=0 → b+c=0 → b=0 ∧ c=0) b c hm hp⟩

theorem always (hg : ∀ a b, g a = g b) (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0) (n : Axis) : d n i = 1 := by
  apply (h.both _ _).resolve_left
  intro hn
  have ht : cPart (R n i) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨a,b,c,hx⟩ := h.orbit hg s hi hj hk x
    rw [hx]
    have h₀ := h.col_in n i
    have h₁ := h.invariant h₀ m j
    have h₂ := h.invariant h₁ m j
    exact add_mem (add_mem (smul_mem _ _ h₀) (smul_mem _ _ h₁)) (smul_mem _ _ h₂)
  have he := h.small hn
  change finrank F₃ (cPart (R n i)) ≤ 2 at he
  rw [ht,finrank_top,finrank_pi] at he
  exact (by decide : ¬ Fintype.card Axis ≤ 2) he

theorem col_equal (hg : ∀ a b, g a = g b) (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 0) (hk : d m k = 0)
    (hi' : d n i = 1) (hj' : d n j = 1) : v i = v j := by
  obtain ⟨a,b,c,hx⟩ := h.orbit hg s hi hj hk (v j)
  have hsc : v i = a • v j := by
    calc
      _ = (R n j * L n i) *ᵥ (R m j * L m i) *ᵥ v i := by
        rw [h.eval hi,← h.swap hi' hj',h.eval hj']
      _ = (R m j * L m i) *ᵥ v j := by rw [mulVec_mulVec,h.comm,← mulVec_mulVec,h.eval hi']
      _ = _ := by
        nth_rw 1 [hx]
        simp only [mulVec_add,mulVec_smul,h.kill hi hj,h.eval hi,smul_zero,add_zero]
  have ha := h.unit i
  rw [hsc,hg i j,dotProduct_smul,h.unit,smul_eq_mul,mul_one] at ha
  rwa [ha,one_smul] at hsc

theorem mixed : ¬ ∀ a b, g a = g b := by
  intro hg
  obtain ⟨m,i,j,k,s,hi,hj,hk⟩ := h.single hg
  obtain ⟨n,hj'⟩ := h.onto j
  have hi' := h.always hg s hi hj hk n
  have hv := h.col_equal hg s hi hj hk hi' hj'
  apply h.nontrivial s hi' (h.absent s hi' hj')
  have hf : (R n i * L n j) *ᵥ v i = v i := by
    rw [h.swap hi' hj',h.eval hi',← hv]
  have hc : ∀ x : V F₃, (R n i * L n j) *ᵥ (R m i * L m j) *ᵥ x =
      (R m i * L m j) *ᵥ (R n i * L n j) *ᵥ x := fun x => by
    rw [mulVec_mulVec,h.comm,← mulVec_mulVec]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a,b,c,hx⟩ := h.orbit hg s hi hj hk x
  rw [hx,one_mulVec]
  simp only [mulVec_add,mulVec_smul,hc,hf]

theorem positive (s : Sep i j k) (hi : d m i = 1) (hj : d m j = 1) (hk : d m k = 0) :
    ∃ u : V F₃, g i ⬝ᵥ u = -1 ∧ g k ⬝ᵥ u = -1 ∧ (R m k * L m i) *ᵥ u = 0 := by
  refine ⟨v k + (R m i * L m j) *ᵥ v k,?_,?_,?_⟩
  · rw [dotProduct_add,dotProduct_mulVec,h.transfer hi,← add_dotProduct,
      eq_neg_of_add_eq_zero_left (h.g_total s),neg_dotProduct,h.unit]
  · rw [dotProduct_add,dotProduct_mulVec,h.cross s hi hj,h.unit]
    decide
  · rw [mulVec_add,h.minus s hi hk,add_neg_cancel]

theorem fixed_line (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 1) (hk : d m k = 0)
    (hi' : d n i = 0) (hj' : d n j = 0) (hk' : d n k = 1) :
    ∃ u : V F₃, u ≠ 0 ∧ (R n k * L n i) *ᵥ u = u := by
  obtain ⟨u,hui,huk,hu⟩ := h.positive s hi hj hk
  have hn : u ≠ 0 := by
    intro he
    rw [he,dotProduct_zero] at hui
    exact (by decide : (0 : F₃) ≠ -1) hui
  have hd : finrank F₃ (R m k * L m i).mulVecLin.ker ≤ 1 := by
    have hw := h.wide s.rot.rot hk' hi' hj' m
    have hr := rank_mul_le_left (R m k * L m i) (R m i)
    rw [mul_assoc,h.right hi,mul_one] at hr
    have he := rank_kernel (R m k * L m i)
    omega
  have ht : (R n k * L n i) *ᵥ u ∈ (R m k * L m i).mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,h.comm,← mulVec_mulVec,hu,mulVec_zero]
  rw [line_of_mem (show u ∈ (R m k * L m i).mulVecLin.ker from hu) hn hd] at ht
  obtain ⟨a,ha⟩ := mem_span_singleton.mp ht
  have hc := congrArg (g k ⬝ᵥ ·) ha
  rw [dotProduct_mulVec,h.transfer hk',dotProduct_smul,hui,huk,smul_eq_mul,mul_neg,
    mul_one,neg_inj] at hc
  rw [hc,one_smul] at ha
  exact ⟨u,hn,ha.symm⟩

theorem conflict (s : Sep i j k)
    (hi : d m i = 1) (hj : d m j = 1) (hk : d m k = 0)
    (hi' : d n i = 0) (hj' : d n j = 0) (hk' : d n k = 1)
    (hi'' : d o i = 1) (hj'' : d o j = 0) (hk'' : d o k = 0) : False := by
  obtain ⟨u,hn,hu⟩ := h.fixed_line s hi hj hk hi' hj' hk'
  have hr := rank_mul_le_right (R n k) (L n i)
  have ht := hr.trans (h.thin s hi'' hj'' hk'' hi')
  have he := h.minus s.rot.rot hk' hj' u
  rw [hu] at he
  have hz : (R n j * L n k) *ᵥ u = 0 := by
    have hc := Scalar.triple ((R n j * L n k) *ᵥ u)
    rwa [eq_neg_iff_add_eq_zero.mp he,zero_add] at hc
  have hl := line_of_mem (show u ∈ cPart (R n k * L n i) from ⟨u,hu⟩) hn ht
  have hf : (R n k * L n i) *ᵥ v k ∈ F₃ ∙ u := by rw [← hl]; exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hf
  have hkz := h.minus s.rot.rot hk' hj' (v k)
  rw [← ha,mulVec_smul,hz,smul_zero,h.eval hk',eq_comm,neg_eq_zero] at hkz
  exact h.vnz j hkz

theorem impossible : False := by
  obtain ⟨m,i,j,hij,hi,hj⟩ := h.pair
  obtain ⟨k,s⟩ := Sep.third hij
  have hk := h.absent s hi hj
  obtain ⟨n,hk'⟩ := h.onto k
  obtain ⟨hi',hj'⟩ := h.special s hi hj h.mixed hk'
  have hn : m ≠ n := by
    rintro rfl
    exact one_ne_zero (hi.symm.trans hi')
  obtain ⟨o,so⟩ := Sep.third hn
  have hk'' : d o k = 0 := by
    apply (h.both _ _).resolve_right
    intro he
    obtain ⟨hi'',hj''⟩ := h.special s hi hj h.mixed he
    apply so.jk
    apply h.sep
    funext l
    rcases s.all l with rfl | rfl | rfl
    · exact hi'.trans hi''.symm
    · exact hj'.trans hj''.symm
    · exact hk'.trans he.symm
  obtain ⟨l,hl⟩ := h.has o
  have ho := h.diff s hi hj so.ik.symm
  rcases s.all l with rfl | rfl | rfl
  · have hj'' := ho.resolve_left (by rw [hl]; exact one_ne_zero)
    exact h.conflict s hi hj hk hi' hj' hk' hl hj'' hk''
  · have hi'' := ho.resolve_right (by rw [hl]; exact one_ne_zero)
    exact h.conflict s.flip hj hi hk hj' hi' hk' hl hi'' hk''
  · exact one_ne_zero (hl.symm.trans hk'')

end Prism

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

def coord (r q : Axis → V F₃) (X : M F₃) : V F₃ := fun i => r i ⬝ᵥ X *ᵥ q i

/-- Conditions on a wide block with three atomic triples and one spare position. -/
structure Gate (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (i : I) (r q : Axis → V F₃) :
    Prop extends Wall a b c s P where
  spare : i ∉ s
  free : LinearIndependent F₃ r
  total : ∑ m, q m = 0
  ker : ∀ X ∈ byRows (normal P), coord r q X = 0 → X ∈ perp (hull c s)
  diag (Z m) : slice a b c (insert i s) Z (r m) (q m) = coord r q Z m • (1 : M F₃)
  comm (X Y m n o) :
    slice a b c (insert i s) X (r m) (q n) * slice a b c (insert i s) Y (r m) (q o) =
      slice a b c (insert i s) Y (r m) (q o) * slice a b c (insert i s) X (r m) (q n)
  cube (Z m n) :
    slice a b c (insert i s) Z (r m) (q n) * slice a b c (insert i s) Z (r m) (q n) *
      slice a b c (insert i s) Z (r m) (q n) = slice a b c (insert i s) Z (r m) (q n)

theorem slice_left (z : F₃) :
    slice a b c s X (z • r) q = z • slice a b c s X r q := by
  simp only [slice,smul_vecMul,dy,smul_vecMulVec,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

open Border

namespace Gate

variable {J : Axis → I} {A : Axis → M F₃} {r q : Axis → V F₃}
    (h : Gate a b c s P i r q) {m n o g l : Axis}
include h

theorem scale {z : V F₃} (hz : ∀ m, z m ≠ 0) : Gate a b c s P i (fun m => z m • r m) q := by
  refine ⟨h.toWall,h.spare,h.free.units_smul (fun m => Units.mk0 _ (hz m)),h.total,?_,?_,?_,?_⟩
  · intro X hx he
    apply h.ker X hx
    funext m
    have hu := congrFun he m
    change z m • r m ⬝ᵥ X *ᵥ q m = 0 at hu
    rwa [smul_dotProduct,smul_eq_zero_iff_right (hz m)] at hu
  · intro Z m
    rw [slice_left,h.diag]
    simp only [coord,smul_dotProduct,smul_assoc]
  · intro X Y m n o
    rw [slice_left,slice_left,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,h.comm]
  · intro Z m n
    rw [slice_left,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      h.cube,← mul_smul,← mul_smul,(by decide : ∀ z : F₃, z * z * z = z)]

theorem basis (t : Trio a b c s P J A) :
    LinearIndependent F₃ (fun m => coord r q (A m)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz m
  have he : Fintype.linearCombination F₃ A z ∈ perp (hull c s) := by
    apply h.ker
    · rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ (fun j _ => smul_mem _ _ (t.lift j).rows)
    funext j
    rw [Fintype.linearCombination_apply]
    have hc := congrFun hz j
    simp only [Finset.sum_apply,coord,Pi.smul_apply] at hc
    simpa only [coord,Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul] using hc
  exact congrFun (t.independent he) m

theorem onto (t : Trio a b c s P J A) (m : Axis) : ∃ n, coord r q (A n) m ≠ 0 := by
  by_contra! hz
  have ht := (h.basis t).span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  obtain ⟨z,he⟩ := (mem_span_range_iff_exists_fun F₃).mp
    (show (1 : V F₃) ∈ span F₃ (Set.range fun j => coord r q (A j)) by rw [ht]; exact mem_top)
  replace he := congrFun he m
  simp [Finset.sum_apply,hz] at he

theorem lead (t : Trio a b c s P J A) (n : Axis) : ∃ m, coord r q (A n) m ≠ 0 := by
  by_contra! hz
  exact (h.basis t).ne_zero n (funext hz)

theorem split (Z : M F₃) (x y : V F₃) : slice a b c (insert i s) Z x y =
    slice a b c s Z x y + trace (c i * Z) • dy (x ᵥ* b i) (a i *ᵥ y) := by
  rw [Set.insert_eq,slice_union (Set.disjoint_singleton_left.mpr h.spare),slice_single,add_comm]

end Gate

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem axes_apart {E : Type} [AddCommGroup E] [Module F₃ E] {f : Axis → E} {a b : F₃}
    (hf : LinearIndependent F₃ f) (hn : i ≠ j) (he : a • f i = b • f j) : a = 0 := by
  have ht := Fintype.linearIndependent_iff.mp hf (Pi.single i a - Pi.single j b)
  have hc : ∑ l, (Pi.single i a - Pi.single j b : V F₃) l • f l = 0 := by
    simp only [Pi.sub_apply,sub_smul,sum_sub_distrib]
    rw [sum_eq_single i,sum_eq_single j]
    · simp [he]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl,zero_smul]
    · simp
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl,zero_smul]
    simp
  simpa [hn] using ht hc i

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

open Border

namespace Gate

variable {J : Axis → I} {A : Axis → M F₃} {r q : Axis → V F₃}
    (h : Gate a b c s P i r q) {m n o g l : Axis}
include h

theorem vanish (t : Trio a b c s P J A) (hn : n ≠ m)
    (he : Evaluator (hull b (part a P (J m))) (hull b (s \ part a P (J m))) x)
    (hw : width b (part a P (J m)) = 3) (g : Axis) :
    coord r q (A n) g • x =
      trace (c i * A n) • x ᵥ* dy (r g ᵥ* b i) (a i *ᵥ q g) := by
  have hj : J n ∉ part a P (J m) := fun hmem =>
    Set.disjoint_left.mp (t.disjoint _ _ hn) (h.point (t.lift n).live.1) hmem
  have hh := congrArg (x ᵥ* ·) (h.diag (A n) g)
  rwa [h.split,vecMul_add,slice_other (t.lift n).subset hj he hw,zero_add,vecMul_smul,
    vecMul_smul,vecMul_one,eq_comm] at hh

theorem small (t : Trio a b c s P J A) (m : Axis) : width b (part a P (J m)) = 2 := by
  have := h.at_most (t.lift m).live
  have := h.at_least (t.lift m).live
  by_contra hn
  have hw : width b (part a P (J m)) = 3 := by omega
  obtain ⟨x,he⟩ := (t.lift m).evaluator
  obtain ⟨u,v,hs⟩ := Sep.exists m
  have hu : trace (c i * A v) = 0 := by
    apply axes_apart (h.basis t) hs.jk (b := trace (c i * A u))
    funext g
    apply smul_left_injective F₃ he.nonzero
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul]
    rw [h.vanish t hs.ij.symm he hw,h.vanish t hs.ik.symm he hw,smul_comm]
  obtain ⟨g,hg⟩ := h.lead t v
  have hv := h.vanish t hs.ik.symm he hw g
  rw [hu,zero_smul] at hv
  exact smul_ne_zero hg he.nonzero hv

end Gate

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

def rows3 (x y z : V F₃) : M F₃ := of ![x,y,z]
def cols3 (x y z : V F₃) : M F₃ := (rows3 x y z)ᵀ

theorem rows3_at (i : Axis) : Pi.single i 1 ᵥ* rows3 x y z = ![x,y,z] i := by
  rw [single_one_vecMul]
  rfl

theorem cols3_at (i : Axis) : cols3 x y z *ᵥ Pi.single i 1 = ![x,y,z] i := by
  rw [mulVec_single_one]
  rfl

theorem product3 :
    cols3 x y z * rows3 u v w = dy x u + dy y v + dy z w := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  rfl

theorem sum3 {p q r : Axis → V F₃} (hp : ∑ i, p i = 0) (hq : ∑ i, q i = 0)
    (hr : ∑ i, r i = 0) : ∑ i, rows3 (p i) (q i) (r i) = 0 := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i
  · simpa only [Finset.sum_apply] using! congrFun hp j
  · simpa only [Finset.sum_apply] using! congrFun hq j
  · simpa only [Finset.sum_apply] using! congrFun hr j

theorem flip_product {d : F₃} (hn : d ≠ 0) (he : X * Y = d • (1 : M F₃)) :
    Y * X = d • (1 : M F₃) := by
  have ht : X * (d⁻¹ • Y) = 1 := by rw [Matrix.mul_smul,he,inv_smul_smul₀ hn]
  have hr := congrArg (d • ·) (mul_eq_one_comm.mp ht)
  rwa [Matrix.smul_mul,smul_inv_smul₀ hn] at hr

theorem end_product {d : F₃} (hn : d ≠ 0)
    (he : cols3 x y z * rows3 u v w = d • (1 : M F₃)) : w ⬝ᵥ z = d := by
  have ht := congrArg (fun A : M F₃ => A 2 2) (flip_product hn he)
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using! ht

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

open Border

namespace Gate

variable {J : Axis → I} {A : Axis → M F₃} {r q : Axis → V F₃}
    (h : Gate a b c s P i r q) {m n o g l : Axis}
include h

theorem match_spare (t : Trio a b c s P J A) (hn : coord r q (A n) m ≠ 0) :
    trace (c i * A n) * ((a i *ᵥ q m) ⬝ᵥ (r m ᵥ* b i)) = coord r q (A n) m := by
  obtain ⟨B,_,C,_,_,G,H,he⟩ := (t.lift n).factor (h.small t n)
  rw [← smul_eq_mul,← smul_dotProduct]
  apply end_product (x := r m ᵥ* B) (y := r m ᵥ* C) (u := G *ᵥ q m) (v := H *ᵥ q m) hn
  rw [product3,← he,← h.diag,h.split]
  simp only [dy,vecMulVec_smul]

theorem spare_ne (t : Trio a b c s P J A) (n : Axis) : trace (c i * A n) ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := h.lead t n
  exact hm (by rw [← h.match_spare t hm,he,zero_mul])

theorem scale_ne (m : Axis) : (a i *ᵥ q m) ⬝ᵥ (r m ᵥ* b i) ≠ 0 := by
  intro he
  obtain ⟨J,A,t⟩ := h.trio
  obtain ⟨n,hn⟩ := h.onto t m
  exact hn (by rw [← h.match_spare t hn,he,mul_zero])

theorem normalized :
    ∃ r', Gate a b c s P i r' q ∧ ∀ m, (a i *ᵥ q m) ⬝ᵥ (r' m ᵥ* b i) = 1 := by
  let z : V F₃ := fun m => ((a i *ᵥ q m) ⬝ᵥ (r m ᵥ* b i))⁻¹
  refine ⟨_,h.scale (z := z) (fun m => inv_ne_zero (h.scale_ne m)),?_⟩
  intro m
  rw [smul_vecMul,dotProduct_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (h.scale_ne m)

end Gate

namespace SectionAt

variable (h : SectionAt a b c s P i Z)
include h

theorem scale {z : F₃} (hz : z ≠ 0) : SectionAt a b c s P i (z • Z) := by
  refine ⟨h.toWall,h.live,smul_mem _ _ h.rows,?_,?_⟩
  · intro hn
    apply h.outer
    exact (inv_smul_smul₀ hz Z) ▸ smul_mem (perp (hull c s)) z⁻¹ hn
  · rintro j ⟨hj,hj'⟩
    apply h.subset
    refine ⟨hj,?_⟩
    intro he
    exact hj' (by rw [Matrix.mul_smul,trace_smul,he,smul_zero])

end SectionAt

namespace Gate

variable {J : Axis → I} {A : Axis → M F₃} {r q : Axis → V F₃}
    (h : Gate a b c s P i r q) {m n o g l : Axis}
include h

theorem sections : ∃ J A, Trio a b c s P J A ∧ ∀ m, trace (c i * A m) = 1 := by
  obtain ⟨J,A,t⟩ := h.trio
  let z : Axis → F₃ := fun m => (trace (c i * A m))⁻¹
  refine ⟨J,fun m => z m • A m,⟨h.toWall,
    fun m => (t.lift m).scale (inv_ne_zero (h.spare_ne t m)),t.disjoint⟩,?_⟩
  intro m
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (h.spare_ne t m)

theorem one (t : Trio a b c s P J A) (he : ∀ m, trace (c i * A m) = 1)
    (hu : ∀ m, (a i *ᵥ q m) ⬝ᵥ (r m ᵥ* b i) = 1)
    (hn : coord r q (A n) m ≠ 0) : coord r q (A n) m = 1 := by
  rw [← h.match_spare t hn,he,hu,one_mul]

end Gate

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem basis_zero {f : Axis → V F₃} (hf : LinearIndependent F₃ f)
    (hx : ∀ i, f i ⬝ᵥ x = 0) : x = 0 := by
  apply dotProduct_eq_zero
  intro u
  have ht := hf.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun F₃).mp
    (show u ∈ span F₃ (Set.range f) by rw [ht]; exact mem_top)
  rw [dotProduct_comm,sum_dotProduct]
  simp only [smul_dotProduct,hx,smul_zero,sum_const_zero]

theorem basis_varies {f : Axis → V F₃} (hf : LinearIndependent F₃ f) (hn : x ≠ 0)
    (hx : ∀ i j, f i ⬝ᵥ x = f j ⬝ᵥ x)
    (hy : ∀ i j, f i ⬝ᵥ y = f j ⬝ᵥ y) : ∃ t : F₃, y = t • x := by
  have h₀ : f 0 ⬝ᵥ x ≠ 0 := fun he => hn (basis_zero hf (fun i => (hx i 0).trans he))
  refine ⟨(f 0 ⬝ᵥ y) / (f 0 ⬝ᵥ x),sub_eq_zero.mp (basis_zero hf ?_)⟩
  intro i
  rw [dotProduct_sub,dotProduct_smul,hx i 0,hy i 0,smul_eq_mul,div_mul_cancel₀ _ h₀,sub_self]

end

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

section

open Border

namespace Gate

variable {J : Axis → I} {A : Axis → M F₃} {r q : Axis → V F₃}
    (h : Gate a b c s P i r q) {m n o g l : Axis}
include h

theorem varies {B C : M F₃} {v : Axis → V F₃} (t : Trio a b c s P J A)
    (hb : B ∈ hull b (part a P (J m))) (hc : C ∈ hull b (part a P (J m))) (ha : Apart F₃ B C) :
    ¬∀ g l, cols3 (r g ᵥ* B) (r g ᵥ* C) (v g) = cols3 (r l ᵥ* B) (r l ᵥ* C) (v l) := by
  intro he
  obtain ⟨x,hx⟩ := (t.lift m).evaluator
  have hn : B *ᵥ x ≠ 0 := fun hz => ha.1 (hx.faithful hb hz)
  have he₁ : ∀ g l, r g ᵥ* B = r l ᵥ* B := fun g l =>
    congrArg (·.col 0) (he g l)
  have he₂ : ∀ g l, r g ᵥ* C = r l ᵥ* C := fun g l =>
    congrArg (·.col 1) (he g l)
  obtain ⟨z,hz⟩ := basis_varies (y := C *ᵥ x) h.free hn
    (fun g l => by rw [dotProduct_mulVec,dotProduct_mulVec,he₁ g l])
    (fun g l => by rw [dotProduct_mulVec,dotProduct_mulVec,he₂ g l])
  have ht := hx.faithful (sub_mem hc (smul_mem _ z hb)) (by rw [sub_mulVec,smul_mulVec,hz,sub_self])
  exact ha.2 (mem_span_singleton.mpr ⟨z,(sub_eq_zero.mp ht).symm⟩)

theorem contradiction (t : Trio a b c s P J A)
    (hu : ∀ m, (a i *ᵥ q m) ⬝ᵥ (r m ᵥ* b i) = 1)
    (he : ∀ m, trace (c i * A m) = 1) : False := by
  choose B hb C hc ha U W hw using fun m => (t.lift m).factor (h.small t m)
  let v (g) := r g ᵥ* b i
  let G (g) := a i *ᵥ q g
  let R (m g) := cols3 (r g ᵥ* B m) (r g ᵥ* C m) (v g)
  let L (m g) := rows3 (U m *ᵥ q g) (W m *ᵥ q g) (G g)
  have heq (m g l) : R m g * L m l = slice a b c (insert i s) (A m) (r g) (q l) := by
    unfold R L v G
    rw [product3,h.split,he,one_smul,hw]
  apply Prism.impossible (R := R) (L := L) (v := v) (g := G) (d := fun m => coord r q (A m))
    (e := Pi.single 2 1)
  refine ⟨?_,?_,?_,?_,(h.basis t).injective,?_,?_,?_,hu,?_,?_,?_⟩
  · intro m g
    rw [heq,h.diag]
  · intro m g
    exact or_iff_not_imp_left.mpr (h.one t he hu)
  · intro m
    obtain ⟨g,hg⟩ := h.lead t m
    exact ⟨g,h.one t he hu hg⟩
  · intro g
    obtain ⟨m,hm⟩ := h.onto t g
    exact ⟨m,h.one t he hu hm⟩
  · intro m
    unfold L G
    apply sum3 <;> rw [← mulVec_sum,h.total,mulVec_zero]
  · intro m g
    exact cols3_at 2
  · intro m g
    exact rows3_at 2
  · intro m n g j k
    rw [heq,heq,h.comm]
  · intro m g j
    rw [heq,h.cube]
  · intro m
    exact h.varies t (hb m) (hc m) (ha m)

theorem impossible : False := by
  obtain ⟨r',h',hu⟩ := h.normalized
  obtain ⟨J,A,t,he⟩ := h'.sections
  exact h'.contradiction t hu he

end Gate

end

structure Atomic (c a b : I → M F₃) (X : M F₃) : Prop where
  formula : Formula c a b
  count : Fintype.card I ≤ 22
  rank : X.rank = 1
  weight : wt c X = 3

structure Wide (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) :
    Prop extends WideBlock a b c s P S where

theorem Wide.choose (h : Wide a b c s P S) (hx : X.rank = 1) :
    Atomic c a b X ∨ 5 ≤ wt c X := by
  rcases Residual.dyad h.formula.cycle.cycle h.count hx with hw|hw
  · exact Or.inl ⟨h.formula.cycle.cycle,h.count,hx,hw⟩
  exact Or.inr hw.1

theorem Wide.atom (h : Wide a b c s P S) : ∃ X ∈ S, Atomic c a b X := by
  obtain ⟨X,hx,hr,hw⟩ := h.light
  exact ⟨X,hx,(h.choose hr).resolve_right (by omega)⟩

namespace Atomic

variable (h : Atomic c a b X)
include h

theorem three : (seen c X).ncard = 3 := h.weight

theorem min : wt c X = 3 * X.rank := by rw [h.rank,h.weight]

theorem rows : hull a (seen c X) = byRows (rPart X) := h.formula.right_at_min h.min

theorem cols : hull b (seen c X) = byCols (cPart X) := h.formula.left_at_min h.min

theorem rline : finrank F₃ (rPart X) = 1 := (rPart_dim X).trans h.rank

theorem cline : finrank F₃ (cPart X) = 1 := (cPart_dim X).trans h.rank

theorem at_row : a i ∈ byRows (rPart X) ↔ i ∈ seen c X := by
  refine ⟨fun hi => ?_,fun hi => h.rows.le (mem_hull _ hi)⟩
  by_contra hn
  have hs : hull a (insert i (seen c X)) ≤ byRows (rPart X) := by
    refine hull_le.mpr ?_
    rintro j (rfl | hj)
    · exact hi
    exact h.rows.le (mem_hull _ hj)
  have he := Residual.row_cap h.formula.cycle h.count h.rline hs
  rw [Set.ncard_insert_of_notMem hn,h.three] at he
  omega

theorem at_col : b i ∈ byCols (cPart X) ↔ i ∈ seen c X := by
  refine ⟨fun hi => ?_,fun hi => h.cols.le (mem_hull _ hi)⟩
  by_contra hn
  have hs : hull b (insert i (seen c X)) ≤ byCols (cPart X) := by
    refine hull_le.mpr ?_
    rintro j (rfl | hj)
    · exact hi
    exact h.cols.le (mem_hull _ hj)
  have he := Residual.col_cap h.formula.cycle.cycle h.count h.cline hs
  rw [Set.ncard_insert_of_notMem hn,h.three] at he
  omega

end Atomic

end

end Lemmata.MatmulRank23.Ternary.Cp
