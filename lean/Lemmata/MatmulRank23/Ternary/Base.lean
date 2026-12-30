module

public import Lemmata.MatmulRank23.Ternary.Coordinates
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination

/-!
# Tests, supports and the cost of a restriction
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem Formula.cycle (h : Formula a b c) : Formula b c a := by
  intro X Y Z
  rw [trace_mul_cycle,h]
  apply sum_congr rfl
  intro i _
  ring

theorem read_flip (X Y : M K) : trace (Xᵀ * Y) = trace (X * Yᵀ) := by
  rw [← trace_transpose (Xᵀ * Y),transpose_mul,transpose_transpose,trace_mul_comm]

abbrev flipList (a : I → M K) := fun i => (a i)ᵀ

theorem Formula.flip (h : Formula a b c) :
    Formula (flipList a) (flipList c) (flipList b) := by
  intro X Y Z
  rw [← trace_transpose,transpose_mul,transpose_mul,← Matrix.mul_assoc,trace_mul_cycle,h]
  simp only [flipList,read_flip]
  apply sum_congr rfl
  intro i _
  ring

theorem formula_output : Formula a b c ↔ ∀ X Y : M K, X * Y =
    ∑ i, (trace (a i * X) * trace (b i * Y)) • c i := by
  simp only [Formula,Matrix.ext_iff_trace_mul_right,Matrix.sum_mul,trace_sum,
    Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem Formula.output (h : Formula a b c) (X Y : M K) : X * Y =
    ∑ i, (trace (a i * X) * trace (b i * Y)) • c i :=
  formula_output.mp h X Y

theorem Formula.baseChange {L : Type} [Field L] (h : Formula a b c) (f : K →+* L) :
    Formula (fun i => (a i).map f) (fun i => (b i).map f) (fun i => (c i).map f) := by
  apply formula_iff.mpr
  intro i j k l m n
  simpa only [map_sum,map_mul,apply_ite f,map_one,map_zero,Matrix.map_apply] using
    congrArg f (formula_iff.mp h i j k l m n)

def readout (a : I → M K) : M K →ₗ[K] (I → K) where
  toFun X i := trace (a i * X)
  map_add' X Y := by funext i;simp [Matrix.mul_add]
  map_smul' t X := by funext i;simp

omit [Fintype I] in
@[simp] theorem readout_apply (a : I → M K) (X : M K) (i : I) :
    readout a X i = trace (a i * X) := rfl

theorem Formula.detect (h : Formula a b c) : Function.Injective (readout a) := by
  intro X Y he
  have hh (A : M K) : A = ∑ i, (readout a A i * trace (b i)) • c i := by
    simpa only [Matrix.mul_one,readout_apply] using h.output A 1
  exact (hh X).trans (by rw [he];exact (hh Y).symm)

theorem dimM : finrank K (M K) = 9 := by
  change finrank K (Axis → Axis → K) = 9
  rw [finrank_pi_fintype]
  simp [Axis]

theorem dimV : finrank K (V K) = 3 := by
  simp [V,Axis]

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

abbrev Lines (K : Type) [Field K] := Submodule K (V K)
abbrev Family (K : Type) [Field K] := Submodule K (M K)

def byRows (P : Lines K) : Family K where
  carrier := {X | ∀ i, X i ∈ P}
  zero_mem' := fun _ => zero_mem P
  add_mem' hu hv i := P.add_mem (hu i) (hv i)
  smul_mem' a _ hu i := P.smul_mem a (hu i)

def byCols (P : Lines K) : Family K :=
  (byRows P).comap (transposeLinearEquiv Axis Axis K K).toLinearMap

theorem mem_rows : X ∈ byRows P ↔ ∀ i, X i ∈ P := Iff.rfl
theorem mem_cols : X ∈ byCols P ↔ ∀ i, Xᵀ i ∈ P := Iff.rfl

theorem flip_rows : Xᵀ ∈ byRows P ↔ X ∈ byCols P := Iff.rfl
theorem flip_cols : Xᵀ ∈ byCols P ↔ X ∈ byRows P := by
  rw [← flip_rows,transpose_transpose]

theorem rows_sub (h : P ≤ Q) : byRows P ≤ byRows Q :=
  fun _ hx i => h (hx i)
theorem cols_sub (h : P ≤ Q) : byCols P ≤ byCols Q :=
  fun _ hx => flip_rows.mp (rows_sub h (flip_rows.mpr hx))

def rowModel (P : Lines K) : (Axis → P) ≃ₗ[K] byRows P where
  toFun f := ⟨Matrix.of fun i => (f i).val,fun i => (f i).property⟩
  invFun X i := ⟨X.val i,X.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def switch (P : Lines K) : byCols P ≃ₗ[K] byRows P where
  toFun X := ⟨X.valᵀ,X.property⟩
  invFun X := ⟨X.valᵀ,flip_cols.mpr X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_dim (P : Lines K) : finrank K (byRows P) = 3 * finrank K P := by
  rw [← (rowModel P).finrank_eq,finrank_pi_fintype]
  simp [Axis]

theorem cols_dim (P : Lines K) : finrank K (byCols P) = 3 * finrank K P :=
  (switch P).finrank_eq.trans (rows_dim P)

abbrev rPart (X : M K) := X.vecMulLinear.range
abbrev cPart (X : M K) := X.mulVecLin.range

theorem cPart_dim (X : M K) : finrank K (cPart X) = X.rank := rfl
theorem rPart_dim (X : M K) : finrank K (rPart X) = X.rank := by
  rw [← rank_transpose X,← cPart_dim,cPart,mulVecLin_transpose]

theorem image_right (X : M K) :
    (LinearMap.mulRight K X).range = byRows (rPart X) := by
  apply le_antisymm
  · rintro _ ⟨Y,rfl⟩
    exact fun i => ⟨Y i,rfl⟩
  intro Y hy
  choose v hv using (show ∀ i, ∃ z, X.vecMulLinear z = Y i from hy)
  exact ⟨Matrix.of v,Matrix.ext fun i j => congrFun (hv i) j⟩

theorem image_left (X : M K) :
    (LinearMap.mulLeft K X).range = byCols (cPart X) := by
  have he : byRows (cPart X) = (LinearMap.mulRight K Xᵀ).range := by
    rw [image_right,rPart,← mulVecLin_transpose,transpose_transpose]
  ext Y
  rw [← flip_rows,he]
  constructor
  · rintro ⟨Z,rfl⟩
    exact ⟨Zᵀ,(transpose_mul X Z).symm⟩
  rintro ⟨Z,hz⟩
  change Z * Xᵀ = Yᵀ at hz
  exact ⟨Zᵀ,by change X * Zᵀ = Y;rw [← transpose_transpose Y,← hz,transpose_mul,transpose_transpose]⟩

theorem columns (X : M K) : X ∈ byCols (cPart X) :=
  image_left X ▸ (show X ∈ (LinearMap.mulLeft K X).range from ⟨1,Matrix.mul_one _⟩)
theorem row_space (X : M K) : X ∈ byRows (rPart X) :=
  image_right X ▸ (show X ∈ (LinearMap.mulRight K X).range from ⟨1,Matrix.one_mul _⟩)

def pairing : M K →ₗ[K] Dual K (M K) where
  toFun X := { toFun := fun Y => trace (X * Y)
               map_add' := by intros;simp [Matrix.mul_add]
               map_smul' := by intros;simp }
  map_add' := by intros;ext1;simp [Matrix.add_mul]
  map_smul' := by intros;ext1;simp

def traceDual : M K ≃ₗ[K] Dual K (M K) :=
  LinearEquiv.ofInjectiveOfFinrankEq pairing
    (by intro X Y e;exact Matrix.ext_iff_trace_mul_right.mpr (fun Z => DFunLike.congr_fun e Z))
    Subspace.dual_finrank_eq.symm

def perp (S : Family K) : Family K := S.dualAnnihilator.comap traceDual.toLinearMap

theorem mem_perp : X ∈ perp S ↔ ∀ Y ∈ S, trace (X * Y) = 0 :=
  mem_dualAnnihilator _

theorem mem_perp' : X ∈ perp S ↔ ∀ Y ∈ S, trace (Y * X) = 0 := by
  rw [mem_perp]
  exact forall_congr' fun Y => forall_congr' fun _ => by rw [trace_mul_comm X]

theorem perp_dim (S : Family K) : finrank K S + finrank K (perp S) = 9 := by
  rw [perp,comap_equiv_eq_map_symm,← (Submodule.equivMapOfInjective _ traceDual.symm.injective _).finrank_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,dimM]

theorem perp_anti (h : S ≤ T) : perp T ≤ perp S :=
  fun _ hx => mem_perp.mpr fun Y hy => mem_perp.mp hx Y (h hy)

@[simp] theorem perp_perp (S : Family K) : perp (perp S) = S := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun X hx =>
    mem_perp'.mpr fun Y hy => mem_perp.mp hy X hx) ?_).symm
  have := perp_dim S
  have := perp_dim (perp S)
  omega

theorem le_perp : S ≤ perp T ↔ T ≤ perp S :=
  ⟨fun h => le_trans (perp_perp T).symm.le (perp_anti h),
    fun h => le_trans (perp_perp S).symm.le (perp_anti h)⟩

abbrev hull (a : I → M K) (s : Set I) := Submodule.span K (a '' s)

theorem mem_hull (a : I → M K) (hi : i ∈ s) : a i ∈ hull a s :=
  subset_span ⟨i,hi,rfl⟩

theorem hull_le : hull a s ≤ S ↔ ∀ i ∈ s, a i ∈ S := by
  simp [hull,span_le,Set.subset_def]

theorem hull_mono (a : I → M K) (h : s ⊆ t) : hull a s ≤ hull a t :=
  hull_le.mpr fun _ hi => mem_hull a (h hi)

theorem mem_perp_hull : X ∈ perp (hull a s) ↔ ∀ i ∈ s, trace (a i * X) = 0 := by
  rw [mem_perp]
  change (∀ Y ∈ hull a s, Y ∈ (pairing X).ker) ↔ _
  rw [← IsConcreteLE.le_iff,hull_le]
  exact forall_congr' fun i => forall_congr' fun _ => by
    change trace (X * a i) = 0 ↔ _
    rw [trace_mul_comm]

section

variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module K E] [Module K F] [Module K G] [FiniteDimensional K E]

theorem dim_map (f : E →ₗ[K] F) (R : Submodule K E) :
    finrank K (R.map f) + finrank K (R ⊓ f.ker : Submodule K E) = finrank K R := by
  have h := (f.domRestrict R).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
      (Submodule.equivMapOfInjective _ R.subtype_injective _).finrank_eq,
      map_comap_eq,range_subtype] at h
  exact h

theorem dim_map_le_add (f : E →ₗ[K] F) (R : Submodule K E) :
    finrank K R ≤ finrank K (R.map f) + finrank K f.ker :=
  (dim_map f R).symm.le.trans (Nat.add_le_add_left (finrank_mono inf_le_right) _)

omit [FiniteDimensional K E] in
theorem dim_comp [FiniteDimensional K F] (f : E →ₗ[K] F) (g : F →ₗ[K] G) :
    finrank K f.range + finrank K g.range ≤
      finrank K (g.comp f).range + finrank K F := by
  rw [LinearMap.range_comp]
  have := dim_map_le_add g f.range
  have := g.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K E] in
theorem dim_inj (R : Submodule K E) (f : E →ₗ[K] F) (h : Function.Injective f) :
    finrank K (R.map f) = finrank K R :=
  (Submodule.equivMapOfInjective _ h _).finrank_eq.symm

theorem dim_inter (R U : Submodule K E) :
    finrank K R + finrank K U ≤ finrank K (R ⊓ U : Submodule K E) + finrank K E := by
  have := R.finrank_sup_add_finrank_inf_eq U
  have := (R ⊔ U : Submodule K E).finrank_le
  omega

theorem dim_join (R U : Submodule K E) :
    finrank K (R ⊔ U : Submodule K E) ≤ finrank K R + finrank K U := by
  have := R.finrank_sup_add_finrank_inf_eq U
  omega

omit [FiniteDimensional K E] in
theorem dim_comp_inj (f : E →ₗ[K] F) (g : F →ₗ[K] G) (hg : Function.Injective g) :
    finrank K (g.comp f).range = finrank K f.range := by
  rw [LinearMap.range_comp,dim_inj _ _ hg]

end

abbrev width (a : I → M K) (s : Set I) := finrank K (hull a s)
abbrev onSet (a : I → M K) (s : Set I) := fun i : s => a i

theorem width_le_dim (a : I → M K) (s : Set I) : width a s ≤ 9 :=
  (hull a s).finrank_le.trans dimM.le

theorem width_mono (a : I → M K) (hst : s ⊆ t) : width a s ≤ width a t :=
  Submodule.finrank_mono (hull_mono a hst)

theorem read_ker (a : I → M K) (s : Set I) :
    (readout (onSet a s)).ker = perp (hull a s) := by
  ext X
  rw [LinearMap.mem_ker,mem_perp_hull]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

theorem read_rank (a : I → M K) (s : Set I) :
    finrank K (readout (onSet a s)).range = width a s := by
  have hh := (readout (onSet a s)).finrank_range_add_finrank_ker
  rw [dimM,read_ker] at hh
  have : width a s + finrank K (perp (hull a s)) = 9 := perp_dim _
  omega

section

variable [Fintype I]

theorem ncard_parts (s : Set I) : s.ncard + sᶜ.ncard = Fintype.card I := by
  rw [Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]

theorem width_le (a : I → M K) (s : Set I) : width a s ≤ s.ncard := by
  have h := (readout (onSet a s)).range.finrank_le
  rwa [read_rank,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at h

theorem sum_image (a : I → M K) (s : Set I) :
    (Fintype.linearCombination K (onSet a s)).range = hull a s := by
  rw [Fintype.range_linearCombination,hull,Set.image_eq_range]

end

def seen (a : I → M K) (X : M K) : Set I := {i | trace (a i * X) ≠ 0}

abbrev wt (a : I → M K) (X : M K) := (seen a X).ncard

def active (a : I → M K) (S : Family K) : Set I := {i | ∃ X ∈ S, i ∈ seen a X}

def confined (a : I → M K) (s : Set I) := perp (hull a sᶜ)

theorem mem_confined : X ∈ confined a s ↔ seen a X ⊆ s := by
  rw [confined,mem_perp_hull]
  simp only [Set.mem_compl_iff,seen,Set.subset_def,Set.mem_ofPred_eq]
  exact forall_congr' fun i => by tauto

theorem active_mono (a : I → M K) (h : S ≤ T) : active a S ⊆ active a T := by
  rintro i ⟨X,hx,hi⟩
  exact ⟨X,h hx,hi⟩

theorem seen_active (a : I → M K) (hx : X ∈ S) : seen a X ⊆ active a S :=
  fun _ hi => ⟨X,hx,hi⟩

theorem active_confined : active a S ⊆ s ↔ S ≤ confined a s := by
  constructor
  · intro h X hx
    exact mem_confined.mpr ((seen_active a hx).trans h)
  rintro h i ⟨X,hx,hi⟩
  exact mem_confined.mp (h hx) hi

theorem inactive : i ∉ active a S ↔ a i ∈ perp S := by
  rw [mem_perp]
  simp [active,seen]

variable [Fintype I]

theorem Formula.confined_le (h : Formula a b c) (s : Set I) :
    finrank K (confined a s) ≤ width a s := by
  have hh : Function.Injective ((readout (onSet a s)).domRestrict (confined a s)) := by
    intro X Y eq
    apply Subtype.ext
    apply h.detect
    funext i
    by_cases hi : i ∈ s
    · exact congrFun eq ⟨i,hi⟩
    rw [readout_apply,readout_apply,mem_perp_hull.mp X.property i hi,
      mem_perp_hull.mp Y.property i hi]
  rw [← read_rank,← LinearMap.finrank_range_of_inj hh]
  exact finrank_mono (LinearMap.range_comp_le_range _ _)

theorem Formula.support (h : Formula a b c) (S : Family K) :
    finrank K S ≤ width a (active a S) :=
  (finrank_mono (active_confined.mp (.refl _))).trans (h.confined_le _)

omit [Fintype I] in
theorem width_union (a : I → M K) (s t : Set I) :
    width a (s ∪ t) ≤ width a s + width a t := by
  rw [width,hull,Set.image_union,span_union]
  exact dim_join _ _

theorem width_drop (a : I → M K) (h : s ⊆ t) :
    width a t + s.ncard ≤ width a s + t.ncard := by
  have he := width_union a s (t \ s)
  rw [Set.union_sdiff_cancel h] at he
  have := width_le a (t \ s)
  have := Set.ncard_sdiff_add_ncard_of_subset h
  omega

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

/-- The sublist on s gives the right answer at X. -/
def Gives (a b c : I → M K) (s : Set I) (X : M K) : Prop :=
  ∀ Y Z : M K, trace (X * Y * Z) =
    ∑ i ∈ s.toFinset, trace (a i * X) * trace (b i * Y) * trace (c i * Z)

def Computes (a b c : I → M K) (s : Set I) (S : Family K) : Prop :=
  ∀ ⦃X⦄, X ∈ S → Gives a b c s X

theorem Gives.out (h : Gives a b c s X) (Y : M K) : X * Y =
    ∑ i ∈ s.toFinset, (trace (a i * X) * trace (b i * Y)) • c i := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Z
  simpa only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul] using h Y Z

theorem gives_iff_out : Gives a b c s X ↔ ∀ Y : M K, X * Y =
    ∑ i ∈ s.toFinset, (trace (a i * X) * trace (b i * Y)) • c i := by
  simp only [Gives,Matrix.ext_iff_trace_mul_right,Matrix.sum_mul,trace_sum,
    Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem Gives.right (h : Gives a b c s X) (Z : M K) : Z * X =
    ∑ i ∈ s.toFinset, (trace (a i * X) * trace (c i * Z)) • b i := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Y
  rw [trace_mul_cycle, trace_mul_cycle, h]
  simp only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem Formula.gives (h : Formula a b c) (hx : seen a X ⊆ s) : Gives a b c s X := by
  intro Y Z
  rw [h]
  symm
  apply Fintype.sum_subset
  intro i hi
  exact Set.mem_toFinset.mpr (hx (by intro hz;change trace (a i * X) = 0 at hz;simp [hz] at hi))

theorem Formula.computes (h : Formula a b c) (hs : active a S ⊆ s) : Computes a b c s S :=
  fun _ hx => h.gives ((seen_active a hx).trans hs)

theorem Computes.restrict (h : Computes a b c s S) (ht : T ≤ S) : Computes a b c s T :=
  fun _ hx => h (ht hx)

theorem Gives.shrink (h : Gives a b c s X) (ht : t ⊆ s) (hx : s ∩ seen a X ⊆ t) :
    Gives a b c t X := by
  intro Y Z
  rw [h]
  symm
  refine sum_subset (Set.toFinset_subset_toFinset.mpr ht) ?_
  intro i hi ho
  have he : trace (a i * X) = 0 :=
    by_contra fun hn => ho (Set.mem_toFinset.mpr (hx ⟨Set.mem_toFinset.mp hi,hn⟩))
  simp [he]

theorem Computes.shrink (h : Computes a b c s S) (ht : t ⊆ s) (hs : s ∩ active a S ⊆ t) :
    Computes a b c t S :=
  fun _ hx => (h hx).shrink ht fun _ hi => hs ⟨hi.1,seen_active _ hx hi.2⟩

theorem Gives.left_space (h : Gives a b c s X) : byCols (cPart X) ≤ hull c s := by
  rw [← image_left]
  rintro _ ⟨Y,rfl⟩
  rw [LinearMap.mulLeft_apply,h.out]
  exact sum_mem fun i hi => smul_mem _ _ (mem_hull c (Set.mem_toFinset.mp hi))

theorem Gives.right_space (h : Gives a b c s X) : byRows (rPart X) ≤ hull b s := by
  rw [← image_right]
  rintro _ ⟨Z,rfl⟩
  rw [LinearMap.mulRight_apply,h.right]
  exact sum_mem fun i hi => smul_mem _ _ (mem_hull b (Set.mem_toFinset.mp hi))

theorem Gives.c_width (h : Gives a b c s X) : 3 * X.rank ≤ width c s := by
  have := finrank_mono h.left_space
  rwa [cols_dim,cPart_dim] at this

theorem Gives.b_width (h : Gives a b c s X) : 3 * X.rank ≤ width b s := by
  have := finrank_mono h.right_space
  rwa [rows_dim,rPart_dim] at this

theorem Gives.size (h : Gives a b c s X) : 3 * X.rank ≤ s.ncard :=
  h.c_width.trans (width_le c s)

theorem Formula.weight (h : Formula a b c) (X : M K) :
    3 * X.rank ≤ wt a X := (h.gives (Set.Subset.refl _)).size

abbrev synth (a : I → M K) (s : Set I) := Fintype.linearCombination K (onSet a s)
abbrev words (a : I → M K) (s : Set I) := readout (onSet a s)
abbrev scale (v : I → K) := LinearMap.mulLeft K v

omit [Fintype I] in
theorem scale_inj {v : I → K} (hv : ∀ i, v i ≠ 0) : Function.Injective (scale v) := by
  intro u w he
  funext i
  exact mul_left_cancel₀ (hv i) (congrFun he i)

theorem Gives.factor (h : Gives a b c s X) (Y : M K) :
    synth c s (words a s X * words b s Y) = X * Y := by
  rw [h.out,Fintype.linearCombination_apply]
  symm
  exact sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => (trace (a i * X) * trace (b i * Y)) • c i)

theorem Gives.factor_map (h : Gives a b c s X) :
    (synth c s).comp ((scale (words a s X)).comp (words b s)) = LinearMap.mulLeft K X :=
  LinearMap.ext h.factor

theorem Gives.factor_rank (h : Gives a b c s X) (hx : s ⊆ seen a X) :
    width b s + width c s ≤ 3 * X.rank + s.ncard := by
  have he := dim_comp ((scale (words a s X)).comp (words b s)) (synth c s)
  have hi : Function.Injective (scale (words a s X)) :=
    scale_inj fun i => hx i.property
  rw [dim_comp_inj _ _ hi,h.factor_map,image_left,cols_dim,cPart_dim,
    finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at he
  unfold synth words at he
  rw [sum_image,read_rank] at he
  exact he

theorem Formula.factor_rank (h : Formula a b c) (X : M K) :
    width b (seen a X) + width c (seen a X) ≤ 3 * X.rank + wt a X :=
  (h.gives (.refl _)).factor_rank (.refl _)

theorem Formula.left_at_min (h : Formula a b c) (hx : wt a X = 3 * X.rank) :
    hull c (seen a X) = byCols (cPart X) := by
  apply (Submodule.eq_of_le_of_finrank_eq (h.gives (.refl _)).left_space ?_).symm
  rw [cols_dim,cPart_dim,← hx]
  exact le_antisymm (hx.le.trans (h.gives (.refl _)).c_width) (width_le _ _)

theorem Formula.right_at_min (h : Formula a b c) (hx : wt a X = 3 * X.rank) :
    hull b (seen a X) = byRows (rPart X) := by
  apply (Submodule.eq_of_le_of_finrank_eq (h.gives (.refl _)).right_space ?_).symm
  rw [rows_dim,rPart_dim,← hx]
  exact le_antisymm (hx.le.trans (h.gives (.refl _)).b_width) (width_le _ _)

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

theorem separator (hx : X ∉ S) : ∃ Z ∈ perp S, trace (X * Z) ≠ 0 := by
  by_contra! h
  exact hx ((perp_perp S) ▸ (mem_perp.mpr h : X ∈ perp (perp S)))

def along (X Z : M K) : M K →ₗ[K] M K :=
  LinearMap.id - (pairing Z).smulRight ((trace (Z * X))⁻¹ • X)

theorem along_apply (X Z Y : M K) :
    along X Z Y = Y - (trace (Z * Y) / trace (Z * X)) • X := by
  rw [div_eq_mul_inv,mul_smul]
  rfl

theorem along_self (h : trace (X * Z) ≠ 0) : along X Z X = 0 := by
  rw [along_apply,trace_mul_comm,div_self h,one_smul,sub_self]

theorem along_fixed (hz : Z ∈ perp S) (hy : Y ∈ S) : along X Z Y = Y := by
  rw [along_apply,mem_perp.mp hz _ hy,zero_div,zero_smul,sub_zero]

theorem along_width (c : I → M K) (s : Set I) (i : I) (Z : M K) (h : c i ≠ 0) :
    width c s ≤ width (along (c i) Z ∘ c) (s \ {i}) + 1 := by
  let L := hull (along (c i) Z ∘ c) (s \ {i})
  have hv : hull c s ≤ L ⊔ K ∙ c i := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hji : j = i
    · subst j
      exact mem_sup_right (mem_span_singleton_self _)
    have hh : along (c i) Z (c j) ∈ L :=
      mem_hull (along (c i) Z ∘ c) (show j ∈ s \ {i} from ⟨hj,hji⟩)
    rw [along_apply] at hh
    exact mem_sup.mpr ⟨_,hh,_,smul_mem _ _ (mem_span_singleton_self _),sub_add_cancel _ _⟩
  have hh := (finrank_mono hv).trans (dim_join L (K ∙ c i))
  rwa [finrank_span_singleton h] at hh

variable [Fintype I]

theorem idx_sub (ht : t ⊆ s) : t.toFinset ⊆ s.toFinset := Set.toFinset_subset_toFinset.mpr ht

theorem idx_in (hi : i ∈ s) : i ∈ s.toFinset := Set.mem_toFinset.mpr hi

def SendsTo (S L : Family K) : Prop := ∀ ⦃X⦄, X ∈ S → ∀ Y : M K, X * Y ∈ L

theorem Computes.move (h : Computes a b c s S) (hl : SendsTo S L)
    (hz : Z ∈ perp L) (hi : trace (c i * Z) ≠ 0) :
    Computes a b (along (c i) Z ∘ c) (s \ {i}) S := by
  intro X hx
  apply gives_iff_out.mpr
  intro Y
  have he := congrArg (along (c i) Z) ((h hx).out Y)
  rw [along_fixed hz (hl hx Y),map_sum] at he
  simp only [map_smul] at he
  rw [he]
  symm
  apply sum_subset (idx_sub Set.sdiff_subset)
  intro j hj hn
  have hj' : j = i :=
    by_contra fun hne => hn (idx_in ⟨Set.mem_toFinset.mp hj,hne⟩)
  subst j
  rw [Function.comp_apply,along_self hi,smul_zero]

theorem Computes.other_hull (h : Computes a b c s S) (hl : SendsTo S L)
    (hi : i ∈ s) (ha : i ∈ active a S) (hc : c i ∉ L) :
    hull b (s \ {i}) = hull b s := by
  apply le_antisymm (hull_mono b Set.sdiff_subset)
  refine hull_le.mpr fun j hj => ?_
  by_cases hji : j = i
  · subst j
    by_contra hb
    obtain ⟨X,hx,hxi⟩ := ha
    obtain ⟨Y,hy,hyi⟩ := separator hb
    have hm := hl hx Y
    rw [(h hx).out, sum_eq_single_of_mem i (idx_in hi)] at hm
    · exact hc ((L.smul_mem_iff (mul_ne_zero hxi hyi)).mp hm)
    intro j hj hji
    rw [mem_perp_hull.mp hy j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]
  exact mem_hull _ ⟨hj,hji⟩

theorem delete_size (hi : i ∈ s) : (s \ {i}).ncard + 1 = s.ncard := by
  have hh : 0 < s.ncard := Set.ncard_pos (Set.toFinite s) |>.mpr ⟨i,hi⟩
  rw [Set.ncard_sdiff_singleton_of_mem hi]
  omega

/-- Eliminate an entire excess on the output side. The other label span stays
unchanged because every first evaluation is active. -/
theorem Computes.project (h : Computes a b c s S) (hl : SendsTo S L)
    (ha : s ⊆ active a S) :
    ∃ (t : Set I) (c' : I → M K), t ⊆ s ∧ Computes a b c' t S ∧
       hull b t = hull b s ∧ hull c' t ≤ L ∧
       t.ncard + width c s ≤ s.ncard + finrank K L := by
  induction s using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf generalizing c with
  | h s ih =>
    by_cases hle : hull c s ≤ L
    · exact ⟨s,c,.refl _,h,rfl,hle,Nat.add_le_add_left (finrank_mono hle) _⟩
    rw [hull_le] at hle
    push Not at hle
    obtain ⟨i,hi,hci⟩ := hle
    obtain ⟨Z,hz,hiZ⟩ := separator hci
    have he := delete_size hi
    obtain ⟨t,c',ht,h',hb,hc,hsize⟩ := ih (s \ {i}) (show (s \ {i}).ncard < s.ncard by omega)
      (h.move hl hz hiZ) (Set.sdiff_subset.trans ha)
    refine ⟨t,c',ht.trans Set.sdiff_subset,h',hb.trans (h.other_hull hl hi (ha hi) hci),hc,?_⟩
    have := along_width c s i Z (by intro h0;exact hci (h0 ▸ zero_mem L))
    omega

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

abbrev turn (S : Family K) := S.comap (transposeLinearEquiv Axis Axis K K).toLinearMap

omit [Fintype I] in
theorem turn_mem : X ∈ turn S ↔ Xᵀ ∈ S := Iff.rfl
omit [Fintype I] in
@[simp] theorem turn_twice (S : Family K) : turn (turn S) = S := by
  ext X;rw [turn_mem,turn_mem,transpose_transpose]
omit [Fintype I] in
theorem turn_dim (S : Family K) : finrank K (turn S) = finrank K S := by
  rw [turn,comap_equiv_eq_map_symm,dim_inj _ _ (LinearEquiv.injective _)]
omit [Fintype I] in
theorem turn_hull (a : I → M K) (s : Set I) : hull (flipList a) s = turn (hull a s) := by
  have he (f : I → M K) : hull (flipList f) s ≤ turn (hull f s) := by
    refine hull_le.mpr fun i hi => turn_mem.mpr ?_
    rw [flipList,transpose_transpose]
    exact mem_hull _ hi
  refine le_antisymm (he a) fun X hx => ?_
  have hh := he (flipList a) (show Xᵀ ∈ hull (flipList (flipList a)) s by
    exact turn_mem.mp hx)
  simpa only [transpose_transpose] using turn_mem.mp hh

omit [Fintype I] in
theorem flip_width (a : I → M K) (s : Set I) : width (flipList a) s = width a s := by
  rw [width,turn_hull,turn_dim]

omit [Fintype I] in
theorem flip_active (a : I → M K) (S : Family K) : active (flipList a) (turn S) = active a S := by
  ext i
  constructor
  · rintro ⟨X,hx,hi⟩
    exact ⟨Xᵀ,hx,by simpa only [seen,Set.mem_ofPred_eq,flipList,read_flip] using hi⟩
  rintro ⟨X,hx,hi⟩
  exact ⟨Xᵀ,turn_mem.mpr (by simpa),by
    simpa only [seen,Set.mem_ofPred_eq,flipList,read_flip,transpose_transpose] using hi⟩

theorem Computes.flip (h : Computes a b c s S) : Computes (flipList a) (flipList c)
    (flipList b) s (turn S) := by
  intro X hx Y Z
  rw [← trace_transpose,transpose_mul,transpose_mul,← Matrix.mul_assoc,
    trace_mul_cycle,h (turn_mem.mp hx)]
  simp only [flipList,read_flip]
  apply sum_congr rfl
  intro i _
  ring

/-- Cost of a restriction with a fixed set of available term indices. -/
def Cost (I : Type) [Fintype I] (S : Family K) (n : ℕ) : Prop :=
  ∀ ⦃a b c : I → M K⦄ ⦃s : Set I⦄, Computes a b c s S → n ≤ s.ncard

variable {n : ℕ}

theorem Cost.turn_cost (hc : Cost I S n) : Cost I (turn S) n := by
  intro a b c s h
  exact hc (turn_twice S ▸ h.flip)

theorem Cost.output (hc : Cost I S n) (h : Computes a b c s S) (hl : SendsTo S L) :
    n + width c s ≤ s.ncard + finrank K L := by
  obtain ⟨t,c',_,ht,_,_,he⟩ := (h.shrink Set.inter_subset_left (.refl _)).project hl
     Set.inter_subset_right
  have := hc ht
  have := width_drop c (Set.inter_subset_left (s := s) (t := active a S))
  omega

theorem Cost.both (hc : Cost I S n) (h : Computes a b c s S)
    (hs : s ⊆ active a S) (hl : SendsTo S L) (hr : SendsTo (turn S) T) :
    n + width c s + width b s ≤ s.ncard + finrank K L + finrank K T := by
  obtain ⟨t,c',_,ht,hb,_,he⟩ := h.project hl hs
  have hh := hc.turn_cost.output ht.flip hr
  rw [flip_width,width,hb] at hh
  unfold width at *
  omega

end

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

section

variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A B : Submodule K E} {x y : E}

theorem outside (h : finrank K B < finrank K A) : ∃ x ∈ A, x ∉ B := by
  by_contra! hh
  exact h.not_ge (finrank_mono (show A ≤ B from hh))

theorem nonzero_of_dim (h : 0 < finrank K A) : ∃ x ∈ A, x ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := outside (B := ⊥) (A := A) (by simpa)
  exact ⟨x,hx,by simpa using hx'⟩

omit [FiniteDimensional K E] in
theorem dim_line_le (x : E) : finrank K (K ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · subst x;rw [span_singleton_eq_bot.mpr rfl];simp
  exact (finrank_span_singleton hx).le

theorem dim_extend (hx : x ∉ A) :
    finrank K (A ⊔ K ∙ x : Submodule K E) = finrank K A + 1 := by
  have hh : A < A ⊔ K ∙ x := lt_of_le_not_ge le_sup_left
    (fun h => hx (h (mem_sup_right (mem_span_singleton_self x))))
  have := finrank_lt_finrank_of_lt hh
  have := dim_join A (K ∙ x)
  have := dim_line_le (K := K) x
  omega

/-- Two independent directions. -/
def Apart (K : Type) [Field K] {E : Type} [AddCommGroup E] [Module K E] (x y : E) :=
  x ≠ 0 ∧ y ∉ K ∙ x

omit [FiniteDimensional K E] in
theorem Apart.ne (h : Apart K x y) : y ≠ 0 := by
  intro hy;exact h.2 (hy ▸ zero_mem _)

omit [FiniteDimensional K E] in
theorem Apart.symm (h : Apart K x y) : Apart K y x := by
  refine ⟨h.ne,?_⟩
  rintro hx
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hx
  have h0 : t ≠ 0 := by rintro rfl;exact h.1 (by simpa using ht.symm)
  exact h.2 (mem_span_singleton.mpr ⟨t⁻¹,by rw [← ht,inv_smul_smul₀ h0]⟩)

omit [FiniteDimensional K E] in
theorem Apart.cancel (h : Apart K x y) (a b : K) (he : a • x + b • y = 0) :
    a = 0 ∧ b = 0 :=
  (LinearIndependent.pair_iff.mp ((LinearIndependent.pair_iff' h.1).mpr
    (fun t ht => h.2 (mem_span_singleton.mpr ⟨t,ht⟩)))) a b he

theorem Apart.dim (h : Apart K x y) :
    finrank K (K ∙ x ⊔ K ∙ y : Submodule K E) = 2 := by
  rw [dim_extend h.2,finrank_span_singleton h.1]

theorem pair_inside (ha : 2 ≤ finrank K A) (_hx : x ∈ A) (h0 : x ≠ 0) :
    ∃ y ∈ A, Apart K x y := by
  obtain ⟨y,hy,hy'⟩ := outside (A := A) (B := K ∙ x) (by rw [finrank_span_singleton h0];omega)
  exact ⟨y,hy,h0,hy'⟩

theorem some_pair (ha : 2 ≤ finrank K A) : ∃ x ∈ A, ∃ y ∈ A, Apart K x y := by
  obtain ⟨x,hx,h0⟩ := nonzero_of_dim (A := A) (by omega)
  exact ⟨x,hx,pair_inside ha hx h0⟩

theorem Apart.basis (h : Apart K x y) (ha : finrank K A = 2) (hx : x ∈ A) (hy : y ∈ A) :
    K ∙ x ⊔ K ∙ y = A :=
  Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)) (h.dim.trans ha.symm)

theorem Apart.expand (h : Apart K x y) (ha : finrank K A = 2) (hx : x ∈ A) (hy : y ∈ A)
    {z : E} (hz : z ∈ A) : ∃ a b : K, z = a • x + b • y := by
  rw [← h.basis ha hx hy] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨a,b,rfl⟩

end

abbrev dy (p q : V K) : M K := vecMulVec p q

def fan (p : V K) : V K →ₗ[K] M K where
  toFun := dy p
  map_add' _ _ := vecMulVec_add _ _ _
  map_smul' _ _ := vecMulVec_smul _ _ _

@[simp] theorem fan_apply (p q : V K) : fan p q = dy p q := rfl

theorem dy_inj (hp : p ≠ 0) : Function.Injective (dy p) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  intro u v huv
  funext j
  exact mul_left_cancel₀ (show p i ≠ 0 from hi) (Matrix.ext_iff.mpr huv i j)

theorem dy_ne (hp : p ≠ 0) (hq : q ≠ 0) : dy p q ≠ 0 := by
  intro h;exact hq (dy_inj hp (h.trans (vecMulVec_zero p).symm))

theorem dy_cancel {x u v w : V K} (h : Apart K p x) (he : dy x u + dy p v = dy p w) :
    u = 0 ∧ v = w := by
  have hh (j : Axis) : v j - w j = 0 ∧ u j = 0 := by
    refine h.cancel _ _ ?_
    funext i
    have := Matrix.ext_iff.mpr he i j
    simp only [dy,Matrix.add_apply,vecMulVec_apply] at this
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    linear_combination this
  exact ⟨funext fun j => (hh j).2,funext fun j => sub_eq_zero.mp (hh j).1⟩

theorem dy_cols (hp : p ∈ P) (q : V K) : dy p q ∈ byCols P := by
  rw [mem_cols,dy,transpose_vecMulVec]
  intro j
  exact P.smul_mem (q j) hp

theorem dy_rows (hq : q ∈ Q) (p : V K) : dy p q ∈ byRows Q :=
  fun i => Q.smul_mem (p i) hq

theorem dy_rows_iff (hp : p ≠ 0) : dy p q ∈ byRows Q ↔ q ∈ Q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact ⟨fun h => (Q.smul_mem_iff (show p i ≠ 0 from hi)).mp (mem_rows.mp h i),
    fun h => dy_rows h _⟩

theorem dy_cols_iff (hq : q ≠ 0) : dy p q ∈ byCols P ↔ p ∈ P := by
  rw [← flip_rows,dy,transpose_vecMulVec]
  exact dy_rows_iff hq

theorem rows_le_iff : byRows Q ≤ S ↔ ∀ q ∈ Q, ∀ p : V K, dy p q ∈ S := by
  refine ⟨fun h _ hq _ => h (dy_rows hq _),?_⟩
  intro h X hx
  have he : X = ∑ i, dy (Pi.single i 1) (X i) := by
    ext i j;simp [dy,Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [he]
  exact sum_mem fun i _ => h (X i) (mem_rows.mp hx i) _

theorem cols_le_iff : byCols P ≤ S ↔ ∀ p ∈ P, ∀ q : V K, dy p q ∈ S := by
  refine ⟨fun h _ hp _ => h (dy_cols hp _),?_⟩
  intro h X hx
  have ht : byRows P ≤ turn S := rows_le_iff.mpr fun p hp q =>
    turn_mem.mpr (by rw [dy,transpose_vecMulVec];exact h p hp q)
  exact turn_mem.mp (ht (flip_rows.mpr hx))

theorem fan_image (p : V K) : (fan p).range = byCols (K ∙ p) := by
  apply le_antisymm
  · rintro _ ⟨q,rfl⟩
    exact dy_cols (mem_span_singleton_self _) _
  refine cols_le_iff.mpr fun x hx y => ?_
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
  exact ⟨t • y,by rw [fan_apply,dy,dy,smul_vecMulVec,vecMulVec_smul]⟩

theorem cols_ray : byCols (K ∙ p) ≤ S ↔ ∀ q, dy p q ∈ S := by
  rw [← fan_image]
  exact ⟨fun h q => h ⟨q,rfl⟩,by rintro h _ ⟨q,rfl⟩;exact h q⟩

theorem rows_ray : byRows (K ∙ q) ≤ S ↔ ∀ p, dy p q ∈ S := by
  refine ⟨fun h p => h (dy_rows (mem_span_singleton_self _) _),fun h => ?_⟩
  refine rows_le_iff.mpr fun x hx y => ?_
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
  rw [dy,vecMulVec_smul];exact smul_mem _ _ (h y)

theorem cPart_le : cPart X ≤ P ↔ X ∈ byCols P := by
  rw [cPart,range_mulVecLin,span_le,Set.range_subset_iff,mem_cols]
  rfl

theorem rPart_le : rPart X ≤ Q ↔ X ∈ byRows Q := by
  rw [← flip_cols,← cPart_le,cPart,mulVecLin_transpose]

theorem rank_le_cols (h : X ∈ byCols P) : X.rank ≤ finrank K P :=
  finrank_mono (cPart_le.mpr h)

theorem rank_le_rows (h : X ∈ byRows Q) : X.rank ≤ finrank K Q :=
  (rPart_dim _).symm.le.trans (finrank_mono (rPart_le.mpr h))

theorem cPart_dy (hq : q ≠ 0) : cPart (dy p q) = K ∙ p :=
  le_antisymm (cPart_le.mpr (dy_cols (mem_span_singleton_self _) _))
    ((span_singleton_le_iff_mem _ _).mpr ((dy_cols_iff hq).mp (columns _)))

theorem rPart_dy (hp : p ≠ 0) : rPart (dy p q) = K ∙ q :=
  le_antisymm (rPart_le.mpr (dy_rows (mem_span_singleton_self _) _))
    ((span_singleton_le_iff_mem _ _).mpr ((dy_rows_iff hp).mp (row_space _)))

theorem dy_rank (hp : p ≠ 0) (hq : q ≠ 0) : (dy p q).rank = 1 := by
  rw [← cPart_dim,cPart_dy hq,finrank_span_singleton hp]

theorem rank_nonzero (hx : X ≠ 0) : 0 < X.rank := by
  by_contra! hh
  have he : cPart X = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
  have hc := columns X
  rw [he,mem_cols] at hc
  exact hx (Matrix.ext fun i j => congrFun (show Xᵀ j = 0 from hc j) i)

theorem as_dy (hx : X.rank = 1) : ∃ p q, p ≠ 0 ∧ q ≠ 0 ∧ X = dy p q := by
  obtain ⟨p,hp,h0⟩ := nonzero_of_dim (A := cPart X) (by rw [cPart_dim,hx];decide)
  have he : K ∙ p = cPart X := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hp) (by rw [finrank_span_singleton h0,cPart_dim,hx])
  have hh := columns X
  rw [← he,← fan_image] at hh
  obtain ⟨q,rfl⟩ := hh
  refine ⟨p,q,h0,?_,rfl⟩
  intro h
  subst q
  simp [dy] at hx

theorem rows_sup (P Q : Lines K) : byRows (P ⊔ Q) = byRows P ⊔ byRows Q := by
  refine le_antisymm (rows_le_iff.mpr ?_) (sup_le (rows_sub le_sup_left) (rows_sub le_sup_right))
  intro q hq p
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hq
  rw [dy,vecMulVec_add]
  exact add_mem (mem_sup_left (dy_rows hu p)) (mem_sup_right (dy_rows hv p))

theorem cols_sup (P Q : Lines K) : byCols (P ⊔ Q) = byCols P ⊔ byCols Q := by
  refine le_antisymm (cols_le_iff.mpr ?_) (sup_le (cols_sub le_sup_left) (cols_sub le_sup_right))
  intro p hp q
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hp
  rw [dy,add_vecMulVec]
  exact add_mem (mem_sup_left (dy_cols hu q)) (mem_sup_right (dy_cols hv q))

theorem turn_cols (P : Lines K) : turn (byCols P) = byRows P := by
  ext X;exact flip_cols

theorem turn_rows (P : Lines K) : turn (byRows P) = byCols P := rfl

theorem cols_sends (h : S ≤ byCols P) : SendsTo S (byCols P) := by
  intro X hx Y
  have he : (LinearMap.mulLeft K X).range ≤ byCols P := by
    rw [image_left]
    exact cols_sub (cPart_le.mpr (h hx))
  exact he ⟨Y,rfl⟩

theorem rows_sends (h : S ≤ byRows Q) : SendsTo (turn S) (byCols Q) :=
  cols_sends fun _ hx => flip_rows.mp (h (turn_mem.mp hx))

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

abbrev leftDirs (S : Family K) := ⨆ X : S, cPart X.val
abbrev rightDirs (S : Family K) := ⨆ X : S, rPart X.val

omit [Fintype I] in
theorem left_min : leftDirs S ≤ P ↔ S ≤ byCols P := by
  rw [leftDirs,iSup_le_iff]
  exact ⟨fun h X hx => cPart_le.mp (h ⟨X,hx⟩),
    fun h X => cPart_le.mpr (h X.property)⟩

omit [Fintype I] in
theorem right_min : rightDirs S ≤ Q ↔ S ≤ byRows Q := by
  rw [rightDirs,iSup_le_iff]
  exact ⟨fun h X hx => rPart_le.mp (h ⟨X,hx⟩),
    fun h X => rPart_le.mpr (h X.property)⟩

theorem Computes.left_dirs (h : Computes a b c s S) : byCols (leftDirs S) ≤ hull c s := by
  refine cols_le_iff.mpr fun p hp q => ?_
  let U := (turn (hull c s)).comap (fan q)
  have he : leftDirs S ≤ U := by
    refine iSup_le fun X x hx => ?_
    change fan q x ∈ turn (hull c s)
    rw [turn_mem]
    rw [fan_apply,dy,transpose_vecMulVec]
    exact (h X.property).left_space (dy_cols hx q)
  have := turn_mem.mp (show fan q p ∈ turn (hull c s) from he hp)
  rwa [fan_apply,dy,transpose_vecMulVec] at this

theorem Computes.right_dirs (h : Computes a b c s S) : byRows (rightDirs S) ≤ hull b s := by
  refine rows_le_iff.mpr fun q hq p => ?_
  have he : rightDirs S ≤ (hull b s).comap (fan p) := by
    refine iSup_le fun X x hx => ?_
    exact (h X.property).right_space (dy_rows hx p)
  exact he hq

theorem Computes.left_dim (h : Computes a b c s S) :
    3 * finrank K (leftDirs S) ≤ width c s := by
  rw [← cols_dim]
  exact finrank_mono h.left_dirs

theorem Computes.right_dim (h : Computes a b c s S) :
    3 * finrank K (rightDirs S) ≤ width b s := by
  rw [← rows_dim]
  exact finrank_mono h.right_dirs

theorem Cost.input {n : ℕ} (hc : Cost I S n) (h : Computes a b c s S)
    (hr : S ≤ byRows Q) : n + width b s ≤ s.ncard + 3 * finrank K Q := by
  have hh := hc.turn_cost.output h.flip (rows_sends hr)
  rwa [flip_width,cols_dim] at hh

theorem Cost.joint {n : ℕ} (hc : Cost I S n) (h : Computes a b c s S)
    (hs : s ⊆ active a S) (hl : S ≤ byCols P) (hr : S ≤ byRows Q) :
    n + width c s + width b s ≤ s.ncard + 3 * finrank K P + 3 * finrank K Q := by
  have hh := hc.both h hs (cols_sends hl) (rows_sends hr)
  rwa [cols_dim,cols_dim] at hh

theorem Cost.cut {n : ℕ} (hc : Cost I S n) (hx : S ≤ T) (hr : S ≤ byRows Q) :
    Cost I T (n + 3 * finrank K (rightDirs T) - 3 * finrank K Q) := by
  intro a b c s h
  have := hc.input (h.restrict hx) hr
  have := h.right_dim
  omega

end

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T L : Submodule K (M K)} {P Q : Submodule K (V K)} {p q r : V K}
    {s t u : Set I} {i j : I}

abbrev rectangle (P Q : Lines K) := byCols P ⊓ byRows Q

theorem dy_rect (hp : p ∈ P) (hq : q ∈ Q) : dy p q ∈ rectangle P Q :=
  ⟨dy_cols hp _,dy_rows hq _⟩

theorem ray_rectangle (Q : Lines K) (hp : p ≠ 0) :
    rectangle (K ∙ p) Q = Q.map (fan p) := by
  apply le_antisymm
  · rintro X ⟨h,h'⟩
    rw [← fan_image] at h
    obtain ⟨q,rfl⟩ := h
    exact ⟨q,(dy_rows_iff hp).mp h',rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact dy_rect (mem_span_singleton_self p) hq

theorem ray_disjoint (Q : Lines K) (hp : p ∉ P) : byCols P ⊓ Q.map (fan p) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,q,hq,rfl⟩
  by_cases h0 : q = 0
  · subst q;rw [map_zero];exact zero_mem _
  exact (hp ((dy_cols_iff h0).mp h)).elim

theorem rect_upper (hp : finrank K P = 2) (Q : Lines K) :
    finrank K (rectangle P Q) ≤ 2 * finrank K Q := by
  obtain ⟨p,_,hp'⟩ := outside (A := ⊤) (B := P) (by rw [finrank_top,dimV,hp];decide)
  have hn : p ≠ 0 := by intro he;exact hp' (he ▸ zero_mem _)
  have he : Q.map (fan p) ≤ byRows Q := by
    rintro _ ⟨q,hq,rfl⟩
    exact dy_rows hq _
  have hh := finrank_sup_add_finrank_inf_eq (byCols P) (Q.map (fan p))
  rw [ray_disjoint _ hp',finrank_bot,dim_inj _ _ (dy_inj hn)] at hh
  have := finrank_mono (sup_le_sup (le_refl (byCols P)) he)
  have hx := finrank_sup_add_finrank_inf_eq (byCols P) (byRows Q)
  rw [rows_dim] at hx
  unfold rectangle
  omega

theorem rect_dim (hp : finrank K P = 2) (Q : Lines K) :
    finrank K (rectangle P Q) = 2 * finrank K Q := by
  obtain ⟨p,hp',x,hx,h⟩ := some_pair hp.ge
  have he (u : V K) (hu : u ∈ P) : Q.map (fan u) ≤ rectangle P Q := by
    rintro _ ⟨q,hq,rfl⟩
    exact dy_rect hu hq
  have hd : Q.map (fan p) ⊓ Q.map (fan x) = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (inf_le_inf_right _ ?_) (ray_disjoint Q h.2).le)
    rw [← ray_rectangle Q h.1]
    exact inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (Q.map (fan p)) (Q.map (fan x))
  rw [hd,finrank_bot,dim_inj _ _ (dy_inj h.1),dim_inj _ _ (dy_inj h.ne)] at hh
  have := finrank_mono (sup_le (he p hp') (he x hx))
  have := rect_upper hp Q
  omega

theorem rect_bound (hp : finrank K P = 2) (h : S ≤ byCols P) :
    finrank K S ≤ 2 * finrank K (rightDirs S) :=
  (finrank_mono (le_inf h (right_min.mp le_rfl))).trans (rect_upper hp _)

theorem block_long (hp : finrank K P = 2) (h : S ≤ byCols P) (hd : 5 ≤ finrank K S) :
    finrank K (rightDirs S) = 3 := by
  have := rect_bound hp h
  have he := (rightDirs S).finrank_le
  rw [dimV] at he
  omega

theorem rect_full (hp : finrank K P = 2) (h : S ≤ byCols P) (hd : finrank K S = 4)
    (hr : finrank K (rightDirs S) = 2) : rectangle P (rightDirs S) = S :=
  (Submodule.eq_of_le_of_finrank_eq (le_inf h (right_min.mp le_rfl))
    (hd.trans (by rw [rect_dim hp,hr]))).symm

end

end Lemmata.MatmulRank23.Ternary
