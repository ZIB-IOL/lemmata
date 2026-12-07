module

public import Lemmata.GF128Rank.BinaryRank
public import Mathlib.Data.List.FinRange
public import Lemmata.GF128Rank.Packing
public import Lemmata.GF128Rank.Extension

/-! Echelon -/

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule

def IsEchelon {n : ℕ} : List (Pivot n) → Prop
  | [] => True
  | p :: ps => rowVector p.row p.column = 1 ∧
      (∀ q ∈ ps, rowVector q.row p.column = 0) ∧ IsEchelon ps

theorem echelonCheck_iff {n : ℕ} (ps : List (Pivot n)) :
    echelonCheck ps = true ↔ IsEchelon ps := by
  induction ps with
  | nil => simp [echelonCheck, IsEchelon]
  | cons p ps ih =>
    have h₁ (x : BitVec n) : x.getLsbD p.column.val = true ↔ rowVector x p.column = 1 := by
      cases h : x.getLsbD p.column.val <;> rw [rowVector, h] <;> decide
    have h₀ (x : BitVec n) : (!x.getLsbD p.column.val) = true ↔ rowVector x p.column = 0 := by
      cases h : x.getLsbD p.column.val <;> rw [rowVector, h] <;> decide
    simp only [echelonCheck, IsEchelon, Bool.and_eq_true, List.all_eq_true, ih, h₁, h₀, and_assoc]

theorem rowVector_eliminate {n : ℕ} (p : Pivot n) (x : BitVec n) :
    rowVector (eliminate p x) = rowVector x + rowVector x p.column • rowVector p.row := by
  cases h : x.getLsbD p.column.val
  · have h₀ : rowVector x p.column = 0 := by unfold rowVector; rw [h]; rfl
    simp only [eliminate, h, Bool.false_eq_true, ite_false, h₀, zero_smul, add_zero]
  · have h₁ : rowVector x p.column = 1 := by unfold rowVector; rw [h]; rfl
    simp only [eliminate, h, ite_true, rowVector_xor, h₁, one_smul]

private theorem rowSpan_cons {n : ℕ} (p : Pivot n) (ps : List (Pivot n)) :
    rowSpan ((p :: ps).map Pivot.row) =
      F₂ ∙ rowVector p.row ⊔ rowSpan (ps.map Pivot.row) := by
  rw [List.map_cons]
  have h : rowVector '' {row : BitVec n | row ∈ p.row :: ps.map Pivot.row} =
      insert (rowVector p.row) (rowVector '' {row : BitVec n | row ∈ ps.map Pivot.row}) := by
    ext x
    simp [eq_comm]
  unfold rowSpan
  rw [h, span_insert]

private theorem trailingRows_zero {n : ℕ} (ps : List (Pivot n)) (c : Fin n)
    (h : ∀ q ∈ ps, rowVector q.row c = 0)
    {z : Fin n → F₂} (hz : z ∈ rowSpan (ps.map Pivot.row)) : z c = 0 := by
  have hh : rowSpan (ps.map Pivot.row) ≤ LinearMap.ker (LinearMap.proj c) := by
    apply span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact h q hq
  exact hh hz

private theorem eliminate_mem_tail_iff {n : ℕ} (p : Pivot n) (ps : List (Pivot n))
    (h₁ : rowVector p.row p.column = 1)
    (h₀ : ∀ q ∈ ps, rowVector q.row p.column = 0) (x : BitVec n) :
    rowVector (eliminate p x) ∈ rowSpan (ps.map Pivot.row) ↔
      rowVector x ∈ rowSpan ((p :: ps).map Pivot.row) := by
  let T := rowSpan (ps.map Pivot.row)
  rw [rowSpan_cons, rowVector_eliminate]
  have hpp : rowVector x p.column • rowVector p.row ∈ F₂ ∙ rowVector p.row :=
    smul_mem _ _ (subset_span (by simp))
  have hchar (w : Fin n → F₂) : w + w = 0 := by
    simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]
  constructor
  · intro hx
    have hh := add_mem_sup hpp hx
    rw [← add_assoc, add_comm (_ • _) (rowVector x), add_assoc, hchar, add_zero] at hh
    exact hh
  · intro hx
    obtain ⟨u, hu, w, hw, he⟩ := mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
    have hcoef := congrFun he p.column
    change a * rowVector p.row p.column + w p.column = rowVector x p.column at hcoef
    rw [h₁, mul_one, trailingRows_zero ps p.column h₀ hw, add_zero] at hcoef
    rw [← hcoef, ← he, add_assoc, add_comm w, ← add_assoc, hchar, zero_add]
    exact hw

/-- Reduction is zero precisely for members of the span of the checked rows. -/
theorem reduceEchelon_eq_zero_iff {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps)
    (x : BitVec n) :
    reduceEchelon ps x = 0 ↔ rowVector x ∈ rowSpan (ps.map Pivot.row) := by
  induction ps generalizing x with
  | nil =>
    simp only [reduceEchelon, rowSpan, List.map_nil, List.not_mem_nil, Set.ofPred_false,
      Set.image_empty, span_empty, Submodule.mem_bot]
    rw [← rowVector_zero]
    exact rowVector_injective.eq_iff.symm
  | cons p ps ih =>
    obtain ⟨h₁, h₀, htail⟩ := h
    exact (ih htail (eliminate p x)).trans (eliminate_mem_tail_iff p ps h₁ h₀ x)

theorem reduceEchelon_xor {n : ℕ} (ps : List (Pivot n)) (x y : BitVec n) :
    reduceEchelon ps (x ^^^ y) = reduceEchelon ps x ^^^ reduceEchelon ps y := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    have he : eliminate p (x ^^^ y) = eliminate p x ^^^ eliminate p y := by
      apply rowVector_injective
      simp only [rowVector_eliminate, rowVector_xor, Pi.add_apply, add_smul]
      abel
    simp only [reduceEchelon, he, ih]

/-- The packed reducer gives the same representative exactly on equal cosets. -/
theorem reduceEchelon_eq_iff {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps) (x y : BitVec n) :
    reduceEchelon ps x = reduceEchelon ps y ↔
      rowVector x + rowVector y ∈ rowSpan (ps.map Pivot.row) := by
  rw [← rowVector_xor, ← reduceEchelon_eq_zero_iff ps h, reduceEchelon_xor]
  have hxz (u v : BitVec n) : u ^^^ v = 0 ↔ u = v := by
    have hzero : rowVector (0 : BitVec n) = 0 := rowVector_zero
    have hh : rowVector u - rowVector v = rowVector u + rowVector v := by
      funext i
      exact CharTwo.sub_eq_add _ _
    rw [← rowVector_injective.eq_iff, rowVector_xor, hzero, ← hh, sub_eq_zero,
      rowVector_injective.eq_iff]
  exact (hxz _ _).symm

/-- A checked pivot list is independent and its span has dimension its length. -/
theorem finrank_echelon_span {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps) :
    Module.finrank F₂ (rowSpan (ps.map Pivot.row)) = ps.length := by
  induction ps with
  | nil =>
    change Module.finrank F₂ (rowSpan ([] : List (BitVec n))) = 0
    have hz : rowSpan ([] : List (BitVec n)) = ⊥ := by
      unfold rowSpan
      rw [show {row : BitVec n | row ∈ ([] : List (BitVec n))} = ∅ by ext; simp,
        Set.image_empty, span_empty]
    rw [hz, finrank_bot]
  | cons p ps ih =>
    obtain ⟨h₁, h₀, htail⟩ := h
    have hn : rowVector p.row ∉ rowSpan (ps.map Pivot.row) := by
      intro hh
      have hh' := trailingRows_zero ps p.column h₀ hh
      rw [h₁] at hh'
      exact one_ne_zero hh'
    rw [rowSpan_cons, sup_comm, finrank_sup_span_singleton hn, ih htail, List.length_cons]

theorem echelonContainsRows_iff {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps)
    (rows : List (BitVec n)) :
    echelonContainsRows ps rows = true ↔ rowSpan rows ≤ rowSpan (ps.map Pivot.row) := by
  simp only [echelonContainsRows, List.all_eq_true, beq_iff_eq, reduceEchelon_eq_zero_iff ps h]
  constructor
  · intro hm
    apply span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    exact hm r hr
  · intro hm r hr
    exact hm (subset_span ⟨r, hr, rfl⟩)

end Lemmata.GF128Rank

end

/-! BuildEchelon -/

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule

private theorem binary_add_self {n : ℕ} (a : Fin n → F₂) : a + a = 0 := by
  simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]

theorem reduceEchelon_same_class {n : ℕ} (ps : List (Pivot n)) (x : BitVec n) :
    rowVector (reduceEchelon ps x) + rowVector x ∈ rowSpan (ps.map Pivot.row) := by
  induction ps generalizing x with
  | nil =>
    rw [reduceEchelon, binary_add_self]
    exact zero_mem _
  | cons p ps ih =>
    let T := rowSpan ((p :: ps).map Pivot.row)
    have hT : rowSpan (ps.map Pivot.row) ≤ T := by
      apply span_mono
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩
    have hp : rowVector p.row ∈ T := subset_span ⟨p.row, by simp, rfl⟩
    have ht := hT (ih (eliminate p x))
    have hh : rowVector (eliminate p x) + rowVector x =
        rowVector x p.column • rowVector p.row := by
      rw [rowVector_eliminate, add_comm _ (rowVector x), ← add_assoc,
        binary_add_self, zero_add]
    have hc : rowVector (eliminate p x) + rowVector x ∈ T :=
      hh.symm ▸ smul_mem T _ hp
    have hs := T.add_mem ht hc
    rw [add_assoc, ← add_assoc (rowVector (eliminate p x)),
      binary_add_self, zero_add] at hs
    exact hs

private theorem reduceEchelon_preserves_coordinate {n : ℕ} (ps : List (Pivot n)) (x : BitVec n)
    (c : Fin n) (h : ∀ p ∈ ps, rowVector p.row c = 0) :
    rowVector (reduceEchelon ps x) c = rowVector x c := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [reduceEchelon, ih (eliminate p x) (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      rowVector_eliminate]
    change rowVector x c + rowVector x p.column * rowVector p.row c = rowVector x c
    rw [h p (by simp), mul_zero, add_zero]

theorem reduceEchelon_pivots_zero {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps)
    (x : BitVec n) (p : Pivot n) (hp : p ∈ ps) :
    rowVector (reduceEchelon ps x) p.column = 0 := by
  induction ps generalizing x with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨h₁, h₀, htail⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [reduceEchelon, reduceEchelon_preserves_coordinate qs _ p.column h₀,
        rowVector_eliminate]
      change rowVector x p.column + rowVector x p.column * rowVector p.row p.column = 0
      rw [h₁, mul_one, CharTwo.add_self_eq_zero]
    · exact ih htail (eliminate q x) hp

private theorem echelon_append {n : ℕ} (ps : List (Pivot n)) (p : Pivot n)
    (h : IsEchelon ps) (hp : rowVector p.row p.column = 1)
    (hz : ∀ q ∈ ps, rowVector p.row q.column = 0) : IsEchelon (ps ++ [p]) := by
  induction ps with
  | nil => simpa [IsEchelon] using hp
  | cons q qs ih =>
    obtain ⟨h₁, h₀, htail⟩ := h
    refine ⟨h₁, ?_, ih htail (fun r hr => hz r (List.mem_cons_of_mem _ hr))⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h₀ r hr
    · rw [List.mem_singleton.mp hr]
      exact hz q (by simp)

theorem addPackedRow_spec {n : ℕ} (ps : List (Pivot n)) (h : IsEchelon ps) (x : BitVec n) :
    IsEchelon (addPackedRow ps x) ∧
      rowSpan ((addPackedRow ps x).map Pivot.row) =
        rowSpan (ps.map Pivot.row) ⊔ F₂ ∙ rowVector x := by
  let r := reduceEchelon ps x
  let T := rowSpan (ps.map Pivot.row)
  have he : rowVector r + rowVector x ∈ T := reduceEchelon_same_class ps x
  have hx_equiv {S : Submodule F₂ (Fin n → F₂)} (hTS : T ≤ S) :
      rowVector x ∈ S ↔ rowVector r ∈ S := by
    constructor
    · intro hx
      have hh := S.sub_mem (hTS he) hx
      rwa [add_sub_cancel_right] at hh
    · intro hr
      have hh := S.sub_mem (hTS he) hr
      rwa [add_comm, add_sub_cancel_right] at hh
  cases hchoice : (List.finRange n).find? (fun j => r.getLsbD j.val) with
  | none =>
    have hresult : addPackedRow ps x = ps := by
      change (match (List.finRange n).find? (fun j => r.getLsbD j.val) with
        | none => ps | some j => ps ++ [Pivot.mk j r]) = _
      rw [hchoice]
    rw [hresult]
    refine ⟨h, ?_⟩
    have hz : rowVector r = 0 := by
      ext k
      have hb := List.find?_eq_none.mp hchoice k (List.mem_finRange k)
      unfold rowVector
      rw [ite_eq_right hb]
      rfl
    have hx : rowVector x ∈ T := (hx_equiv le_rfl).mpr (hz.symm ▸ zero_mem _)
    change T = T ⊔ F₂ ∙ rowVector x
    exact (sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hx))).symm
  | some j =>
    let p : Pivot n := ⟨j, r⟩
    have hresult : addPackedRow ps x = ps ++ [p] := by
      change (match (List.finRange n).find? (fun j => r.getLsbD j.val) with
        | none => ps | some j => ps ++ [Pivot.mk j r]) = _
      rw [hchoice]
    rw [hresult]
    have hbit := List.find?_some hchoice
    have h₁ : rowVector r j = 1 := by
      unfold rowVector
      rw [ite_eq_left hbit]
    refine ⟨echelon_append ps p h h₁ (fun q hq => reduceEchelon_pivots_zero ps h x q hq), ?_⟩
    let T' := rowSpan ((ps ++ [p]).map Pivot.row)
    have hTT : T ≤ T' := by
      apply span_mono
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      change y ∈ (ps ++ [p]).map Pivot.row
      rw [List.map_append]
      exact List.mem_append.mpr (Or.inl hy)
    have hrT : rowVector r ∈ T' := by
      apply subset_span
      refine ⟨r, ?_, rfl⟩
      change r ∈ (ps ++ [p]).map Pivot.row
      rw [List.map_append]
      exact List.mem_append.mpr (Or.inr (by simp [p]))
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      change y ∈ (ps ++ [p]).map Pivot.row at hy
      rw [List.map_append, List.mem_append] at hy
      rcases hy with hy | hy
      · exact mem_sup_left (subset_span ⟨y, hy, rfl⟩)
      · have hy' : y = r := by simpa [p] using hy
        subst y
        exact (hx_equiv le_sup_left).mp (mem_sup_right (subset_span (by simp)))
    · exact sup_le hTT (span_le.mpr (Set.singleton_subset_iff.mpr ((hx_equiv hTT).mpr hrT)))

theorem buildEchelon_spec {n : ℕ} (rows : List (BitVec n)) :
    IsEchelon (buildEchelon rows) ∧
      rowSpan ((buildEchelon rows).map Pivot.row) = rowSpan rows := by
  induction rows with
  | nil => exact ⟨trivial, rfl⟩
  | cons x rows ih =>
    have h := addPackedRow_spec (buildEchelon rows) ih.1 x
    refine ⟨h.1, ?_⟩
    rw [buildEchelon, h.2, ih.2]
    have he : rowVector '' {row : BitVec n | row ∈ x :: rows} =
        insert (rowVector x) (rowVector '' {row : BitVec n | row ∈ rows}) := by
      ext z
      simp [eq_comm]
    unfold rowSpan
    rw [he, span_insert, sup_comm]

end Lemmata.GF128Rank

end

/-! PackedQuotient -/

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule

/-- The subspace of operators spanned by a list of packed matrices. -/
noncomputable def packedSpan (xs : List (BitVec 49)) : Submodule F₂ Operator :=
  (rowSpan xs).map flatOperator.toLinearMap

theorem packedSpan_finrank (xs : List (BitVec 49)) :
    Module.finrank F₂ (packedSpan xs) = Module.finrank F₂ (rowSpan xs) :=
  flatOperator.finrank_map_eq _

theorem packedSpan_eq (xs : List (BitVec 49)) :
    packedSpan xs = span F₂ (packedOperator '' {x | x ∈ xs}) := by
  rw [packedSpan, rowSpan, map_span, Set.image_image]
  rfl

theorem packedSpan_ofFn {n : ℕ} (f : Fin n → BitVec 49) :
    packedSpan (List.ofFn f) = span F₂ (Set.range (packedOperator ∘ f)) := by
  rw [packedSpan_eq]
  congr 1
  ext A
  simp [List.mem_ofFn, Set.mem_range]

theorem packedSpan_slices : packedSpan (List.ofFn packedSlice) = sliceSpace := by
  rw [packedSpan_ofFn]
  simp only [Function.comp_def, packedSlice_operator]
  change span F₂ (Set.range (slice ∘ powerBasis)) = sliceSpace
  rw [Set.range_comp, ← map_span, powerBasis.span_eq, Submodule.map_top, sliceSpace]

theorem packedSpan_append (xs ys : List (BitVec 49)) :
    packedSpan (xs ++ ys) = packedSpan xs ⊔ packedSpan ys := by
  simp only [packedSpan_eq]
  rw [← span_union, ← Set.image_union]
  congr 2
  ext x
  simp

/-- The linear map on flat coordinates computed by packed echelon reduction. -/
def echelonLinearMap {n : ℕ} (ps : List (Pivot n)) (hp : IsEchelon ps) :
    (Fin n → F₂) →ₗ[F₂] (Fin n → F₂) where
  toFun x := rowVector (reduceEchelon ps (packCoordinates x))
  map_add' x y := by
    have h : packCoordinates (x + y) = packCoordinates x ^^^ packCoordinates y := by
      apply rowVector_injective
      simp [rowVector_xor]
    rw [h, reduceEchelon_xor, rowVector_xor]
  map_smul' a x := by
    rcases eq_zero_or_one a with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      have h : packCoordinates (0 : Fin n → F₂) = 0 := by
        apply rowVector_injective
        rw [rowVector_packCoordinates]
        exact rowVector_zero.symm
      have hz : rowVector (0 : BitVec n) = 0 := rowVector_zero
      have hzero := (reduceEchelon_eq_zero_iff ps hp (0 : BitVec n)).mpr (by rw [hz]; exact zero_mem _)
      rw [h, hzero, hz]
    · simp only [one_smul, RingHom.id_apply]

theorem ker_echelonLinearMap {n : ℕ} (ps : List (Pivot n)) (hp : IsEchelon ps) :
    LinearMap.ker (echelonLinearMap ps hp) = rowSpan (ps.map Pivot.row) := by
  ext x
  change rowVector (reduceEchelon ps (packCoordinates x)) = 0 ↔ _
  have hz : rowVector (0 : BitVec n) = 0 := rowVector_zero
  rw [← hz, rowVector_injective.eq_iff, reduceEchelon_eq_zero_iff ps hp, rowVector_packCoordinates]

noncomputable def packedReduction (xs : List (BitVec 49)) :
    Operator →ₗ[F₂] (Fin 49 → F₂) :=
  (echelonLinearMap (buildEchelon xs) (buildEchelon_spec xs).1).comp flatOperator.symm.toLinearMap

theorem ker_packedReduction (xs : List (BitVec 49)) :
    LinearMap.ker (packedReduction xs) = packedSpan xs := by
  rw [packedReduction, LinearMap.ker_comp, ker_echelonLinearMap, (buildEchelon_spec xs).2,
    packedSpan]
  ext x
  constructor
  · intro hx
    exact ⟨flatOperator.symm x, hx, flatOperator.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    change flatOperator.symm (flatOperator y) ∈ rowSpan xs
    rw [LinearEquiv.symm_apply_apply]
    exact hy

/-- Additive, injective encoding of a quotient by a packed span. -/
noncomputable def packedQuotientEncoding (xs : List (BitVec 49)) :
    (Operator ⧸ packedSpan xs) →ₗ[F₂] (Fin 49 → F₂) :=
  (packedSpan xs).liftQ (packedReduction xs) (ker_packedReduction xs).symm.le

theorem packedQuotientEncoding_injective (xs : List (BitVec 49)) :
    Function.Injective (packedQuotientEncoding xs) := by
  rw [← LinearMap.ker_eq_bot, packedQuotientEncoding, ker_liftQ, ker_packedReduction]
  apply le_antisymm _ bot_le
  rintro _ ⟨y, hy, rfl⟩
  exact (Quotient.mk_eq_zero (packedSpan xs)).mpr hy

/-- Evaluating the quotient encoding uses only packed echelon operations. -/
theorem packedQuotientEncoding_apply (xs : List (BitVec 49)) (w : BitVec 49) :
    packedQuotientEncoding xs ((packedSpan xs).mkQ (packedOperator w)) =
      rowVector (reduceEchelon (buildEchelon xs) w) := by
  change echelonLinearMap (buildEchelon xs) (buildEchelon_spec xs).1
    (flatOperator.symm (flatOperator (rowVector w))) = _
  rw [LinearEquiv.symm_apply_apply]
  change rowVector (reduceEchelon _ (packCoordinates (rowVector w))) = _
  rw [packCoordinates_rowVector]

end Lemmata.GF128Rank

end
