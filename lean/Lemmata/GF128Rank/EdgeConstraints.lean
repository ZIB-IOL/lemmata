module

public import Lemmata.GF128Rank.FieldWordOps
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Basic
public import Lemmata.GF128Rank.EdgeCompute
public import Lemmata.GF128Rank.OperatorWords
public import Lemmata.GF128Rank.CommonSummands

/-! BitsetEnumeration -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem mem_bitsetIndices {depth word i : ℕ} :
    i ∈ bitsetIndices depth word ↔ i < 2 ^ depth ∧ word.testBit i = true := by
  induction depth generalizing word i with
  | zero =>
    simp only [bitsetIndices, pow_zero]
    cases hw : word.testBit 0
    · simp
      intro hi
      have h : i = 0 := by omega
      simp [h, hw]
    · simp
      rintro rfl
      exact hw
  | succ depth ih =>
    by_cases hw : word = 0
    · simp [bitsetIndices, hw]
    · simp only [bitsetIndices, hw, ite_false, List.mem_append, List.mem_map, ih,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, pow_succ]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hi, _, hbit⟩ | ⟨j, ⟨hj, hbit⟩, rfl⟩)
        · exact ⟨by omega, hbit⟩
        · exact ⟨by omega, by simpa [Nat.add_comm] using hbit⟩
      · rintro ⟨hi, hb⟩
        by_cases h : i < 2 ^ depth
        · exact Or.inl ⟨h, h, hb⟩
        · refine Or.inr ⟨i - 2 ^ depth, ⟨by omega, ?_⟩, by omega⟩
          rwa [show 2 ^ depth + (i - 2 ^ depth) = i by omega]

end Lemmata.GF128Rank

end

/-! EdgeConstraints -/

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem evaluatingForms_checked (a : Fin 16) :
    ∀ (i : Fin 8) (b : Fin 128),
      let x := BitVec.ofNat 7 (a.val * 8 + i.val)
      (evaluatingForms x).getLsbD b.val = paritySeven (x &&& (⟨b⟩ : BitVec 7)) := by
  fin_cases a <;> decide +kernel

/-- Each column lookup tests exactly the dot product of the covector and
the input word. -/
theorem evaluatingForms_spec (x b : BitVec 7) :
    (evaluatingForms x).getLsbD b.toNat = paritySeven (x &&& b) := by
  let a : Fin 16 := ⟨x.toNat / 8, by have := x.toFin.isLt; omega⟩
  let i : Fin 8 := ⟨x.toNat % 8, by omega⟩
  have he : BitVec.ofNat 7 (a.val * 8 + i.val) = x := by
    apply BitVec.eq_of_toNat_eq
    change (x.toNat / 8 * 8 + x.toNat % 8) % 128 = x.toNat
    have := x.toFin.isLt
    omega
  have h := evaluatingForms_checked a i b.toFin
  change (evaluatingForms (BitVec.ofNat 7 (a.val * 8 + i.val))).getLsbD b.toNat =
    paritySeven (BitVec.ofNat 7 (a.val * 8 + i.val) &&& b) at h
  rwa [he] at h

theorem equationMask_spec (eq : BitVec 7 × Bool) (b : BitVec 7) :
    (equationMask eq).getLsbD b.toNat = true ↔ paritySeven (eq.1 &&& b) = eq.2 := by
  obtain ⟨x, e⟩ := eq
  cases e
  · have hb : b.toNat < 128 := b.toFin.isLt
    simp only [equationMask, Bool.false_eq_true, ite_false, BitVec.getLsbD_not, hb,
      decide_true, Bool.true_and, evaluatingForms_spec]
    cases paritySeven (x &&& b) <;> decide
  · simp only [equationMask, ite_true, evaluatingForms_spec]

theorem allowedForms_spec (eqs : List (BitVec 7 × Bool)) (b : BitVec 7) :
    (allowedForms eqs).getLsbD b.toNat = true ↔
      ∀ e ∈ eqs, paritySeven (e.1 &&& b) = e.2 := by
  induction eqs with
  | nil =>
    have hb : b.toNat < 128 := b.toFin.isLt
    have hzero : (0 : BitVec 128).getLsbD b.toNat = false := by
      change (0 : Nat).testBit b.toNat = false
      simp
    simp only [allowedForms, BitVec.getLsbD_not, hb, decide_true, Bool.true_and,
      hzero, Bool.not_false, List.not_mem_nil, false_implies, implies_true]
  | cons eq rest ih =>
    simp only [allowedForms, BitVec.getLsbD_and, Bool.and_eq_true, equationMask_spec, ih,
      List.forall_mem_cons]

/-- Every solution of the linear system is listed, and every listed
covector solves the system. -/
theorem mem_formsSolving (eqs : List (BitVec 7 × Bool)) (b : BitVec 7) :
    b ∈ formsSolving eqs ↔ ∀ e ∈ eqs,
      decodeForm b (decodeField e.1) = if e.2 then 1 else 0 := by
  have hb : b.toNat < 128 := b.toFin.isLt
  have hx : b ∈ formsSolving eqs ↔ (allowedForms eqs).getLsbD b.toNat = true := by
    simp only [formsSolving, List.mem_map, mem_bitsetIndices]
    constructor
    · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
      change Nat.testBit (allowedForms eqs).toNat (i % 128) = true
      have hi' : i < 128 := hi
      rwa [Nat.mod_eq_of_lt hi']
    · intro h
      refine ⟨b.toNat, ⟨hb, h⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt hb
  rw [hx, allowedForms_spec]
  apply forall_congr' (fun e => forall_congr' fun _ => ?_)
  rw [decodeForm_apply, BitVec.and_comm b]
  cases paritySeven (e.1 &&& b) <;> cases e.2 <;> decide

theorem mem_edgeColumns {x y common a : BitVec 7} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : decodeForm common (decodeField x)⁻¹ = 1)
    (hv : decodeForm common (decodeField y)⁻¹ = 1) :
    a ∈ edgeColumns x y common ↔ a ≠ 0 ∧
      decodeField a ∈ range (slice (decodeField x) - (decodeForm common).smulRight (1 : GF128)) ∧
      decodeField a ∈ range (slice (decodeField y) - (decodeForm common).smulRight (1 : GF128)) := by
  have hx' : decodeField x ≠ 0 := fun h => hx (decodeField_injective (h.trans decodeField_zero.symm))
  have hy' : decodeField y ≠ 0 := fun h => hy (decodeField_injective (h.trans decodeField_zero.symm))
  rw [normalized_residual_image _ hx' _ hu, normalized_residual_image _ hy' _ hv]
  rw [← invWord_spec, ← mulWord_spec, decodeForm_apply, ← invWord_spec, ← mulWord_spec,
    decodeForm_apply]
  simp only [edgeColumns, List.mem_filter, mem_allFieldWords, true_and, Bool.and_eq_true,
    bne_iff_ne, Bool.not_eq_true', and_assoc]
  cases paritySeven (common &&& mulWord (invWord x) a) <;>
    cases paritySeven (common &&& mulWord (invWord y) a) <;> simp

end Lemmata.GF128Rank

end
