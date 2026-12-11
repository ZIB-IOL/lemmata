module

public import Lemmata.MaximumRatioAugmentation.ActiveBasis
public import Lemmata.MaximumRatioAugmentation.Determinant

@[expose] public section

/-! Compression of a *supplied finite system*, with weak comparisons (rhs zero)
and strict gains already rescaled to rhs one. No LP vertex, oracle or general
position hypothesis. The signed orthant avoids a change of binary coordinates. -/
namespace Lemmata.MaximumRatioAugmentation
open Set Matrix

noncomputable def form {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin n) (fun j => (a j : ℝ))).toContinuousLinearMap

lemma form_apply {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℝ) :
    form w x = ∑ j, (w j : ℝ) * x j := rfl

/-- Hadamard bound for mixed LP rows, including the empty/zero-step system. -/
theorem mixedLP_integer {n : ℕ} {ι : Type*} [Fintype ι] {R : ℝ} (hR : 1 ≤ R)
    (w : ι → Fin n → ℤ) (rhs : ι → ℤ) (c : Fin n → ℝ)
    (hw : ∀ i j, |(w i j : ℝ)| ≤ R) (hb : ∀ i, 0 ≤ rhs i ∧ rhs i ≤ 1)
    (hc : ∀ i, (rhs i : ℝ) ≤ form (w i) c) :
    ∃ d : Fin n → ℤ, (∀ j, |(d j : ℝ)| ≤ Real.sqrt n * (R * Real.sqrt n)^(n-1)) ∧
      ∀ i, (rhs i : ℝ) ≤ form (w i) (fun j => (d j : ℝ)) := by
  classical
  let s : Fin n → ℤ := fun j => if c j < 0 then -1 else 1
  let v : Sum ι (Fin n) → Fin n → ℤ := Sum.elim w (fun j => Pi.single j (s j))
  let b : Sum ι (Fin n) → ℤ := Sum.elim rhs (fun _ => 0)
  let rows := fun i => form (v i)
  let P : Set (Fin n → ℝ) := {z | ∀ i, (b i : ℝ) ≤ rows i z}
  let f := form s
  have hsingle (z : Fin n → ℝ) (j : Fin n) : rows (.inr j) z = (s j : ℝ)*z j := by
    simp [rows,v,form_apply,Pi.single_apply]
  have hf (z : Fin n → ℝ) (hz : z ∈ P) : f z = ∑ j, |z j| := by
    change ∑ j, (s j : ℝ)*z j = ∑ j, |z j|
    apply Finset.sum_congr rfl
    intro j _
    have hh := hz (.inr j)
    rw [hsingle] at hh
    by_cases hj : c j < 0
    · have h : z j ≤ 0 := by simpa [s,b,hj] using hh
      simp [s,hj,abs_of_nonpos h]
    · have h : 0 ≤ z j := by simpa [s,b,hj] using hh
      simp [s,hj,abs_of_nonneg h]
  have hfeas : c ∈ P := by
    intro i
    cases i with
    | inl i => exact hc i
    | inr j => rw [hsingle]; by_cases hj : c j < 0 <;> simp [s,b,hj] <;> linarith
  have hclosed : IsClosed P := by
    simpa only [P, setOf_forall] using
      isClosed_iInter (fun i => isClosed_le continuous_const (rows i).continuous)
  have hcompact : IsCompact {z ∈ P | f z ≤ f c} := by
    let C := f c
    apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin n => -C) (fun _ => C))).of_isClosed_subset
      (hclosed.inter (isClosed_le f.continuous continuous_const))
    intro z hz
    have hsum : (∑ j, |z j|) ≤ C := by rw [← hf z hz.1]; exact hz.2
    have hj : ∀ j, |z j| ≤ C := fun j =>
      le_trans (Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (Finset.mem_univ j)) hsum
    exact ⟨fun j => (abs_le.mp (hj j)).1, fun j => (abs_le.mp (hj j)).2⟩
  obtain ⟨z, hz⟩ := extremePoint_exists_of_compact_sublevel P hclosed f c hfeas hcompact
  obtain ⟨a, ha, hli⟩ := independent_active_forms_exist rows (fun i => (b i : ℝ)) z hz
  let A : Matrix (Fin n) (Fin n) ℤ := fun i => v (a i)
  let B : Fin n → ℤ := fun i => b (a i)
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map (fun x => (x : ℝ))
  have hliR : LinearIndependent ℝ AR.row := by
    apply LinearIndependent.of_comp (dotProductEquiv ℝ (Fin n)).toLinearMap
    exact hli
  have hdetR : AR.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hliR)).ne_zero
  have hdet : A.det ≠ 0 := by
    intro he
    apply hdetR
    change (A.map (fun x => (x : ℝ))).det = 0
    rw [← Int.cast_det, he, Int.cast_zero]
  have hsolve : AR *ᵥ z = fun i => (B i : ℝ) := by ext i; exact ha i
  have hA : ∀ i j, |(A i j : ℝ)| ≤ R := by
    intro i j
    dsimp [A]
    cases a i with
    | inl k => exact hw k j
    | inr k =>
      by_cases hj : j = k <;> by_cases hc' : c k < 0 <;> simp [v,Pi.single_apply,hj,s,hc'] <;> linarith
  have hB : ∀ i, |(B i : ℝ)| ≤ 1 := by
    intro i
    dsimp [B,b]
    cases a i with
    | inl k =>
      have h : |rhs k| ≤ 1 := by rw [abs_of_nonneg (hb k).1]; exact (hb k).2
      exact_mod_cast h
    | inr k => norm_num
  let d := cramerRepresentative A B
  refine ⟨d, ?_, ?_⟩
  · intro j
    have hbound := int_cramer_hadamard_bound A B (le_trans zero_le_one hR) j hA hB
    have hsign : |(Int.sign A.det : ℝ)| = 1 := by rw [← Int.cast_abs, Int.abs_sign_of_ne_zero hdet, Int.cast_one]
    simpa only [d,cramerRepresentative,Int.cast_mul,abs_mul,hsign,one_mul] using hbound
  · have hvec : (fun j => (d j : ℝ)) = |(A.det : ℝ)| • z := funext (integerRepresentative_scales_solution A B z hsolve)
    have hone : (1:ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |A.det| from abs_pos.mpr hdet)
    intro i
    have hi : (rhs i : ℝ) ≤ form (w i) z := hz.1 (.inl i)
    have h0 : (0:ℝ) ≤ rhs i := by exact_mod_cast (hb i).1
    rw [hvec, map_smul, smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) (le_trans h0 hi)]

end Lemmata.MaximumRatioAugmentation
