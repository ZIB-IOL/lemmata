module

public import Lemmata.MaximumRatioAugmentation.Approx

@[expose] public section

/-! The transferable upper-bound ingredient. Phase-entry moves need not be a
connected walk. The premise below is the notes' two-phase decay, *not* exact
ratio optimality or a conclusion about replay at the same scales. -/
namespace Lemmata.MaximumRatioAugmentation.Approx
open Finset

def decayRow {n} (x y v w : Vertex n) : Fin n → ℤ :=
  (hamming v w : ℤ) • direction x y - (2*(hamming x y:ℤ)) • direction v w
lemma decay_form {n} (x y v w : Vertex n) (c : Fin n → ℝ) :
    form (decayRow x y v w) c = hamming v w*(value c y-value c x)-2*hamming x y*(value c w-value c v) := by
  rw [←form_direction,←form_direction]; simp [decayRow,form_apply,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

lemma direction_abs {n} (x y : Vertex n) (j : Fin n) : |(direction x y j:ℝ)|≤1 := by
  cases hx:x j <;> cases hy:y j <;> simp [direction,bit,hx,hy]

/-- The same mixed-LP lemma, with row bound 3D rather than n, preserves the
positive gains and strict two-phase ratio decay of the notes, even for first
moves of *disconnected* phases. No compressed rerun or old upper theorem. -/
theorem compress_phase_rows {n D R : ℕ} (hD:1≤D) (x y : ℕ → Vertex n) (c : Fin n → ℝ)
    (len : ∀ i<R, hamming (x i) (y i)≤D)
    (gain : ∀ i<R, value c (x i)<value c (y i))
    (decay : ∀ i, i+2<R → 0<form (decayRow (x i) (y i) (x (i+2)) (y (i+2))) c) :
    ∃ d : Fin n → ℤ, (∀ j, |(d j:ℝ)|≤Real.sqrt n*(3*D*Real.sqrt n)^(n-1)) ∧
      (∀ i<R, objective d (x i)<objective d (y i)) ∧
      ∀ i, i+2<R → 0<form (decayRow (x i) (y i) (x (i+2)) (y (i+2))) (fun j => (d j:ℝ)) := by
  classical
  let I := Fin R ⊕ Fin (R-2)
  let w : I → Fin n → ℤ := Sum.elim (fun i => direction (x i) (y i)) (fun i => decayRow (x i) (y i) (x (i.val+2)) (y (i.val+2)))
  have hp (i : I) : 0<form (w i) c := by
    cases i with
    | inl i => exact (form_direction ..) ▸ sub_pos.mpr (gain i i.isLt)
    | inr i => exact decay i (by have := i.isLt; omega)
  let scale := 1+∑ i : I, (form (w i) c)⁻¹
  have hw (i : I) (j : Fin n) : |(w i j : ℝ)| ≤ 3*D := by
    have hD' : (1:ℝ)≤D := by exact_mod_cast hD
    cases i with
    | inl i => exact (direction_abs (x i) (y i) j).trans (by linarith)
    | inr i =>
      let v := i.val+2
      have hv : v<R := by dsimp [v]; have := i.isLt; omega
      have hi : i.val<R := by omega
      have hi' : (hamming (x i) (y i):ℝ)≤D := by exact_mod_cast len i hi
      have hv' : (hamming (x v) (y v):ℝ)≤D := by exact_mod_cast len v hv
      change |(decayRow (x i) (y i) (x v) (y v) j:ℝ)|≤3*D
      unfold decayRow; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
      apply (abs_sub ..).trans; rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤hamming (x v) (y v) by positivity),abs_of_nonneg (show (0:ℝ)≤2*hamming (x i) (y i) by positivity)]
      nlinarith only [hi',hv',mul_le_mul_of_nonneg_left (direction_abs (x i) (y i) j) (show (0:ℝ)≤hamming (x v) (y v) by positivity),
        mul_le_mul_of_nonneg_left (direction_abs (x v) (y v) j) (show (0:ℝ)≤hamming (x i) (y i) by positivity)]
  have feas (i : I) : (1:ℝ) ≤ form (w i) (scale • c) := by
    rw [map_smul,smul_eq_mul]
    have hb := single_le_sum (f:=fun i : I => (form (w i) c)⁻¹) (s:=univ) (fun i _ => (inv_pos.mpr (hp i)).le) (mem_univ i)
    have hh : (form (w i) c)⁻¹≤scale := by dsimp [scale]; linarith
    calc 1 = (form (w i) c)⁻¹*form (w i) c := (inv_mul_cancel₀ (hp i).ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_right hh (hp i).le
  obtain ⟨d,hd,hr⟩ := mixedLP_integer (show (1:ℝ)≤3*D by exact_mod_cast (show 1≤3*D by omega)) w (fun _ => 1) (scale • c) hw (by simp) (by simpa using feas)
  refine ⟨d,hd,?_,?_⟩
  · intro i hi; have h := hr (Sum.inl ⟨i,hi⟩); simp [w,form_direction] at h; exact_mod_cast (show (objective d (x i):ℝ)<objective d (y i) by linarith)
  · intro i hi; have h := hr (Sum.inr ⟨i,by omega⟩); simpa only [w,Sum.elim_inr] using lt_of_lt_of_le (by norm_num : (0:ℝ)<(1:ℤ)) h

end Lemmata.MaximumRatioAugmentation.Approx
