module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! Lean 4.35 port of reusable lemmas from `geoscaling-sidecar/lean/GeometricScaling/` (HadamardCompression.lean and Compression.lean).
No previous MRA dimension theorem is imported. -/
namespace Lemmata.MaximumRatioAugmentation
open Matrix Set
open scoped BigOperators

/-- The geometric mean of nonnegative reals is at most the arithmetic mean. -/
theorem prod_le_div_pow_sum {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / m) ^ m := by
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ 1 := by simp
  have hw' : (0 : ℝ) < ∑ i ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) := by
    simp [hm]
  have hz' : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ z i := fun i _ => hz i
  have hmain := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) z hw hw' hz'
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul,
    Finset.card_univ, Fintype.card_fin] at hmain
  have hA : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hmain m
  rw [← Real.rpow_natCast] at hpow
  rw [← Real.rpow_mul hA] at hpow
  have he : (m : ℝ)⁻¹ * (m : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  rw [he, Real.rpow_one] at hpow
  exact hpow

/-- Hadamard's determinant inequality for positive-semidefinite matrices with
positive diagonal. The proof conjugates by the inverse square-root diagonal,
which makes every diagonal entry one, and then applies AM-GM to the
eigenvalues. -/
theorem det_le_prod_diag_of_posSemidef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i, 0 < G i i) :
    G.det ≤ ∏ i, G i i := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    simp
  let Dinv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i => (Real.sqrt (G i i))⁻¹)
  have hDinvH : Dinvᴴ = Dinv := by
    ext i j
    simp only [Dinv, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  let G' : Matrix (Fin m) (Fin m) ℝ := Dinv * G * Dinv
  have hG' : G'.PosSemidef := by
    have hps := hG.conjTranspose_mul_mul_same Dinv
    rw [hDinvH] at hps
    simpa [G'] using hps
  have hdiag' : ∀ i, G' i i = 1 := by
    intro i
    have hsq : (Real.sqrt (G i i)) ^ 2 = G i i := Real.sq_sqrt (le_of_lt (hdiag i))
    have hne : Real.sqrt (G i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hdiag i))
    simp only [G', Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [show (√(G i i))⁻¹ * G i i * (√(G i i))⁻¹ = G i i / (√(G i i))^2 by
      field_simp]
    rw [hsq, div_self (ne_of_gt (hdiag i))]
  have htrace : G'.trace = (m : ℝ) := by
    simp [Matrix.trace, hdiag']
  have hprod : (∏ i, Real.sqrt (G i i)) * (∏ i, Real.sqrt (G i i)) = ∏ i, G i i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa [pow_two] using Real.sq_sqrt (le_of_lt (hdiag i))
  have hdet : G'.det = G.det / ∏ i, G i i := by
    simp only [G', Dinv, det_mul, det_diagonal]
    calc (∏ i, (Real.sqrt (G i i))⁻¹) * G.det * (∏ i, (Real.sqrt (G i i))⁻¹)
        = G.det * ((∏ i, Real.sqrt (G i i))⁻¹ * (∏ i, Real.sqrt (G i i))⁻¹) := by
          rw [Finset.prod_inv_distrib]; ring
      _ = G.det * ((∏ i, Real.sqrt (G i i)) * (∏ i, Real.sqrt (G i i)))⁻¹ := by
          rw [mul_inv]
      _ = G.det * (∏ i, G i i)⁻¹ := by rw [hprod]
      _ = G.det / ∏ i, G i i := by rw [div_eq_mul_inv]
  have hprod_eig : G'.det = ∏ i, (hG'.1.eigenvalues i : ℝ) := hG'.1.det_eq_prod_eigenvalues
  have hsum_eig : G'.trace = ∑ i, (hG'.1.eigenvalues i : ℝ) := hG'.1.trace_eq_sum_eigenvalues
  have heig_nonneg : ∀ i, 0 ≤ (hG'.1.eigenvalues i : ℝ) := fun i => hG'.eigenvalues_nonneg i
  have hdet_le_one : G'.det ≤ 1 := by
    rw [hprod_eig]
    calc ∏ i, (hG'.1.eigenvalues i : ℝ) ≤
        ((∑ i, (hG'.1.eigenvalues i : ℝ)) / m) ^ m :=
          prod_le_div_pow_sum hm _ heig_nonneg
      _ = 1 := by rw [← hsum_eig, htrace, div_self (by positivity : (m : ℝ) ≠ 0), one_pow]
  have hprodpos : 0 < ∏ i, G i i := Finset.prod_pos (fun i _ => hdiag i)
  rw [hdet] at hdet_le_one
  exact (div_le_one hprodpos).mp hdet_le_one

/-- Hadamard's inequality: the squared determinant of a real matrix is at most
the product of the squared Euclidean column norms. -/
theorem det_sq_le_prod_col_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ j, ∑ i, (A i j) ^ 2 := by
  classical
  have hdiagG : ∀ i, (Aᴴ * A) i i = ∑ j, (A j i) ^ 2 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl (fun j _ => by rw [pow_two])
  by_cases hall : ∀ i, 0 < (Aᴴ * A) i i
  · have hG : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
    have h := det_le_prod_diag_of_posSemidef hG hall
    have hdet : (Aᴴ * A).det = A.det ^ 2 := by
      rw [det_mul, det_conjTranspose, star_trivial, pow_two]
    rw [hdet] at h
    simpa only [hdiagG] using h
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hsum0 : (∑ j, (A j i) ^ 2) = 0 := by
      rw [← hdiagG i]
      exact le_antisymm hi (by rw [hdiagG]; positivity)
    have hcol : ∀ j, A j i = 0 := by
      intro j
      have hterm : (A j i) ^ 2 = 0 := by
        have := Finset.single_le_sum (f := fun j => (A j i) ^ 2)
          (fun j _ => sq_nonneg (A j i)) (Finset.mem_univ j)
        rw [hsum0] at this
        exact le_antisymm this (sq_nonneg _)
      exact eq_zero_of_pow_eq_zero hterm
    have hdet0 : A.det = 0 := det_eq_zero_of_column_eq_zero i hcol
    rw [hdet0]
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))

/-- Hadamard's inequality in Euclidean-norm form. -/
theorem abs_det_le_prod_col_norm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ≤ ∏ j, Real.sqrt (∑ i, (A i j) ^ 2) := by
  have h := Real.sqrt_le_sqrt (det_sq_le_prod_col_sq A)
  rw [Real.sqrt_sq_eq_abs] at h
  rw [Real.sqrt_prod] at h
  · exact h
  · intro j _
    positivity

/-- Euclidean norm bound from a uniform entry bound. -/
theorem sqrt_sum_sq_le {m : ℕ} (v : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) :
    Real.sqrt (∑ i, (v i) ^ 2) ≤ Real.sqrt m * c := by
  have h1 : ∑ i, (v i) ^ 2 ≤ m * c ^ 2 := by
    calc ∑ i, (v i) ^ 2 ≤ ∑ _i : Fin m, c ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have := pow_le_pow_left₀ (abs_nonneg (v i)) (hv i) 2
          simpa [sq_abs] using this
      _ = m * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ i, (v i) ^ 2) ≤ Real.sqrt ((m : ℝ) * c ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt m * c := by rw [Real.sqrt_mul (by positivity) (c ^ 2), Real.sqrt_sq hc]

/-- Sharp Hadamard bound for a matrix whose `j0`-th column has entries bounded
by `1` and whose other columns have entries bounded by `R`. -/
theorem abs_det_le_sqrt_mul_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {R : ℝ}
    (hR : 0 ≤ R) (j0 : Fin m)
    (hcol : ∀ i, |A i j0| ≤ 1) (hother : ∀ i j, j ≠ j0 → |A i j| ≤ R) :
    |A.det| ≤ Real.sqrt m * (R * Real.sqrt m) ^ (m - 1) := by
  classical
  have h1 := abs_det_le_prod_col_norm A
  have hnorm : ∀ j, Real.sqrt (∑ i, (A i j) ^ 2) ≤
      (if j = j0 then 1 else R) * Real.sqrt m := by
    intro j
    by_cases hj : j = j0
    · subst hj
      have := sqrt_sum_sq_le (fun i => A i j) (by norm_num : (0:ℝ) ≤ 1) hcol
      simpa [mul_comm] using this
    · have := sqrt_sum_sq_le (fun i => A i j) hR (fun i => hother i j hj)
      simpa [hj, mul_comm] using this
  have hprod : ∏ j, Real.sqrt (∑ i, (A i j) ^ 2) ≤
      ∏ j, ((if j = j0 then 1 else R) * Real.sqrt m) :=
    Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hnorm j)
  refine le_trans h1 (le_trans hprod ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcprod : ∏ j, (if j = j0 then (1:ℝ) else R) = R ^ (m - 1) := by
    rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ j0)
      (fun j => if j = j0 then (1:ℝ) else R)]
    have hconst : ∀ j ∈ (Finset.univ : Finset (Fin m)) \ {j0},
        (if j = j0 then (1:ℝ) else R) = R := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
      simp [hj.2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hcprod]
  rw [mul_pow]
  have hm1 : 1 ≤ m := by have := j0.isLt; omega
  have hpow : (Real.sqrt m) ^ m = Real.sqrt m * (Real.sqrt m) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  rw [hpow]
  linarith

/-- Hadamard bound for one Cramer determinant of an integer matrix: the
replacement column has entries bounded by one, the others by `R`. -/
theorem int_cramer_hadamard_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Fin m → ℤ) {R : ℝ} (hR : 0 ≤ R) (j : Fin m)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ R) (hB : ∀ i, |(B i : ℝ)| ≤ 1) :
    |(A.cramer B j : ℝ)| ≤ Real.sqrt m * (R * Real.sqrt m) ^ (m - 1) := by
  have hdet : (A.cramer B j : ℝ) =
      ((A.updateCol j B).map (fun a : ℤ => (a : ℝ))).det := by
    rw [Matrix.cramer_apply, Int.cast_det]
  rw [hdet]
  apply abs_det_le_sqrt_mul_pow _ hR j
  · intro i
    simpa [Matrix.map_apply, Matrix.updateCol_apply] using hB i
  · intro i k hk
    simpa only [Matrix.map_apply, Matrix.updateCol_apply, if_neg hk] using hA i k


 theorem cast_cramer {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (b : Fin m → ℤ) (i : Fin m) :
    (A.cramer b i : ℝ) =
      (A.map (fun z => (z : ℝ))).cramer (fun j => (b j : ℝ)) i := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, Int.cast_det]
  congr 1
  ext j k
  simp [Matrix.map_apply, Matrix.updateCol_apply]

 theorem cramer_of_solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (b : Fin m → ℤ) (z : Fin m → ℝ)
    (hsolve : (A.map (fun a => (a : ℝ))) *ᵥ z = fun i => (b i : ℝ)) :
    ∀ i, (A.cramer b i : ℝ) = (A.det : ℝ) * z i := by
  let AR : Matrix (Fin m) (Fin m) ℝ := A.map (fun a => (a : ℝ))
  have hcr : AR.cramer (fun i => (b i : ℝ)) = AR.det • z := by
    rw [← hsolve, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro i
  rw [cast_cramer]
  have hi := congrFun hcr i
  simpa [AR, ← Int.cast_det] using hi

 def cramerRepresentative {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (b : Fin m → ℤ) : Fin m → ℤ := fun i => Int.sign A.det * A.cramer b i

 theorem integerRepresentative_scales_solution {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ) (z : Fin m → ℝ)
    (hsolve : (A.map (fun a => (a : ℝ))) *ᵥ z = fun i => (b i : ℝ)) :
    ∀ i, (cramerRepresentative A b i : ℝ) = |(A.det : ℝ)| * z i := by
  intro i
  have hi := cramer_of_solution A b z hsolve i
  have hs : (Int.sign A.det : ℝ) * (A.det : ℝ) = |(A.det : ℝ)| := by
    exact_mod_cast Int.sign_mul_self_eq_abs A.det
  simp only [cramerRepresentative, Int.cast_mul]
  rw [hi, ← mul_assoc, hs]

end Lemmata.MaximumRatioAugmentation
