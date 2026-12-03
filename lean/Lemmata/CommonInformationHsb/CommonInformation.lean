module

public import Lemmata.CommonInformationHsb.FactorSeed

@[expose] public section

/-!
# Common information

The common information of a matrix is that of the entry `extended-formulations-core`: the
infimum, over the nonnegative factorizations of the matrix, of the information of the seed. For
an entrywise nonnegative matrix of positive total mass it is the infimum of the costs of the
finite product seeds of the normalized matrix. A product seed and a nonnegative factorization
determine each other up to the scaling of the two factors, and by the formula of the core for the
information of a seed the cost of the one is the information of the other.
-/

namespace Lemmata.CommonInformationHsb

open scoped BigOperators
open Lemmata.ExtendedFormulations

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Costs of all finite conditional-independent extensions of the normalized matrix.
There is no bound on seed cardinality and no uniformity condition on the factors. -/
def admissibleCosts (M : I → J → ℝ) : Set ℝ :=
  {c | ∃ k, ∃ s : ProductSeed (normalize M) k, s.cost = c}

/-- Wyner common information of the finite matrix, in nats: the common information of the entry
`extended-formulations-core`. -/
noncomputable abbrev commonInformationNat (M : I → J → ℝ) : ℝ :=
  ExtendedFormulations.commonInfo (M : Matrix I J ℝ)

/-- Wyner common information, in bits. -/
noncomputable def commonInformation (M : I → J → ℝ) : ℝ :=
  commonInformationNat M / Real.log 2

theorem admissibleCosts_nonempty {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) : (admissibleCosts M).Nonempty := by
  let s := ProductSeed.points (isProbability_normalize hM hmass)
  exact ⟨s.cost, _, s, rfl⟩

theorem admissibleCosts_bddBelow (M : I → J → ℝ) : BddBelow (admissibleCosts M) := by
  refine ⟨0, ?_⟩
  rintro c ⟨k, s, rfl⟩
  exact s.cost_nonneg

/-! ### Seeds and factorizations -/

/-- The entropy mass of a nonnegative vector is its total mass times the entropy of the
normalized vector. -/
theorem sum_mul_entropy_normalizeVector {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) * entropy (normalizeVector p) = ExtendedFormulations.entropyMass p := by
  classical
  by_cases hs : ∑ i, p i = 0
  · have h0 : ∀ i, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hs i (Finset.mem_univ i)
    simp [ExtendedFormulations.entropyMass, h0]
  · have hpos : 0 < ∑ i, p i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hs)
    have e : normalizeVector p = fun i => p i / ∑ j, p j := by
      funext i
      simp [normalizeVector, hs]
    have h1 := ExtendedFormulations.entropy_div p hp hpos rfl
    rw [e]
    change (∑ i, p i) * ExtendedFormulations.entropy (fun i => p i / ∑ j, p j) = _
    rw [h1, ExtendedFormulations.entropyMass, Real.negMulLog]
    field_simp
    ring

/-- The entropy mass of a multiple of a probability vector. -/
theorem entropyMass_mul_probability {p : I → ℝ} (hp : IsProbability p) (c : ℝ) :
    ExtendedFormulations.entropyMass (fun i => c * p i) = c * entropy p := by
  have e : ∀ i, Real.negMulLog (c * p i) = p i * Real.negMulLog c + c * Real.negMulLog (p i) :=
    fun i => Real.negMulLog_mul _ _
  rw [entropy_def]
  unfold ExtendedFormulations.entropyMass
  rw [← Finset.mul_sum, hp.2, mul_one, Finset.sum_congr rfl fun i _ => e i,
    Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul, ← Finset.mul_sum]
  ring

/-- The cost of the seed of a factorization is the information of the seed in the sense of the
core. -/
theorem cost_factorSeed [Nonempty I] [Nonempty J] {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (hmass : 0 < matrixMass M) :
    (factorSeed F hmass).cost =
      ExtendedFormulations.seedInfo (ExtendedFormulations.trivialCondition (I := I) (J := J))
        (fun i l => F.left l i) fun l j => F.right l j := by
  have hW : (∑ a, ∑ b, M a b) ≠ 0 := hmass.ne'
  rw [ExtendedFormulations.seedInfo_formula (M : Matrix I J ℝ) _ _ F.isNonnegFactorization hmass]
  have e : ∑ z, (factorSeed F hmass).weight z *
      (entropy ((factorSeed F hmass).left z) + entropy ((factorSeed F hmass).right z)) =
      (∑ z, ((∑ b, F.right z b) * ExtendedFormulations.entropyMass (fun a => F.left z a) +
        (∑ a, F.left z a) * ExtendedFormulations.entropyMass fun b => F.right z b)) /
          ∑ a, ∑ b, M a b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sum_mul_entropy_normalizeVector (F.left_nonneg z),
      ← sum_mul_entropy_normalizeVector (F.right_nonneg z)]
    change (∑ i, F.left z i) * (∑ j, F.right z j) / (∑ a, ∑ b, M a b) *
      (entropy (normalizeVector (F.left z)) + entropy (normalizeVector (F.right z))) = _
    field_simp
  unfold ProductSeed.cost
  rw [e]
  rfl

/-- Every product seed of the normalized matrix of a matrix of positive mass costs at least the
common information. -/
theorem commonInformationNat_le_cost_of_pos {M : I → J → ℝ} (hmass : 0 < matrixMass M) {k : ℕ}
    (s : ProductSeed (normalize M) k) : commonInformationNat M ≤ s.cost := by
  have hW : (∑ a, ∑ b, M a b) ≠ 0 := hmass.ne'
  set T : Matrix I (Fin k) ℝ := fun a z => matrixMass M * s.weight z * s.left z a with hT
  set U : Matrix (Fin k) J ℝ := fun z b => s.right z b with hU
  have hf : ExtendedFormulations.IsNonnegFactorization (M : Matrix I J ℝ) T U := by
    refine ⟨fun a z => mul_nonneg (mul_nonneg hmass.le (s.weight_prob.1 z)) ((s.left_prob z).1 a),
      fun z b => (s.right_prob z).1 b, fun a b => ?_⟩
    have h1 := s.reconstruct a b
    have h2 : M a b = matrixMass M * normalize M a b := by
      unfold normalize
      field_simp
    rw [h2, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by simp only [hT, hU]; ring
  have h1 := ExtendedFormulations.commonInfoGiven_le
    (ω := ExtendedFormulations.trivialCondition (I := I) (J := J)) (fun _ _ _ => zero_le_one) hf
  rw [ExtendedFormulations.seedInfo_formula (M : Matrix I J ℝ) T U hf hmass] at h1
  have e1 : ∀ z, ∑ b, U z b = 1 := fun z => (s.right_prob z).2
  have e2 : ∀ z, ∑ a, T a z = matrixMass M * s.weight z := fun z => by
    simp only [hT]
    rw [← Finset.mul_sum, (s.left_prob z).2, mul_one]
  have e3 : ∀ z, ExtendedFormulations.entropyMass (fun a => T a z) =
      matrixMass M * s.weight z * entropy (s.left z) := fun z =>
    entropyMass_mul_probability (s.left_prob z) _
  have e4 : ∀ z, ExtendedFormulations.entropyMass (fun b => U z b) = entropy (s.right z) :=
      fun z => by
    have h := entropyMass_mul_probability (s.right_prob z) 1
    simpa using h
  have e5 : (∑ z, ((∑ b, U z b) * ExtendedFormulations.entropyMass (fun a => T a z) +
      (∑ a, T a z) * ExtendedFormulations.entropyMass fun b => U z b)) / ∑ a, ∑ b, M a b =
      ∑ z, s.weight z * (entropy (s.left z) + entropy (s.right z)) := by
    simp only [e1, e2, e3, e4]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ / matrixMass M = _
    field_simp
  rw [e5] at h1
  exact h1

/-- Every actual finite seed is an upper bound on the common information. -/
theorem commonInformationNat_le_cost {M : I → J → ℝ} {k : ℕ}
    (s : ProductSeed (normalize M) k) : commonInformationNat M ≤ s.cost := by
  rcases lt_trichotomy (matrixMass M) 0 with hneg | h0 | hpos
  · -- an entry is negative, so there is no factorization and the common information is zero
    have hne : ∃ i j, M i j < 0 := by
      by_contra hcon
      push Not at hcon
      have := matrixMass_nonneg hcon
      linarith
    obtain ⟨i, j, hij⟩ := hne
    have hempty : {v | ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
        ExtendedFormulations.IsNonnegFactorization (M : Matrix I J ℝ) T U ∧
          ExtendedFormulations.seedInfo
            (ExtendedFormulations.trivialCondition (I := I) (J := J)) T U = v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, T, U, hf, -⟩
      have := (NonnegativeFactorization.ofCore hf).nonneg i j
      linarith
    have hzero : commonInformationNat M = 0 := by
      unfold commonInformationNat ExtendedFormulations.commonInfo
        ExtendedFormulations.commonInfoGiven
      rw [hempty, Real.sInf_empty]
    rw [hzero]
    exact s.cost_nonneg
  · -- the normalized matrix of a matrix of mass zero is zero and has no seed
    exfalso
    have h1 : ∀ i j, normalize M i j = 0 := fun i j => by simp [normalize, h0]
    have h2 : ∑ i, ∑ j, ∑ z, s.weight z * s.left z i * s.right z j = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [← s.reconstruct i j, h1]
    have h3 : ∑ i, ∑ j, ∑ z, s.weight z * s.left z i * s.right z j = 1 := by
      have e : ∀ z, ∑ i, ∑ j, s.weight z * s.left z i * s.right z j = s.weight z := fun z => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [(s.right_prob z).2]
        simp [(s.left_prob z).2]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun z _ => e z, s.weight_prob.2]
    linarith
  · exact commonInformationNat_le_cost_of_pos hpos s

/-- A bound valid for every finite seed is a bound on genuine common information. -/
theorem le_commonInformationNat {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) {a : ℝ}
    (h : ∀ k (s : ProductSeed (normalize M) k), a ≤ s.cost) :
    a ≤ commonInformationNat M := by
  refine ExtendedFormulations.le_commonInfoGiven hM fun k T U hf => ?_
  have hne : Nonempty (I × J) := (isProbability_normalize hM hmass).nonempty
  have : Nonempty I := ⟨(Classical.choice hne).1⟩
  have : Nonempty J := ⟨(Classical.choice hne).2⟩
  have h1 := h k (factorSeed (NonnegativeFactorization.ofCore hf) hmass)
  rw [cost_factorSeed] at h1
  exact h1

/-- **Common information through product seeds.** For an entrywise nonnegative matrix of positive
total mass, the common information is the infimum of the costs of the finite product seeds of
the normalized matrix. -/
theorem commonInformationNat_eq_sInf {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) : commonInformationNat M = sInf (admissibleCosts M) :=
  le_antisymm
    (le_csInf (admissibleCosts_nonempty hM hmass) fun c hc => by
      obtain ⟨k, s, rfl⟩ := hc
      exact commonInformationNat_le_cost s)
    (le_commonInformationNat hM hmass fun k s =>
      csInf_le (admissibleCosts_bddBelow M) ⟨k, s, rfl⟩)

theorem commonInformationNat_nonneg {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) : 0 ≤ commonInformationNat M :=
  le_commonInformationNat hM hmass (fun _ s => s.cost_nonneg)

theorem commonInformation_nonneg {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) : 0 ≤ commonInformation M :=
  div_nonneg (commonInformationNat_nonneg hM hmass) (Real.log_nonneg (by norm_num))

theorem commonInformationNat_le_entropy {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) :
    commonInformationNat M ≤ entropy (Function.uncurry (normalize M)) := by
  simpa only [ProductSeed.cost_points] using
    commonInformationNat_le_cost (ProductSeed.points (isProbability_normalize hM hmass))

end Lemmata.CommonInformationHsb
