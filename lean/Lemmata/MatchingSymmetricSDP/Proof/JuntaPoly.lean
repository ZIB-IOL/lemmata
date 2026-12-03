module

public import Lemmata.MatchingSymmetricSDP.Proof.DerivationTheorem
public import Lemmata.MatchingSymmetricSDP.Proof.SumOfSquares

@[expose] public section

/-!
# Juntas are polynomials of low degree

A function on the perfect matchings that depends only on the edges inside a set `W` is the
restriction of a polynomial of degree at most `|W|`: the product over the vertices `w` of `W` of
`x_{w, μ w}`, if the partner of `w` lies in `W`, and of `∑_{v ∉ W} x_{wv}` otherwise, is the
indicator of the perfect matchings with the same edges inside `W` as `μ`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem eval_edgeVar_perfect {μ : V → V} (h : IsPerfectMatching μ) (u v : V) :
    eval (edgeIndicator μ) (edgeVar u v) = if μ u = v then 1 else 0 :=
  eval_edgeVar_of_mem (isPerfectMatchingOn_univ h) (Finset.mem_univ u) v

omit [Fintype V] [DecidableEq V] in
theorem AgreeOn.symm {W : Finset V} {μ ν : V → V} (h : AgreeOn W μ ν) : AgreeOn W ν μ :=
  fun v hv hor => (h v hv hor.symm).symm

omit [Fintype V] [DecidableEq V] in
theorem AgreeOn.trans {W : Finset V} {μ ν ρ : V → V} (h₁ : AgreeOn W μ ν) (h₂ : AgreeOn W ν ρ) :
    AgreeOn W μ ρ := by
  intro v hv hor
  rcases hor with h | h
  · have e := h₁ v hv (Or.inl h)
    rw [e]
    exact h₂ v hv (Or.inl (e ▸ h))
  · have e := h₂ v hv (Or.inr h)
    rw [← e]
    exact h₁ v hv (Or.inr (e ▸ h))

omit [Fintype V] in
instance decidableAgreeOn (W : Finset V) (μ ν : V → V) : Decidable (AgreeOn W μ ν) := by
  unfold AgreeOn
  infer_instance

/-- The indicator polynomial of the perfect matchings with the same edges inside `W` as `μ`. -/
noncomputable def patternPoly (W : Finset V) (μ : V → V) : MvPolynomial (Edge V) ℝ :=
  ∏ w ∈ W, if μ w ∈ W then edgeVar w (μ w) else ∑ v ∈ Wᶜ, edgeVar w v

theorem totalDegree_patternPoly_le (W : Finset V) (μ : V → V) :
    (patternPoly W μ).totalDegree ≤ W.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ w ∈ W, (if μ w ∈ W then edgeVar w (μ w) else ∑ v ∈ Wᶜ, edgeVar w v).totalDegree
      ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum fun w _ => by
        split_ifs
        · exact totalDegree_edgeVar_le _ _
        · exact totalDegree_finsetSum_le fun v _ => totalDegree_edgeVar_le _ _
    _ = W.card := by simp

theorem eval_patternPoly (W : Finset V) (μ : V → V) {ν : V → V} (hν : IsPerfectMatching ν) :
    eval (edgeIndicator ν) (patternPoly W μ) = if AgreeOn W μ ν then 1 else 0 := by
  rw [patternPoly, map_prod]
  have hfac : ∀ w ∈ W, eval (edgeIndicator ν)
      (if μ w ∈ W then edgeVar w (μ w) else ∑ v ∈ Wᶜ, edgeVar w v) =
        if (μ w ∈ W → ν w = μ w) ∧ (μ w ∉ W → ν w ∉ W) then 1 else 0 := by
    intro w _
    by_cases h : μ w ∈ W
    · rw [ite_eq_left h, eval_edgeVar_perfect hν]
      simp [h]
    · rw [ite_eq_right h, map_sum, Finset.sum_congr rfl fun v _ => eval_edgeVar_perfect hν w v,
        Finset.sum_ite_eq]
      simp [h]
  rw [Finset.prod_congr rfl hfac]
  by_cases hA : AgreeOn W μ ν
  · rw [ite_eq_left hA]
    refine Finset.prod_eq_one fun w hw => ?_
    rw [ite_eq_left]
    exact ⟨fun h => (hA w hw (Or.inl h)).symm, fun h h' => h (by
      rw [hA w hw (Or.inr h')]
      exact h')⟩
  · rw [ite_eq_right hA]
    unfold AgreeOn at hA
    push Not at hA
    obtain ⟨w, hw, hor, hne⟩ := hA
    refine Finset.prod_eq_zero hw ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    rcases hor with h | h
    · exact hne (h1 h).symm
    · by_cases h' : μ w ∈ W
      · exact hne (h1 h').symm
      · exact h2 h' h

/-- **A junta is a polynomial of low degree.** -/
theorem exists_poly_of_isJunta {k : ℕ} {h : {μ : V → V // IsPerfectMatching μ} → ℝ}
    (hh : IsJunta k h) :
    ∃ H : MvPolynomial (Edge V) ℝ, H.totalDegree ≤ k - 1 ∧
      ∀ M : {μ : V → V // IsPerfectMatching μ}, eval (edgeIndicator M.1) H = h M := by
  obtain ⟨W, hW, hdep⟩ := hh
  let cls : {μ : V → V // IsPerfectMatching μ} → Finset {μ : V → V // IsPerfectMatching μ} :=
    fun M => Finset.univ.filter fun M' => AgreeOn W M.1 M'.1
  have hmem : ∀ M M', M' ∈ cls M ↔ AgreeOn W M.1 M'.1 := fun M M' => by
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcls : ∀ M M', AgreeOn W M.1 M'.1 → cls M = cls M' := by
    intro M M' hMM'
    ext M''
    rw [hmem, hmem]
    exact ⟨fun h1 => hMM'.symm.trans h1, fun h1 => hMM'.trans h1⟩
  have hpos : ∀ M, (0 : ℝ) < (cls M).card := fun M => by
    have : M ∈ cls M := (hmem M M).mpr fun _ _ _ => rfl
    exact_mod_cast Finset.card_pos.mpr ⟨M, this⟩
  refine ⟨∑ M : {μ : V → V // IsPerfectMatching μ}, C (h M / (cls M).card) * patternPoly W M.1,
    ?_, fun M₀ => ?_⟩
  · refine totalDegree_finsetSum_le fun M _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_patternPoly_le W M.1).trans (by omega)
  · rw [map_sum]
    have hterm : ∀ M : {μ : V → V // IsPerfectMatching μ},
        eval (edgeIndicator M₀.1) (C (h M / (cls M).card) * patternPoly W M.1) =
          if M ∈ cls M₀ then h M₀ / (cls M₀).card else 0 := by
      intro M
      rw [map_mul, eval_C, eval_patternPoly W M.1 M₀.2]
      by_cases hA : AgreeOn W M.1 M₀.1
      · rw [ite_eq_left hA, ite_eq_left ((hmem M₀ M).mpr hA.symm), mul_one, hdep M M₀ hA,
          hcls M M₀ hA]
      · have hA' : M ∉ cls M₀ := fun h' => hA ((hmem M₀ M).mp h').symm
        rw [ite_eq_right hA, ite_eq_right hA', mul_zero]
    rw [Finset.sum_congr rfl fun M _ => hterm M, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have := (hpos M₀).ne'
    field_simp

/-- A linear combination of juntas of size less than `k` is a polynomial of degree at most
`k - 1`. -/
theorem exists_poly_of_mem_span {k : ℕ} {q : {μ : V → V // IsPerfectMatching μ} → ℝ}
    (hq : q ∈ Submodule.span ℝ {h : {μ : V → V // IsPerfectMatching μ} → ℝ | IsJunta k h}) :
    ∃ Q : MvPolynomial (Edge V) ℝ, Q.totalDegree ≤ k - 1 ∧
      ∀ M : {μ : V → V // IsPerfectMatching μ}, eval (edgeIndicator M.1) Q = q M := by
  induction hq using Submodule.span_induction with
  | mem h hh => exact exists_poly_of_isJunta hh
  | zero =>
    refine ⟨0, ?_, fun M => ?_⟩
    · rw [totalDegree_zero]
      exact Nat.zero_le _
    · rw [map_zero]
      rfl
  | add f g _ _ hf hg =>
    obtain ⟨Q₁, h₁, e₁⟩ := hf
    obtain ⟨Q₂, h₂, e₂⟩ := hg
    refine ⟨Q₁ + Q₂, (totalDegree_add _ _).trans (max_le h₁ h₂), fun M => ?_⟩
    rw [map_add, e₁, e₂]
    rfl
  | smul a f _ hf =>
    obtain ⟨Q, h₁, e₁⟩ := hf
    refine ⟨C a * Q, ?_, fun M => ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h₁
    · rw [map_mul, eval_C, e₁]
      rfl

/-- The polynomial that counts the edges of a matching inside `U`. -/
noncomputable def insidePoly (U : Finset V) : MvPolynomial (Edge V) ℝ :=
  C (1 / 2 : ℝ) * ∑ v ∈ U, ∑ u ∈ U, edgeVar v u

omit [Fintype V] in
theorem totalDegree_insidePoly_le (U : Finset V) : (insidePoly U).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun v _ => totalDegree_finsetSum_le fun u _ =>
    totalDegree_edgeVar_le _ _

theorem eval_insidePoly {μ : V → V} (hμ : IsPerfectMatching μ) (U : Finset V) :
    eval (edgeIndicator μ) (insidePoly U) = insideEdges μ U := by
  rw [insidePoly, map_mul, eval_C, map_sum]
  have h1 : ∀ v ∈ U, eval (edgeIndicator μ) (∑ u ∈ U, edgeVar v u) =
      if μ v ∈ U then 1 else 0 := by
    intro v _
    rw [map_sum, Finset.sum_congr rfl fun u _ => eval_edgeVar_perfect hμ v u, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, insideEdges]
  ring

end Lemmata.MatchingSymmetricSDP
