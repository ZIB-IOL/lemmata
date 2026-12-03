module

public import Lemmata.MatchingSymmetricSDP.Proof.EvenTours
public import Lemmata.MatchingSymmetricSDP.Proof.TourJunta
public import Lemmata.MatchingSymmetricSDP.Proof.TourDerivationTheorem

@[expose] public section

/-!
# Sum of squares relaxations are optimal among symmetric SDPs for the traveling salesperson problem

A small symmetric SDP formulation for the instances on the doubled vertex set gives, for every
metric instance, a sum of squares certificate over the tours for the difference of the value and
the optimum divided by the factor: the functions of the certificate are juntas, and along the
doubled tours they depend only on the positions of few vertices, so they are polynomials of low
degree. By the theorem on low-degree derivations the certificate is a polynomial identity with a
derivation of low degree from the tour constraints (Theorem 4.1 of the paper).
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-! ### The polynomial of the value of a tour -/

omit [DecidableEq V] in
theorem eval_tourPoly (d : V → V → ℝ) (σ : V ≃ Fin n) :
    eval (tourPoint σ) (tourPoly n d) = tourValue d σ := by
  unfold tourPoly tourValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single (σ.symm i)]
  · rw [map_sum, Finset.sum_eq_single (σ.symm (nextPos i))]
    · rw [map_mul, map_mul, eval_C, eval_var, eval_var, ite_eq_left (σ.apply_symm_apply i),
        ite_eq_left (σ.apply_symm_apply _), mul_one, mul_one]
    · intro v _ hv
      have hne : σ v ≠ nextPos i := fun e => hv (by rw [← e, σ.symm_apply_apply])
      rw [map_mul, map_mul, eval_var, eval_var, ite_eq_right hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    have hne : σ u ≠ i := fun e => hu (by rw [← e, σ.symm_apply_apply])
    rw [map_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [map_mul, map_mul, eval_var, ite_eq_right hne, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq V] in
theorem totalDegree_tourPoly_le (d : V → V → ℝ) : (tourPoly n d).totalDegree ≤ 2 := by
  refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun u _ =>
    totalDegree_finsetSum_le fun v _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, totalDegree_X]

omit [DecidableEq V] in
/-- A lower bound proved by a sum of squares relaxation is a lower bound on the values of all
tours. -/
theorem le_tourValue_of_isLasserreBound {D : ℕ} {d : V → V → ℝ} {c : ℝ}
    (h : IsLasserreBound n D d c) (σ : V ≃ Fin n) : c ≤ tourValue d σ := by
  obtain ⟨N, G, -, hG⟩ := h
  have hσ : Set.BijOn σ (Finset.univ : Finset V) (Finset.univ : Finset (Fin n)) := by
    rw [Finset.coe_univ, Finset.coe_univ]
    exact Set.bijOn_univ.mpr σ.bijective
  have h0 := eval_of_mem hσ hG
  rw [map_sub, map_sub, eval_tourPoly, eval_C, map_sum] at h0
  have hsq : 0 ≤ ∑ i, eval (tourPoint σ) (G i ^ 2) := Finset.sum_nonneg fun i _ => by
    rw [map_pow]
    exact sq_nonneg _
  linarith

/-! ### Functions of the positions of few vertices are polynomials of low degree -/

/-- The indicator polynomial of the tours with the same positions of the vertices in `W` as
`σ₀`. -/
noncomputable def patt (W : Finset V) (σ₀ : V ≃ Fin n) : MvPolynomial (V × Fin n) ℝ :=
  ∏ w ∈ W, X (w, σ₀ w)

omit [Fintype V] [DecidableEq V] in
theorem totalDegree_patt_le (W : Finset V) (σ₀ : V ≃ Fin n) :
    (patt W σ₀).totalDegree ≤ W.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.sum_congr rfl fun w _ => totalDegree_X _, Finset.sum_const, smul_eq_mul, mul_one]

theorem eval_patt (W : Finset V) (σ₀ σ : V ≃ Fin n) :
    eval (tourPoint σ) (patt W σ₀) = if ∀ w ∈ W, σ₀ w = σ w then 1 else 0 := by
  rw [patt, map_prod]
  by_cases h : ∀ w ∈ W, σ₀ w = σ w
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun w hw => by rw [eval_var, ite_eq_left (h w hw).symm]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨w, hw, hne⟩ := h
    exact Finset.prod_eq_zero hw (by rw [eval_var, ite_eq_right (Ne.symm hne)])

/-- A function on the tours that depends only on the positions of the vertices in `W` is the
restriction of a polynomial of degree at most `|W|`. -/
theorem exists_poly_of_positions (W : Finset V) (g : (V ≃ Fin n) → ℝ)
    (hg : ∀ σ₁ σ₂ : V ≃ Fin n, (∀ w ∈ W, σ₁ w = σ₂ w) → g σ₁ = g σ₂) :
    ∃ Q : MvPolynomial (V × Fin n) ℝ, Q.totalDegree ≤ W.card ∧
      ∀ σ : V ≃ Fin n, eval (tourPoint σ) Q = g σ := by
  let cls : (V ≃ Fin n) → Finset (V ≃ Fin n) :=
    fun σ => Finset.univ.filter fun σ' => ∀ w ∈ W, σ w = σ' w
  have hmem : ∀ σ σ', σ' ∈ cls σ ↔ ∀ w ∈ W, σ w = σ' w := fun σ σ' => by
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcls : ∀ σ σ', (∀ w ∈ W, σ w = σ' w) → cls σ = cls σ' := by
    intro σ σ' h
    ext τ
    rw [hmem, hmem]
    exact ⟨fun h1 w hw => (h w hw).symm.trans (h1 w hw), fun h1 w hw => (h w hw).trans (h1 w hw)⟩
  have hpos : ∀ σ, (0 : ℝ) < (cls σ).card := fun σ => by
    have : σ ∈ cls σ := (hmem σ σ).mpr fun _ _ => rfl
    exact_mod_cast Finset.card_pos.mpr ⟨σ, this⟩
  refine ⟨∑ σ₀ : V ≃ Fin n, C (g σ₀ / (cls σ₀).card) * patt W σ₀, ?_, fun σ => ?_⟩
  · refine totalDegree_finsetSum_le fun σ₀ _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_patt_le W σ₀
  · rw [map_sum]
    have hterm : ∀ σ₀ : V ≃ Fin n,
        eval (tourPoint σ) (C (g σ₀ / (cls σ₀).card) * patt W σ₀) =
          if σ₀ ∈ cls σ then g σ / (cls σ).card else 0 := by
      intro σ₀
      rw [map_mul, eval_C, eval_patt]
      by_cases hA : ∀ w ∈ W, σ₀ w = σ w
      · rw [ite_eq_left hA, ite_eq_left ((hmem σ σ₀).mpr fun w hw => (hA w hw).symm), mul_one,
          hg σ₀ σ hA, hcls σ₀ σ hA]
      · have hA' : σ₀ ∉ cls σ := fun h' => hA fun w hw => ((hmem σ σ₀).mp h' w hw).symm
        rw [ite_eq_right hA, ite_eq_right hA', mul_zero]
    rw [Finset.sum_congr rfl fun σ₀ _ => hterm σ₀, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have := (hpos σ).ne'
    field_simp

/-- A junta on the tours of the doubled vertex set is, along the doubled tours, a polynomial of
low degree. -/
theorem exists_poly_of_isTourJunta {k : ℕ} {h : (V × Fin 2 ≃ Fin (n * 2)) → ℝ}
    (hh : IsTourJunta k h) :
    ∃ Q : MvPolynomial (V × Fin n) ℝ, Q.totalDegree ≤ k - 1 ∧
      ∀ σ : V ≃ Fin n, eval (tourPoint σ) Q = h (doubleTour σ) := by
  obtain ⟨W', hW', hdep⟩ := hh
  obtain ⟨Q, hQd, hQ⟩ := exists_poly_of_positions (W'.image Prod.fst)
    (fun σ => h (doubleTour σ)) fun σ₁ σ₂ hag => hdep _ _ (fun x hx => by
      obtain ⟨v, b⟩ := x
      rw [doubleTour_apply, doubleTour_apply, hag v (Finset.mem_image_of_mem Prod.fst hx)])
      (sign_doubleTour σ₁ σ₂)
  refine ⟨Q, hQd.trans ?_, hQ⟩
  have := Finset.card_image_le (s := W') (f := Prod.fst)
  omega

/-- A linear combination of juntas of size less than `k` is, along the doubled tours, a
polynomial of degree at most `k - 1`. -/
theorem exists_poly_of_mem_span {k : ℕ} {q : (V × Fin 2 ≃ Fin (n * 2)) → ℝ}
    (hq : q ∈ Submodule.span ℝ {h : (V × Fin 2 ≃ Fin (n * 2)) → ℝ | IsTourJunta k h}) :
    ∃ Q : MvPolynomial (V × Fin n) ℝ, Q.totalDegree ≤ k - 1 ∧
      ∀ σ : V ≃ Fin n, eval (tourPoint σ) Q = q (doubleTour σ) := by
  induction hq using Submodule.span_induction with
  | mem h hh => exact exists_poly_of_isTourJunta hh
  | zero =>
    refine ⟨0, ?_, fun σ => ?_⟩
    · rw [totalDegree_zero]
      exact Nat.zero_le _
    · rw [map_zero]
      rfl
  | add f g _ _ hf hg =>
    obtain ⟨Q₁, h₁, e₁⟩ := hf
    obtain ⟨Q₂, h₂, e₂⟩ := hg
    refine ⟨Q₁ + Q₂, (totalDegree_add _ _).trans (max_le h₁ h₂), fun σ => ?_⟩
    rw [map_add, e₁, e₂]
    rfl
  | smul a f _ hf =>
    obtain ⟨Q, h₁, e₁⟩ := hf
    refine ⟨C a * Q, ?_, fun σ => ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h₁
    · rw [map_mul, eval_C, e₁]
      rfl

/-! ### The theorem -/

/-- **Theorem 4.1.** A symmetric SDP formulation of the traveling salesperson problem on the
doubled vertex set within the factor `ρ`, of size `r` with `(r + 1 choose 2) < C(2n, k)`, shows
that the sum of squares relaxation of level `4k - 5` is within the factor `ρ` on `n` vertices. -/
theorem isLasserreBound_of_sdp {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (V × Fin 2)) κ] (k : ℕ) (ρ : ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : (V × Fin 2 ≃ Fin (n * 2)) → F)
    (w : {d : V × Fin 2 → V × Fin 2 → ℝ // IsMetric d} → F →ᵃ[ℝ] ℝ)
    (r : alternatingGroup (V × Fin 2) →* (F ≃ᵃ[ℝ] F))
    (hV : Fintype.card V = n) (hn : 5 ≤ n) (hk2 : 2 ≤ k) (hk : 2 * k ≤ n)
    (hlt : (Fintype.card κ + 1).choose 2 < (n * 2).choose k)
    (hsdp : IsSymmetricTourSDP (n * 2) ρ L P p w r) {d : V → V → ℝ} (hd : IsMetric d) :
    IsLasserreBound n (4 * k - 5) d (tourOpt n d / ρ) := by
  let _ : MulAction (Perm (V × Fin 2)) (V × Fin 2 ≃ Fin (n * 2)) := tourAction
  have hW : Fintype.card (V × Fin 2) = n * 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, hV]
  obtain ⟨H, hfin, hcard, hinv, hsq⟩ := symmetric_sdp_sum_of_squares _ _ _ _ L P p w r hsdp
  have hinv' : ∀ g : alternatingGroup (V × Fin 2), ∀ h ∈ H,
      (fun σ : V × Fin 2 ≃ Fin (n * 2) => h ((g : Perm (V × Fin 2)).trans σ)) ∈ H := by
    intro g h hh
    exact hinv g h hh
  have hjunta := isTourJunta_of_invariant k H (by omega) (by omega) hfin
    (by rw [hW]; exact hcard.trans_lt hlt) hinv'
  -- the doubled instance
  obtain ⟨d', hd'⟩ : ∃ d' : {d : V × Fin 2 → V × Fin 2 → ℝ // IsMetric d},
      d'.1 = doubleMetric d := ⟨⟨_, isMetric_doubleMetric hd⟩, rfl⟩
  have hsound : IsSoundInstance (-1)
      (fun (d : {d : V × Fin 2 → V × Fin 2 → ℝ // IsMetric d})
        (σ : V × Fin 2 ≃ Fin (n * 2)) => tourValue d.1 σ) (fun d => tourOpt (n * 2) d.1) d' := by
    intro σ
    have := tourOpt_le d'.1 σ
    linarith
  obtain ⟨q, μ, hμ, hq, hrep⟩ := hsq d' hsound
  have hq' : ∀ a b, q a b ∈ Submodule.span ℝ
      {h : (V × Fin 2 ≃ Fin (n * 2)) → ℝ | IsTourJunta k h} := fun a b =>
    Submodule.span_mono (fun h hh => hjunta h hh) (hq a b)
  choose Q hQdeg hQeval using fun a b => exists_poly_of_mem_span (hq' a b)
  -- the polynomial of the certificate
  obtain ⟨Fp, hFp⟩ : ∃ Fp : MvPolynomial (V × Fin n) ℝ, Fp =
      tourPoly n d - C (tourOpt n d / ρ) - ∑ a, ∑ b, Q a b ^ 2 - C μ := ⟨_, rfl⟩
  have hvan : ∀ σ : V ≃ Fin n, eval (tourPoint σ) Fp = 0 := by
    intro σ
    have h1 := hrep (doubleTour σ)
    rw [hd', tourOpt_doubleMetric hd, tourValue_doubleTour hd.2.1] at h1
    have h2 : eval (tourPoint σ) (∑ a, ∑ b, Q a b ^ 2) =
        ∑ a, ∑ b, q a b (doubleTour σ) ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_pow, hQeval a b σ]
    rw [hFp, map_sub, map_sub, map_sub, eval_C, eval_C, eval_tourPoly, h2]
    linarith
  have hdeg : Fp.totalDegree ≤ 2 * (k - 1) := by
    rw [hFp]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · exact (totalDegree_tourPoly_le d).trans (by omega)
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hQdeg a b))
    · rw [totalDegree_C]
      exact Nat.zero_le _
  have hder : Fp ∈ tourDerivations (Finset.univ : Finset V) (Finset.univ : Finset (Fin n))
      (4 * k - 5) :=
    derivations_mono _ _ (by omega)
      (mem_univ_of_eval_eq_zero (by rw [hV, Fintype.card_fin]) Fp hvan)
  -- the squares
  let eq := Fintype.equivFin (κ × κ)
  refine ⟨Fintype.card (κ × κ) + 1,
    Fin.cons (C (Real.sqrt μ)) fun i => Q (eq.symm i).1 (eq.symm i).2, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, totalDegree_C]
      exact Nat.zero_le _
    · rw [Fin.cons_succ]
      have := hQdeg (eq.symm j).1 (eq.symm j).2
      omega
  · have hsum : ∑ i : Fin (Fintype.card (κ × κ) + 1),
        (Fin.cons (C (Real.sqrt μ)) (fun i => Q (eq.symm i).1 (eq.symm i).2) :
          Fin (Fintype.card (κ × κ) + 1) → MvPolynomial (V × Fin n) ℝ) i ^ 2 =
        C μ + ∑ a, ∑ b, Q a b ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.cons_zero, ← C_pow, Real.sq_sqrt hμ]
      congr 1
      simp only [Fin.cons_succ]
      rw [Equiv.sum_comp eq.symm fun x : κ × κ => Q x.1 x.2 ^ 2, Fintype.sum_prod_type]
    rw [hsum]
    have e : tourPoly n d - C (tourOpt n d / ρ) - (C μ + ∑ a, ∑ b, Q a b ^ 2) = Fp := by
      rw [hFp]
      ring
    rw [e]
    exact hder

end Lemmata.MatchingSymmetricSDP.Tour
