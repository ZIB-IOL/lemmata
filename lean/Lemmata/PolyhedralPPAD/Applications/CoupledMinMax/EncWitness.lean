module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncPromises

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: nonvacuity with rational witnesses, and exact VI solutions

Manuscript: the remark after `thm:minmax` ("the instances are not vacuous").

The core instances of both families have **rational approximate VI solutions at every
positive tolerance**: uniform PPAD membership (`PDDec.core_uniform_membership`: `Member1`,
`Member2` of `genCol` at every valid binary tolerance) maps the instance to an End-of-Line
instance, which has a solution (`EndOfLine.exists_solution`), and the membership decoder turns
it into a witness list `ys` (length `n`, positive binary denominators) whose point solves the
VI at the tolerance (`approx1`, `approx2`). No fixed-point theorem is needed.

* `quad_local_approx` (in `EncPromises`) turns such a point into a local equilibrium of each
  encoded instance; **`minmax_nonvacuous`**: every encoded instance (`mmE1`, `mmB1`, `mmG1` for
  all allowed `γ, δ`, and the class (2) versions) has a solution whose both points are given by
  rational witness lists of the instance's length with positive denominators. Hence the
  hypotheses of the soundness implications of `minmax_encoded` and `minmax_general` are
  satisfiable.
* **`exists_exactVI1`, `exists_exactVI2`**: exact VI solutions exist (compactness of `P` and
  the nested closed sets of `1/2^k`-solutions); **`minmax_nonvacuous_exact`** discharges the
  antecedents of `minmax_nonvacuous_of_vi`.

**Bit length.** The witnesses here are existential; the polynomial bit-length bound, uniform
in `E` and the allowed `γ, δ`, is `MinMax.minmax_witness_size` (`EncSize`). The tolerance
`tolK k` has a `(k + 1)`-bit denominator, so the decoder's precision exponent is `k + 1`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB)
open Superstring.BitCode
open Asm OutF OutE PDBin PDDec

/-! ### Rational approximate VI solutions of both families -/

/-- The tolerance `1/2^k` in binary, with a denominator of `k + 1` bits (so the precision
exponent of the reduction is `k + 1`, linear in `k`). -/
def tolK (k : ℕ) : Tol := ([true], Circ.bitsL (k + 1) (2 ^ k))

lemma bv_tolK (k : ℕ) : bv (Circ.bitsL (k + 1) (2 ^ k)) = 2 ^ k := by
  rw [Circ.bv_bitsL, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]

lemma tolK_ok (k : ℕ) : TolOK (tolK k) (1 / 2 ^ k) := by
  refine ⟨by simp [tolK, Complexity.bv], ?_, ?_⟩
  · simp only [tolK, bv_tolK]; positivity
  · simp only [tolK, bv_tolK]; simp [Complexity.bv]

/-- An approximate VI solution in the normalized sense gives an `ApproxVI` with
unnormalized bound `n ρ`. -/
lemma approxVI_of_solves {n : ℕ} {R : List (ARow (Fin n))} {M : Matching (Fin n)} {ρ : ℝ}
    {x : Fin n → ℝ} (h : SolvesVI (polyOf R) M ρ x) :
    ApproxVI R M (n * ρ) x := by
  refine ⟨h.1, fun z hz => ?_⟩
  have hg := h.2 z hz
  simp only [gain, ndot, Fintype.card_fin] at hg
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [dot]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn'] at hg
    linarith

/-- For every `η > 0` some `k` has `n / 2^k ≤ η`. -/
lemma exists_tol (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k : ℕ, (n : ℝ) * (1 / 2 ^ k) ≤ η := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n : ℝ) / η) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_one_div, div_le_iff₀ h2]
  rw [div_lt_iff₀ hη] at hk
  linarith

/-- Rational witness lists: length `n`, positive binary denominators. -/
def RatW (n : ℕ) (xs : List QEnt) : Prop := xs.length = n ∧ ∀ q ∈ xs, 0 < bv q.2

/-- **Class (1)**: rational approximate VI solutions at every `η > 0`. -/
theorem approx1 {c : MICode} {A : MatchingInstance} (h : Agree1 c A) {η : ℝ} (hη : 0 < η) :
    ∃ ys : List QEnt, RatW A.H.ne ys ∧ ApproxVI (matchRows A.H) A.M η (ptOf ys A.H.ne) := by
  obtain ⟨k, hk⟩ := exists_tol A.H.ne hη
  obtain ⟨-, -, hm, -⟩ := core_uniform_membership
  obtain ⟨E', -, hE'⟩ := hm h (tolK_ok k)
  obtain ⟨w, hw⟩ := E'.exists_solution
  obtain ⟨hl, hd, hs⟩ := hE' w hw
  refine ⟨_, ⟨hl, hd⟩, ?_⟩
  rw [← polyOf_matchRows] at hs
  have := approxVI_of_solves hs
  exact ⟨this.1, fun z hz => (this.2 z hz).trans hk⟩

/-- **Class (2)**: rational approximate VI solutions at every `η > 0`. -/
theorem approx2 {c : FCode} {A : FullInstance} (h : Agree2 c A) {η : ℝ} (hη : 0 < η) :
    ∃ ys : List QEnt, RatW A.n ys ∧ ApproxVI (fullRows A) A.M η (ptOf ys A.n) := by
  obtain ⟨k, hk⟩ := exists_tol A.n hη
  obtain ⟨-, -, -, -, -, hm⟩ := core_uniform_membership
  obtain ⟨E', -, hE'⟩ := hm h (tolK_ok k)
  obtain ⟨w, hw⟩ := E'.exists_solution
  obtain ⟨hl, hd, hs⟩ := hE' w hw
  refine ⟨_, ⟨hl, hd⟩, ?_⟩
  rw [← polyOf_fullRows] at hs
  have := approxVI_of_solves hs
  exact ⟨this.1, fun z hz => (this.2 z hz).trans hk⟩

/-! ### Dividing a rational witness by `q` -/

/-- Multiply every denominator of a rational witness by the binary number `qb`. -/
def divW (qb : List Bool) (xs : List QEnt) : List QEnt := xs.map fun r => (r.1, mulB qb r.2)

lemma ptOf_divW (qb : List Bool) (xs : List QEnt) (n : ℕ) :
    ptOf (divW qb xs) n = (bv qb : ℝ)⁻¹ • ptOf xs n := by
  funext i
  simp only [ptOf, Pi.smul_apply, smul_eq_mul, Complexity.entry, divW, List.getElem?_map]
  cases xs[(i : ℕ)]? with
  | none => simp [Complexity.dflt, Complexity.qval]
  | some r =>
    simp only [Option.map_some, Option.getD_some, Complexity.qval, bv_mulB]
    push_cast
    rw [div_mul_eq_div_div_swap]
    ring

lemma ratW_divW {qb : List Bool} (hq : 0 < bv qb) {n : ℕ} {xs : List QEnt} (h : RatW n xs) :
    RatW n (divW qb xs) := by
  refine ⟨by simp [divW, h.1], fun r hr => ?_⟩
  simp only [divW, List.mem_map] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  simp only [bv_mulB]
  exact Nat.mul_pos hq (h.2 s hs)

/-! ### Nonvacuity with rational witnesses -/

section Abstract

attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2

variable {a : ℚ}

/-- Solutions with rational witnesses of the three encoded instances of one instance, from a
rational approximate VI solution generator. -/
theorem nonvac_generic {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
    {M : Matching (Fin n)} (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hcube : polyOf R ⊆ cube (Fin n))
    (hap : ∀ η : ℝ, 0 < η → ∃ ys : List QEnt, RatW n ys ∧ ApproxVI R M η (ptOf ys n)) :
    (∃ xs ys : List QEnt, RatW n xs ∧ RatW n ys ∧
      (mmE a d src Rr).Sol n (ptOf xs n) (ptOf ys n)) ∧
    (∃ xs ys : List QEnt, RatW n xs ∧ RatW n ys ∧
      (mmB a d src Rr).Sol n (ptOf xs n) (ptOf ys n)) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ → (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊ →
      ∃ xs ys : List QEnt, RatW n xs ∧ RatW n ys ∧
        (mmG a γ δ d src Rr).Sol n (ptOf xs n) (ptOf ys n)) := by
  subst hd
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h3 : (0 : ℝ) < 3 * (a : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩
  · obtain ⟨ys, hy, hv⟩ := hap _ h3
    exact ⟨ys, ys, hy, hy, mmE_sol_approx rfl hn hsrc ha hR le_rfl hv⟩
  · obtain ⟨ys, hy, hv⟩ := hap _ h3
    have hq : 0 < bv (qbOf d) := by rw [bv_qbOf]; exact ceil_sqrt_pos hn
    refine ⟨divW (qbOf d) ys, divW (qbOf d) ys, ratW_divW hq hy, ratW_divW hq hy, ?_⟩
    rw [ptOf_divW, bv_qbOf]
    exact mmB_sol_approx rfl hn hsrc ha hR hcube h3.le le_rfl hv
  · have hδ' : (0 : ℝ) < qval δ := by exact_mod_cast hδ
    have hq : (0 : ℝ) < ⌈Real.sqrt d⌉₊ := by exact_mod_cast ceil_sqrt_pos hn
    obtain ⟨ys, hy, hv⟩ := hap (2 * a * ⌈Real.sqrt d⌉₊ * qval δ) (by positivity)
    exact ⟨ys, ys, hy, hy, mmG_sol_approx hsrc ha hR hγ hδ hδq le_rfl hv⟩

end Abstract

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **Nonvacuity of all encoded instances, with rational witnesses.** For every band width
`0 < a` and End-of-Line instance `E`, each encoded instance — `mmE1`, `mmB1`, `mmE2`, `mmB2`,
and `mmG1`, `mmG2` for every rational `γ > 0`, `0 < δ ≤ 2aq` — has a solution (an
`(ε, δ)`-local min–max equilibrium on `{g ≤ 0}` with its own parameters) whose two points are
`ptOf xs d`, `ptOf ys d` for witness lists of length `d` with positive binary denominators.
In particular the soundness hypotheses of `minmax_encoded` and `minmax_general` are not
vacuous. -/
theorem minmax_nonvacuous {a : ℚ} (ha : 0 < a) (E : EndOfLine) :
    ((∃ xs ys : List QEnt, RatW (mmE1 a E.encode).1 xs ∧ RatW (mmE1 a E.encode).1 ys ∧
        (mmE1 a E.encode).Sol _ (ptOf xs (mmE1 a E.encode).1) (ptOf ys (mmE1 a E.encode).1)) ∧
      (∃ xs ys : List QEnt, RatW (mmB1 a E.encode).1 xs ∧ RatW (mmB1 a E.encode).1 ys ∧
        (mmB1 a E.encode).Sol _ (ptOf xs (mmB1 a E.encode).1) (ptOf ys (mmB1 a E.encode).1)) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (E.encode, γ, δ)).1⌉₊ →
        ∃ xs ys : List QEnt, RatW (mmG1 a (E.encode, γ, δ)).1 xs ∧
          RatW (mmG1 a (E.encode, γ, δ)).1 ys ∧
          (mmG1 a (E.encode, γ, δ)).Sol _ (ptOf xs (mmG1 a (E.encode, γ, δ)).1)
            (ptOf ys (mmG1 a (E.encode, γ, δ)).1))) ∧
    ((∃ xs ys : List QEnt, RatW (mmE2 a E.encode).1 xs ∧ RatW (mmE2 a E.encode).1 ys ∧
        (mmE2 a E.encode).Sol _ (ptOf xs (mmE2 a E.encode).1) (ptOf ys (mmE2 a E.encode).1)) ∧
      (∃ xs ys : List QEnt, RatW (mmB2 a E.encode).1 xs ∧ RatW (mmB2 a E.encode).1 ys ∧
        (mmB2 a E.encode).Sol _ (ptOf xs (mmB2 a E.encode).1) (ptOf ys (mmB2 a E.encode).1)) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (E.encode, γ, δ)).1⌉₊ →
        ∃ xs ys : List QEnt, RatW (mmG2 a (E.encode, γ, δ)).1 xs ∧
          RatW (mmG2 a (E.encode, γ, δ)).1 ys ∧
          (mmG2 a (E.encode, γ, δ)).Sol _ (ptOf xs (mmG2 a (E.encode, γ, δ)).1)
            (ptOf ys (mmG2 a (E.encode, γ, δ)).1))) := by
  have h1 := build1_agree E
  have h2 := outF_bagree E
  have hn1 := dim1_pos E (NumE.πE1 E) (NumE.πV1 E)
  have hn2 := dim2_pos E
  have g1 := nonvac_generic (a := a) h1.ne hn1 (srcOK1 h1) ha (rowsOK1 h1 a) (match_poly _).2
    (fun η hη => approx1 h1 hη)
  have g2 := nonvac_generic (a := a) h2.n hn2 (srcOK2 h2) ha (rowsOK2 h2 a) (full_poly _).2
    (fun η hη => approx2 h2 hη)
  have e1 : (mmE1 a E.encode).1 = ((instE E).perm (NumE.πE1 E) (NumE.πV1 E)).H.ne := h1.ne
  have e1' : (mmB1 a E.encode).1 = ((instE E).perm (NumE.πE1 E) (NumE.πV1 E)).H.ne := h1.ne
  have e1'' : ∀ γ δ, (mmG1 a (E.encode, γ, δ)).1 =
      ((instE E).perm (NumE.πE1 E) (NumE.πV1 E)).H.ne := fun _ _ => h1.ne
  have e2 : (mmE2 a E.encode).1 = (outF E).n := h2.n
  have e2' : (mmB2 a E.encode).1 = (outF E).n := h2.n
  have e2'' : ∀ γ δ, (mmG2 a (E.encode, γ, δ)).1 = (outF E).n := fun _ _ => h2.n
  refine ⟨⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩, ⟨?_, ?_, fun γ δ hγ hδ hδq => ?_⟩⟩
  · rw [e1]; exact g1.1
  · rw [e1']; exact g1.2.1
  · rw [e1'']; exact g1.2.2 γ δ hγ hδ hδq
  · rw [e2]; exact g2.1
  · rw [e2']; exact g2.2.1
  · rw [e2'']; exact g2.2.2 γ δ hγ hδ hδq

/-! ### Exact VI solutions, by compactness -/

section Exact

variable {n : ℕ}

lemma continuous_dot_left (u : Fin n → ℝ) : Continuous fun x : Fin n → ℝ => dot u x := by
  unfold dot; fun_prop

lemma continuous_apply_M (M : Matching (Fin n)) : Continuous M.apply := by
  refine continuous_pi fun i => ?_
  rcases h : M.src i with _ | j
  · simp only [Matching.apply, h]; exact continuous_const
  · simp only [Matching.apply, h]; exact continuous_apply j

lemma continuous_gainF (M : Matching (Fin n)) (z : Fin n → ℝ) :
    Continuous fun x : Fin n → ℝ => dot (z - x) (M.apply x) := by
  have hM := continuous_apply_M M
  unfold dot
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_const.sub continuous_id).comp (continuous_apply i) |>.mul
    ((continuous_apply i).comp hM))

lemma isClosed_polyOf (R : List (ARow (Fin n))) : IsClosed (polyOf R) := by
  have : polyOf R = ⋂ r ∈ R, {x : Fin n → ℝ | dot r.α x ≤ r.β} := by
    ext x; simp [polyOf]
  rw [this]
  exact isClosed_biInter fun r _ => isClosed_le (continuous_dot_left _) continuous_const

lemma isCompact_cube : IsCompact (cube (Fin n)) := by
  have : cube (Fin n) = Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc

/-- **Exact VI solutions** of `(polyOf R, M)` from approximate ones at every positive
tolerance, for `polyOf R ⊆ [0,1]^n`. -/
theorem exists_exactVI_of {R : List (ARow (Fin n))} {M : Matching (Fin n)}
    (hcube : polyOf R ⊆ cube (Fin n)) (hap : ∀ η : ℝ, 0 < η → ∃ x, ApproxVI R M η x) :
    ∃ x, ExactVI R M x := by
  set t : ℕ → Set (Fin n → ℝ) := fun k => {x | ApproxVI R M (1 / 2 ^ k) x}
  have htcl : ∀ k, IsClosed (t k) := fun k => by
    have : t k = polyOf R ∩ ⋂ z ∈ polyOf R,
        {x : Fin n → ℝ | dot (z - x) (M.apply x) ≤ 1 / 2 ^ k} := by
      ext x; simp [t, ApproxVI]
    rw [this]
    exact (isClosed_polyOf R).inter (isClosed_biInter fun z _ =>
      isClosed_le (continuous_gainF M z) continuous_const)
  have htd : ∀ k, t (k + 1) ⊆ t k := fun k x hx => by
    refine ⟨hx.1, fun z hz => (hx.2 z hz).trans ?_⟩
    rw [pow_succ]
    have : (0 : ℝ) < 2 ^ k := by positivity
    rw [one_div_le_one_div (by positivity) this]; linarith
  have htn : ∀ k, (t k).Nonempty := fun k => hap _ (by positivity)
  have ht0 : IsCompact (t 0) :=
    isCompact_cube.of_isClosed_subset (htcl 0) fun x hx => hcube hx.1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    ht0 htcl
  simp only [Set.mem_iInter] at hx
  refine ⟨x, (hx 0).1, fun z hz => ?_⟩
  by_contra hpos
  push Not at hpos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have := (hx k).2 z hz
  rw [one_div_pow] at hk
  linarith

/-- **Class (1)**: an exact VI solution exists, for every instance listed by a code. -/
theorem exists_exactVI1 {c : MICode} {A : MatchingInstance} (h : Agree1 c A) :
    ∃ x, ExactVI (matchRows A.H) A.M x :=
  exists_exactVI_of (match_poly A).2 fun _ hη =>
    let ⟨_, _, hv⟩ := approx1 h hη; ⟨_, hv⟩

/-- **Class (2)**: an exact VI solution exists. -/
theorem exists_exactVI2 {c : FCode} {A : FullInstance} (h : Agree2 c A) :
    ∃ x, ExactVI (fullRows A) A.M x :=
  exists_exactVI_of (full_poly A).2 fun _ hη =>
    let ⟨_, _, hv⟩ := approx2 h hη; ⟨_, hv⟩

end Exact

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **`minmax_nonvacuous_of_vi` with its antecedents discharged**: for every `a > 0` and
End-of-Line instance, both families have exact VI solutions, so every encoded instance has a
(real) solution of the form `(x, x)` (resp. `(x/q, x/q)`). -/
theorem minmax_nonvacuous_exact {a : ℚ} (ha : 0 < a) (E : EndOfLine) :
    ((∃ x y : Fin (mmE1 a E.encode).1 → ℝ, (mmE1 a E.encode).Sol _ x y) ∧
      (∃ x y : Fin (mmB1 a E.encode).1 → ℝ, (mmB1 a E.encode).Sol _ x y) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (E.encode, γ, δ)).1⌉₊ →
        ∃ x y : Fin (mmG1 a (E.encode, γ, δ)).1 → ℝ, (mmG1 a (E.encode, γ, δ)).Sol _ x y)) ∧
    ((∃ x y : Fin (mmE2 a E.encode).1 → ℝ, (mmE2 a E.encode).Sol _ x y) ∧
      (∃ x y : Fin (mmB2 a E.encode).1 → ℝ, (mmB2 a E.encode).Sol _ x y) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (E.encode, γ, δ)).1⌉₊ →
        ∃ x y : Fin (mmG2 a (E.encode, γ, δ)).1 → ℝ, (mmG2 a (E.encode, γ, δ)).Sol _ x y)) :=
  ⟨(minmax_nonvacuous_of_vi ha E).1 (exists_exactVI1 (build1_agree E)),
    (minmax_nonvacuous_of_vi ha E).2 (exists_exactVI2 (build2_agree E))⟩

end Lemmata.PolyhedralPPAD.MinMax
