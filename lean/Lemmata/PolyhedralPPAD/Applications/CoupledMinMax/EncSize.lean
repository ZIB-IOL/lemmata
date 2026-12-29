module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.EncWitness

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: polynomial bit length of the rational nonvacuity witnesses

Manuscript: the remark after `thm:minmax` ("the instances are not vacuous"), quantitative form.

For the fixed band width `0 < a` there is **one polynomial `P`** such that for every
End-of-Line instance `E` and all allowed rational `γ, δ`, every encoded hard instance of both
classes (`mmE1`, `mmB1`, `mmG1`, `mmE2`, `mmB2`, `mmG2`) has a solution `(ptOf xs d, ptOf ys d)`
with rational witness lists of bit size at most `P(s)`, where `s` is the **source** bit size:
`bitSize E.encode` for `mmE·`, `mmB·`, and `bitSize (E.encode, γ, δ)` for `mmG·`
(`minmax_witness_size`). Nothing here is conditional on an auxiliary object of unbounded size:

* the End-of-Line witness `w` of the membership instance `E'` (some solution of `E'` exists,
  `EndOfLine.exists_solution`; it is not claimed to be found efficiently) has length
  `E'.n ≤ |E'.encode|` (`eol_n_le`), and `E'.encode = make toD genCol (c, tolK k)` is the output
  of a `Poly` map, so `|w|` is polynomial in `bitSize c + k` (`fromEOL_size`);
* the decoded witness is `readSol toD ((c, tolK k), w)`, the output of a `Poly` map
  (`approx1_size`, `approx2_size`); `bitSize (tolK k) = 2k + 6` (`bitSize_tolK`);
* the precision: `k = n + K` for `mmE`, `mmB` (`η = 3a²`) and `k = n + K + |den δ|` for `mmG`
  (`η = 2aqδ ≥ 2a·2^{-|den δ|}`, `qval_ge`), with `K` depending only on `a`
  (`nonvac_size`);
* the bounded rescaling multiplies each denominator by `q = ⌈√d⌉` in binary
  (`bitSize_divW`, `|qbOf d| ≤ d`);
* the code `c = build1 E.encode` (resp. `build2 E.encode`) has bit size polynomial in
  `bitSize E.encode` (`poly_build1`, `poly_build2`), and the dimension `n < bitSize c`.

**Target size.** `minmax_target_size`: the encoded instances (the **target**) have bit size
polynomial in the source size (they are `Poly` images). The witness bound is stated in the
source size; a bound in the target size alone would need the converse estimate
(source size polynomial in target size), which is not formalized.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB length_mulB bitSize_bools)
open Superstring.BitCode
open Asm OutF OutE PDBin PDDec

/-! ### Sizes of the basic objects -/

lemma eol_n_le (E : EndOfLine) : E.n ≤ E.encode.length := by
  have := ParseEOL.n_le_circuit E.S
  simp only [EndOfLine.encode, List.length_append]; omega

lemma bitSize_ofFn_bool {m : ℕ} (w : Fin m → Bool) : bitSize (List.ofFn w) = 2 * m + 1 := by
  rw [bitSize_bools, List.length_ofFn]

lemma bitSize_tolK (k : ℕ) : bitSize (tolK k) = 2 * k + 6 := by
  simp only [tolK, bitSize_prod, bitSize_bools, Circ.length_bitsL, List.length_singleton]; ring

lemma le_bitSize_fst {α β : Type} [Coded α] [Coded β] (p : α × β) : bitSize p.1 ≤ bitSize p := by
  change _ ≤ (bits p.1 ++ bits p.2).length; simp

lemma le_bitSize_snd {α β : Type} [Coded α] [Coded β] (p : α × β) : bitSize p.2 ≤ bitSize p := by
  change _ ≤ (bits p.1 ++ bits p.2).length; simp

lemma bitSize_divW (qb : List Bool) (xs : List QEnt) :
    bitSize (divW qb xs) ≤ bitSize xs + 4 * qb.length * xs.length := by
  induction xs with
  | nil => simp [divW]
  | cons r xs ih =>
    obtain ⟨r1, r2⟩ := r
    have hm := length_mulB qb r2
    change bitSize ((r1, mulB qb r2) :: divW qb xs) ≤ _
    simp only [bitSize_cons, bitSize_prod, bitSize_bools, List.length_cons] at ih ⊢
    nlinarith

lemma bitSize_divW_le (qb : List Bool) (xs : List QEnt) :
    bitSize (divW qb xs) ≤ bitSize xs * (1 + 4 * qb.length) := by
  have h1 := bitSize_divW qb xs
  have h2 := length_le_bitSize xs
  nlinarith

lemma length_qbOf_le (d : ℕ) : (qbOf d).length ≤ d := by
  simp only [qbOf, Circ.length_bitsL, qU_eq]; exact ceil_sqrt_le d

/-- A positive binary rational is at least `2^{-|den|}`. -/
lemma qval_ge (r : QEnt) (h : 0 < qval r) : (1 : ℝ) / 2 ^ r.2.length ≤ qval r := by
  obtain ⟨⟨s, p⟩, q⟩ := r
  have hlt : (bv q : ℝ) < 2 ^ q.length := by exact_mod_cast Circ.bv_lt q
  cases s with
  | true =>
    exfalso
    simp only [qval, ite_true] at h
    have : -(bv p : ℚ) / bv q ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    linarith
  | false =>
    simp only [qval, Bool.false_eq_true, ite_false] at h ⊢
    have hq : 0 < bv q := by
      rcases Nat.eq_zero_or_pos (bv q) with h0 | h0
      · simp [h0] at h
      · exact h0
    have hp : 0 < bv p := by
      rcases Nat.eq_zero_or_pos (bv p) with h0 | h0
      · simp [h0] at h
      · exact h0
    have hq' : (0 : ℝ) < bv q := by exact_mod_cast hq
    have hp' : (1 : ℝ) ≤ bv p := by exact_mod_cast hp
    push_cast
    rw [div_le_div_iff₀ (by positivity) hq']
    nlinarith

lemma ApproxVI.mono {n : ℕ} {R : List (ARow (Fin n))} {M : Matching (Fin n)} {η η' : ℝ}
    {x : Fin n → ℝ} (h : ApproxVI R M η x) (hle : η ≤ η') : ApproxVI R M η' x :=
  ⟨h.1, fun z hz => (h.2 z hz).trans hle⟩

lemma tol_le (n K : ℕ) : (n : ℝ) * (1 / 2 ^ (n + K)) ≤ 1 / 2 ^ K := by
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (0 : ℝ) < 2 ^ K := by positivity
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [pow_add, mul_one_div, div_le_div_iff₀ (by positivity) h3]
  nlinarith

/-! ### The decoded witness of uniform membership, with its size -/

/-- The witness decoded from **some** End-of-Line solution of the membership instance has bit
size bounded through the sizes of the two `Poly` maps: the solution `w` has length
`E'.n ≤ |E'.encode|`, and `E'.encode` is the output of `make`. -/
theorem fromEOL_size {β : Type} [Coded β] {toD : β → PDData.PDCode} {gen : Generator} {c : β}
    {t : Tol} {n : ℕ} {F : Set (Fin n → ℝ)} {M : Matching (Fin n)} {ρ : ℝ}
    (hP : FromEOL (make toD gen (c, t)) (fun w => readSol toD ((c, t), w)) F M ρ)
    {Pm Pr : Polynomial ℕ} (hPm : ∀ q, bitSize (make toD gen q) ≤ Pm.eval (bitSize q))
    (hPr : ∀ q, bitSize (readSol toD q) ≤ Pr.eval (bitSize q)) :
    ∃ ys : List QEnt, ys.length = n ∧ (∀ q ∈ ys, 0 < bv q.2) ∧ SolvesVI F M ρ (ptOf ys n) ∧
      bitSize ys ≤ Pr.eval (bitSize (c, t) + 1 + Pm.eval (bitSize (c, t))) := by
  obtain ⟨E', he, hs⟩ := hP
  obtain ⟨w, hw⟩ := E'.exists_solution
  obtain ⟨hl, hd, hv⟩ := hs w hw
  refine ⟨_, hl, hd, hv, (hPr _).trans (eval_mono_nat _ ?_)⟩
  have h1 := eol_n_le E'
  have h2 := hPm (c, t)
  rw [← he, bitSize_bools] at h2
  have h3 : bitSize ((c, t), List.ofFn w) = bitSize (c, t) + bitSize (List.ofFn w) :=
    bitSize_prod _ _
  rw [h3, bitSize_ofFn_bool]
  omega

/-- **Class (1)**: rational approximate VI solutions at tolerance `n/2^k`, of bit size
polynomial in `bitSize c + k`. -/
theorem approx1_size : ∃ P : Polynomial ℕ, ∀ {c : MICode} {A : MatchingInstance}, Agree1 c A →
    ∀ k : ℕ, ∃ ys : List QEnt, RatW A.H.ne ys ∧
      ApproxVI (matchRows A.H) A.M (A.H.ne * (1 / 2 ^ k)) (ptOf ys A.H.ne) ∧
      bitSize ys ≤ P.eval (bitSize c + k) := by
  obtain ⟨hmk, hrd, hm, -⟩ := core_uniform_membership
  obtain ⟨Pm, hPm⟩ := hmk.output_size
  obtain ⟨Pr, hPr⟩ := hrd.output_size
  refine ⟨Pr.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 7 +
    Pm.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 6)), fun {c A} h k => ?_⟩
  obtain ⟨ys, hl, hd, hs, hb⟩ := fromEOL_size (hm h (tolK_ok k)) hPm hPr
  rw [← polyOf_matchRows] at hs
  refine ⟨ys, ⟨hl, hd⟩, approxVI_of_solves hs, hb.trans ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine eval_mono_nat _ ?_
  have e : bitSize (c, tolK k) = bitSize c + bitSize (tolK k) := bitSize_prod _ _
  rw [e, bitSize_tolK]
  have : Pm.eval (bitSize c + (2 * k + 6)) ≤ Pm.eval (2 * (bitSize c + k) + 6) :=
    eval_mono_nat Pm (by omega)
  omega

/-- **Class (2)**: rational approximate VI solutions at tolerance `n/2^k`, of bit size
polynomial in `bitSize c + k`. -/
theorem approx2_size : ∃ P : Polynomial ℕ, ∀ {c : FCode} {A : FullInstance}, Agree2 c A →
    ∀ k : ℕ, ∃ ys : List QEnt, RatW A.n ys ∧
      ApproxVI (fullRows A) A.M (A.n * (1 / 2 ^ k)) (ptOf ys A.n) ∧
      bitSize ys ≤ P.eval (bitSize c + k) := by
  obtain ⟨-, -, -, hmk, hrd, hm⟩ := core_uniform_membership
  obtain ⟨Pm, hPm⟩ := hmk.output_size
  obtain ⟨Pr, hPr⟩ := hrd.output_size
  refine ⟨Pr.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 7 +
    Pm.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 6)), fun {c A} h k => ?_⟩
  obtain ⟨ys, hl, hd, hs, hb⟩ := fromEOL_size (hm h (tolK_ok k)) hPm hPr
  rw [← polyOf_fullRows] at hs
  refine ⟨ys, ⟨hl, hd⟩, approxVI_of_solves hs, hb.trans ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine eval_mono_nat _ ?_
  have e : bitSize (c, tolK k) = bitSize c + bitSize (tolK k) := bitSize_prod _ _
  rw [e, bitSize_tolK]
  have : Pm.eval (bitSize c + (2 * k + 6)) ≤ Pm.eval (2 * (bitSize c + k) + 6) :=
    eval_mono_nat Pm (by omega)
  omega

/-! ### Solutions with sized witnesses -/

/-- The encoded instance `I` has a solution `(ptOf xs I.1, ptOf ys I.1)` with rational witness
lists of length `I.1`, positive binary denominators and bit size at most `N`. -/
def HasSolW (I : MMInst) (N : ℕ) : Prop :=
  ∃ xs ys : List QEnt, RatW I.1 xs ∧ RatW I.1 ys ∧ I.Sol I.1 (ptOf xs I.1) (ptOf ys I.1) ∧
    bitSize xs ≤ N ∧ bitSize ys ≤ N

lemma HasSolW.mono {I : MMInst} {N N' : ℕ} (h : HasSolW I N) (hle : N ≤ N') : HasSolW I N' :=
  let ⟨xs, ys, hx, hy, hs, hbx, hby⟩ := h
  ⟨xs, ys, hx, hy, hs, hbx.trans hle, hby.trans hle⟩

section Abstract

variable {a : ℚ}

/-- Sized solutions of the three encoded instances of one instance, from sized rational
approximate VI solutions at every tolerance `n/2^k`. -/
theorem nonvac_size {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
    {M : Matching (Fin n)} (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M) (ha : 0 < a)
    (hR : RowsOK d Rr R a) (hcube : polyOf R ⊆ cube (Fin n)) {B : ℕ → ℕ} {K : ℕ}
    (hK3 : (1 : ℝ) / 2 ^ K ≤ 3 * (a : ℝ) ^ 2) (hK2 : (1 : ℝ) / 2 ^ K ≤ 2 * a)
    (hap : ∀ k : ℕ, ∃ ys : List QEnt, RatW n ys ∧
      ApproxVI R M (n * (1 / 2 ^ k)) (ptOf ys n) ∧ bitSize ys ≤ B k) :
    HasSolW (mmE a d src Rr) (B (n + K)) ∧
    HasSolW (mmB a d src Rr) (B (n + K) * (1 + 4 * n)) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ → (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊ →
      HasSolW (mmG a γ δ d src Rr) (B (n + K + δ.2.length))) := by
  subst hd
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨ys, hy, hv, hb⟩ := hap (d + K)
  have hη : (d : ℝ) * (1 / 2 ^ (d + K)) ≤ 3 * (a : ℝ) ^ 2 := (tol_le d K).trans hK3
  refine ⟨⟨ys, ys, hy, hy, mmE_sol_approx rfl hn hsrc ha hR hη hv, hb, hb⟩, ?_,
    fun γ δ hγ hδ hδq => ?_⟩
  · have hq : 0 < bv (qbOf d) := by rw [bv_qbOf]; exact ceil_sqrt_pos hn
    have hs := bitSize_divW_le (qbOf d) ys
    have hl := length_qbOf_le d
    have hb' : bitSize (divW (qbOf d) ys) ≤ B (d + K) * (1 + 4 * d) :=
      hs.trans (Nat.mul_le_mul hb (by omega))
    refine ⟨divW (qbOf d) ys, divW (qbOf d) ys, ratW_divW hq hy, ratW_divW hq hy, ?_, hb', hb'⟩
    change (mmB a d src Rr).Sol d (ptOf (divW (qbOf d) ys) d) (ptOf (divW (qbOf d) ys) d)
    rw [ptOf_divW, bv_qbOf]
    exact mmB_sol_approx rfl hn hsrc ha hR hcube (by positivity) hη hv
  · obtain ⟨ys, hy, hv, hb⟩ := hap (d + K + δ.2.length)
    have hδ' := qval_ge δ hδ
    have hq : (1 : ℝ) ≤ ⌈Real.sqrt d⌉₊ := by exact_mod_cast ceil_sqrt_pos hn
    have hδ0 : (0 : ℝ) < qval δ := by exact_mod_cast hδ
    have hη : (d : ℝ) * (1 / 2 ^ (d + K + δ.2.length)) ≤
        2 * a * ⌈Real.sqrt d⌉₊ * qval δ := by
      have e : (1 : ℝ) / 2 ^ (d + K + δ.2.length) = 1 / 2 ^ (d + K) * (1 / 2 ^ δ.2.length) := by
        rw [pow_add]; field_simp
      rw [e, ← mul_assoc]
      have h1 := (tol_le d K).trans hK2
      have h2 : (0 : ℝ) ≤ 1 / 2 ^ δ.2.length := by positivity
      calc (d : ℝ) * (1 / 2 ^ (d + K)) * (1 / 2 ^ δ.2.length)
          ≤ 2 * a * qval δ := mul_le_mul h1 hδ' h2 (by positivity)
        _ ≤ 2 * a * ⌈Real.sqrt d⌉₊ * qval δ := by
          have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * a * qval δ)
          nlinarith
    exact ⟨ys, ys, hy, hy, mmG_sol_approx hsrc ha hR hγ hδ hδq hη hv, hb, hb⟩

end Abstract

/-! ### Polynomial bookkeeping -/

/-- The polynomial bounding all three families of one class: `Pc` from the decoder, `Pb` from
the code map, `K` from `a`. -/
noncomputable def bigP (Pc Pb : Polynomial ℕ) (K : ℕ) : Polynomial ℕ :=
  Pc.comp (Polynomial.C 2 * Pb + Polynomial.C K + Polynomial.X) * (1 + Polynomial.C 4 * Pb)

lemma bigP_bound {Pc Pb : Polynomial ℕ} {K s N n j : ℕ} (hN : N ≤ Pb.eval s) (hn : n ≤ N)
    (hj : j ≤ n + K + s) : Pc.eval (N + j) * (1 + 4 * n) ≤ (bigP Pc Pb K).eval s := by
  simp only [bigP, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul (eval_mono_nat _ (by omega)) (by omega)

lemma bigP_bound' {Pc Pb : Polynomial ℕ} {K s N n j : ℕ} (hN : N ≤ Pb.eval s) (hn : n ≤ N)
    (hj : j ≤ n + K + s) : Pc.eval (N + j) ≤ (bigP Pc Pb K).eval s :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans (bigP_bound hN hn hj)

/-- A tolerance exponent `K` with `2^{-K} ≤ min(3a², 2a)`. -/
lemma exists_K {a : ℚ} (ha : 0 < a) :
    ∃ K : ℕ, (1 : ℝ) / 2 ^ K ≤ 3 * (a : ℝ) ^ 2 ∧ (1 : ℝ) / 2 ^ K ≤ 2 * a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨K, hK⟩ := exists_tol 1 (lt_min (by positivity : (0 : ℝ) < 3 * (a : ℝ) ^ 2)
    (by positivity : (0 : ℝ) < 2 * a))
  rw [Nat.cast_one, one_mul] at hK
  exact ⟨K, hK.trans (min_le_left _ _), hK.trans (min_le_right _ _)⟩

/-- One class at a time: the abstract sized bound, composed with the code map. -/
theorem class_size {a : ℚ} (ha : 0 < a) {K : ℕ}
    (hK3 : (1 : ℝ) / 2 ^ K ≤ 3 * (a : ℝ) ^ 2) (hK2 : (1 : ℝ) / 2 ^ K ≤ 2 * a)
    {Pc Pb : Polynomial ℕ} {l : List Bool} {β : Type} [Coded β] {c : β}
    (hc : bitSize c ≤ Pb.eval (bitSize l))
    {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
    {M : Matching (Fin n)} (hd : d = n) (hn : 0 < n) (hnc : n ≤ bitSize c) (hsrc : SrcOK src M)
    (hR : RowsOK d Rr R a) (hcube : polyOf R ⊆ cube (Fin n))
    (hap : ∀ k : ℕ, ∃ ys : List QEnt, RatW n ys ∧
      ApproxVI R M (n * (1 / 2 ^ k)) (ptOf ys n) ∧ bitSize ys ≤ Pc.eval (bitSize c + k)) :
    HasSolW (mmE a d src Rr) ((bigP Pc Pb K).eval (bitSize l)) ∧
    HasSolW (mmB a d src Rr) ((bigP Pc Pb K).eval (bitSize l)) ∧
    (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ → (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt d⌉₊ →
      HasSolW (mmG a γ δ d src Rr) ((bigP Pc Pb K).eval (bitSize (l, γ, δ)))) := by
  obtain ⟨gE, gB, gG⟩ := nonvac_size (B := fun k => Pc.eval (bitSize c + k)) hd hn hsrc ha hR
    hcube hK3 hK2 hap
  refine ⟨gE.mono (bigP_bound' hc hnc (by omega)), gB.mono (bigP_bound hc hnc (by omega)),
    fun γ δ hγ hδ hδq => (gG γ δ hγ hδ hδq).mono ?_⟩
  have e1 : bitSize (l, γ, δ) = bitSize l + (bitSize γ + bitSize δ) := by
    rw [bitSize_prod, bitSize_prod]
  have e2 := le_bitSize_snd δ
  have e3 := bitSize_bools δ.2
  have hm : Pb.eval (bitSize l) ≤ Pb.eval (bitSize (l, γ, δ)) := eval_mono_nat _ (by omega)
  exact bigP_bound' (hc.trans hm) hnc (by omega)

/-! ### The bound for the actual encoded hard instances -/

lemma ne_lt_bitSize (c : MICode) : c.2.1 < bitSize c := by
  have h1 := le_bitSize_fst c.2
  have h2 := le_bitSize_snd c
  have h3 : bitSize c.2.1 = c.2.1 + 1 := bitSize_nat _
  omega

lemma n_lt_bitSize (c : FCode) : c.1 < bitSize c := by
  have h1 := le_bitSize_fst c
  have h3 : bitSize c.1 = c.1 + 1 := bitSize_nat _
  omega

attribute [local irreducible] Asm.QE OutE.build1 OutF.build2 PDBin.hardB rows1 rows2 in
/-- **Polynomial bit length of the nonvacuity witnesses.** For the fixed band width `0 < a`
there is one polynomial `P` such that for **every** End-of-Line instance `E`, each encoded hard
instance — `mmE1`, `mmB1`, `mmE2`, `mmB2`, and `mmG1`, `mmG2` for every rational `γ > 0`,
`0 < δ ≤ 2aq` — has a solution given by rational witness lists (length `d`, positive binary
denominators) of bit size at most `P(s)`, `s` the source bit size: `bitSize E.encode`, resp.
`bitSize (E.encode, γ, δ)`. The End-of-Line witness used inside, the precision `1/2^k` and the
bounded rescaling are all accounted for; see the module docstring. -/
theorem minmax_witness_size {a : ℚ} (ha : 0 < a) : ∃ P : Polynomial ℕ, ∀ E : EndOfLine,
    (HasSolW (mmE1 a E.encode) (P.eval (bitSize E.encode)) ∧
      HasSolW (mmB1 a E.encode) (P.eval (bitSize E.encode)) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG1 a (E.encode, γ, δ)).1⌉₊ →
        HasSolW (mmG1 a (E.encode, γ, δ)) (P.eval (bitSize (E.encode, γ, δ))))) ∧
    (HasSolW (mmE2 a E.encode) (P.eval (bitSize E.encode)) ∧
      HasSolW (mmB2 a E.encode) (P.eval (bitSize E.encode)) ∧
      (∀ γ δ : QEnt, 0 < qval γ → 0 < qval δ →
        (qval δ : ℝ) ≤ 2 * a * ⌈Real.sqrt (mmG2 a (E.encode, γ, δ)).1⌉₊ →
        HasSolW (mmG2 a (E.encode, γ, δ)) (P.eval (bitSize (E.encode, γ, δ))))) := by
  obtain ⟨K, hK3, hK2⟩ := exists_K ha
  obtain ⟨P1, hP1⟩ := approx1_size
  obtain ⟨P2, hP2⟩ := approx2_size
  obtain ⟨Pb1, hPb1⟩ := poly_build1.output_size
  obtain ⟨Pb2, hPb2⟩ := OutF.poly_build2.output_size
  refine ⟨bigP P1 Pb1 K + bigP P2 Pb2 K, fun E => ?_⟩
  have le1 : ∀ s, (bigP P1 Pb1 K).eval s ≤ (bigP P1 Pb1 K + bigP P2 Pb2 K).eval s := fun s => by
    rw [Polynomial.eval_add]; omega
  have le2 : ∀ s, (bigP P2 Pb2 K).eval s ≤ (bigP P1 Pb1 K + bigP P2 Pb2 K).eval s := fun s => by
    rw [Polynomial.eval_add]; omega
  have h1 := build1_agree E
  have h2 := outF_bagree E
  have h2' := build2_agree E
  have hn1 := dim1_pos E (NumE.πE1 E) (NumE.πV1 E)
  have hn2 := dim2_pos E
  have g1 := class_size ha hK3 hK2 (hPb1 E.encode) h1.ne hn1
    (h1.ne ▸ (ne_lt_bitSize _).le) (srcOK1 h1) (rowsOK1 h1 a) (match_poly _).2
    (fun k => hP1 h1 k)
  have g2 := class_size ha hK3 hK2 (hPb2 E.encode) h2.n hn2
    (h2'.n ▸ (n_lt_bitSize _).le) (srcOK2 h2) (rowsOK2 h2 a) (full_poly _).2
    (fun k => hP2 h2' k)
  exact ⟨⟨g1.1.mono (le1 _), g1.2.1.mono (le1 _),
      fun γ δ hγ hδ hδq => (g1.2.2 γ δ hγ hδ hδq).mono (le1 _)⟩,
    ⟨g2.1.mono (le2 _), g2.2.1.mono (le2 _),
      fun γ δ hγ hδ hδq => (g2.2.2 γ δ hγ hδ hδq).mono (le2 _)⟩⟩

attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2 mmG in
/-- **Target size.** The encoded instances (the targets of the reduction) have bit size
polynomial in the source bit size. -/
theorem minmax_target_size (a : ℚ) : ∃ Q : Polynomial ℕ, ∀ (l : List Bool) (γ δ : QEnt),
    bitSize (mmE1 a l) ≤ Q.eval (bitSize l) ∧ bitSize (mmB1 a l) ≤ Q.eval (bitSize l) ∧
    bitSize (mmE2 a l) ≤ Q.eval (bitSize l) ∧ bitSize (mmB2 a l) ≤ Q.eval (bitSize l) ∧
    bitSize (mmG1 a (l, γ, δ)) ≤ Q.eval (bitSize (l, γ, δ)) ∧
    bitSize (mmG2 a (l, γ, δ)) ≤ Q.eval (bitSize (l, γ, δ)) := by
  obtain ⟨Q1, h1⟩ := (poly_mmE1 a).output_size
  obtain ⟨Q2, h2⟩ := (poly_mmB1 a).output_size
  obtain ⟨Q3, h3⟩ := (poly_mmE2 a).output_size
  obtain ⟨Q4, h4⟩ := (poly_mmB2 a).output_size
  obtain ⟨Q5, h5⟩ := (poly_mmG1 a).output_size
  obtain ⟨Q6, h6⟩ := (poly_mmG2 a).output_size
  refine ⟨Q1 + Q2 + Q3 + Q4 + Q5 + Q6, fun l γ δ => ?_⟩
  simp only [Polynomial.eval_add]
  have := h1 l; have := h2 l; have := h3 l; have := h4 l
  have := h5 (l, γ, δ); have := h6 (l, γ, δ)
  omega

end Lemmata.PolyhedralPPAD.MinMax
