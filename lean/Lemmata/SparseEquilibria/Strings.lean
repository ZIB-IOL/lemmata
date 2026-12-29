module

public import Lemmata.SparseEquilibria.Slice

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Strings, legal laws and the next-letter lemma (`thm:finite`, "The pure actions")

"Both players choose strings of a fixed length `λ` over the alphabet. Put `N_* = d^λ` and let
`Ψ = I − P_E^{⊗λ}`, an orthogonal projector. A probability vector on strings is *legal* if `Ψ`
annihilates it. Every power `p(z)^{⊗λ}` is legal. For a legal law the next letter given any
prefix of positive probability has a distribution in `p(S)`: contracting a tensor of `E^{⊗λ}` with
the indicator vectors of the prefix letters and with the all-ones vector at the later positions
leaves a vector of `E`, which after division by the prefix probability lies in `p(S)` by
`eq:slice`."

Generic in a finite alphabet `Λ`, a subspace `E ≤ ℝ^Λ` and a length `λ`:

* `Str Λ λ = Fin λ → Λ`; `pureT v s = ∏_i v_i(s_i)`; `tensPow E λ = E^{⊗λ}`, the span of the
  pure tensors with factors in `E` (the range of `P_E^{⊗λ}`, i.e. the kernel of `Ψ`);
  `StrLegal E λ μ :↔ μ ∈ tensPow E λ`;
* `powLaw q = q^{⊗λ}`; **`powLaw_legal`**: `q ∈ E ⇒ q^{⊗λ}` is legal; `powLaw_mass`: it has mass
  one if `q` does;
* `gate k w l i a`: the indicator of the prefix letter `w_i` at `i < k`, of `l` at `i = k`, and
  `1` later (`prod_gate`: the product of the gates is the indicator of
  `s_{<k} = w_{<k} ∧ s_k = l`);
* `nextV μ k w l = Σ_s ∏_i gate … · μ s`, the unnormalised next-letter law after the prefix
  `w_{<k}`; `prefP μ k w = Σ_l nextV μ k w l`, the prefix probability (`prefP_eq`);
* **`nextV_mem`**: for a legal `μ`, `nextV μ k w ∈ E`;
* **`next_letter`** (the next-letter lemma): for a letter map `P` with `p ≥ 0` on `S`, a legal
  nonnegative `μ` (legal for `E = P.sliceE`) and a prefix of positive probability, the conditional
  next-letter law `nextV / prefP` is `p(z)` for a point `z` of `S`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

variable {Λ : Type*} [Fintype Λ] (E : Submodule ℝ (Λ → ℝ)) (lam : ℕ)

/-! ### Strings and legal laws -/

/-- Strings of length `λ`. -/
abbrev Str (Λ : Type*) (lam : ℕ) := Fin lam → Λ

variable {lam} in
/-- The pure tensor `s ↦ ∏_i v_i(s_i)`. -/
def pureT (v : Fin lam → Λ → ℝ) : Str Λ lam → ℝ := fun s => ∏ i, v i (s i)

/-- `E^{⊗λ}`: the span of the pure tensors with all factors in `E`. -/
def tensPow : Submodule ℝ (Str Λ lam → ℝ) :=
  Submodule.span ℝ {μ | ∃ v : Fin lam → Λ → ℝ, (∀ i, v i ∈ E) ∧ pureT v = μ}

/-- A law on strings is legal if it lies in `E^{⊗λ}` (`Ψ μ = 0`). -/
def StrLegal (μ : Str Λ lam → ℝ) : Prop := μ ∈ tensPow E lam

variable {lam} in
/-- The power law `q^{⊗λ}`. -/
def powLaw (q : Λ → ℝ) : Str Λ lam → ℝ := pureT fun _ => q

omit [Fintype Λ] in
variable {E} in
/-- **Every power `q^{⊗λ}` with `q ∈ E` is legal.** -/
theorem powLaw_legal {q : Λ → ℝ} (hq : q ∈ E) : StrLegal E lam (powLaw q) :=
  Submodule.subset_span ⟨fun _ => q, fun _ => hq, rfl⟩

lemma powLaw_mass {q : Λ → ℝ} (hq : ∑ l, q l = 1) : ∑ s : Str Λ lam, powLaw q s = 1 := by
  unfold powLaw pureT
  rw [← Fintype.prod_sum (fun (_ : Fin lam) l => q l)]
  simp [hq]

omit [Fintype Λ] in
lemma powLaw_nonneg {q : Λ → ℝ} (hq : ∀ l, 0 ≤ q l) (s : Str Λ lam) : 0 ≤ powLaw q s := by
  unfold powLaw pureT; exact Finset.prod_nonneg fun i _ => hq (s i)

/-! ### The next-letter law -/

variable {lam}

/-- The gate at position `i`: the prefix letter `w_i` before `k`, the letter `l` at `k`, all
letters after `k`. -/
def gate (k : Fin lam) (w : Str Λ lam) (l : Λ) (i : Fin lam) (a : Λ) : ℝ :=
  if i < k then (if a = w i then 1 else 0) else if i = k then (if a = l then 1 else 0) else 1

omit [Fintype Λ] in
/-- The product of the gates is the indicator of `s_{<k} = w_{<k}` and `s_k = l`. -/
lemma prod_gate (k : Fin lam) (w : Str Λ lam) (l : Λ) (s : Str Λ lam) :
    ∏ i, gate k w l i (s i) =
      if (∀ i : Fin lam, i < k → s i = w i) ∧ s k = l then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    unfold gate
    split_ifs with h1 h2 h3 h4 <;> first | rfl | exact absurd (h.1 i h1) h2 |
      (subst h3; exact absurd h.2 h4)
  · push Not at h
    by_cases hp : ∀ i : Fin lam, i < k → s i = w i
    · refine prod_eq_zero (i := k) (mem_univ _) ?_
      unfold gate
      simp [h hp]
    · push Not at hp
      obtain ⟨i, hi, hne⟩ := hp
      refine prod_eq_zero (i := i) (mem_univ _) ?_
      unfold gate
      simp [hi, hne]

/-- The unnormalised next-letter law after the prefix `w_{<k}`, as a linear map of the law. -/
def nextL (k : Fin lam) (w : Str Λ lam) : (Str Λ lam → ℝ) →ₗ[ℝ] (Λ → ℝ) where
  toFun μ l := ∑ s, (∏ i, gate k w l i (s i)) * μ s
  map_add' μ ν := by funext l; simp [mul_add, sum_add_distrib]
  map_smul' c μ := by funext l; simp [mul_sum, mul_left_comm]

/-- The unnormalised next-letter law. -/
def nextV (μ : Str Λ lam → ℝ) (k : Fin lam) (w : Str Λ lam) : Λ → ℝ := nextL k w μ

/-- The prefix probability. -/
def prefP (μ : Str Λ lam → ℝ) (k : Fin lam) (w : Str Λ lam) : ℝ := ∑ l, nextV μ k w l

lemma nextV_apply (μ : Str Λ lam → ℝ) (k : Fin lam) (w : Str Λ lam) (l : Λ) :
    nextV μ k w l = ∑ s, (if (∀ i : Fin lam, i < k → s i = w i) ∧ s k = l then μ s else 0) := by
  unfold nextV nextL
  simp only [LinearMap.coe_mk, AddHom.coe_mk, prod_gate]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- **The prefix probability** is the mass of the strings with prefix `w_{<k}`. -/
lemma prefP_eq (μ : Str Λ lam → ℝ) (k : Fin lam) (w : Str Λ lam) :
    prefP μ k w = ∑ s, (if ∀ i : Fin lam, i < k → s i = w i then μ s else 0) := by
  unfold prefP
  simp only [nextV_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ∀ i : Fin lam, i < k → s i = w i
  · simp only [and_iff_right h]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact (ite_eq_left_of_eq_true _ _ (eq_true h)).symm
  · simp [h]

lemma nextV_nonneg {μ : Str Λ lam → ℝ} (hμ : ∀ s, 0 ≤ μ s) (k : Fin lam) (w : Str Λ lam) (l : Λ) :
    0 ≤ nextV μ k w l := by
  rw [nextV_apply]
  exact sum_nonneg fun s _ => by split_ifs <;> simp [hμ s]

/-- The gate outside position `k` does not see the letter `l`. -/
def gate0 (k : Fin lam) (w : Str Λ lam) (i : Fin lam) (a : Λ) : ℝ :=
  if i < k then (if a = w i then 1 else 0) else 1

/-- On a pure tensor the next-letter law is a multiple of the factor at `k`. -/
lemma nextL_pureT (k : Fin lam) (w : Str Λ lam) (v : Fin lam → Λ → ℝ) :
    nextL k w (pureT v) = (∏ i ∈ {k}ᶜ, ∑ a, gate0 k w i a * v i a) • v k := by
  funext l
  simp only [nextL, LinearMap.coe_mk, AddHom.coe_mk, pureT, Pi.smul_apply, smul_eq_mul]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => gate k w l i a * v i a), Fintype.prod_eq_mul_prod_compl k]
  have hk : ∑ a, gate k w l k a * v k a = v k l := by
    simp [gate, ite_mul]
  have hi : ∀ i ∈ ({k}ᶜ : Finset (Fin lam)),
      ∑ a, gate k w l i a * v i a = ∑ a, gate0 k w i a * v i a := by
    intro i hi
    have hne : i ≠ k := by simpa using hi
    refine sum_congr rfl fun a _ => ?_
    simp [gate, gate0, hne]
  rw [hk, prod_congr rfl hi, mul_comm]

variable {E} in
/-- **Contracting a legal law with a prefix leaves a vector of `E`.** -/
theorem nextV_mem {μ : Str Λ lam → ℝ} (hμ : StrLegal E lam μ) (k : Fin lam) (w : Str Λ lam) :
    nextV μ k w ∈ E := by
  have hle : tensPow E lam ≤ E.comap (nextL k w) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    change nextL k w (pureT v) ∈ E
    rw [nextL_pureT]
    exact E.smul_mem _ (hv k)
  exact hle hμ

/-! ### The next-letter lemma -/

/-- **The next-letter lemma**: for a legal nonnegative law and a prefix of positive probability,
the conditional next-letter law lies in `p(S)`. -/
theorem next_letter {V : Type*} {rs : List (SRow V)} (P : LetterMap rs Λ)
    (hnn : ∀ z, SatAll rs z → ∀ l, 0 ≤ P.p z l) {μ : Str Λ lam → ℝ} (hμ : StrLegal P.sliceE lam μ)
    (h0 : ∀ s, 0 ≤ μ s) (k : Fin lam) (w : Str Λ lam) (hp : 0 < prefP μ k w) :
    ∃ z, SatAll rs z ∧ P.p z = (prefP μ k w)⁻¹ • nextV μ k w := by
  have hmem : (prefP μ k w)⁻¹ • nextV μ k w ∈
      {v | v ∈ P.sliceE ∧ (∀ l, 0 ≤ v l) ∧ ∑ l, v l = 1} := by
    refine ⟨P.sliceE.smul_mem _ (nextV_mem hμ k w), fun l => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hp.le) (nextV_nonneg h0 k w l)
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hp.ne'
  rw [P.slice_eq hnn] at hmem
  obtain ⟨z, hz, e⟩ := hmem
  exact ⟨z, hz, e⟩

end Lemmata.SparseEquilibria.Exchange
