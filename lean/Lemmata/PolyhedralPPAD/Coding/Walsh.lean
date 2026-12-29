module

public import Lemmata.PolyhedralPPAD.Coding.Uncertainty
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Walsh concatenation

Manuscript: Section 3.4, Lemma `lem:walsh`.

A *sign system* assigns to every symbol `α ∈ S` a row `χ α : V → ℝ` with orthogonality
`∑_v χ α v · χ β v = |V| · [α = β]`. The expected sign array of a site family is
`W̄(p)(i,v) = ∑_α p_i(α) χ α v`; a word `c` has sign array `W(c)(i,v) = χ (c i) v`.
With normalization by `m = |I| · |V|` and uniform site measure,
`1 − ‖W̄(p)‖²_m = ū(p)`, `⟨W(c),W(c')⟩_m = Pr_i[c_i = c'_i]`, `⟨W(c),W̄(p)⟩_m = E_i p_i(c_i)`.

The concrete system of the manuscript is `binaryWalsh`: `S = V = F₂ᵗ` (the additive group of
`F_q`, `q = 2ᵗ`, after fixing an `F₂`-basis), `χ α v = (−1)^{α·v}`; `binaryWalsh_orth` proves
its orthogonality.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {I S V : Type*} [Fintype I] [Fintype S] [DecidableEq S] [Fintype V]

/-- An orthogonal system of rows. -/
def Orthogonal (χ : S → V → ℝ) : Prop :=
  ∀ α β, ∑ v, χ α v * χ β v = if α = β then (Fintype.card V : ℝ) else 0

/-- Expected sign array of a site family. -/
def Wbar (χ : S → V → ℝ) (p : I → S → ℝ) : I × V → ℝ := fun iv => ∑ α, p iv.1 α * χ α iv.2

/-- Sign array of a word. -/
def Wword (χ : S → V → ℝ) (c : I → S) : I × V → ℝ := fun iv => χ (c iv.1) iv.2

/-- Normalized pairing on `I × V`, `m = |I|·|V|`. -/
noncomputable def mdot (f g : I × V → ℝ) : ℝ :=
  (∑ iv, f iv * g iv) / (Fintype.card I * Fintype.card V)

lemma block_sq (χ : S → V → ℝ) (hχ : Orthogonal χ) (q : S → ℝ) :
    ∑ v, (∑ α, q α * χ α v) ^ 2 = Fintype.card V * ∑ α, q α ^ 2 := by
  unfold Orthogonal at hχ
  calc ∑ v, (∑ α, q α * χ α v) ^ 2 = ∑ v, ∑ α, ∑ β, q α * q β * (χ α v * χ β v) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
    _ = ∑ α, ∑ β, ∑ v, q α * q β * (χ α v * χ β v) := by
        rw [sum_comm]; exact sum_congr rfl fun α _ => sum_comm
    _ = ∑ α, ∑ β, q α * q β * (if α = β then (Fintype.card V : ℝ) else 0) := by
        simp only [← mul_sum, hχ]
    _ = Fintype.card V * ∑ α, q α ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun α _ => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        ring

/-- `lem:walsh`, first identity: `1 − ‖W̄(p)‖²_m = ū(p)` (uniform site measure). -/
theorem walsh_norm (χ : S → V → ℝ) (hχ : Orthogonal χ) (hV : 0 < Fintype.card V)
    (hI : 0 < Fintype.card I) (p : I → S → ℝ) :
    1 - mdot (Wbar χ p) (Wbar χ p) = avg (fun _ => (1 : ℝ) / Fintype.card I) fun i => unc (p i) := by
  have hIr : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hVr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold mdot avg unc Wbar
  rw [Fintype.sum_prod_type]
  simp only [← sq, block_sq χ hχ]
  rw [← mul_sum, ← mul_sum, sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- `lem:walsh`, second identity: `⟨W(c), W(c')⟩_m = Pr_i[c_i = c'_i]`. -/
theorem walsh_agree (χ : S → V → ℝ) (hχ : Orthogonal χ) (hV : 0 < Fintype.card V)
    (c c' : I → S) :
    mdot (Wword χ c) (Wword χ c') = avg (fun _ => (1 : ℝ) / Fintype.card I)
      fun i => if c i = c' i then 1 else 0 := by
  have hVr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold Orthogonal at hχ
  unfold mdot avg Wword
  rw [Fintype.sum_prod_type]
  simp only [hχ, ← mul_sum]
  rw [Finset.sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> field_simp <;> simp

/-- `lem:walsh`, third identity: `⟨W(c), W̄(p)⟩_m = E_i p_i(c_i)`. -/
theorem walsh_corr (χ : S → V → ℝ) (hχ : Orthogonal χ) (hV : 0 < Fintype.card V)
    (c : I → S) (p : I → S → ℝ) :
    mdot (Wword χ c) (Wbar χ p) = avg (fun _ => (1 : ℝ) / Fintype.card I) fun i => p i (c i) := by
  have hVr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  unfold Orthogonal at hχ
  unfold mdot avg Wword Wbar
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  have : ∑ v, χ (c i) v * ∑ α, p i α * χ α v = ∑ α, p i α * ∑ v, χ (c i) v * χ α v := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_congr rfl fun v _ => by ring
  rw [this]
  simp only [hχ, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

/-- The binary characters `(−1)^{α·v}` on `F₂ᵗ`. -/
def binaryWalsh (t : ℕ) : (Fin t → ZMod 2) → (Fin t → ZMod 2) → ℝ :=
  fun α v => ∏ j, if α j * v j = 0 then 1 else -1

lemma bit_sum (a b : ZMod 2) :
    ∑ x : ZMod 2, (if a * x = 0 then (1:ℝ) else -1) * (if b * x = 0 then 1 else -1)
      = if a = b then 2 else 0 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> norm_num

/-- Orthogonality of the binary Walsh rows. -/
theorem binaryWalsh_orth (t : ℕ) : Orthogonal (binaryWalsh t) := by
  intro α β
  unfold binaryWalsh
  have : ∀ v : Fin t → ZMod 2, (∏ j, if α j * v j = 0 then (1:ℝ) else -1) *
      (∏ j, if β j * v j = 0 then (1:ℝ) else -1)
      = ∏ j, (if α j * v j = 0 then (1:ℝ) else -1) * (if β j * v j = 0 then 1 else -1) :=
    fun v => (prod_mul_distrib).symm
  simp only [this]
  rw [← Fintype.prod_sum (f := fun j x => (if α j * x = 0 then (1:ℝ) else -1) *
    (if β j * x = 0 then 1 else -1))]
  simp only [bit_sum]
  by_cases h : α = β
  · subst h; simp [ZMod.card]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ β j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact prod_eq_zero (mem_univ j) (by simp [hj])

end Lemmata.PolyhedralPPAD.Coding
