module

public import Lemmata.PolyhedralPPAD.Coding.CodeHull
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Reed–Solomon codes and their tensor powers

Manuscript: Section 3.2, equation `eq:rsdist`, and Section 4.2 ("The encoding"):
`Δ(Q⊗) = Δ₁^κ` with `Δ₁ = 1 − (κ−1)/q` for the tensor product of Reed–Solomon codes of degree
`< k` on `F_q` with uniform measures and line laws on the axis lines, and
`Δ₁^κ ≥ 1 − κ(κ−1)/q ≥ 7/8` when `q ≥ 8κ²`.

The `n`-fold tensor set `QT k n` lives on `Sites F n = (((Unit × F) × F) × ⋯) × F`; its members
are exactly the site families whose restriction to every axis line in each of the `n`
directions is a mixture of Reed–Solomon words (`hull (rsCode k)`), i.e. carries a law on the
line words with these marginals.
-/

open Finset Polynomial

namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Reed–Solomon code: evaluations on all of `F` of polynomials of degree `< k`. -/
def rsCode (k : ℕ) : Set (F → F) := {f | ∃ P : F[X], P.natDegree < k ∧ ∀ x, f x = P.eval x}

lemma rs_zero {k : ℕ} (hk : 0 < k) : (0 : F → F) ∈ rsCode k := ⟨0, by simpa using hk, by simp⟩

lemma rs_sub {k : ℕ} {f g : F → F} (hf : f ∈ rsCode k) (hg : g ∈ rsCode k) :
    f - g ∈ rsCode k := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P - Q, (natDegree_sub_le P Q).trans_lt (max_lt hP hQ), fun x => by simp [hf, hg]⟩

lemma rs_smul {k : ℕ} {f : F → F} (hf : f ∈ rsCode k) (t : F) : t • f ∈ rsCode k := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨C t * P, (natDegree_C_mul_le t P).trans_lt hP, fun x => by simp [hf]⟩

/-- A nonzero Reed–Solomon word has at most `k − 1` zeros. -/
lemma rs_zeros_le {k : ℕ} {f : F → F} (hf : f ∈ rsCode k) (hne : f ≠ 0) :
    (univ.filter fun x => f x = 0).card ≤ k - 1 := by
  obtain ⟨P, hP, hfP⟩ := hf
  have hP0 : P ≠ 0 := by
    rintro rfl; exact hne (funext fun x => by simp [hfP])
  have hsub : (univ.filter fun x => f x = 0).val ⊆ P.roots := by
    intro x hx
    simp only [Finset.mem_val, mem_filter, mem_univ, true_and] at hx
    exact (mem_roots hP0).mpr (by simpa [IsRoot, ← hfP] using hx)
  have := card_le_degree_of_subset_roots hsub
  omega

/-- Relative weight under the uniform measure: `wt(f) ≥ 1 − (k−1)/q` for nonzero `f`. -/
theorem rs_wt {k : ℕ} {f : F → F} (hf : f ∈ rsCode k) (hne : f ≠ 0) :
    1 - ((k : ℝ) - 1) / Fintype.card F ≤ wt (fun _ => (1 : ℝ) / Fintype.card F) f := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold wt avg
  rw [← mul_sum]
  have hz := rs_zeros_le hf hne
  have hcount : ∑ x, (if f x = 0 then (0:ℝ) else 1)
      = Fintype.card F - (univ.filter fun x => f x = 0).card := by
    have : ∑ x, (if f x = 0 then (0:ℝ) else 1) = ∑ x, (1 - if f x = 0 then (1:ℝ) else 0) :=
      sum_congr rfl fun x _ => by split_ifs <;> norm_num
    rw [this, sum_sub_distrib, sum_boole]; simp
  rw [hcount, one_div, ← div_eq_inv_mul, le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']
  have hk1 : ((univ.filter fun x => f x = 0).card : ℝ) ≤ (k : ℝ) - 1 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; obtain ⟨P, hP, _⟩ := hf; omega
    · have := Nat.cast_le (α := ℝ) |>.mpr hz
      rw [Nat.cast_sub h] at this; simpa using this
  linarith

/-- Iterated site type `Sites F n = (⋯((Unit × F) × F)⋯) × F`. -/
def Sites (F : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Sites F n × F

instance instFintypeSites (F : Type) [Fintype F] : (n : ℕ) → Fintype (Sites F n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ (instFintypeSites F n) _

instance instNonemptySites (F : Type) [Nonempty F] : (n : ℕ) → Nonempty (Sites F n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => @instNonemptyProd _ _ (instNonemptySites F n) _

/-- The `n`-fold tensor set of the Reed–Solomon line-law polytope. -/
def QT (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (n : ℕ) → Set (Fam (Sites F n) F)
  | 0 => {p | ∀ i, IsProb (p i)}
  | n + 1 => tensor (QT F k n) (hull (rsCode k))

/-- Uniform measure on `Sites F n`, as an iterated product measure. -/
noncomputable def unif (F : Type) [Fintype F] : (n : ℕ) → Sites F n → ℝ
  | 0 => fun _ => 1
  | n + 1 => pmeas (unif F n) fun _ => (1 : ℝ) / Fintype.card F

lemma unif_nonneg (n : ℕ) (i : Sites F n) : 0 ≤ unif F n i := by
  induction n with
  | zero => simp [unif]
  | succ n ih => exact mul_nonneg (ih i.1) (by positivity)

/-- `eq:rsdist`, lower bound: the `n`-fold tensor of the RS line laws has distance constant
`Δ₁ⁿ`, `Δ₁ = 1 − (k−1)/q`. -/
theorem QT_distConst {k : ℕ} (hk : 0 < k) (hkq : k ≤ Fintype.card F + 1) (n : ℕ) :
    DistConst (unif F n) (QT F k n) ((1 - ((k : ℝ) - 1) / Fintype.card F) ^ n) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hΔ1 : 0 ≤ 1 - ((k : ℝ) - 1) / Fintype.card F := by
    rw [sub_nonneg, div_le_one hq]
    have : (k : ℝ) ≤ Fintype.card F + 1 := by exact_mod_cast hkq
    linarith
  induction n with
  | zero =>
    intro p hp i
    simp only [unif, avg, one_mul, pow_zero]
    exact single_le_sum (f := fun j => dz (p j))
      (fun j _ => by unfold dz; linarith [(hp j).le_one 0]) (mem_univ i)
  | succ n ih =>
    rw [pow_succ]
    exact tensor_distConst (unif_nonneg n) hΔ1 ih
      (hull_distConst (fun _ => by positivity) hΔ1 fun f hf hne => rs_wt hf hne)

/-- `QT F k n` satisfies the hypotheses of `thm:mfd`. -/
theorem QT_diffClosed {k : ℕ} (hk : 0 < k) (n : ℕ) : DiffClosed (QT F k n) := by
  induction n with
  | zero =>
    refine ⟨fun p hp => hp, ?_, ?_, ?_⟩
    · intro p hp p' hp' s t hs ht hst i
      refine ⟨fun a => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [(hp i).1 a, (hp' i).1 a]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          (hp i).2, (hp' i).2, hst, mul_one]
    · intro i
      refine ⟨fun a => by simp only [word]; split_ifs <;> norm_num, by simp [word]⟩
    · intro p hp p' hp' i
      exact isProb_lawSub (hp i) (hp' i)
  | succ n ih =>
    exact tensor_diffClosed ih (hull_diffClosed (rs_zero hk) fun _ hf _ hg => rs_sub hf hg)

omit [Fintype F] [DecidableEq F] in
/-- Bernoulli: `(1 − (κ−1)/q)^κ ≥ 1 − κ(κ−1)/q`, which is at least `7/8` when `q ≥ 8κ²`. -/
theorem rs_tensor_bound {κ : ℕ} {q : ℝ} (hq : 8 * (κ : ℝ) ^ 2 ≤ q) (hκ : 1 ≤ κ) :
    (7 : ℝ) / 8 ≤ (1 - ((κ : ℝ) - 1) / q) ^ κ := by
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hqpos : 0 < q := by nlinarith
  have hx : -2 ≤ -(((κ : ℝ) - 1) / q) := by
    have : ((κ : ℝ) - 1) / q ≤ 1 := by rw [div_le_one hqpos]; nlinarith
    linarith
  have hb := one_add_mul_le_pow hx κ
  have h1 : (κ : ℝ) * (((κ : ℝ) - 1) / q) ≤ 1 / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ hqpos (by norm_num)]; nlinarith
  have e : 1 + (κ : ℝ) * -(((κ : ℝ) - 1) / q) = 1 - κ * (((κ : ℝ) - 1) / q) := by ring
  rw [← sub_eq_add_neg] at hb
  linarith

end Lemmata.PolyhedralPPAD.Coding
