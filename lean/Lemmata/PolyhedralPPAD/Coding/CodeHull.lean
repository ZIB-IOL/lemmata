module

public import Lemmata.PolyhedralPPAD.Coding.Tensor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Convex hulls of linear codes

Manuscript: Section 3.2, paragraph after Theorem `thm:tensor`: for a nonzero linear code the
convex hull of its words, in site-law coordinates, is closed under differences and scalars, and
its parameter is the minimum `μ`-weighted relative distance.

`hull C` is the set of mixtures `∑ₖ λₖ word(wₖ)` of words of `C`, indexed by an arbitrary
finite type (this avoids reindexing when two mixtures are combined).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {I F : Type*} [Fintype I] [Field F] [Fintype F] [DecidableEq F]

/-- Mixtures of point-mass families of words of `C`. -/
def hull (C : Set (I → F)) : Set (Fam I F) :=
  {p | ∃ (K : Type) (_ : Fintype K) (lam : K → ℝ) (w : K → I → F),
    (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧ (∀ k, w k ∈ C) ∧ p = ∑ k, lam k • word (w k)}

/-- `μ`-weighted relative weight of a word. -/
def wt (μ : I → ℝ) (c : I → F) : ℝ := avg μ fun i => if c i = 0 then 0 else 1

omit [Fintype I] [Fintype F] in
lemma mix_apply {K : Type} [Fintype K] (lam : K → ℝ) (w : K → I → F) (i : I) (a : F) :
    (∑ k, lam k • word (w k)) i a = ∑ k, lam k * (if a = w k i then 1 else 0) := by
  simp [Finset.sum_apply, word]

/-- The hull consists of site families. -/
lemma hull_isProb {C : Set (I → F)} {p : Fam I F} (hp : p ∈ hull C) (i : I) : IsProb (p i) := by
  obtain ⟨K, _, lam, w, h0, h1, -, rfl⟩ := hp
  refine ⟨fun a => ?_, ?_⟩
  · rw [mix_apply]; exact sum_nonneg fun k _ => mul_nonneg (h0 k) (by split_ifs <;> norm_num)
  · simp only [mix_apply]
    rw [sum_comm]
    simp only [← mul_sum, sum_ite_eq', mem_univ, ite_true, mul_one, h1]

/-- The parameter of the hull is at least the minimum relative weight of the nonzero words. -/
theorem hull_distConst {C : Set (I → F)} {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {Δ : ℝ} (_hΔ : 0 ≤ Δ)
    (hw : ∀ c ∈ C, c ≠ 0 → Δ ≤ wt μ c) : DistConst μ (hull C) Δ := by
  rintro p ⟨K, _, lam, w, h0, h1, hC, rfl⟩ i
  have hdz : ∀ j, dz ((∑ k, lam k • word (w k)) j) = ∑ k, lam k * (if w k j = 0 then 0 else 1) := by
    intro j
    unfold dz
    rw [mix_apply]
    nth_rewrite 1 [← h1]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by
      by_cases h : w k j = 0 <;> simp [h, eq_comm]
  have hwt_nn : ∀ c : I → F, 0 ≤ wt μ c := fun c => by
    unfold wt avg
    exact sum_nonneg fun i _ => mul_nonneg (hμ i) (by dsimp only; split_ifs <;> norm_num)
  simp only [hdz]
  have havg : (avg μ fun j => ∑ k, lam k * (if w k j = 0 then 0 else 1)) = ∑ k, lam k * wt μ (w k) := by
    unfold avg wt avg
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [havg, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases h : w k i = 0
  · simp only [h, ite_true, mul_zero]; exact mul_nonneg (h0 k) (hwt_nn _)
  · have hne : w k ≠ 0 := fun he => h (by simp [he])
    simp only [h, ite_false, mul_one]
    nlinarith [hw _ (hC k) hne, h0 k]

omit [Fintype I] in
lemma lawSub_word (a b : F) :
    lawSub (S := F) (fun s => if s = a then 1 else 0) (fun s => if s = b then 1 else 0)
      = fun s => if s = a - b then 1 else 0 := by
  funext c
  unfold lawSub
  rw [sum_eq_single a, sum_eq_single b]
  · rcases eq_or_ne (a - b) c with h | h
    · subst h; simp
    · simp [h, h.symm]
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; exact sum_eq_zero fun y _ => by simp [hx]
  · simp

omit [Fintype I] in
lemma lawSub_eq_left (q r : F → ℝ) (c : F) :
    lawSub q r c = ∑ x, q x * ∑ y, (if x - y = c then r y else 0) := by
  unfold lawSub
  exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp

omit [Fintype I] in
lemma lawSub_eq_right (q r : F → ℝ) (c : F) :
    lawSub q r c = ∑ y, r y * ∑ x, (if x - y = c then q x else 0) := by
  unfold lawSub
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by split_ifs <;> simp [mul_comm]

omit [Fintype I] [Field F] [DecidableEq F] in
lemma sum_mix_mul {K : Type} [Fintype K] (lam : K → ℝ) (q : K → F → ℝ) (A : F → ℝ) :
    ∑ x, (∑ k, lam k * q k x) * A x = ∑ k, lam k * ∑ x, q k x * A x := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

omit [Fintype I] in
lemma lawSub_sum_left {K : Type} [Fintype K] (lam : K → ℝ) (q : K → F → ℝ) (r : F → ℝ) :
    lawSub (S := F) (∑ k, lam k • q k) r = ∑ k, lam k • lawSub (q k) r := by
  funext c
  have h := sum_mix_mul lam q (fun x => ∑ y, if x - y = c then r y else 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lawSub_eq_left]
  exact h

omit [Fintype I] in
lemma lawSub_sum_right {K : Type} [Fintype K] (lam : K → ℝ) (q : F → ℝ) (r : K → F → ℝ) :
    lawSub (S := F) q (∑ k, lam k • r k) = ∑ k, lam k • lawSub q (r k) := by
  funext c
  have h := sum_mix_mul lam r (fun y => ∑ x, if x - y = c then q x else 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lawSub_eq_right]
  exact h

omit [Fintype I] in
lemma lawSub_mix {K K' : Type} [Fintype K] [Fintype K'] (lam : K → ℝ) (lam' : K' → ℝ)
    (a : K → F) (b : K' → F) :
    lawSub (∑ k, lam k • fun s : F => if s = a k then (1:ℝ) else 0)
      (∑ k', lam' k' • fun s : F => if s = b k' then (1:ℝ) else 0)
      = ∑ kk : K × K', (lam kk.1 * lam' kk.2) • fun s : F => if s = a kk.1 - b kk.2 then (1:ℝ) else 0 := by
  rw [lawSub_sum_left, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [lawSub_sum_right, smul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [lawSub_word, smul_smul]

/-- The hull of an additive subgroup of words is closed under differences. -/
theorem hull_diffClosed {C : Set (I → F)} (h0 : (0 : I → F) ∈ C)
    (hsub : ∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ C) : DiffClosed (hull C) := by
  refine ⟨fun p hp i => hull_isProb hp i, ?_, ?_, ?_⟩
  · rintro p ⟨K, _, lam, w, h0', h1, hC, rfl⟩ p' ⟨K', _, lam', w', h0'', h1', hC', rfl⟩ s t hs ht hst
    refine ⟨K ⊕ K', inferInstance, Sum.elim (fun k => s * lam k) (fun k => t * lam' k),
      Sum.elim w w', ?_, ?_, ?_, ?_⟩
    · rintro (k | k)
      · exact mul_nonneg hs (h0' k)
      · exact mul_nonneg ht (h0'' k)
    · simp [Fintype.sum_sum_type, ← mul_sum, h1, h1', hst]
    · rintro (k | k) <;> simp [hC, hC']
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_sum, mul_smul]
  · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp,
      fun _ => h0, by simp⟩
  · rintro p ⟨K, _, lam, w, h0', h1, hC, rfl⟩ p' ⟨K', _, lam', w', h0'', h1', hC', rfl⟩
    refine ⟨K × K', inferInstance, fun kk => lam kk.1 * lam' kk.2, fun kk => w kk.1 - w' kk.2,
      fun kk => mul_nonneg (h0' _) (h0'' _), ?_, fun kk => hsub _ (hC _) _ (hC' _), ?_⟩
    · rw [Fintype.sum_prod_type]; simp [← mul_sum, ← sum_mul, h1, h1']
    · funext i
      have e1 : (∑ k, lam k • word (w k)) i = ∑ k, lam k • fun s => if s = w k i then 1 else 0 := by
        funext s; simp [Finset.sum_apply, word]
      have e2 : (∑ k, lam' k • word (w' k)) i = ∑ k, lam' k • fun s => if s = w' k i then 1 else 0 := by
        funext s; simp [Finset.sum_apply, word]
      simp only [famSub, e1, e2, lawSub_mix]
      funext s
      simp [Finset.sum_apply, word]

omit [Fintype I] in
lemma lawScale_mix {K : Type} [Fintype K] (c : F) (lam : K → ℝ) (a : K → F) :
    lawScale c (∑ k, lam k • fun s => if s = a k then (1:ℝ) else 0)
      = ∑ k, lam k • fun s => if s = c * a k then 1 else 0 := by
  funext y
  simp only [lawScale, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ x, (if c * x = y then ∑ k, lam k * (if x = a k then (1:ℝ) else 0) else 0)
      = ∑ k, lam k * (if c * x = y ∧ x = a k then 1 else 0) := by
    intro x; by_cases hx : c * x = y <;> simp [hx]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_eq_single (a k)]
  · rcases eq_or_ne (c * a k) y with h | h
    · subst h; simp
    · simp [h, h.symm]
  · intro x _ hx; simp [hx]
  · simp

/-- The hull of a code closed under scalars is closed under scalars. -/
theorem hull_scalarClosed {C : Set (I → F)} (hsc : ∀ c ∈ C, ∀ t : F, t • c ∈ C) :
    ScalarClosed (hull C) := by
  rintro p ⟨K, _, lam, w, h0, h1, hC, rfl⟩ t
  refine ⟨K, inferInstance, lam, fun k => t • w k, h0, h1, fun k => hsc _ (hC k) t, ?_⟩
  funext i
  have e1 : (∑ k, lam k • word (w k)) i = ∑ k, lam k • fun s => if s = w k i then 1 else 0 := by
    funext s; simp [Finset.sum_apply, word]
  simp only [famScale, e1, lawScale_mix]
  funext s
  simp [Finset.sum_apply, word]

/-- The hull is convex. -/
theorem hull_convex (C : Set (I → F)) : Convex ℝ (hull C) := by
  rintro p ⟨K, _, lam, w, h0', h1, hC, rfl⟩ p' ⟨K', _, lam', w', h0'', h1', hC', rfl⟩ s t hs ht hst
  refine ⟨K ⊕ K', inferInstance, Sum.elim (fun k => s * lam k) (fun k => t * lam' k),
    Sum.elim w w', ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact mul_nonneg hs (h0' k)
    · exact mul_nonneg ht (h0'' k)
  · simp [Fintype.sum_sum_type, ← mul_sum, h1, h1', hst]
  · rintro (k | k) <;> simp [hC, hC']
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_sum, mul_smul]

end Lemmata.PolyhedralPPAD.Coding
