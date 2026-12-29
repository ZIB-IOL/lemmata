module

public import Lemmata.PolyhedralPPAD.Basic.Normalized

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Matching matrices

Manuscript: Section 2, paragraph "The normalized gap": a matching matrix is a zero-one
partial permutation matrix `M` with `M² = 0`; its nonzero entries `M i j = 1` are directed
pairs `i ← j` (target `i`, source `j`) in which no index occurs twice.

We represent `M` by the partial map `src : ι → Option ι` sending a target to its source.
`apply M x` is the matrix-vector product `M x`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD

/-- A matching matrix, as a partial injective map from targets to sources such that
no source is a target (this is `M² = 0`). -/
structure Matching (ι : Type*) where
  /-- `src i = some j` iff `M i j = 1`. -/
  src : ι → Option ι
  /-- Partial permutation: distinct targets have distinct sources. -/
  inj : ∀ i i' j, src i = some j → src i' = some j → i = i'
  /-- `M² = 0`: a source is never a target. -/
  sq_zero : ∀ i j, src i = some j → src j = none

namespace Matching

variable {ι : Type*}

/-- The matrix-vector product `(M x) i`. -/
def apply (M : Matching ι) (x : ι → ℝ) : ι → ℝ :=
  fun i => match M.src i with
    | none => 0
    | some j => x j

/-- The matrix entry `M i j`. -/
def entry [DecidableEq ι] (M : Matching ι) (i j : ι) : ℝ :=
  if M.src i = some j then 1 else 0

lemma apply_eq_sum [Fintype ι] [DecidableEq ι] (M : Matching ι) (x : ι → ℝ) (i : ι) :
    M.apply x i = ∑ j, M.entry i j * x j := by
  unfold apply entry
  rcases h : M.src i with _ | j
  · simp
  · simp [ite_mul, Finset.sum_ite_eq]

lemma apply_add (M : Matching ι) (x y : ι → ℝ) : M.apply (x + y) = M.apply x + M.apply y := by
  funext i; rcases h : M.src i with _ | j <;> simp [apply, h]

lemma apply_sub (M : Matching ι) (x y : ι → ℝ) : M.apply (x - y) = M.apply x - M.apply y := by
  funext i; rcases h : M.src i with _ | j <;> simp [apply, h]

lemma apply_smul (M : Matching ι) (c : ℝ) (x : ι → ℝ) : M.apply (c • x) = c • M.apply x := by
  funext i; rcases h : M.src i with _ | j <;> simp [apply, h]

lemma apply_zero (M : Matching ι) : M.apply 0 = 0 := by
  funext i; rcases h : M.src i with _ | j <;> simp [apply, h]

/-- `M² = 0` as an operator identity. -/
lemma apply_apply (M : Matching ι) (x : ι → ℝ) : M.apply (M.apply x) = 0 := by
  funext i
  unfold apply
  rcases h : M.src i with _ | j
  · simp
  · simp [M.sq_zero i j h]

/-- The set of targets. -/
def targets [Fintype ι] (M : Matching ι) : Finset ι := univ.filter fun i => (M.src i).isSome

/-- Twice the number of pairs is at most the dimension. -/
lemma two_mul_card_targets_le [Fintype ι] (M : Matching ι) :
    2 * M.targets.card ≤ Fintype.card ι := by
  classical
  -- the source map is an injection from targets into non-targets
  let f : ι → ι := fun i => (M.src i).getD i
  have hmaps : ∀ i ∈ M.targets, f i ∈ univ \ M.targets := by
    intro i hi
    simp only [targets, mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
    simp only [f, hj, Option.getD_some, mem_sdiff, mem_univ, targets, mem_filter, true_and,
      M.sq_zero i j hj, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  have hinj : Set.InjOn f M.targets := by
    intro i hi i' hi' hf
    simp only [coe_filter, targets, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hi'
    simp only [f, hj, hj', Option.getD_some] at hf
    exact M.inj i i' j hj (hf ▸ hj')
  have h := card_le_card_of_injOn f hmaps hinj
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at h
  omega

/-- The bilinear form `uᵀ M x` as a sum over pairs. -/
lemma dot_apply [Fintype ι] (M : Matching ι) (u x : ι → ℝ) :
    dot u (M.apply x) = ∑ i ∈ M.targets, u i * M.apply x i := by
  unfold dot
  rw [← sum_filter_add_sum_filter_not univ fun i => (M.src i).isSome]
  have : ∑ i ∈ univ.filter (fun i => ¬ (M.src i).isSome = true), u i * M.apply x i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [mem_filter, mem_univ, true_and, Option.not_isSome_iff_eq_none] at hi
    simp [apply, hi]
  rw [this, add_zero]
  rfl

/-- `|hᵀ M h| ≤ (|ι| / 2) a²` when `‖h‖_∞ ≤ a` (manuscript, after `eq:gain`). -/
lemma abs_dot_apply_self_le [Fintype ι] (M : Matching ι) {h : ι → ℝ} {a : ℝ}
    (hh : SupLE h a) : |dot h (M.apply h)| ≤ Fintype.card ι / 2 * a ^ 2 := by
  rw [dot_apply]
  have hterm : ∀ i, |h i * M.apply h i| ≤ a ^ 2 := by
    intro i
    have ha : 0 ≤ a := (abs_nonneg _).trans (hh i)
    have h2 : |M.apply h i| ≤ a := by
      rcases hs : M.src i with _ | j
      · simpa [apply, hs] using ha
      · simpa [apply, hs] using hh j
    rw [abs_mul, sq]
    exact mul_le_mul (hh i) h2 (abs_nonneg _) ha
  calc |∑ i ∈ M.targets, h i * M.apply h i| ≤ ∑ i ∈ M.targets, |h i * M.apply h i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ M.targets, a ^ 2 := sum_le_sum fun i _ => hterm i
    _ = M.targets.card * a ^ 2 := by simp
    _ ≤ Fintype.card ι / 2 * a ^ 2 := by
        have := M.two_mul_card_targets_le
        have hc : (M.targets.card : ℝ) ≤ Fintype.card ι / 2 := by
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
          exact_mod_cast (by omega : M.targets.card * 2 ≤ Fintype.card ι)
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg a)

/-- On the cube, `‖M x‖_∞ ≤ 1`. -/
lemma apply_mem_cube {x : ι → ℝ} (M : Matching ι) (hx : x ∈ cube ι) : M.apply x ∈ cube ι := by
  intro i; rcases h : M.src i with _ | j
  · simp [apply, h]
  · simpa [apply, h] using hx j

/-- The source of a target (`i` itself if `i` is not a target). -/
def s (M : Matching ι) (i : ι) : ι := (M.src i).getD i

lemma apply_of_mem_targets [Fintype ι] (M : Matching ι) {i : ι} (hi : i ∈ M.targets)
    (x : ι → ℝ) : M.apply x i = x (M.s i) := by
  simp only [targets, mem_filter, mem_univ, true_and] at hi
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  simp [apply, s, hj]

/-- `uᵀ M x = ∑_{i target} u_i x_{s(i)}`. -/
lemma dot_apply' [Fintype ι] (M : Matching ι) (u x : ι → ℝ) :
    dot u (M.apply x) = ∑ i ∈ M.targets, u i * x (M.s i) := by
  rw [dot_apply]
  exact sum_congr rfl fun i hi => by rw [M.apply_of_mem_targets hi]

lemma s_mem_compl [Fintype ι] (M : Matching ι) {i : ι} (hi : i ∈ M.targets) :
    M.s i ∉ M.targets := by
  simp only [targets, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  simp [s, hj, M.sq_zero i j hj]

lemma s_injOn [Fintype ι] (M : Matching ι) : Set.InjOn M.s M.targets := by
  intro i hi i' hi' h
  simp only [coe_filter, targets, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hi'
  simp only [s, hj, hj', Option.getD_some] at h
  exact M.inj i i' j hj (h ▸ hj')

/-- Targets and their sources are disjoint and the source map is injective, so for a
nonnegative function the sum over targets plus the sum over their sources is at most the
total sum. This is the "disjoint pairs" bookkeeping of the manuscript. -/
lemma sum_targets_add_sum_sources_le [Fintype ι] (M : Matching ι) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ M.targets, c i + ∑ i ∈ M.targets, c (M.s i) ≤ ∑ i, c i := by
  classical
  rw [← sum_image (f := c) (fun i hi i' hi' h => M.s_injOn hi hi' h)]
  have hdisj : Disjoint M.targets (M.targets.image M.s) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi'
    exact M.s_mem_compl hk hi
  rw [← sum_union hdisj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hc i

/-- The transpose `Mᵀ v`. -/
def applyT [Fintype ι] [DecidableEq ι] (M : Matching ι) (v : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, M.entry i j * v i

lemma dot_applyT [Fintype ι] [DecidableEq ι] (M : Matching ι) (v w : ι → ℝ) :
    dot (M.applyT v) w = dot v (M.apply w) := by
  simp only [dot, applyT, apply_eq_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma applyT_add [Fintype ι] [DecidableEq ι] (M : Matching ι) (v w : ι → ℝ) :
    M.applyT (v + w) = M.applyT v + M.applyT w := by
  funext j; simp [applyT, mul_add, sum_add_distrib]

lemma applyT_sub [Fintype ι] [DecidableEq ι] (M : Matching ι) (v w : ι → ℝ) :
    M.applyT (v - w) = M.applyT v - M.applyT w := by
  funext j; simp [applyT, mul_sub, sum_sub_distrib]

lemma applyT_smul [Fintype ι] [DecidableEq ι] (M : Matching ι) (c : ℝ) (v : ι → ℝ) :
    M.applyT (c • v) = c • M.applyT v := by
  funext j; simp [applyT, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- `‖M x‖² = ∑_{i target} x_{s(i)}²`. -/
lemma dot_apply_apply [Fintype ι] (M : Matching ι) (x : ι → ℝ) :
    dot (M.apply x) (M.apply x) = ∑ i ∈ M.targets, x (M.s i) ^ 2 := by
  rw [dot_apply']
  exact sum_congr rfl fun i hi => by rw [M.apply_of_mem_targets hi, sq]

/-- `M Mᵀ v` agrees with `v` on targets. -/
lemma apply_applyT_of_mem [Fintype ι] [DecidableEq ι] (M : Matching ι) (v : ι → ℝ) {i : ι}
    (hi : i ∈ M.targets) : M.apply (M.applyT v) i = v i := by
  rw [M.apply_of_mem_targets hi]
  simp only [applyT, entry]
  simp only [targets, mem_filter, mem_univ, true_and] at hi
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  have hs : M.s i = j := by simp [s, hj]
  rw [hs, sum_eq_single i]
  · simp [hj]
  · intro k _ hk
    have : M.src k ≠ some j := fun h => hk (M.inj k i j h hj)
    simp [this]
  · simp

/-- `‖Mᵀ v‖² = ∑_{i target} v_i²`. -/
lemma dot_applyT_applyT [Fintype ι] [DecidableEq ι] (M : Matching ι) (v : ι → ℝ) :
    dot (M.applyT v) (M.applyT v) = ∑ i ∈ M.targets, v i ^ 2 := by
  rw [dot_applyT, dot_apply]
  exact sum_congr rfl fun i hi => by rw [M.apply_applyT_of_mem v hi, sq]

/-- `⟨Mᵀ v, M a⟩ = 0`, from `M² = 0`. -/
lemma dot_applyT_apply [Fintype ι] [DecidableEq ι] (M : Matching ι) (v a : ι → ℝ) :
    dot (M.applyT v) (M.apply a) = 0 := by
  rw [dot_applyT, M.apply_apply]; simp [dot]

/-- A matching matrix does not increase the Euclidean norm. -/
lemma dot_apply_self_le [Fintype ι] [DecidableEq ι] (N : Matching ι) (x : ι → ℝ) :
    dot (N.apply x) (N.apply x) ≤ dot x x := by
  rw [N.dot_apply_apply]
  calc ∑ i ∈ N.targets, x (N.s i) ^ 2 = ∑ j ∈ N.targets.image N.s, x j ^ 2 :=
        (sum_image (f := fun j => x j ^ 2) fun i hi i' hi' h => N.s_injOn (mem_coe.mpr hi) (mem_coe.mpr hi') h).symm
    _ ≤ ∑ j, x j ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = dot x x := by simp [dot, sq]

lemma l2_apply_le [Fintype ι] [DecidableEq ι] (N : Matching ι) (x : ι → ℝ) :
    l2 (N.apply x) ≤ l2 x := Real.sqrt_le_sqrt (dot_apply_self_le N x)

end Matching

end Lemmata.PolyhedralPPAD
