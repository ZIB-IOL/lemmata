module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Mean uncertainty and maximum uncertainty

Manuscript: Section 3.1 (`sec:codes`), definitions before `eq:mfd`, and Theorem `thm:mfd`.

A *site family* `p : I → Σ → ℝ` gives a probability law `p i` on the finite abelian group
`Σ` at every site `i`. With a full-support probability measure `μ` on the sites,
* `unc (p i) = 1 − ∑ₐ p i a²` is the probability that two independent draws differ,
* `dz (p i) = 1 − p i 0` is the probability that one draw is nonzero,
* `famSub p p'` is the family of laws of `X_i − X'_i` for *independent* `X_i ∼ p i`,
  `X'_i ∼ p' i`, site by site (no coupling between sites).

`Δ` is a *distance constant* of `Q` if `Δ · d_i(p) ≤ d̄(p)` for all `p ∈ Q` and all `i`, and an
*uncertainty constant* if `Δ · u_i(p) ≤ ū(p)`. The max-fractional distance `Δ_μ(Q)` of
`eq:mfd` is the largest distance constant, and Theorem `thm:mfd` says exactly that the two
sets of constants coincide. For each fixed `η > 0`, restricting the uncertainty bound to
`ū ≤ η` gives the same set of constants (`mfd_iff_below`). For nontrivial `Q` and full
support, `mfd_sup_below` proves the numerical supremum of `max u / ū` over `ū > 0`
and over each `0 < ū < η`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

section General

variable {I S : Type*} [Fintype I] [Fintype S]

/-- A site family (one law on `S` per site, not yet required to be a probability law). -/
abbrev Fam (I S : Type*) := I → S → ℝ

/-- A probability vector on `S`. -/
def IsProb (q : S → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1

/-- Collision complement `1 − ∑ₐ q(a)²`. -/
def unc (q : S → ℝ) : ℝ := 1 - ∑ a, q a ^ 2

/-- `μ`-average of a function on the sites. -/
def avg (μ : I → ℝ) (f : I → ℝ) : ℝ := ∑ i, μ i * f i

lemma IsProb.le_one {q : S → ℝ} (h : IsProb q) (a : S) : q a ≤ 1 :=
  (single_le_sum (f := q) (fun i _ => h.1 i) (mem_univ a)).trans h.2.le

lemma sum_sq_le_one {q : S → ℝ} (h : IsProb q) : ∑ a, q a ^ 2 ≤ 1 := by
  calc ∑ a, q a ^ 2 ≤ ∑ a, q a := sum_le_sum fun a _ => by
        nlinarith [h.1 a, h.le_one a]
    _ = 1 := h.2

lemma unc_nonneg' {q : S → ℝ} (h : IsProb q) : 0 ≤ unc q := by
  unfold unc; linarith [sum_sq_le_one h]

end General

variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- Probability of a nonzero draw. -/
def dz (q : S → ℝ) : ℝ := 1 - q 0

/-- Law of `X − X'` for independent `X ∼ q`, `X' ∼ q'`. -/
def lawSub (q q' : S → ℝ) : S → ℝ := fun c => ∑ x, ∑ y, if x - y = c then q x * q' y else 0

/-- Site-by-site difference of independent draws, `p ⊖ p'`. -/
def famSub (p p' : Fam I S) : Fam I S := fun i => lawSub (p i) (p' i)

/-- The point-mass family of a word `c : I → S`. -/
def word (c : I → S) : Fam I S := fun i a => if a = c i then 1 else 0

/-- Hypotheses of Theorem `thm:mfd`: a convex set of site families, containing the zero word
and closed under differences. -/
structure DiffClosed (Q : Set (Fam I S)) : Prop where
  fam : ∀ p ∈ Q, ∀ i, IsProb (p i)
  convex : Convex ℝ Q
  zero : word 0 ∈ Q
  sub : ∀ p ∈ Q, ∀ p' ∈ Q, famSub p p' ∈ Q

/-- `Δ` is a lower bound for `d̄(p)/max_i d_i(p)` on `Q`. -/
def DistConst (μ : I → ℝ) (Q : Set (Fam I S)) (Δ : ℝ) : Prop :=
  ∀ p ∈ Q, ∀ i, Δ * dz (p i) ≤ avg μ fun j => dz (p j)

/-- `Δ` is a lower bound for `ū(p)/max_i u_i(p)` on the members of `Q` with `ū(p) ≤ η`. -/
def UncConstBelow (μ : I → ℝ) (Q : Set (Fam I S)) (η Δ : ℝ) : Prop :=
  ∀ p ∈ Q, avg μ (fun j => unc (p j)) ≤ η → ∀ i, Δ * unc (p i) ≤ avg μ fun j => unc (p j)

/-- `Δ` is a lower bound for `ū(p)/max_i u_i(p)` on `Q`. -/
def UncConst (μ : I → ℝ) (Q : Set (Fam I S)) (Δ : ℝ) : Prop :=
  ∀ p ∈ Q, ∀ i, Δ * unc (p i) ≤ avg μ fun j => unc (p j)

omit [Fintype I] in
/-- `d(p ⊖ p) = u(p)`. -/
lemma dz_lawSub_self (q : S → ℝ) : dz (lawSub q q) = unc q := by
  unfold dz unc lawSub
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · simp [sq]
  · intro y _ hy; simp [sub_eq_zero, Ne.symm hy]
  · simp

omit [Fintype I] in
/-- `d(p ⊖ c) = 1 − p(c)` for a point mass at `c`. -/
lemma dz_lawSub_point (q : S → ℝ) (c : S) :
    dz (lawSub q fun a => if a = c then 1 else 0) = 1 - q c := by
  unfold dz lawSub
  congr 1
  have inner : ∀ x, (∑ y, if x - y = 0 then q x * (if y = c then (1:ℝ) else 0) else 0)
      = if x = c then q x else 0 := by
    intro x
    rw [sum_eq_single c]
    · by_cases hx : x = c <;> simp [hx, sub_eq_zero]
    · intro y _ hy; simp [hy]
    · simp
  simp only [inner, sum_ite_eq', mem_univ, ite_true]

omit [Fintype I] in
lemma sum_lawSub (q r : S → ℝ) : ∑ c, lawSub q r c = (∑ x, q x) * ∑ y, r y := by
  unfold lawSub
  rw [Finset.sum_comm, sum_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [Finset.sum_ite_eq]

omit [Fintype I] in
/-- The difference of independent draws is a probability law. -/
lemma isProb_lawSub {q r : S → ℝ} (hq : IsProb q) (hr : IsProb r) : IsProb (lawSub q r) :=
  ⟨fun c => sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split_ifs
    · exact mul_nonneg (hq.1 x) (hr.1 y)
    · exact le_rfl, by rw [sum_lawSub, hq.2, hr.2, one_mul]⟩

/-- First half of Theorem `thm:mfd`: a distance constant is an uncertainty constant, and
also bounds the disagreement with any word of `Q`. -/
theorem mfd_forward {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ} {Δ : ℝ}
    (hΔ : DistConst μ Q Δ) :
    UncConst μ Q Δ ∧
    ∀ c, word c ∈ Q → ∀ p ∈ Q, ∀ i,
      Δ * (1 - p i (c i)) ≤ avg μ fun j => 1 - p j (c j) := by
  refine ⟨fun p hp i => ?_, fun c hc p hp i => ?_⟩
  · have h := hΔ _ (hQ.sub p hp p hp) i
    simpa only [famSub, dz_lawSub_self] using h
  · have h := hΔ _ (hQ.sub p hp _ hc) i
    have e : ∀ j, dz (lawSub (p j) (word c j)) = 1 - p j (c j) := fun j =>
      dz_lawSub_point (p j) (c j)
    simpa only [famSub, e] using h

omit [Fintype I] in
/-- Uncertainty of the mixture `α q + (1−α) δ₀`: `u = 2α d − α² e` with
`e = 2d − 1 + ∑ q²`. -/
lemma unc_mix (q : S → ℝ) (hq : ∑ a, q a = 1) (α : ℝ) :
    unc (fun a => α * q a + (1 - α) * (if a = 0 then 1 else 0))
      = 2 * α * dz q - α ^ 2 * (2 * dz q - 1 + ∑ a, q a ^ 2) := by
  unfold unc dz
  have e : ∀ a, (α * q a + (1 - α) * (if a = 0 then (1:ℝ) else 0)) ^ 2
      = α ^ 2 * q a ^ 2 + (if a = 0 then 2 * α * (1 - α) * q a + (1 - α) ^ 2 else 0) := by
    intro a; split_ifs <;> ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Sharpness in `thm:mfd`. A bound at any one fixed positive cutoff on mean
uncertainty suffices to bound the distance ratio on all of `Q`. -/
theorem mfd_reverse_below {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {η Δ : ℝ} (hη : 0 < η)
    (hΔ : UncConstBelow μ Q η Δ) : DistConst μ Q Δ := by
  intro p hp i
  have hP := hQ.fam p hp
  -- the mixtures `p^α = α p + (1 − α) 0`
  let pa : ℝ → Fam I S := fun α j a => α * p j a + (1 - α) * (if a = 0 then 1 else 0)
  have hpaQ : ∀ α, 0 ≤ α → α ≤ 1 → pa α ∈ Q := by
    intro α h0 h1
    have := hQ.convex hp hQ.zero h0 (by linarith : 0 ≤ 1 - α) (by ring)
    convert this using 1
    funext j a
    simp [pa, word]
  set e : I → ℝ := fun j => 2 * dz (p j) - 1 + ∑ a, p j a ^ 2
  have hunc : ∀ α j, unc (pa α j) = 2 * α * dz (p j) - α ^ 2 * e j := fun α j =>
    unc_mix (p j) (hP j).2 α
  have he : ∀ j, |e j| ≤ 3 := by
    intro j
    have h1 := sum_sq_le_one (hP j)
    have h2 : 0 ≤ ∑ a, p j a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
    have h3 := (hP j).le_one 0
    have h4 := (hP j).1 0
    simp only [e, dz, abs_le]; constructor <;> linarith
  have havg_abs : ∀ f : I → ℝ, (∀ j, |f j| ≤ 3) → |avg μ f| ≤ 3 := by
    intro f hf
    unfold avg
    calc |∑ j, μ j * f j| ≤ ∑ j, μ j * 3 := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ => by rw [abs_mul, abs_of_nonneg (hμ j)]; exact
            mul_le_mul_of_nonneg_left (hf j) (hμ j))
      _ = 3 := by rw [← sum_mul, hμ1, one_mul]
  have hdz : ∀ j, 0 ≤ dz (p j) ∧ dz (p j) ≤ 1 := fun j => by
    unfold dz; constructor <;> linarith [(hP j).le_one 0, (hP j).1 0]
  have havg_dz : avg μ (fun j => dz (p j)) ≤ 1 := by
    unfold avg
    calc ∑ j, μ j * dz (p j) ≤ ∑ j, μ j * 1 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdz j).2 (hμ j)
      _ = 1 := by simp [hμ1]
  -- for every small α > 0, `Δ d_i − d̄ ≤ (α/2) (Δ e_i − ē)`
  set K : ℝ := 3 * |Δ| + 3
  apply le_of_forall_pos_le_add
  intro ε hε
  -- Keep the mean below the supplied cutoff as ε tends to zero.
  set α : ℝ := min (η / 3) (min (ε / K) (1 / 4))
  have hK : 0 < K := by positivity
  have hα0 : 0 < α := by positivity
  have hαη : α ≤ η / 3 := min_le_left _ _
  have hα4 : α ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hα1 : α ≤ 1 := by linarith
  have hαK : α * K ≤ ε := by
    have : α ≤ ε / K := (min_le_right _ _).trans (min_le_left _ _)
    calc α * K ≤ ε / K * K := mul_le_mul_of_nonneg_right this hK.le
      _ = ε := by field_simp
  have hsmall : avg μ (fun j => unc (pa α j)) ≤ 3 * α := by
    simp only [hunc]
    unfold avg
    have : ∀ j, μ j * (2 * α * dz (p j) - α ^ 2 * e j) ≤ μ j * (3 * α) := by
      intro j
      refine mul_le_mul_of_nonneg_left ?_ (hμ j)
      have h0 := (abs_le.mp (he j)).1
      have h1 : 2 * α * dz (p j) ≤ 2 * α := by nlinarith [(hdz j).2]
      have h2 : -(α ^ 2 * e j) ≤ 3 * α ^ 2 := by nlinarith [sq_nonneg α]
      have h3 : 3 * α ^ 2 ≤ α := by nlinarith
      linarith
    calc _ ≤ ∑ j, μ j * (3 * α) := sum_le_sum fun j _ => this j
      _ = 3 * α := by rw [← sum_mul, hμ1, one_mul]
  have h := hΔ (pa α) (hpaQ α hα0.le hα1) (hsmall.trans (by linarith)) i
  simp only [hunc] at h
  have hsplit : avg μ (fun j => 2 * α * dz (p j) - α ^ 2 * e j)
      = 2 * α * avg μ (fun j => dz (p j)) - α ^ 2 * avg μ e := by
    unfold avg; rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit] at h
  have hb : Δ * e i - avg μ e ≤ K := by
    have h1 := havg_abs e he
    have h2 : |Δ * e i| ≤ 3 * |Δ| := by rw [abs_mul]; nlinarith [abs_nonneg Δ, he i]
    have := le_abs_self (Δ * e i); have := neg_abs_le (avg μ e)
    linarith
  -- divide by `2α`
  have key : 2 * α * (Δ * dz (p i) - avg μ (fun j => dz (p j))) ≤ α ^ 2 * K := by
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg α)]
  have : Δ * dz (p i) - avg μ (fun j => dz (p j)) ≤ α * K / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h2 : 0 < 2 * α := by positivity
    nlinarith
  linarith

/-- For every positive cutoff separately, the valid constants coincide. -/
theorem mfd_iff_below {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (Δ : ℝ) :
    ∀ η > 0, (DistConst μ Q Δ ↔ UncConstBelow μ Q η Δ) :=
  fun _ hη => ⟨fun h p hp _ => (mfd_forward hQ h).1 p hp, mfd_reverse_below hQ hμ hμ1 hη⟩

/-- The version with a bound supplied simultaneously for all positive cutoffs. -/
theorem mfd_reverse {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {Δ : ℝ}
    (hΔ : ∀ η > 0, UncConstBelow μ Q η Δ) : DistConst μ Q Δ :=
  mfd_reverse_below hQ hμ hμ1 zero_lt_one (hΔ 1 zero_lt_one)

/-- The global distance and uncertainty constants coincide. The second conjunct
tests all positive cutoffs jointly. See `mfd_iff_below` for a single cutoff. -/
theorem mfd_iff {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (Δ : ℝ) :
    (DistConst μ Q Δ ↔ UncConst μ Q Δ) ∧
    (DistConst μ Q Δ ↔ ∀ η > 0, UncConstBelow μ Q η Δ) := by
  have h1 : UncConst μ Q Δ → ∀ η > 0, UncConstBelow μ Q η Δ :=
    fun h _ _ p hp _ i => h p hp i
  exact ⟨⟨fun h => (mfd_forward hQ h).1, fun h => mfd_reverse hQ hμ hμ1 (h1 h)⟩,
    ⟨fun h => h1 (mfd_forward hQ h).1, mfd_reverse hQ hμ hμ1⟩⟩

/-- The max-fractional distance of `eq:mfd`, defined by the supremum of the distance
constants. For a nontrivial difference-closed family and a full-support measure,
this supremum is a positive, valid constant. -/
noncomputable def mfd (μ : I → ℝ) (Q : Set (Fam I S)) : ℝ := sSup {Δ | DistConst μ Q Δ}

/-- The best uncertainty constant. By `mfd_iff` it equals `mfd μ Q`. -/
noncomputable def uncBest (μ : I → ℝ) (Q : Set (Fam I S)) : ℝ := sSup {Δ | UncConst μ Q Δ}

theorem uncBest_eq_mfd {Q : Set (Fam I S)} (hQ : DiffClosed Q) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) : uncBest μ Q = mfd μ Q := by
  unfold uncBest mfd
  congr 1
  ext Δ
  exact ((mfd_iff hQ hμ hμ1 Δ).1).symm

section Ratios

variable [Nonempty I] {Q : Set (Fam I S)} {μ : I → ℝ}

/-- The ratios in `thm:mfd`. The predicate selects the allowed means, and the
denominator is always strictly positive. -/
def uncRatios (μ : I → ℝ) (Q : Set (Fam I S)) (P : ℝ → Prop) : Set ℝ :=
  {r | ∃ p ∈ Q, let u := fun i => unc (p i)
                0 < avg μ u ∧ P (avg μ u) ∧ r = univ.sup' univ_nonempty u / avg μ u}

-- Full support gives a positive admissible constant. A family other than the
-- zero word bounds all admissible constants from above.
private lemma cutoff_greatest (hQ : DiffClosed Q) (hne : Q ≠ {word 0})
    (hμ : ∀ i, 0 < μ i) :
    0 < mfd μ Q ∧ IsGreatest {d | DistConst μ Q d} (mfd μ Q) := by
  obtain ⟨p,hp,i,hi⟩ : ∃ p ∈ Q, ∃ i, 0 < dz (p i) := by
    by_contra! h
    apply hne
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hQ.zero, fun p hp => ?_⟩
    funext i a
    have H := hQ.fam p hp i
    have hz : p i 0 = 1 := le_antisymm (H.le_one 0) (sub_nonpos.mp (h p hp i))
    by_cases ha : a = 0
    · simp [word, ha, hz]
    have hsum := sum_erase_add univ (p i) (mem_univ (0 : S))
    have hle := single_le_sum (f := p i) (fun b _ => H.1 b)
      (mem_erase.mpr ⟨ha, mem_univ a⟩)
    simp only [word, Pi.zero_apply, ite_eq_right ha]
    linarith [H.2, H.1 a]
  have hb : BddAbove {d | DistConst μ Q d} :=
    ⟨avg μ (fun j => dz (p j)) / dz (p i), fun _ hd => (le_div_iff₀ hi).mpr (hd p hp i)⟩
  obtain ⟨k,_,hk⟩ := univ.exists_min_image μ univ_nonempty
  have hk' : DistConst μ Q (μ k) := by
    intro q hq j
    have hn (l) : 0 ≤ dz (q l) := sub_nonneg.mpr ((hQ.fam q hq l).le_one 0)
    exact (mul_le_mul_of_nonneg_right (hk j (mem_univ j)) (hn j)).trans
      (single_le_sum (f := fun l => μ l * dz (q l))
        (fun l _ => mul_nonneg (hμ l).le (hn l)) (mem_univ j))
  refine ⟨(hμ k).trans_le (le_csSup hb hk'), ?_, fun _ hd => le_csSup hb hd⟩
  intro q hq j
  rcases (sub_nonneg.mpr ((hQ.fam q hq j).le_one 0) : 0 ≤ dz (q j)).eq_or_lt with hz | hj
  · change 0 = dz (q j) at hz
    simpa only [← hz, mul_zero] using hk' q hq j
  exact (le_div_iff₀ hj).mp (csSup_le ⟨μ k, hk'⟩ fun d hd =>
    (le_div_iff₀ hj).mpr (hd q hq j))

/-- Quotient form of `thm:mfd`. The supremum is unchanged by any restriction
on the positive mean which admits the interval `(0, η]` for some `η > 0`. -/
theorem mfd_sup_ratios (hQ : DiffClosed Q) (hne : Q ≠ {word 0})
    (hμ : ∀ i, 0 < μ i) (hμ1 : ∑ i, μ i = 1) {P : ℝ → Prop}
    {η : ℝ} (hη : 0 < η) (hP : ∀ a, 0 < a → a ≤ η → P a) :
    sSup (uncRatios μ Q P) = 1 / mfd μ Q := by
  obtain ⟨hm, hg⟩ := cutoff_greatest hQ hne hμ
  have test (d : ℝ) (hd : 0 < d) :
      1 / d ∈ upperBounds (uncRatios μ Q P) ↔ DistConst μ Q d := by
    have div_iff (x : ℝ) {a : ℝ} (ha : 0 < a) : x / a ≤ 1 / d ↔ d * x ≤ a := by
      rw [div_le_div_iff₀ ha hd, one_mul, mul_comm x]
    constructor
    · intro hub
      apply mfd_reverse_below hQ (fun i => (hμ i).le) hμ1 hη
      intro p hp hsmall i
      let u := fun j => unc (p j)
      have hu (j) : 0 ≤ u j := unc_nonneg' (hQ.fam p hp j)
      rcases (hu i).eq_or_lt with hz | hi
      · change d * u i ≤ avg μ u
        rw [← hz, mul_zero]
        exact sum_nonneg fun j _ => mul_nonneg (hμ j).le (hu j)
      have ha : 0 < avg μ u := sum_pos'
        (fun j _ => mul_nonneg (hμ j).le (hu j)) ⟨i, mem_univ i, mul_pos (hμ i) hi⟩
      have ht : univ.sup' univ_nonempty u / avg μ u ≤ 1 / d :=
        hub ⟨p, hp, ha, hP _ ha hsmall, rfl⟩
      exact (mul_le_mul_of_nonneg_left (le_sup' u (mem_univ i)) hd.le).trans
        ((div_iff _ ha).mp ht)
    · rintro h _ ⟨p, hp, ha, _, rfl⟩
      obtain ⟨i, _, e⟩ := exists_mem_eq_sup' univ_nonempty (fun j => unc (p j))
      rw [e]
      exact (div_iff _ ha).mpr ((mfd_forward hQ h).1 p hp i)
  -- A strictly larger constant must fail, so the ratio set has a positive member.
  have hm' : 0 < mfd μ Q + 1 := by positivity
  have bad : ¬ ∀ r ∈ uncRatios μ Q P, r ≤ 1 / (mfd μ Q + 1) := by
    intro h
    have := hg.2 ((test _ hm').mp h)
    linarith
  push Not at bad
  obtain ⟨r, hr, hlt⟩ := bad
  have hsup := isLUB_csSup (show (uncRatios μ Q P).Nonempty from ⟨r, hr⟩)
    ⟨_, (test _ hm).mpr hg.1⟩
  have hs : 0 < sSup (uncRatios μ Q P) :=
    ((one_div_pos.mpr hm').trans hlt).trans_le (hsup.1 hr)
  refine le_antisymm (hsup.2 ((test _ hm).mpr hg.1)) ?_
  have h := (test _ (one_div_pos.mpr hs)).mp (by rw [one_div_one_div]; exact hsup.1)
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hs) (hg.2 h)

/-- The supremum over all positive means and over each fixed interval
`0 < ū < η` equals the reciprocal max-fractional distance. -/
theorem mfd_sup_below (hQ : DiffClosed Q) (hne : Q ≠ {word 0})
    (hμ : ∀ i, 0 < μ i) (hμ1 : ∑ i, μ i = 1) :
    sSup (uncRatios μ Q (fun _ => True)) = 1 / mfd μ Q ∧
    ∀ η > 0, sSup (uncRatios μ Q (fun a => a < η)) = 1 / mfd μ Q := by
  refine ⟨mfd_sup_ratios hQ hne hμ hμ1 zero_lt_one (fun _ _ _ => trivial), fun η hη => ?_⟩
  exact mfd_sup_ratios hQ hne hμ hμ1 (half_pos hη) fun _ _ h => h.trans_lt (half_lt_self hη)

end Ratios

end Lemmata.PolyhedralPPAD.Coding
