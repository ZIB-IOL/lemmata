module

public import Lemmata.PolyhedralPPAD.Coding.LineStep

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Local rounding

Manuscript: Lemma `lem:round`.

A scope carries a probability law `lam` on its local words `W` whose one-site marginals are the
site laws `p i`. If every site has uncertainty at most `η` and the scope code has relative
distance at least `β > 2η` under a probability measure `ν` on the scope, then the site modes
agree with a single local word on the scope (`scope_rounding`). Applied to every scope
separately this shows that the array of modes is a codeword: no union bound over scopes is
involved, the conclusion is per scope. A predicate on at most `a` sites with a law on its
allowed patterns with the same marginals is satisfied by the modes when `a η < 1`
(`predicate_rounding`). Modes are given by an *arbitrary* selection `m` of maximizers, so no
choice principle is needed to define them.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {I S W : Type*} [Fintype I] [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W]

/-- A mode has probability at least the collision probability `1 − u`. -/
lemma mode_ge {q : S → ℝ} (hq : IsProb q) {m : S} (hm : ∀ a, q a ≤ q m) : 1 - unc q ≤ q m := by
  unfold unc
  have h : ∀ a, q a ^ 2 ≤ q a * q m := fun a => by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hm a) (hq.1 a)
  have := sum_le_sum (s := univ) fun a _ => h a
  rw [← sum_mul, hq.2, one_mul] at this
  linarith

omit [DecidableEq W] in
lemma imageProb_ge (lam : W → ℝ) (hlam : ∀ w, 0 ≤ lam w) (f : W → S) (w : W) :
    lam w ≤ imageProb lam f (f w) := by
  unfold imageProb
  have := single_le_sum (f := fun w' => if f w' = f w then lam w' else 0)
    (fun w' _ => by split_ifs <;> simp [hlam]) (mem_univ w)
  simpa using this

/-- Two distinct symbols cannot both have probability above one half. -/
lemma unique_of_gt_half {q : S → ℝ} (hq : IsProb q) {a b : S} (ha : 1 / 2 < q a)
    (hb : 1 / 2 < q b) : a = b := by
  by_contra hab
  have h := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ {a, b})
    (fun i _ _ => hq.1 i)
  rw [sum_pair hab, hq.2] at h
  linarith

/-- Lemma `lem:round`, scope part: the site modes agree on the scope with a local word. -/
theorem scope_rounding (p : I → S → ℝ) (hp : ∀ i, IsProb (p i)) {η β : ℝ}
    (hunc : ∀ i, unc (p i) ≤ η) (hβ : 2 * η < β)
    (val : W → I → S) (sc : Finset I) (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (hνsc : ∀ i ∉ sc, ν i = 0)
    (lam : W → ℝ) (hlam : IsProb lam)
    (marg : ∀ i ∈ sc, ∀ a, imageProb lam (fun w => val w i) a = p i a)
    (dist : ∀ w w', β * diff w w' ≤ ∑ i, ν i * diff (val w i) (val w' i))
    (m : I → S) (hm : ∀ i a, p i a ≤ p i (m i)) :
    ∃ w, ∀ i ∈ sc, val w i = m i := by
  have hη : 0 ≤ η := by
    obtain ⟨i⟩ : Nonempty I := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hν1
    exact (unc_nonneg' (hp i)).trans (hunc i)
  have hβ0 : 0 < β := by linarith
  -- distance step: `β · u(lam) ≤ ∑ᵢ νᵢ uᵢ(p) ≤ η`
  have hlow := line_lower lam hlam.1 hlam.2 (fun i w => val w i) ν β dist
  have hsum : ∑ i, ν i * unc (imageProb lam fun w => val w i) ≤ η := by
    calc ∑ i, ν i * unc (imageProb lam fun w => val w i) ≤ ∑ i, ν i * η := by
          refine sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ sc
          · have e : imageProb lam (fun w => val w i) = p i := funext (marg i hi)
            rw [e]; exact mul_le_mul_of_nonneg_left (hunc i) (hν i)
          · simp [hνsc i hi]
      _ = η := by rw [← sum_mul, hν1, one_mul]
  have hu : unc lam < 1 / 2 := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨w, hw⟩ := mode_exists hlam.1 hlam.2
  refine ⟨w, fun i hi => ?_⟩
  have h1 : 1 / 2 < p i (val w i) := by
    rw [← marg i hi]
    exact lt_of_lt_of_le (by linarith) (hw.trans (imageProb_ge lam hlam.1 _ w))
  exact unique_of_gt_half (hp i) h1 (h1.trans_le (hm i _))

/-- Lemma `lem:round`, predicate part: a predicate on the sites `T`, `|T| ≤ a`, with a law on
its allowed patterns `W` whose marginals are the site laws, is satisfied by the modes when
`a η < 1`: some allowed pattern of positive mass agrees with the modes on `T`. -/
theorem predicate_rounding (p : I → S → ℝ) (hp : ∀ i, IsProb (p i)) {η : ℝ} {a : ℕ}
    (hunc : ∀ i, unc (p i) ≤ η) (T : Finset I) (hT : T.card ≤ a) (haη : a * η < 1)
    (val : W → I → S) (lam : W → ℝ) (hlam : IsProb lam)
    (marg : ∀ i ∈ T, ∀ s, imageProb lam (fun w => val w i) s = p i s)
    (m : I → S) (hm : ∀ i s, p i s ≤ p i (m i)) :
    ∃ w, 0 < lam w ∧ ∀ i ∈ T, val w i = m i := by
  classical
  by_contra hcon
  push Not at hcon
  -- every pattern of positive mass disagrees with the modes somewhere on `T`
  have hpt : ∀ w, lam w ≤ ∑ i ∈ T, (if val w i = m i then 0 else lam w) := by
    intro w
    rcases (hlam.1 w).eq_or_lt with h0 | hpos
    · rw [← h0]; exact sum_nonneg fun i _ => by split_ifs <;> simp
    · obtain ⟨i, hi, hne⟩ := hcon w hpos
      calc lam w = (if val w i = m i then 0 else lam w) := by simp [hne]
        _ ≤ _ := single_le_sum (f := fun i => if val w i = m i then 0 else lam w)
              (fun j _ => by split_ifs <;> simp [hlam.1 w]) hi
  have htot : (1 : ℝ) ≤ ∑ i ∈ T, (1 - p i (m i)) := by
    calc (1 : ℝ) = ∑ w, lam w := hlam.2.symm
      _ ≤ ∑ w, ∑ i ∈ T, (if val w i = m i then 0 else lam w) := sum_le_sum fun w _ => hpt w
      _ = ∑ i ∈ T, ∑ w, (if val w i = m i then 0 else lam w) := sum_comm
      _ = ∑ i ∈ T, (1 - p i (m i)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [← marg i hi (m i), ← hlam.2]
          unfold imageProb
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun w _ => by split_ifs <;> simp
  have hbound : ∑ i ∈ T, (1 - p i (m i)) ≤ a * η := by
    have hη : ∀ i, 1 - p i (m i) ≤ η := fun i => by
      have := mode_ge (hp i) (hm i); linarith [hunc i]
    calc ∑ i ∈ T, (1 - p i (m i)) ≤ ∑ _i ∈ T, η := sum_le_sum fun i _ => hη i
      _ = T.card * η := by simp
      _ ≤ a * η := by
          rcases le_or_gt 0 η with h | h
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) h
          · -- `η < 0` is impossible when `T` is nonempty, and the sum is empty otherwise
            rcases T.eq_empty_or_nonempty with he | ⟨i, _⟩
            · rw [he, sum_empty] at htot; norm_num at htot
            · exact absurd ((unc_nonneg' (hp i)).trans (hunc i)) (not_le.mpr h)
  linarith

end Lemmata.PolyhedralPPAD.Coding
