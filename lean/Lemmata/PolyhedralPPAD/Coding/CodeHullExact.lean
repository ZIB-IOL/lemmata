module

public import Lemmata.PolyhedralPPAD.Coding.CodeHull

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact distance of a code hull

The paragraph after `thm:tensor` identifies the distance of a linear code hull with the
minimum weighted relative distance. The minimum nonzero weight already computes `mfd`
for any set of words containing a nonzero word. Linearity gives the closure properties
and identifies nonzero words with differences of distinct words.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {I F : Type*} [Fintype I] [Field F] [Fintype F] [DecidableEq F]
  {C : Set (I → F)} {μ : I → ℝ}

omit [Fintype F] in
/-- A single word gives an upper bound by testing at any nonzero coordinate. -/
theorem hull_distConst_le_word_wt {Δ : ℝ} (hΔ : DistConst μ (hull C) Δ)
    {w : I → F} (hw : w ∈ C) (hne : w ≠ 0) : Δ ≤ wt μ w := by
  have hp : word w ∈ hull C :=
    ⟨Unit, inferInstance, fun _ => 1, fun _ => w, fun _ => zero_le_one,
      by simp, fun _ => hw, by simp⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change w i ≠ 0 at hi
  have hdz (j : I) : dz (word w j) = if w j = 0 then 0 else 1 := by
    by_cases hj : w j = 0 <;> simp [dz, word, hj, eq_comm (a := (0 : F))]
  simpa only [wt, hdz, hi, ↓reduceIte, mul_one] using hΔ _ hp i

/-- The hull distance is attained by a nonzero word of least weight. -/
theorem hull_mfd_isLeast (hμ : ∀ i, 0 ≤ μ i) (hC : ∃ w ∈ C, w ≠ 0) :
    IsLeast (wt μ '' {w | w ∈ C ∧ w ≠ 0}) (mfd μ (hull C)) := by
  classical
  let S := {w | w ∈ C ∧ w ≠ 0}
  obtain ⟨w, hw, hmin⟩ := S.toFinite.toFinset.exists_min_image (wt μ)
    (S.toFinite.toFinset_nonempty.mpr hC)
  simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq] at hw hmin
  have hwt : 0 ≤ wt μ w := by
    unfold wt avg
    exact sum_nonneg fun i _ => mul_nonneg (hμ i) (by dsimp only; split <;> simp)
  have hbest : IsGreatest {Δ | DistConst μ (hull C) Δ} (wt μ w) :=
    ⟨hull_distConst hμ hwt (fun v hv hne => hmin v ⟨hv, hne⟩),
      fun _ hΔ => hull_distConst_le_word_wt hΔ hw.1 hw.2⟩
  unfold mfd
  rw [hbest.csSup_eq]
  refine ⟨⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hmin v hv

/-- Numerical form of the minimum nonzero weight formula. -/
theorem hull_mfd (hμ : ∀ i, 0 ≤ μ i) (hC : ∃ w ∈ C, w ≠ 0) :
    mfd μ (hull C) = sInf (wt μ '' {w | w ∈ C ∧ w ≠ 0}) :=
  (hull_mfd_isLeast hμ hC).csInf_eq.symm

/-- For a nonzero linear code the hull is convex, contains zero and is closed under
differences and scalars. Its distance is the minimum weighted distance of distinct words. -/
theorem linearCode_hull_exact {L : Submodule F (I → F)} (hL : L ≠ ⊥) (hμ : ∀ i, 0 ≤ μ i) :
    DiffClosed (hull (L : Set (I → F))) ∧ ScalarClosed (hull (L : Set (I → F))) ∧
      mfd μ (hull (L : Set (I → F))) =
        sInf {d | ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ wt μ (x - y) = d} := by
  refine ⟨hull_diffClosed L.zero_mem (fun _ hx _ hy => L.sub_mem hx hy),
    hull_scalarClosed (fun _ hx t => L.smul_mem t hx), ?_⟩
  rw [hull_mfd hμ (L.ne_bot_iff.mp hL)]
  congr 1
  ext d
  constructor
  · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
    exact ⟨w, hw, 0, L.zero_mem, hne, by rw [sub_zero]⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x - y, ⟨L.sub_mem hx hy, sub_ne_zero.mpr hne⟩, rfl⟩

end Lemmata.PolyhedralPPAD.Coding
