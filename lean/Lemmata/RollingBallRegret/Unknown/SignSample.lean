module

public import Lemmata.RollingBallRegret.Unknown.SignTail
public import Lemmata.RollingBallRegret.Unknown.Resample
public import Mathlib.Tactic

/-! Count tests by resampling one entire sign word. A test need only
be specified on a nonempty fiber of the bad set, which may itself
already include a conditioning event. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Real Signs Classical Function
open scoped RealInnerProductSpace
variable {α β : Type} [Fintype α] [Fintype β] {p n M : ℕ} {η : ℝ}

theorem resample_fraction [DecidableEq α] [DecidableEq β] [Nonempty β]
    (bad : Finset (α → β)) (b : α)
    (bound : ∀ f : α → β, (univ.filter fun w => update f b w ∈ bad).card * M ≤ Fintype.card β) :
    bad.card * M ≤ Fintype.card (α → β) := by
  by_cases hm : M = 0
  · simp [hm]
  have h := resample_count bad b (Fintype.card β / M)
    (fun f => (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).mpr (bound f))
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := β))
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right M h).trans
  rw [mul_right_comm, mul_comm (Fintype.card (α → β))]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

theorem sign_sample [DecidableEq α] {u : Fin p → Space n} (hu : Orthonormal ℝ u)
    (hp : 0 < p) (hη : 0 ≤ η) (hM : 2 * (M : ℝ) ≤ exp (p * η ^ 2 / 2))
    (bad : Finset (α → Word p)) (b : α)
    (test : ∀ f ∈ bad, ∃ v : Space n, ‖v‖ ≤ 1 ∧
      ∀ g ∈ bad, (∀ a, a ≠ b → g a = f a) → η < |⟪v, signVector u (g b)⟫|) :
    bad.card * M ≤ Fintype.card (α → Word p) := by
  apply resample_fraction bad b
  intro f
  by_cases h : ∃ w, update f b w ∈ bad
  · obtain ⟨w, hw⟩ := h
    obtain ⟨v, hv, hit⟩ := test _ hw
    let s := univ.filter fun y => η < |⟪v, signVector u y⟫|
    have hc : (s.card : ℝ) * (M : ℝ) ≤ Fintype.card (Word p) := by
      have hh := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) s.card)
      have ht : (s.card : ℝ) * exp (p * η ^ 2 / 2) ≤ 2 * Fintype.card (Word p) :=
        signVector_tail hu hp hη hv
      linarith only [hh, ht]
    apply le_trans _ (show s.card * M ≤ Fintype.card (Word p) by exact_mod_cast hc)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simpa using hit _ (mem_filter.mp hy).2 (fun a ha => by simp [update_of_ne ha])
  rw [filter_eq_empty_iff.mpr (fun w _ hw => h ⟨w, hw⟩)]
  simp

/-- Only distinct indices can violate coherence. -/
def conflicts (u : Fin p → Space n) (η : ℝ) (ab : α × α) : Finset (α → Word p) :=
  univ.filter fun f => ab.1 ≠ ab.2 ∧
    η < |⟪signVector u (f ab.1), signVector u (f ab.2)⟫|

def coherent (α : Type) [Fintype α] (u : Fin p → Space n) (η : ℝ) : Finset (α → Word p) :=
  (univ.biUnion (conflicts (α := α) u η))ᶜ

theorem coherent_pair {u : Fin p → Space n} {f : α → Word p} (hf : f ∈ coherent α u η)
    {a b : α} (hne : a ≠ b) : |⟪signVector u (f a), signVector u (f b)⟫| ≤ η := by
  exact le_of_not_gt fun h => mem_compl.mp hf (mem_biUnion.mpr
    ⟨(a,b), mem_univ _, mem_filter.mpr ⟨mem_univ _, hne, h⟩⟩)

theorem incoherent_size (α : Type) [Fintype α] {u : Fin p → Space n} (hu : Orthonormal ℝ u)
    (hp : 0 < p) (hη : 0 ≤ η) (hM : 2 * M * (Fintype.card α : ℝ) ^ 2 ≤ exp (p * η ^ 2 / 2)) :
    ((coherent α u η)ᶜ).card * M ≤ Fintype.card (α → Word p) := by
  let Q := Fintype.card (α × α)
  let A := conflicts (α := α) u η
  have each (ab : α × α) : (A ab).card * (M * Q) ≤ Fintype.card (α → Word p) := by
    apply sign_sample hu hp hη _ _ ab.2
    · intro f _
      refine ⟨signVector u (f ab.1), (signVector_unit hu hp _).le, ?_⟩
      intro g hg he
      obtain ⟨hne, hit⟩ := (mem_filter.mp hg).2
      rw [← he ab.1 hne]
      exact hit
    unfold Q
    rw [Fintype.card_prod]
    push_cast
    linarith
  have hc : (univ.biUnion A).card * M ≤ Fintype.card (α → Word p) := by
    by_cases hz : Q = 0
    · have he : (univ : Finset (α × α)) = ∅ := card_eq_zero.mp (card_univ.trans hz)
      simp [he]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    rw [mul_assoc]
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    exact (sum_le_sum (fun ab _ => each ab)).trans_eq (by
      rw [sum_const, smul_eq_mul, card_univ, mul_comm])
  simpa only [coherent,compl_compl,A] using hc

theorem coherent_size (α : Type) [Fintype α] {u : Fin p → Space n} (hu : Orthonormal ℝ u)
    (hp : 0 < p) (hη : 0 ≤ η) (hM : 4 * (Fintype.card α : ℝ) ^ 2 ≤ exp (p * η ^ 2 / 2)) :
    Fintype.card (α → Word p) ≤ 2 * (coherent α u η).card := by
  have hc := incoherent_size (M := 2) α hu hp hη (by push_cast; linarith)
  rw [card_compl] at hc
  have le := card_le_univ (coherent α u η)
  omega

end Lemmata.RollingBallRegret.Unknown.Tree
