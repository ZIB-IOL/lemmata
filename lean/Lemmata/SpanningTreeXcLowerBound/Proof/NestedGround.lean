module

public import Mathlib

@[expose] public section
/-! Deterministic estimates used after coupling the large grounds by nested prefixes. -/
namespace Lemmata.SpanningTreeXcLowerBound
open scoped BigOperators Classical
noncomputable section

/-- At step i, v i is the globally forbidden fraction in the current ground.
We use a zero-based shift: the actual level is at least i+1. -/
theorem kernel_sum (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hm : Monotone v)
    {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∑ i ∈ Finset.range m, v i * Real.exp (-(c * ((i:ℝ)+1) * v i)) ≤ 1/c := by
  let V (i : ℕ) := ∑ j ∈ Finset.range i, v j
  have step (i : ℕ) : c * (v i * Real.exp (-(c * ((i:ℝ)+1) * v i))) ≤
      Real.exp (-(c * V i)) - Real.exp (-(c * V (i+1))) := by
    have hV : V (i+1) = V i + v i := Finset.sum_range_succ ..
    have bound : V (i+1) ≤ ((i:ℝ)+1) * v i := calc
      _ ≤ ∑ _j ∈ Finset.range (i+1), v i := Finset.sum_le_sum (fun j hj => hm (by simpa using Finset.mem_range.mp hj))
      _ = _ := by simp
    have mono : Real.exp (-(c * ((i:ℝ)+1) * v i)) ≤ Real.exp (-(c * V (i+1))) := by
      apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left bound hc.le]
    have hex := Real.add_one_le_exp (c*v i)
    have hProd : Real.exp (c*v i) * Real.exp (-(c*V (i+1))) = Real.exp (-(c*V i)) := by
      rw [← Real.exp_add, hV]; congr 1; ring
    have hh := mul_le_mul_of_nonneg_right hex (Real.exp_pos (-(c*V (i+1)))).le
    nlinarith [mul_le_mul_of_nonneg_left mono (mul_nonneg hc.le (hv i))]
  have telesc (p : ℕ) : c * (∑ i ∈ Finset.range p, v i * Real.exp (-(c * ((i:ℝ)+1) * v i))) ≤
      1 - Real.exp (-(c*V p)) := by
    induction p with
    | zero => simp [V]
    | succ p ih => rw [Finset.sum_range_succ, mul_add]; linarith [step p]
  apply (le_div_iff₀ hc).mpr
  linarith [telesc m, Real.exp_pos (-(c*V m))]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The non-vacuous intersection of the companions of b in all rows inside R. -/
def targets (A : Finset (Finset α)) (R : Finset α) (b : α) : Finset α :=
  Finset.univ.filter fun a => a ≠ b ∧ (∃ S ∈ A, b ∈ S ∧ S ⊆ R) ∧
    (∀ S ∈ A, b ∈ S → S ⊆ R → a ∈ S)

theorem targets_shrink {A : Finset (Finset α)} {R Q : Finset α} (h : R ⊆ Q) {b : α}
    (occ : ∃ S ∈ A, b ∈ S ∧ S ⊆ R) : targets A Q b ⊆ targets A R b := by
  intro a ha
  simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨ha.1, occ, fun S hS hb hR => ha.2.2 S hS hb (hR.trans h)⟩

/-- The union of eligible labels over the *entire* chain for one opposite hub fits
inside one set of size d. The first occupied time with SMALL positive target set matters. -/
theorem shortlist (A : Finset (Finset α)) (R : ℕ → Finset α) (hR : Monotone R)
    (b : α) (d : ℕ) : ∃ B : Finset α, B.card ≤ d ∧
    ∀ i, (targets A (R i) b).card ≤ d → targets A (R i) b ⊆ B := by
  classical
  let P (i : ℕ) := (targets A (R i) b).Nonempty ∧ (targets A (R i) b).card ≤ d
  by_cases ex : ∃ i, P i
  · let i := Nat.find ex
    obtain ⟨hne,hd⟩ := Nat.find_spec ex
    refine ⟨targets A (R i) b, hd, ?_⟩
    intro j hj a ha
    have hij : i ≤ j := Nat.find_min' ex ⟨⟨a,ha⟩, hj⟩
    obtain ⟨x,hx⟩ := hne
    have occ := ((Finset.mem_filter.mp hx).2).2.1
    exact targets_shrink (hR hij) occ ha
  · exact ⟨∅, by simp, fun i hi a ha => (ex ⟨i, ⟨⟨a,ha⟩, hi⟩⟩).elim⟩

end
end Lemmata.SpanningTreeXcLowerBound
