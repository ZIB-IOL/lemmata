module

public import Lemmata.RollingBallRegret.Unknown.Inputs
public import Mathlib.Tactic

/-! Final list readout. Each level contributes its frozen half, and
the last level also contributes its retained half. The same weights
are used in the actual and virtual coordinates. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.Grid
open Finset
variable {n m T : ℕ} {U : Units T m} (G : Grid U)

/-- The disjoint union keeps repeated replies as separate entries. -/
abbrev Entries := (Σ i : Fin (G.d + 1), Fin (G.pairs i)) ⊕ Fin (G.pairs G.d)

def level : G.Entries → ℕ
  | .inl p => p.1.val
  | .inr _ => G.d

theorem weight_pos (i : ℕ) : 0 < G.weight i :=
  div_pos (mass_pos i) (by exact_mod_cast G.calls_pos _)

theorem half_mass (i : ℕ) : ∑ _k : Fin (G.pairs i), G.weight i = mass (i + 1) := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : mass i = 2 * mass (i + 1) := (endpoint_mass i).symm
  linarith [G.pair_mass i]

theorem weights_sum : ∑ j : G.Entries, G.weight (G.level j) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [level, half_mass]
  rw [Fin.sum_univ_eq_sum_range (fun i => mass (i + 1))]
  have he (i : ℕ) : mass (i + 1) = mass i - mass (i + 1) := by
    have h : mass i = 2 * mass (i + 1) := (endpoint_mass i).symm
    linarith
  have hh : ∑ i ∈ range (G.d + 1), mass (i + 1) = 1 - mass (G.d + 1) := by
    calc
      _ = ∑ i ∈ range (G.d + 1), (mass i - mass (i + 1)) := sum_congr rfl fun i _ => he i
      _ = _ := by
        have h := sum_range_sub mass (G.d + 1)
        rw [sum_sub_distrib] at h ⊢
        linarith [show mass 0 = 1 by simp [mass]]
  linarith

noncomputable def readout {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : G.Entries → E) :=
  ∑ j, G.weight (G.level j) • x j

theorem readout_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {x : G.Entries → E} (hs : Convex ℝ S) (hx : ∀ j, x j ∈ S) : G.readout x ∈ S :=
  hs.sum_mem (fun j _ => (G.weight_pos (G.level j)).le) G.weights_sum (fun j _ => hx j)

theorem measured {α : Type*} [MeasurableSpace α] {x : α → G.Entries → Space n × Space n}
    (hx : ∀ j, Measurable (fun u => x u j)) : Measurable (fun u => G.readout (x u)) := by
  unfold readout
  exact Finset.measurable_fun_sum _ fun j _ => (hx j).const_smul (G.weight (G.level j))

theorem readout_safe {S : Set (Space n)} {x : G.Entries → Space n × Space n}
    (hx : ∀ j, (x j).1 ∈ S) : (G.readout x).1 ∈ convexHull ℝ S := by
  simp only [readout, Prod.fst_sum, Prod.smul_fst]
  exact G.readout_mem (x := fun j => (x j).1) (convex_convexHull ℝ S)
    (fun j => subset_convexHull ℝ S (hx j))

theorem readout_coupled {S : Set (Space n)} {D b : ℝ} {o : Space n}
    {x : G.Entries → Space n × Space n} (hx : ∀ j, (x j).1 ∈ S)
    (hv : ∀ j, ∃ v, ‖v‖ = 1 ∧ (x j).2 = virtualPoint D b U.a o (x j).1 v) :
    G.readout x ∈ coupled S D b U.a o :=
  G.readout_mem (convex_convexHull ℝ _) (fun j => subset_convexHull ℝ _ ⟨hx j,hv j⟩)

/-- Before freezing, the last retained entries contribute only their
cores. Bounding their displacements independently suffices. -/
theorem freeze {x : G.Entries → Space n × Space n} {y : G.Entries → Space n}
    (hf : ∀ j, y (.inl j) = (x (.inl j)).2)
    (ha : ∀ j, ‖y (.inr j) - (x (.inr j)).2‖ ≤ U.a) :
    ‖G.readout y - (G.readout x).2‖ ≤ U.a * mass G.d / 2 := by
  simp only [readout, Prod.snd_sum, Prod.smul_snd]
  simp only [Fintype.sum_sum_type, hf,
    add_sub_add_left_eq_sub, level]
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k : Fin (G.pairs G.d), G.weight G.d * U.a := by
      refine sum_le_sum fun j _ => ?_
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (G.weight_pos _).le]
      exact mul_le_mul_of_nonneg_left (ha j) (G.weight_pos _).le
    _ = _ := by
      rw [← sum_mul, half_mass]
      have h : mass G.d = 2 * mass (G.d + 1) := (endpoint_mass G.d).symm
      rw [h]
      ring

end Lemmata.RollingBallRegret.Unknown.Grid
