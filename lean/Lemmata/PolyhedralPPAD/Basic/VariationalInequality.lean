module

public import Lemmata.PolyhedralPPAD.Basic.Matching

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The normalized gap

Manuscript: Section 2, equation `eq:gap` and Problem `prob:vi`.

`gap_P(x;M) = max_{z∈P} ⟨z−x, Mx⟩_n`. We use two equivalent formulations:

* `GapLE P M x ρ` : every feasible comparison gains at most `ρ`
  (`∀ z ∈ P, ⟨z−x,Mx⟩_n ≤ ρ`). This is the predicate used throughout the development:
  it needs no compactness and no attainment of the maximum.
* `gap P M x = sSup {⟨z−x,Mx⟩_n : z ∈ P}`, the manuscript's quantity.

`gap_le_iff_gapLE` proves that the two agree whenever `P` is a nonempty subset of the
cube and `x` lies in the cube (the only situation in which the paper uses `gap`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD

variable {ι : Type*} [Fintype ι]

/-- Normalized gain `⟨z − x, M x⟩_n` of the comparison point `z` at `x`. -/
noncomputable def gain (M : Matching ι) (x z : ι → ℝ) : ℝ := ndot (z - x) (M.apply x)

/-- Unnormalized gain `(z − x)ᵀ M x`. -/
def Gain (M : Matching ι) (x z : ι → ℝ) : ℝ := dot (z - x) (M.apply x)

lemma gain_eq (M : Matching ι) (x z : ι → ℝ) :
    gain M x z = Gain M x z / Fintype.card ι := rfl

/-- The bounded-gap predicate: no feasible comparison gains more than `ρ`. -/
def GapLE (P : Set (ι → ℝ)) (M : Matching ι) (x : ι → ℝ) (ρ : ℝ) : Prop :=
  ∀ z ∈ P, gain M x z ≤ ρ

/-- The manuscript's normalized gap `gap_P(x;M)`. -/
noncomputable def gap (P : Set (ι → ℝ)) (M : Matching ι) (x : ι → ℝ) : ℝ :=
  sSup (gain M x '' P)

/-- A solution of Problem `prob:vi` at threshold `ρ`. -/
def SolvesVI (P : Set (ι → ℝ)) (M : Matching ι) (ρ : ℝ) (x : ι → ℝ) : Prop :=
  x ∈ P ∧ GapLE P M x ρ

/-- On the cube every gain is at most `1/2` (manuscript: `gap ≤ #pairs/n ≤ 1/2`). -/
lemma gain_le_half (M : Matching ι) {x z : ι → ℝ} (hx : x ∈ cube ι) (hz : z ∈ cube ι) :
    gain M x z ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [gain, ndot, h0]
  have hterm : ∀ i, (z - x) i * M.apply x i ≤ 1 := by
    intro i
    have h1 := cube_sub_supLE hx hz i
    have h2 := M.apply_mem_cube hx i
    rw [abs_le] at h1
    nlinarith [h2.1, h2.2]
  have hsum : Gain M x z ≤ M.targets.card := by
    unfold Gain
    rw [Matching.dot_apply]
    calc ∑ i ∈ M.targets, (z - x) i * M.apply x i ≤ ∑ _i ∈ M.targets, (1 : ℝ) :=
          sum_le_sum fun i _ => hterm i
      _ = M.targets.card := by simp
  have hc := M.two_mul_card_targets_le
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  rw [gain_eq, div_le_iff₀ hn]
  have : (M.targets.card : ℝ) * 2 ≤ Fintype.card ι := by exact_mod_cast (by omega)
  linarith

lemma bddAbove_gain {P : Set (ι → ℝ)} (M : Matching ι) {x : ι → ℝ}
    (hP : P ⊆ cube ι) (hx : x ∈ cube ι) : BddAbove (gain M x '' P) :=
  ⟨1 / 2, by rintro _ ⟨z, hz, rfl⟩; exact gain_le_half M hx (hP hz)⟩

/-- Bridge between the manuscript's `gap` and the predicate `GapLE`. -/
theorem gap_le_iff_gapLE {P : Set (ι → ℝ)} (M : Matching ι) {x : ι → ℝ} {ρ : ℝ}
    (hne : P.Nonempty) (hP : P ⊆ cube ι) (hx : x ∈ cube ι) :
    gap P M x ≤ ρ ↔ GapLE P M x ρ := by
  unfold gap GapLE
  rw [csSup_le_iff (bddAbove_gain M hP hx) (hne.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- `GapLE` is monotone in the threshold. -/
lemma GapLE.mono {P : Set (ι → ℝ)} {M : Matching ι} {x : ι → ℝ} {ρ ρ' : ℝ}
    (h : GapLE P M x ρ) (hρ : ρ ≤ ρ') : GapLE P M x ρ' := fun z hz => (h z hz).trans hρ

/-- Problem `prob:vi` instances on `Fin n`: a feasible set and a matching matrix. -/
structure VIInstance where
  /-- Ambient dimension `n`; every coordinate enters the normalization. -/
  n : ℕ
  /-- The feasible polytope `P ⊆ [0,1]^n`. -/
  P : Set (Fin n → ℝ)
  /-- The matching matrix. -/
  M : Matching (Fin n)

end Lemmata.PolyhedralPPAD
