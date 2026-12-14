module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Lean 4.35 port of reusable lemmas from `geoscaling-sidecar/lean/GeometricScaling/` (Basic.lean).
No previous MRA dimension theorem is imported. -/
namespace Lemmata.MaximumRatioAugmentation
abbrev Vertex (m : ℕ) := Fin m → Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

def objective {m : ℕ} (c : Fin m → ℤ) (x : Vertex m) : ℤ :=
  ∑ i, c i * bit (x i)

def hamming {m : ℕ} (x y : Vertex m) : ℕ :=
  ∑ i, if x i = y i then 0 else 1

def gain {m : ℕ} (c : Fin m → ℤ) (y x : Vertex m) : ℤ :=
  objective c x - objective c y

def RatioMax {m : ℕ} (S : Finset (Vertex m)) (c : Fin m → ℤ)
    (y x : Vertex m) : Prop :=
  x ∈ S ∧ 0 < gain c y x ∧
    ∀ z ∈ S, gain c y z * (hamming y x : ℤ) ≤
      gain c y x * (hamming y z : ℤ)

def UniqueRatioMax {m : ℕ} (S : Finset (Vertex m)) (c : Fin m → ℤ)
    (y x : Vertex m) : Prop :=
  x ∈ S ∧ 0 < gain c y x ∧
    ∀ z ∈ S, z ≠ y → z ≠ x →
      gain c y z * (hamming y x : ℤ) <
        gain c y x * (hamming y z : ℤ)

 theorem hamming_le_dimension {m : ℕ} (x y : Vertex m) : hamming x y ≤ m := by
  calc
    hamming x y ≤ ∑ _i : Fin m, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs <;> omega
    _ = m := by simp

 theorem hamming_eq_zero_iff {m : ℕ} (x y : Vertex m) : hamming x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (if x i = y i then 0 else 1 : ℕ) ≤ hamming x y := by
      simpa [hamming] using
        (Finset.single_le_sum (f := fun j : Fin m => if x j = y j then 0 else 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [h] at hi
    split_ifs at hi with he
    · exact he
    · omega
  · rintro rfl
    simp [hamming]

 theorem hamming_pos {m : ℕ} {x y : Vertex m} (h : x ≠ y) : 0 < hamming x y := by
  exact Nat.pos_of_ne_zero (fun hz => h ((hamming_eq_zero_iff x y).mp hz))

lemma hamming_triangle {n : ℕ} (x y z : Vertex n) : hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases x j <;> cases y j <;> cases z j <;> decide

/-- A strictly improving run fits in its actual feasible set, not just the ambient space. -/
lemma strict_run_card {α : Type*} (S : Finset α) (f : α → ℝ) (x : ℕ → α) (T : ℕ)
    (mem : ∀ i ≤ T, x i ∈ S) (step : ∀ i < T, f (x i) < f (x (i+1))) : T+1 ≤ S.card := by
  let p : Fin (T+1) → ↥S := fun i => ⟨x i, mem i (by omega)⟩
  have mono : StrictMono (fun i : Fin (T+1) => f (x i)) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => step i i.isLt)
  have inj : Function.Injective p := fun _ _ h => mono.injective (congrArg (fun w : ↥S => f w.val) h)
  simpa using Fintype.card_le_of_injective p inj

/-- Entry bound for a ratio-comparison row. A common binary starting point
forces both directions into the same coordinatewise orthant. -/
 theorem comparison_entry_bound (x x' y : Bool) (a b m : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ m) (hbm : b ≤ m) :
    |b * (bit x - bit y) - a * (bit x' - bit y)| ≤ m := by
  cases x <;> cases x' <;> cases y <;> simp [bit, abs_le] <;> omega

/-- Cross multiplication preserves comparisons, without division by zero. -/
 theorem compare_ratios_iff (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    u / a ≤ v / b ↔ b * u - a * v ≤ 0 := by
  rw [div_le_div_iff₀ ha hb]
  constructor <;> intro h <;> nlinarith

/-- A maximal ratio takes at least 1/D of the remaining objective gap.
The hypotheses are precisely the optimum comparison, positive improvement,
and the binary distance bounds; this is not a compression assumption. -/
 theorem gap_contraction (gap improvement step optDistance D : ℝ)
    (hgap : 0 ≤ gap) (hg : 0 ≤ improvement) (hs : 1 ≤ step)
    (hd : optDistance ≤ D) (hD : 0 < D)
    (hmax : gap * step ≤ improvement * optDistance) :
    gap - improvement ≤ (1 - 1 / D) * gap := by
  have h1 : gap ≤ gap * step := by nlinarith
  have h2 : improvement * optDistance ≤ improvement * D :=
    mul_le_mul_of_nonneg_left hd hg
  have h3 : gap ≤ improvement * D := le_trans h1 (le_trans hmax h2)
  apply (le_of_mul_le_mul_right ?_ hD)
  calc
    (gap - improvement) * D ≤ gap * D - gap := by nlinarith
    _ = ((1 - 1 / D) * gap) * D := by field_simp

end Lemmata.MaximumRatioAugmentation
