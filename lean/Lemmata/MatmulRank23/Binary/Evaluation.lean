module

/- Adapted from the workspace BinaryMatmulRank42 project (Apache-2.0)
for order three, with the auxiliary results restricted to this argument. -/

public import Lemmata.MatmulRank23.Binary.Statement
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

abbrev Mat (n : ℕ) := Fin n × Fin n → F₂

/-- Evaluation of one coefficient at a test matrix. -/
def eval {n : ℕ} (a x : Mat n) : F₂ := ∑ i, a i * x i

theorem Decomposes.contract {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) (x : Mat n) (j k : Fin n × Fin n) :
    (∑ s, eval (a s) x * b s j * c s k) =
      if j.2 = k.1 then x (k.2, j.1) else 0 := by
  calc
    _ = ∑ i : Fin n × Fin n, (∑ s, a s i * b s j * c s k) * x i := by
      simp only [eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext s
      ring
    _ = _ := by
      unfold Decomposes at h
      simp only [h]
      by_cases hjk : j.2 = k.1
      · simp only [hjk, true_and, ite_true]
        rw [Finset.sum_eq_single (k.2, j.1)]
        · simp
        · intro i _ hi
          have hn : ¬(i.2 = j.1 ∧ k.2 = i.1) := by
            rintro ⟨h₂, h₁⟩
            exact hi (Prod.ext h₁.symm h₂)
          simp [hn]
        · simp
      · simp [hjk]

/-- Every nonzero test is detected by some coefficient of the decomposition. -/
theorem Decomposes.eval_injective {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) :
    Function.Injective (fun x : Mat n => fun s => eval (a s) x) := by
  intro x y he
  funext i
  have hx := h.contract x (i.2, i.1) (i.1, i.1)
  have hy := h.contract y (i.2, i.1) (i.1, i.1)
  simp at hx hy
  rw [← hx, ← hy]
  congr 1
  funext s
  have hs : eval (a s) x = eval (a s) y := congrFun he s
  rw [hs]

/-- Cyclically permuting the trace factors preserves the decomposition. -/
theorem Decomposes.rotate {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) : Decomposes n r b c a := by
  intro i j k
  have he : (k.2 = i.1 ∧ i.2 = j.1 ∧ j.2 = k.1) ↔
      (i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1) := by tauto
  rw [← if_congr he rfl rfl, ← h k i j]
  apply Finset.sum_congr rfl
  intro s _
  ring

end Lemmata.MatmulRank23.Binary
