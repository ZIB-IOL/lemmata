module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-! Scheduling in the flattened sequence of available oracle slots.
Each aligned period has one job, unless its play block (two periods later)
would start before the common threshold. No horizon extension is needed
to compute the schedule. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Finset

/-- Aligned lengths in slots. Smaller level indices are ancestors. -/
structure Service (n : ℕ) where
  period : Fin n → ℕ
  demand : Fin n → ℕ
  first : ℕ
  pos : ∀ i, 0 < period i
  nested : ∀ i j, period i ≤ period j → period i ∣ period j
  load : ∑ i, (demand i : ℝ) / period i ≤ 1

namespace Service
variable {n : ℕ} (S : Service n) {i j : Fin n} {a b t : ℕ}

def start (i : Fin n) (t : ℕ) := t / S.period i * S.period i

theorem start_eq (ha : S.period i ∣ a) (lo : a ≤ t) (hi : t < a + S.period i) :
    S.start i t = a := by
  obtain ⟨k, rfl⟩ := ha
  rw [Nat.mul_comm _ k] at lo hi ⊢
  rw [start, Nat.div_eq_of_lt_le lo (by simpa [Nat.add_mul] using hi)]

def count (f : ℕ → Option (Fin n)) (i : Fin n) (a b : ℕ) :=
  ∑ t ∈ Ico a b, if f t = some i then 1 else 0

def ready (f : ℕ → Option (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => S.first ≤ S.start i t + 2 * S.period i ∧
    count f i (S.start i t) t < S.demand i

def rank (i : Fin n) := S.period i * n + i.val

noncomputable def pick (s : Finset (Fin n)) : Option (Fin n) :=
  if h : s.Nonempty then some (s.exists_min_image S.rank h).choose else none

/-- One step reads only slots strictly before the current slot. -/
noncomputable def step (t : ℕ) (f : ∀ u, u < t → Option (Fin n)) :=
  S.pick (S.ready (fun u => if h : u < t then f u h else none) t)

noncomputable def run : ℕ → Option (Fin n) :=
  Nat.strongRec (motive := fun _ => Option (Fin n)) S.step

theorem run_eq (t : ℕ) : S.run t = S.pick (S.ready S.run t) := by
  unfold run
  rw [Nat.strongRec_eq]
  change S.pick (S.ready (fun u => if _ : u < t then S.run u else none) t) = _
  apply congrArg S.pick
  apply Finset.ext
  intro i
  have he : count (fun u => if _ : u < t then S.run u else none) i (S.start i t) t =
      count S.run i (S.start i t) t := by
    refine sum_congr rfl fun u hu => ?_
    simp only [dite_eq_left (mem_Ico.mp hu).2]
  unfold ready
  rw [mem_filter, mem_filter, he]
  rfl

theorem selected (h : S.run t = some i) :
    S.first ≤ S.start i t + 2 * S.period i ∧
    count S.run i (S.start i t) t < S.demand i ∧
    ∀ j ∈ S.ready S.run t, S.rank i ≤ S.rank j := by
  rw [run_eq, pick] at h
  split at h
  · rename_i hs
    have hm := (exists_min_image _ S.rank hs).choose_spec
    cases Option.some.inj h
    exact ⟨(mem_filter.mp hm.1).2.1, (mem_filter.mp hm.1).2.2, hm.2⟩
  · contradiction

theorem busy (hi : i ∈ S.ready S.run t) :
    ∃ j, S.run t = some j ∧ S.period j ≤ S.period i := by
  have hs : (S.ready S.run t).Nonempty := ⟨i, hi⟩
  obtain ⟨j, hj⟩ : ∃ j, S.run t = some j := by
    rw [run_eq, pick, dite_eq_left hs]
    exact ⟨_, rfl⟩
  refine ⟨j, hj, ?_⟩
  have h := (S.selected hj).2.2 i hi
  unfold rank at h
  by_contra! hlt
  have := Nat.mul_le_mul_right n (show S.period i + 1 ≤ S.period j from hlt)
  rw [Nat.add_mul, one_mul] at this
  omega

theorem count_mono {f : ℕ → Option (Fin n)} (h : b ≤ t) :
    count f i a b ≤ count f i a t :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h) (by intros; omega)

theorem count_le (ha : S.period i ∣ a) (ht : t ≤ a + S.period i) :
    count S.run i a t ≤ S.demand i := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    by_cases h : a ≤ t
    · rw [count, sum_Ico_succ_top h]
      split
      · rename_i he
        have hlt := (S.selected he).2.1
        rw [S.start_eq ha h ht] at hlt
        exact hlt
      · exact (Nat.add_zero _).le.trans (ih (by omega))
    · simp [count, Ico_eq_empty_of_le (show t + 1 ≤ a by omega)]

/-- Bound usage over a union of whole periods, including inactive ones. -/
theorem count_blocks (ha : S.period i ∣ a) (k : ℕ) :
    count S.run i a (a + S.period i * k) ≤ S.demand i * k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ← add_assoc]
    have h := S.count_le (i := i) (dvd_add ha (dvd_mul_right _ k)) le_rfl
    unfold count at *
    rw [← sum_Ico_consecutive _ (Nat.le_add_right a (S.period i * k)) (Nat.le_add_right ..)]
    exact Nat.add_le_add ih h

theorem usage (ha : S.period i ∣ a) (hji : S.period j ≤ S.period i) :
    (count S.run j a (a + S.period i) : ℝ) ≤
      S.demand j / (S.period j : ℝ) * S.period i := by
  obtain ⟨k, hk⟩ := S.nested j i hji
  have h := S.count_blocks ((S.nested j i hji).trans ha) k
  have hp : (S.period j : ℝ) ≠ 0 := by exact_mod_cast (S.pos j).ne'
  rw [hk, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hp]
  exact_mod_cast h

/-- A missed deadline would keep the whole block busy at strictly
less than its capacity, since all competing periods divide this one. -/
theorem finishes (ha : S.period i ∣ a) (hf : S.first ≤ a + 2 * S.period i) :
    count S.run i a (a + S.period i) = S.demand i := by
  apply (S.count_le ha le_rfl).antisymm
  by_contra! hmiss
  let J := univ.filter fun j => S.period j ≤ S.period i
  have hi : i ∈ J := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have full : ∑ j ∈ J, count S.run j a (a + S.period i) = S.period i := by
    unfold count
    rw [sum_comm]
    calc
      _ = ∑ _t ∈ Ico a (a + S.period i), 1 := by
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨lo, up⟩ := mem_Ico.mp ht
        have hr : i ∈ S.ready S.run t := by
          apply mem_filter.mpr
          rw [S.start_eq ha lo up]
          exact ⟨mem_univ _, hf, lt_of_le_of_lt (count_mono up.le) hmiss⟩
        obtain ⟨j, hj, hp⟩ := S.busy hr
        simp [hj, show j ∈ J from mem_filter.mpr ⟨mem_univ _, hp⟩]
      _ = _ := by simp
  have hp : (S.period i : ℝ) ≠ 0 := by exact_mod_cast (S.pos i).ne'
  have bad : (S.period i : ℝ) < S.period i := calc
    _ = ∑ j ∈ J, (count S.run j a (a + S.period i) : ℝ) := by exact_mod_cast full.symm
    _ < ∑ j ∈ J, S.demand j / (S.period j : ℝ) * S.period i := by
      apply sum_lt_sum (fun j hj => S.usage ha (mem_filter.mp hj).2)
      refine ⟨i, hi, ?_⟩
      rw [div_mul_cancel₀ _ hp]
      exact_mod_cast hmiss
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity)
        ((sum_le_sum_of_subset_of_nonneg (subset_univ J) (by intros; positivity)).trans S.load)
  exact lt_irrefl _ bad

/-- At equal periods a child cannot take a slot until all parent calls
in that very period are complete. -/
theorem parent_first (hij : i < j) (he : S.period i = S.period j)
    (hj : S.run t = some j) :
    S.demand i ≤ count S.run i (S.start i t) t := by
  have h := S.selected hj
  have hs : S.start i t = S.start j t := by rw [start, start, he]
  by_contra! hlt
  have hle := h.2.2 i (mem_filter.mpr ⟨mem_univ _, by rw [hs, he]; exact h.1, hlt⟩)
  rw [rank, rank, he] at hle
  omega

end Service
end Lemmata.RollingBallRegret.Unknown
