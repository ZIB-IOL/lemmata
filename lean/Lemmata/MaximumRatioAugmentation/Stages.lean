module

public import Lemmata.MaximumRatioAugmentation.Model

@[expose] public section

/-! Exact counting and uniqueness, including odd stage lengths and the shared endpoint. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic

/-- `H>0`; a tied jump cannot leave the stage containing its source. -/
def Allowed (H i j : ℕ) := (j=i+1 ∨ j=i+2) ∧ i%H + (j-i) ≤ H

def kept (H i : ℕ) := i%H%2=0

def work (H i : ℕ) := i/H*((H+1)/2) + (i%H+1)/2

lemma work_at {H t : ℕ} (μ : ℕ) (hH : 0 < H) (ht : t ≤ H) :
    work H (H*μ+t) = μ*((H+1)/2)+(t+1)/2 := by
  rcases lt_or_eq_of_le ht with h|rfl
  · simp [work,Nat.mul_add_div hH,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
  · rw [← Nat.mul_succ]; simp [work,Nat.mul_div_cancel_left _ hH,Nat.succ_mul]

lemma work_step {H i j : ℕ} (hH : 0<H) (h : Allowed H i j) : work H j ≤ work H i+1 := by
  let t := i%H
  have ht : t < H := Nat.mod_lt _ hH
  have e : H*(i/H)+t = i := Nat.div_add_mod _ _
  have ej : H*(i/H)+(t+(j-i)) = j := by rcases h.1 with h|h <;> omega
  rw [←ej, work_at _ hH h.2, ← e, work_at _ hH ht.le, e]
  rcases h.1 with h|h <;> omega

/-- From an even retained offset either permitted step advances the stage counter exactly once. -/
lemma work_kept_step {H i j : ℕ} (hH : 0<H) (hi : kept H i) (h : Allowed H i j) : work H j=work H i+1 := by
  let t := i%H
  have ht : t<H := Nat.mod_lt _ hH
  have even : t%2=0 := hi
  have e : H*(i/H)+t=i := Nat.div_add_mod _ _
  have ej : H*(i/H)+(t+(j-i))=j := by rcases h.1 with h|h <;> omega
  rw [←ej,work_at _ hH h.2,←e,work_at _ hH ht.le,e]
  rcases h.1 with h|h <;> omega

/-- Every path of permitted moves from zero to the q-th endpoint, not just a greedy path. -/
theorem every_run_count {H q N : ℕ} (hH : 0<H) (path : ℕ → ℕ) (start : path 0=0)
    (stop : path N=H*q) (steps : ∀ i<N, Allowed H (path i) (path (i+1))) :
    q*((H+1)/2) ≤ N := by
  have h (k : ℕ) (hk : k≤N) : work H (path k) ≤ k := by
    induction k with
    | zero => simp [start,work]
    | succ k ih => exact (work_step hH (steps k (by omega))).trans (by have := ih (by omega); omega)
  simpa [stop,work,Nat.mul_div_cancel_left _ hH] using h N le_rfl

lemma kept_at {H t : ℕ} (μ : ℕ) (ht : t≤H) : kept H (H*μ+t) ↔ t=H ∨ t%2=0 := by
  rcases lt_or_eq_of_le ht with h|rfl
  · simp [kept,Nat.mod_eq_of_lt h,ne_of_lt h]
  · simp [kept]

/-- On the stagewise thinned set, precisely one previously maximal move survives. -/
theorem unique_kept_successor {H i : ℕ} (hH : 0<H) (hi : kept H i) :
    ∃! j, Allowed H i j ∧ kept H j := by
  let t := i%H
  have ht : t < H := Nat.mod_lt _ hH
  have hte : t%2=0 := hi
  have e : H*(i/H)+t = i := Nat.div_add_mod _ _
  have step (u : ℕ) (hu : t+u≤H) : kept H (i+u) ↔ t+u=H ∨ (t+u)%2=0 := by
    rw [← e, Nat.add_assoc]; exact kept_at _ hu
  by_cases htwo : t+2≤H
  · refine ⟨i+2, ⟨⟨Or.inr rfl,by simpa [t] using htwo⟩,(step 2 htwo).mpr (.inr (by omega))⟩,?_⟩
    rintro j ⟨hj,hk⟩
    rcases hj.1 with rfl|rfl
    · have := (step 1 (by omega)).mp hk; omega
    · rfl
  · have hend : t+1=H := by omega
    refine ⟨i+1,⟨⟨Or.inl rfl,by simpa [t] using hend.le⟩,(step 1 hend.le).mpr (.inl hend)⟩,?_⟩
    rintro j ⟨hj,-⟩
    have hb := hj.2
    rcases hj.1 with rfl|rfl
    · rfl
    · simp [← show i%H=t from rfl] at hb; omega

/-- A permitted edge cannot straddle a multiple of H. -/
theorem no_skipped_endpoint {H i j μ : ℕ} (hH : 0<H) (h : Allowed H i j)
    (hi : i<H*μ) : j≤H*μ := by
  have hi' : i/H < μ := (Nat.div_lt_iff_lt_mul hH).mpr (by simpa [Nat.mul_comm] using hi)
  have hmul := Nat.mul_le_mul_left H (show i/H+1≤μ by omega)
  rw [Nat.mul_add_one] at hmul
  have he := Nat.div_add_mod i H
  have hb := h.2
  rcases h.1 with h|h <;> omega

end Lemmata.MaximumRatioAugmentation.Arithmetic
