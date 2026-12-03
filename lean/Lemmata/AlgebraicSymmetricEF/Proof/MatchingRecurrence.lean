module

public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingCount

@[expose] public section

/-!
# Recurrences for the numbers of perfect matchings

Let `N(A, B; i)` be the number of perfect matchings of `A ∪ B` with `i` edges between the
disjoint sets `A` and `B`. Counting the pairs of a matching and one of its crossing edges gives
`|A| |B| N(A - w, B - b; i) = (i + 1) N(A, B; i + 1)`, and counting the pairs of a matching and
one of its edges inside `A` gives `|A| (|A| - 1) N(A - w - b, B; i) = (|A| - i) N(A, B; i)`. On
the left the removed vertices are arbitrary, because the permutations that preserve `A` and `B`
act transitively on the pairs of each kind.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*} [DecidableEq V]

theorem swap_mem_of_mem {S : Finset V} {u v x : V} (hu : u ∈ S) (hv : v ∈ S) (hx : x ∈ S) :
    swap u v x ∈ S := by
  by_cases h1 : x = u
  · rw [h1, swap_apply_left]
    exact hv
  · by_cases h2 : x = v
    · rw [h2, swap_apply_right]
      exact hu
    · rwa [swap_apply_of_ne_of_ne h1 h2]

theorem swap_apply_of_notMem {S : Finset V} {u v x : V} (hu : u ∈ S) (hv : v ∈ S)
    (hx : x ∉ S) : swap u v x = x :=
  swap_apply_of_ne_of_ne (fun e => hx (e ▸ hu)) (fun e => hx (e ▸ hv))

variable [Fintype V]

/-- **Crossing edges.** For `w ∈ A` and `b ∈ B`,
`|A| |B| N(A - w, B - b; i) = (i + 1) N(A, B; i + 1)`. -/
theorem cnt_cross {A B : Finset V} (hAB : Disjoint A B) {w b : V} (hw : w ∈ A) (hb : b ∈ B)
    (i : ℕ) :
    A.card * B.card * cnt ((A.erase w).erase b) ((B.erase w).erase b) i =
      (i + 1) * cnt A B (i + 1) := by
  have hnotA : ∀ {x}, x ∈ B → x ∉ A := fun hx hx' => Finset.disjoint_left.mp hAB hx' hx
  have hnotB : ∀ {x}, x ∈ A → x ∉ B := fun hx hx' => Finset.disjoint_left.mp hAB hx hx'
  have hsum : ∑ μ ∈ pm A B ∅ id (i + 1), crossing μ A = (i + 1) * cnt A B (i + 1) := by
    rw [Finset.sum_congr rfl fun μ hμ => (mem_pm.mp hμ).2.1, Finset.sum_const, smul_eq_mul,
      mul_comm]
    rfl
  have hcross : ∀ μ ∈ pm A B ∅ id (i + 1),
      crossing μ A = ∑ a ∈ A, ∑ b' ∈ B, if μ a = b' then 1 else 0 := by
    intro μ hμ
    rw [crossing_eq_filter hAB (mem_pm.mp hμ).1, Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]
  have hterm : ∀ a ∈ A, ∀ b' ∈ B,
      ∑ μ ∈ pm A B ∅ id (i + 1), (if μ a = b' then 1 else 0) =
        cnt ((A.erase w).erase b) ((B.erase w).erase b) i := by
    intro a ha b' hb'
    have hne : a ≠ b' := fun e => hnotB ha (e ▸ hb')
    rw [← Finset.card_filter, card_filter_pair hne (Finset.mem_union_left B ha)
      (Finset.mem_union_right A hb') (Finset.notMem_empty a) (Finset.notMem_empty b') id (i + 1)]
    have hδ : delta A a b' = 1 := by
      simp [delta, ha, hnotA hb']
    rw [hδ, ite_eq_left (by omega), Nat.add_sub_cancel]
    -- the permutation that maps `w` to `a` and `b` to `b'`
    have h1 : (swap w a * swap b b') w = a := by
      rw [Perm.mul_apply, swap_apply_of_notMem hb hb' (hnotB hw), swap_apply_left]
    have h2 : (swap w a * swap b b') b = b' := by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_notMem hw ha (hnotA hb')]
    have hσ := cnt_erase_perm (swap w a * swap b b') (A := A) (B := B)
      (fun x hx => by
        rw [Perm.mul_apply, swap_apply_of_notMem hb hb' (hnotB hx)]
        exact swap_mem_of_mem hw ha hx)
      (fun x hx => by
        rw [Perm.mul_apply, swap_apply_of_notMem hw ha (hnotA (swap_mem_of_mem hb hb' hx))]
        exact swap_mem_of_mem hb hb' hx) w b i
    rw [h1, h2] at hσ
    exact hσ
  rw [← hsum, Finset.sum_congr rfl hcross, Finset.sum_comm]
  have hinner : ∀ a ∈ A, ∑ μ ∈ pm A B ∅ id (i + 1), ∑ b' ∈ B, (if μ a = b' then 1 else 0) =
      B.card * cnt ((A.erase w).erase b) ((B.erase w).erase b) i := by
    intro a ha
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b' hb' => hterm a ha b' hb', Finset.sum_const,
      smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- **Edges inside `A`.** For different `w, b ∈ A`,
`|A| (|A| - 1) N(A - w - b, B; i) = (|A| - i) N(A, B; i)`. -/
theorem cnt_inside {A B : Finset V} (hAB : Disjoint A B) {w b : V} (hw : w ∈ A) (hb : b ∈ A)
    (hne : w ≠ b) (i : ℕ) :
    A.card * (A.card - 1) * cnt ((A.erase w).erase b) ((B.erase w).erase b) i =
      (A.card - i) * cnt A B i := by
  have hnotA : ∀ {x}, x ∈ B → x ∉ A := fun hx hx' => Finset.disjoint_left.mp hAB hx' hx
  have hin : ∀ μ ∈ pm A B ∅ id i, (A.filter fun a => μ a ∈ A).card = A.card - i := by
    intro μ hμ
    have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun a => μ a ∈ A)
    have h2 : crossing μ A = i := (mem_pm.mp hμ).2.1
    unfold crossing at h2
    omega
  have hsum : ∑ μ ∈ pm A B ∅ id i, (A.filter fun a => μ a ∈ A).card =
      (A.card - i) * cnt A B i := by
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hcount : ∀ μ ∈ pm A B ∅ id i, (A.filter fun a => μ a ∈ A).card =
      ∑ a ∈ A, ∑ a' ∈ A.erase a, if μ a = a' then 1 else 0 := by
    intro μ hμ
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne' : μ a ≠ a := ((mem_pm.mp hμ).1.2.1 a (Finset.mem_union_left B ha)).2
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_erase, hne']
  have hterm : ∀ a ∈ A, ∀ a' ∈ A.erase a,
      ∑ μ ∈ pm A B ∅ id i, (if μ a = a' then 1 else 0) =
        cnt ((A.erase w).erase b) ((B.erase w).erase b) i := by
    intro a ha a' ha'
    obtain ⟨hne', ha'A⟩ := Finset.mem_erase.mp ha'
    rw [← Finset.card_filter, card_filter_pair (Ne.symm hne') (Finset.mem_union_left B ha)
      (Finset.mem_union_left B ha'A) (Finset.notMem_empty a) (Finset.notMem_empty a') id i]
    have hδ : delta A a a' = 0 := by
      simp [delta, ha, ha'A]
    rw [hδ, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
    -- the permutation that maps `w` to `a` and `b` to `a'`
    have hxA : swap w a b ∈ A := swap_mem_of_mem hw ha hb
    have hxa : a ≠ swap w a b := by
      intro e
      have := congrArg (swap w a) e
      rw [swap_apply_right, swap_apply_self] at this
      exact hne this
    have h1 : (swap (swap w a b) a' * swap w a) w = a := by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hxa (Ne.symm hne')]
    have h2 : (swap (swap w a b) a' * swap w a) b = a' := by
      rw [Perm.mul_apply, swap_apply_left]
    have hσ := cnt_erase_perm (swap (swap w a b) a' * swap w a) (A := A) (B := B)
      (fun x hx => by
        rw [Perm.mul_apply]
        exact swap_mem_of_mem hxA ha'A (swap_mem_of_mem hw ha hx))
      (fun x hx => by
        rw [Perm.mul_apply, swap_apply_of_notMem hw ha (hnotA hx),
          swap_apply_of_notMem hxA ha'A (hnotA hx)]
        exact hx) w b i
    rw [h1, h2] at hσ
    exact hσ
  rw [← hsum, Finset.sum_congr rfl hcount, Finset.sum_comm]
  have hinner : ∀ a ∈ A,
      ∑ μ ∈ pm A B ∅ id i, ∑ a' ∈ A.erase a, (if μ a = a' then 1 else 0) =
        (A.card - 1) * cnt ((A.erase w).erase b) ((B.erase w).erase b) i := by
    intro a ha
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a' ha' => hterm a ha a' ha', Finset.sum_const,
      smul_eq_mul, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- A matching has at most `|A|` crossing edges. -/
theorem cnt_eq_zero_of_lt {A B : Finset V} {i : ℕ} (h : A.card < i) : cnt A B i = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  have h1 := (mem_pm.mp hμ).2.1
  have h2 := crossing_le μ A
  omega

end Lemmata.AlgebraicSymmetricEF.Proof
