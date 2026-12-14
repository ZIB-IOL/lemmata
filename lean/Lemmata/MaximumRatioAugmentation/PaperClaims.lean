module

public import Lemmata.MaximumRatioAugmentation.Grid

@[expose] public section

/-! Small bridges to the forms in the current manuscript. The three-point
bounds use `n ≥ 2` explicitly; a dimension-one binary cube cannot meet it. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic

/-- The printed `T_m/2` count for a complete run from the prescribed start. -/
theorem printed_half {m N : ℕ} (hm : 12 ≤ m) (y : ℕ → Vertex (printedDim m))
    (start : y 0 = printed m 0)
    (run : FullRun (points (printed m) (H m * stages m)) (cm m) y N) :
    ((90*m^3-3*m : ℕ) : ℝ)/2 ≤ N := by
  obtain ⟨times, atEndpoint, moveCount⟩ := printed_stage_visits hm y start run
  let L := (H m + 1) / 2
  have elapsed : ∀ (i : ℕ) (hi : i ≤ stages m), i*L ≤ times ⟨i, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      let a : Fin (stages m) := ⟨i, by omega⟩
      have h := moveCount a
      change times ⟨i, by omega⟩ + L ≤ times ⟨i+1, by omega⟩ at h
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) L).trans h
  have hN := (elapsed (stages m) le_rfl).trans (atEndpoint (Fin.last _)).1
  have hH : H m ≤ 2*L := by dsimp [L]; omega
  have k := Nat.mul_le_mul_right (stages m) hH
  have h : H m * stages m ≤ 2*N := by
    calc _ ≤ (2*L)*stages m := k
         _ = 2*(stages m * L) := by ring
         _ ≤ _ := Nat.mul_le_mul_left 2 hN
  rw [← (printed_size hm).1, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : H m * stages m ≤ N*2)

private lemma forced_card {n T} {S : Finset (Vertex n)} {c x} (run : ForcedRatioRun S c x T) :
    T+1 ≤ S.card := by
  apply strict_run_card S (fun z => (objective c z : ℝ)) x T run.1
  intro i hi; exact_mod_cast sub_pos.mp (run.2.2.1 i hi).2.1

private lemma forced_nonzero {n T} {S : Finset (Vertex n)} {c x} (run : ForcedRatioRun S c x T) (h:0<T) : c≠0 := by
  intro eq; have step := (run.2.2.1 0 h).2.1; simp [eq,gain,objective] at step

/-- Proposition 3.4 on the three-point domain. If a previously verified
witness has fewer than two moves, the `n`-move cube is more than enough. -/
theorem lower_86_three {n : ℕ} (hn:2≤n) :
    ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      3≤S.card ∧ c≠0 ∧ ForcedRatioRun S c x T ∧ (n:ℝ)*Real.sqrt n/86≤T := by
  obtain ⟨S,c,x,T,run,lower⟩ := lower_all_dimensions n (by omega)
  by_cases ht : 2≤T
  · exact ⟨S,c,x,T,by have := forced_card run; omega,forced_nonzero run (by omega),run,lower⟩
  · have hT : (T:ℝ)≤n := by exact_mod_cast (show T≤n by omega)
    let cube := cube_forced n
    exact ⟨_,_,_,n,by have := forced_card cube; omega,forced_nonzero cube (by omega),cube,lower.trans hT⟩

/-- Proposition 3.6, strict and against every complete real-oracle run from
one designated start, on an instance with at least three feasible points. -/
theorem all_ties_128_three {n : ℕ} (hn:2≤n) :
    ∃ (S : Finset (Vertex n)) (d : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      3≤S.card ∧ d≠0 ∧ ForcedRatioRun S d x T ∧ ∀ (y : ℕ → Vertex n) (N : ℕ),
        y 0=x 0 → (∀ i<N,RealStep S (fun j => (d j:ℝ)) (y i) (y (i+1))) →
        (∀ z∈S,value (fun j => (d j:ℝ)) z≤value (fun j => (d j:ℝ)) (y N)) → (n:ℝ)*Real.sqrt n/128<N := by
  obtain ⟨S,d,x,T,card,ne,h,lower⟩ := lower_86_three hn
  refine ⟨S,d,x,T,card,ne,h,?_⟩
  intro y N start steps last
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pos := mul_pos np (Real.sqrt_pos.mpr np)
  have count := h.length_le_of_terminal_run y N start (fun i hi => real_step_int_iff.mp (steps i hi)) (by simpa using last)
  calc _ < (n:ℝ)*Real.sqrt n/86 := by linarith only [pos]
       _ ≤ T := lower
       _ ≤ _ := by exact_mod_cast count

end Lemmata.MaximumRatioAugmentation.Arithmetic

namespace Lemmata.MaximumRatioAugmentation
open Arithmetic

private lemma full_run_card {n T} {S : Finset (Vertex n)} {d x} (h : FullRun S d x T) : T+1≤S.card := by
  apply strict_run_card S (value (fun j => (d j:ℝ))) x T
  · intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact (h.2.1 i (by omega)).1
  · intro i hi; exact (real_step_int_iff.mpr (h.2.1 i hi)).2.1

/-- Proposition 4.4 on the three-point domain. Costs need no uniqueness
perturbation, and the witness satisfies the strict bound. -/
theorem coefficient_budget_three {n κ : ℕ} (hn:2≤n) (hk:κ≤n) :
    ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      3≤S.card ∧ c≠0 ∧ (∀ j, |c j|≤(2:ℤ)^κ) ∧ FullRun S c x T ∧ (n:ℝ)*Real.sqrt κ/86<T := by
  obtain ⟨S,c,x,T,ne,cap,run,lower⟩ := coefficient_budget_run (by omega) hk
  by_cases ht : 2≤T
  · exact ⟨S,c,x,T,by have := full_run_card run; omega,ne,cap,run,lower⟩
  · obtain ⟨S,c,a,z,cap,path⟩ := unit_blocks n κ
    obtain ⟨x,_,_,hm,hs,ho⟩ := path.to_run
    have g : FullRun S c x n := ⟨hm,fun i hi => real_step_int_iff.mp (hs i hi),by simpa only [value_int,Int.cast_le] using ho⟩
    have he : (T:ℝ)≤n := by exact_mod_cast (show T≤n by omega)
    exact ⟨S,c,x,n,by have := full_run_card g; omega,path.nonzero_of_pos (by omega),cap,g,lower.trans_le he⟩

end Lemmata.MaximumRatioAugmentation

namespace Lemmata.MaximumRatioAugmentation.Approx
open Arithmetic

/-- The first comparison uses the full printed objective (before normalization). -/
theorem printed_score_double {m : ℕ} (hm : 12 ≤ m) (μ : ℝ) :
    score (fun j => (cm m j : ℝ)) μ (printed m 0) (printed m 2) =
      2 * score (fun j => (cm m j : ℝ)) μ (printed m 0) (printed m 1) := by
  have h : 2 ≤ 30*m^2 := by nlinarith [Nat.mul_self_le_mul_self hm]
  have hp : 0 < stages m := by dsimp [stages]; omega
  have hd := first_score_double hm hp (show stages m ≤ 30*m^2-1 from le_rfl) (μ/4)
  dsimp only at hd
  simp only [score, value_int, printed, cm, restored_dist, restored_objective, Int.cast_mul] at hd ⊢
  norm_num at hd ⊢
  nlinarith only [hd]

theorem printed_successor_not_argmax {m : ℕ} (hm : 12 ≤ m) (μ : ℝ) :
    let c := fun j => (cm m j : ℝ)
    0 < score c μ (printed m 0) (printed m 1) →
      score c μ (printed m 0) (printed m 1) < score c μ (printed m 0) (printed m 2) := by
  dsimp only; intro pos; rw [printed_score_double hm μ]; linarith

/-- The same-scale ArgMax remark; holds for any maximizing tie choice. -/
theorem argmax_stability {n : ℕ} (S : Finset (Vertex n)) (c : Fin n → ℝ) (μ : ℝ)
    (nonneg : 0 ≤ μ) (x y : Vertex n)
    (best : ∀ w ∈ S, score c μ x w ≤ score c μ x y) :
    ∀ z ∈ S, score c μ y z ≤ 0 := by
  intro z hz
  have bound : (hamming x z:ℝ) ≤ hamming x y + hamming y z := by exact_mod_cast hamming_triangle x y z
  have opt := best z hz
  unfold score at opt ⊢
  linarith only [opt, mul_le_mul_of_nonneg_left bound nonneg, mul_add μ (hamming x y:ℝ) (hamming y z:ℝ)]

end Lemmata.MaximumRatioAugmentation.Approx
