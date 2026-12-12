module

public import Lemmata.PerfectComm.Iterated.Lift

/-! Ordered sampling with replacement, using unnormalized weights.
The value of an event after t draws is its weight among all sequences.
Taking the set of the draws makes repetitions harmless. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted Iterated
variable {α : Type} {w : α → ℝ} {V S : Finset α} {E : Finset α → Prop}
  {t M : ℕ} {p : ℝ}

def draws (w : α → ℝ) (V : Finset α) (E : Finset α → Prop) :
    ℕ → Finset α → ℝ
  | 0, S => if E S then 1 else 0
  | t+1, S => ∑ x ∈ V, w x * draws w V E t (insert x S)

lemma draws_nn (nn : NN w) (V : Finset α) (E : Finset α → Prop) (t : ℕ) (S : Finset α) :
    0 ≤ draws w V E t S := by
  induction t generalizing S with
  | zero => rw [draws]; split <;> norm_num
  | succ t ih =>
    rw [draws]
    exact sum_nonneg fun x _ => mul_nonneg (nn x) (ih _)

lemma draws_union {ι : Type} (nn : NN w) (I : Finset ι) (H : ι → Finset α → Prop)
    (sub : ∀ T, S ⊆ T → E T → ∃ i ∈ I, H i T) (t : ℕ) :
    draws w V E t S ≤ ∑ i ∈ I, draws w V (H i) t S := by
  induction t generalizing S with
  | zero =>
    by_cases h : E S
    · obtain ⟨i,ii,hi⟩ := sub S le_rfl h
      apply le_trans _ (single_le_sum (f:=fun i => draws w V (H i) 0 S)
        (fun _ _ => draws_nn nn _ _ _ _) ii)
      simp [draws,h,hi]
    · simp only [draws,ite_eq_right h]
      exact sum_nonneg fun i _ => by split <;> norm_num
  | succ t ih =>
    simp only [draws]
    rw [sum_comm (s:=I)]
    apply sum_le_sum
    intro x hx
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih (S:=insert x S)
      (fun T ht => sub T ((subset_insert ..).trans ht))) (nn x)

lemma draws_lower {ok : Finset α → Prop} (nn : NN w) (pp : 0 ≤ p)
    (valid : ∀ S, ok S → E S)
    (step : ∀ S, S.card < M → ok S → ∃ U ⊆ V,
      p ≤ Weighted.mass w U ∧ ∀ x ∈ U, ok (insert x S))
    (good : ok S) (size : S.card + t ≤ M) :
    p^t ≤ draws w V E t S := by
  induction t generalizing S with
  | zero => simp [draws,valid S good]
  | succ t ih =>
    obtain ⟨U,uv,low,ext⟩ := step S (by omega) good
    rw [draws,pow_succ']
    calc
      _ ≤ Weighted.mass w U * p^t := mul_le_mul_of_nonneg_right low (pow_nonneg pp _)
      _ ≤ ∑ x ∈ U, w x * draws w V E t (insert x S) := by
        rw [Weighted.mass,sum_mul]
        apply sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (ih (ext x hx) (by
          have := card_insert_le x S; omega)) (nn x)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg uv
        (fun x _ _ => mul_nonneg (nn x) (draws_nn nn _ _ _ _))

end Lemmata.PerfectComm.Colored
