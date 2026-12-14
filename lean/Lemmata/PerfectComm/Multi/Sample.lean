module

public import Lemmata.PerfectComm.Multi.Palette

/-! Many multicolorable samples give sparse sets meeting the requested
multiplicities outside a set of small weight. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V S X : Finset α}
  {b t D : ℕ} {p : ℝ} {d : α → ℕ}

lemma many_upper (nn : NN w) (pp : 0 < p) (cap : p ≤ Weighted.mass w V) (xv : X ⊆ V)
    (fail : ∀ C : Palette α b, (∀ i, C i ⊆ X) → p < Weighted.mass w (shortage d X (trim G w p C)))
    (t : ℕ) (S : Finset α) (C : Palette α b) (r : ℕ)
    (sub : ∀ i, C i ⊆ X) (budget : volume w C ≤ r*p) :
    draws w V (feasible G d X C) t S ≤ (2:ℝ)^((b+1)*r) * (Weighted.mass w V-p/2)^t := by
  induction t generalizing S C r with
  | zero =>
    rw [draws,pow_zero,mul_one]
    split
    · exact one_le_pow₀ (by norm_num)
    · positivity
  | succ t ih =>
    let Y := shortage d X (trim G w p C)
    have yv : Y ⊆ V := (filter_subset ..).trans xv
    let Z := (2:ℝ)^((b+1)*r) * (Weighted.mass w V-p/2)^t
    have zn : 0 ≤ Z := by
      have : 0 ≤ Weighted.mass w V - p/2 := by linarith
      unfold Z
      positivity
    have more : p < Weighted.mass w Y := fail C sub
    have point (x) (_ : x ∈ V) : w x * draws w V (feasible G d X C) t (insert x S) ≤
        w x * Z - if x ∈ Y then w x * (Z/2) else 0 := by
      by_cases xy : x ∈ Y
      · have h : draws w V (feasible G d X C) t (insert x S) ≤ Z/2 :=
          halve_many nn pp xy budget (ih (insert x S)) sub cap
        rw [ite_eq_left xy]
        linarith only [mul_le_mul_of_nonneg_left h (nn x)]
      · rw [ite_eq_right xy,sub_zero]
        exact mul_le_mul_of_nonneg_left (ih _ _ _ sub budget) (nn x)
    have filt : (V.filter fun x => x ∈ Y) = Y := by
      ext x
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun h => yv h
    rw [draws]
    apply (sum_le_sum point).trans
    rw [sum_sub_distrib,← sum_filter,filt,← sum_mul,← sum_mul,pow_succ,← mul_assoc ((2:ℝ)^((b+1)*r))]
    change Weighted.mass w V * Z - Weighted.mass w Y * (Z / 2) ≤ Z * (Weighted.mass w V - p/2)
    linarith only [mul_le_mul_of_nonneg_right more.le zn]

def Enough (d : α → ℕ) (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (b : ℕ) (X : Finset α) :=
  ∃ L : Palette α b, (∀ i, L i ⊆ X ∧ Sparse G w (L i) p) ∧
    Weighted.mass w (shortage d X L) ≤ p

theorem cover_of_samples (nn : NN w) (pw : 0 < Weighted.mass w V)
    (pd : 1 ≤ D) (eq : Weighted.mass w V = D*p) (xv : X ⊆ V)
    (often : (Weighted.mass w V - p/4)^trials b D ≤
      draws w V (feasible G d X (fun _ : Fin b => X)) (trials b D) ∅) :
    Enough d G w p b X := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast pd
  have pp := pos_of_mul_pos_right (eq ▸ pw : 0 < (D:ℝ)*p) (by positivity)
  have le : p ≤ Weighted.mass w V := by nlinarith
  by_contra no
  have fail (C : Palette α b) (sub : ∀ i, C i ⊆ X) :
      p < Weighted.mass w (shortage d X (trim G w p C)) := by
    by_contra! small
    exact no ⟨trim G w p C,
      fun i => ⟨(filter_subset ..).trans (sub i),low_sparse nn _ _ _⟩,small⟩
  have budget : volume w (fun _ : Fin b => X) ≤ (↑(b*D):ℝ)*p := by
    rw [volume,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_assoc,← eq]
    exact mul_le_mul_of_nonneg_left (nn.mono xv) (by positivity)
  have low := often.trans (many_upper nn pp le xv fail _ _ _ _ (fun _ => le_rfl) budget)
  exact (test_gap pw pd eq ((b+1)*(b*D))).not_ge low

end Lemmata.PerfectComm.Multi
