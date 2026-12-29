module

public import Lemmata.PolyhedralPPAD.Coding.TensorEnc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Sharpness of eq:rsdist. A minimum-weight line word has exactly k−1
zeros. Its repeated product is a single word of the tensor code, so it
also witnesses sharpness for the larger polytope of axis-line laws. -/

open Finset Polynomial
namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

theorem rs_wt_attained (hk : 0 < k) (hq : k ≤ Fintype.card F) :
    ∃ f : F → F, f ∈ rsCode k ∧ (∃ i, f i ≠ 0) ∧
      wt (fun _ => (1 : ℝ) / Fintype.card F) f = 1 - ((k : ℝ) - 1) / Fintype.card F := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset F)) (n := k-1)
    (by rw [card_univ]; omega)
  let P := ∏ a ∈ s, (X - C a)
  have he (x : F) : P.eval x = 0 ↔ x ∈ s := by
    simp [P,eval_prod,prod_eq_zero_iff,sub_eq_zero]
  refine ⟨fun x => P.eval x,⟨P,?_,fun _ => rfl⟩,?_,?_⟩
  · unfold P
    refine (natDegree_prod_le (s := s) (f := fun a => X - C a)).trans_lt ?_
    simp [hs]
    omega
  · by_contra! h
    have hu : s = univ := eq_univ_of_forall (fun i => (he i).mp (h i))
    rw [hu,card_univ] at hs
    omega
  · have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hx (x : F) : (if P.eval x = 0 then (0 : ℝ) else 1) =
        1 - if x ∈ s then 1 else 0 := by
      by_cases h : x ∈ s <;> simp [he,h]
    unfold wt avg
    simp only [hx,← mul_sum,sum_sub_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,
      mul_one,filter_mem_eq_inter,univ_inter,hs,Nat.cast_sub hk,Nat.cast_one]
    field_simp

lemma wt_product {I : Type} [Fintype I] (μ : I → ℝ) (ν : F → ℝ)
    (u : I → F) (v : F → F) :
    wt (pmeas μ ν) (fun x => v x.2 * u x.1) = wt μ u * wt ν v := by
  unfold wt
  rw [avg_pmeas]
  unfold avg
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0
  · simp [h]
  · simp [mul_eq_zero,h]

theorem TC_wt_attained (hk : 0 < k) (hq : k ≤ Fintype.card F) (n : ℕ) :
    ∃ w : Sites F n → F, w ∈ TC k n ∧ (∃ i, w i ≠ 0) ∧
      wt (unif F n) w = (1 - ((k : ℝ) - 1) / Fintype.card F) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,trivial,⟨(),one_ne_zero⟩,?_⟩
    change wt (fun _ : Unit => 1) (fun _ => (1 : F)) = _
    simp [wt,avg]
  | succ n ih =>
    obtain ⟨u,hu,⟨i,hi⟩,he⟩ := ih
    obtain ⟨v,hv,⟨j,hj⟩,hf⟩ := rs_wt_attained hk hq
    refine ⟨fun x => v x.2 * u x.1,⟨fun y => TC_smul (v y) hu,fun x => ?_⟩,
      ⟨(i,j),mul_ne_zero hj hi⟩,?_⟩
    · simpa only [mul_comm] using rs_smul' hv (u x)
    · rw [pow_succ,← he,← hf]
      exact wt_product _ _ _ _

/-- The distance constant in eq:rsdist is the greatest valid one.
The number of axes can be chosen independently of the degree cutoff. -/
theorem QT_exact (hk : 0 < k) (hq : k ≤ Fintype.card F) (n : ℕ) :
    IsGreatest {d : ℝ | DistConst (unif F n) (QT F k n) d}
      ((1 - ((k : ℝ) - 1) / Fintype.card F) ^ n) := by
  refine ⟨QT_distConst hk (by omega) n,fun d hd => ?_⟩
  obtain ⟨w,hw,⟨i,hi⟩,he⟩ := TC_wt_attained hk hq n
  have h := hd _ (word_mem_QT n hw) i
  have hv (j) : dz (word w j) = if w j = 0 then 0 else 1 := by
    by_cases hj : w j = 0 <;> simp [dz,word,hj,eq_comm (a := (0 : F))]
  rw [← he]
  simpa only [wt,hv,ite_eq_right (fun h => False.elim (hi h)),mul_one] using h

theorem QT_mfd (hk : 0 < k) (hq : k ≤ Fintype.card F) (n : ℕ) :
    mfd (unif F n) (QT F k n) = (1 - ((k : ℝ) - 1) / Fintype.card F) ^ n :=
  (QT_exact hk hq n).csSup_eq

end Lemmata.PolyhedralPPAD.Coding
