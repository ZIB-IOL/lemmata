module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Hazard

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A label cannot use a branch if its mask includes it or one of the
exceptional rules could need it. Products over distinct branches
factor in expectation even with arbitrary overlap among supports.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k r : ℕ} {F : Finset V} {w : Draw (Role k) F}
  {W : Fin r → Bank V} {A L M : Fin r → Family V}
  {P Q θ ξ δ ρ ν : ℝ} {i : Fin k} {j : Fin r} {z : V}

def ground (N : Finset V) (w : Draw (Role k) F) (i : Fin k) :=
  maskGround N (label w (x i)) (endpoint w i)

def deny (W : Fin r → Bank V) (L : Fin r → Family V) (w : Draw (Role k) F)
    (i : Fin k) (z : V) (R : Finset V) :=
  z ∈ R ∨ ∃ j, special (L j) i w ∧ z ∈ (W j).use R

def denial (N : Finset V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) :=
  7/8 + ∑ j, test (special (L j) i w) * (64*probUse N (W j) z)

lemma denial_nn (N : Finset V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) : 0 ≤ denial N W L w i z :=
  add_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    mul_nonneg (test_nn _) (mul_nonneg (by norm_num) (prob_nn _ _ _)))

lemma deny_prob (N : Finset V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (z : V) :
    ber (ground N w i) (7/8) (fun R => test (deny W L w i z R)) ≤ denial N W L w i z := by
  let f := fun (j : Fin r) R => test (special (L j) i w) * test (z ∈ (W j).use R)
  have h (R : Finset V) : test (deny W L w i z R) ≤ test (z ∈ R) + ∑ j, f j R := by
    have hn (j) (_ : j ∈ univ) : 0 ≤ f j R := mul_nonneg (test_nn _) (test_nn _)
    by_cases hh : deny W L w i z R
    · rw [yes hh]
      rcases hh with hm | ⟨j,hj,hz⟩
      · exact le_add_of_le_of_nonneg (yes hm).ge (sum_nonneg hn)
      · refine le_add_of_nonneg_of_le (test_nn _) (le_trans ?_ (single_le_sum hn (mem_univ j)))
        rw [show f j R = 1 by simp [f,yes hj,yes hz]]
    · rw [no hh]
      exact add_nonneg (test_nn _) (sum_nonneg hn)
  refine (ber_mono (by norm_num) (by norm_num) (fun R _ => h R)).trans ?_
  rw [ber_plus,ber_sum _ f]
  refine add_le_add (ber_hit _ _) (sum_le_sum ?_)
  intro j _
  unfold f
  rw [ber_scale]
  exact mul_le_mul_of_nonneg_left (mask_bound _ _ _ (fun _ => test_nn _)) (test_nn _)

structure Counts (L M : Fin r → Family V) (k b : ℕ) (P Q θ ξ : ℝ) : Prop where
  tp : 0 < θ
  xp : 0 < ξ
  xu : ξ ≤ 1
  pp : 0 ≤ P
  size : 3 ≤ b*θ
  fit : 4*(k:ℝ) ≤ b*ξ
  combined : ∀ j, BranchingLists.bill (L j) θ ≤ P
  wide : ∀ j, BranchingLists.bill (M j) ξ ≤ Q
  sub : ∀ j, L j ⊆ M j

lemma cost_nn (h : 0 ≤ P) (θ : ℝ) (b : ℕ) : 0 ≤ cost P θ b 2 2 :=
  mul_nonneg h (sq_nonneg _)

variable [Nonempty ↥F]

lemma denial_bound (h : Counts L M k F.card P Q θ ξ)
    (hz : ∑ j, probUse N (W j) z ≤ δ)
    (hδ : 7/8 + 64 * cost P θ F.card 2 2 * δ ≤ 15/16) (i : Fin k) :
    avg (fun w : Draw (Role k) F => denial N W L w i z) ≤ 15/16 := by
  unfold denial
  rw [avg_add,avg_const,avg_sum _ (fun j w => test (special (L j) i w) * (64*probUse N (W j) z))]
  refine le_trans (add_le_add le_rfl ?_) hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) (cost_nn h.pp θ F.card)))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [avg_post]
  refine (mul_le_mul_of_nonneg_right (special_prob F h.tp (h.combined j) h.size i)
    (mul_nonneg (by norm_num) (prob_nn _ _ _))).trans ?_
  apply le_of_eq
  ring

lemma denial_prod (h : Counts L M k F.card P Q θ ξ)
    (hz : ∑ j, probUse N (W j) z ≤ δ)
    (hδ : 7/8 + 64 * cost P θ F.card 2 2 * δ ≤ 15/16) (J : Finset (Fin k)) :
    avg (fun w : Draw (Role k) F => ∏ i ∈ J, denial N W L w i z) ≤ (15/16)^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i J hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    simp_rw [mul_comm (denial N W L _ i z)]
    refine (average_product (pair i) (fun w => ∏ j ∈ J, denial N W L w j z)
      (fun w => denial N W L w i z) (15/16)
      (fun _ => prod_nonneg fun _ _ => denial_nn _ _ _ _ _ _) ?_ ?_).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
    · intro w v
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp only [denial,special,Hit,block_out (separate hji)]
    · intro w
      have he (v : Draw (Role k) F) : denial N W L (splice (pair i) w v) i z =
          denial N W L v i z := by simp only [denial,special,Hit,block_in (Subset.refl _)]
      simp only [he]
      exact denial_bound h hz hδ i

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
