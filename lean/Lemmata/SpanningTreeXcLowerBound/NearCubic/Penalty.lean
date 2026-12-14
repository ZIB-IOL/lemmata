module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Deny

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Turn a small conditional average into an actual support row. Every
free point of the row is denied that branch.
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

def penalty (A : Family V) (W : Bank V) (w : Draw (Role k) F) (i : Fin k) (R : Finset V) :=
  let v := label w (x i)
  if v ∈ W.active then
    test (endpoint w i ∈ W.get v R) + test (Miss A (R ∪ W.get v R) (block (rest i) w))
  else 0

def failures (A : Fin r → Family V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (R : Finset V) :=
  ∑ j, test (special (L j) i w)*penalty (A j) (W j) w i R

def allowance (N : Finset V) (A : Fin r → Family V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) :=
  ∑ j, test (special (L j) i w) * (64*activeCost N (A j) (W j) i w)

lemma penalty_nn (A : Family V) (W : Bank V) (w : Draw (Role k) F) (i : Fin k) (R : Finset V) :
    0 ≤ penalty A W w i R := by
  unfold penalty
  dsimp only
  split
  · exact add_nonneg (test_nn _) (test_nn _)
  · exact le_rfl

lemma failures_nn (A : Fin r → Family V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (R : Finset V) :
    0 ≤ failures A W L w i R := sum_nonneg fun _ _ =>
  mul_nonneg (test_nn _) (penalty_nn _ _ _ _ _)

lemma allowance_nn (N : Finset V) (A : Fin r → Family V) (W : Fin r → Bank V)
    (L : Fin r → Family V) (w : Draw (Role k) F) (i : Fin k) :
    0 ≤ allowance N A W L w i := sum_nonneg fun _ _ =>
  mul_nonneg (test_nn _) (mul_nonneg (by norm_num) (active_nn _ _ _ _ _))

lemma failures_bound (hw : Function.Injective (value w))
    (N : Finset V) (A : Fin r → Family V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (i : Fin k) :
    ber (ground N w i) (7/8) (failures A W L w i) ≤ allowance N A W L w i := by
  unfold failures
  rw [ber_sum _ (fun j R => test (special (L j) i w)*penalty (A j) (W j) w i R)]
  apply sum_le_sum
  intro j _
  rw [ber_scale]
  apply mul_le_mul_of_nonneg_left _ (test_nn _)
  refine (mask_bound _ _ _ (penalty_nn (A j) (W j) w i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcard : (block (rest i) w).card = (rest i).card := card_image_of_injective _ hw
  unfold penalty
  by_cases hv : label w (x i) ∈ (W j).active
  · simp only [activeCost,ite_eq_left hv,hazard,lifted,yes hcard,one_mul,ber_plus,missProb]
    exact le_rfl
  · simp [activeCost,hv,ber_const]

lemma allowance_bound [Nonempty ↥F] (h : Counts L M k F.card P Q θ ξ)
    (hr : Ready N F (4*k-3) K δ ρ ν A W) (ha : 4*k-3 ≤ F.card) (hp : 0 ≤ ρ)
    (i : Fin k) :
    avg (fun w : Draw (Role k) F => allowance N A W L w i) ≤
      (r:ℝ) * (64 * (cost P θ F.card 2 2 * ((K:ℝ)/F.card + 2*ρ))) := by
  unfold allowance
  rw [avg_sum _ (fun j w => test (special (L j) i w) * (64*activeCost N (A j) (W j) i w))]
  refine le_trans (sum_le_sum (g := fun _ => 64 * (cost P θ F.card 2 2 *
    ((K:ℝ)/F.card + 2*ρ))) ?_) (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])
  intro j _
  simp_rw [mul_left_comm (test _) 64,avg_scale]
  exact mul_le_mul_of_nonneg_left
    (joint_bound ha (hr.valid j) hp h.tp (h.combined j) h.size i) (by norm_num)

lemma value_mem (hw : Function.Injective (value w)) (p : Role k) (S : Finset (Role k)) :
    value w p ∈ block S w ↔ p ∈ S := by simp [block,hw.eq_iff]

def Witness (A : Family V) (W : Fin r → Bank V) (L : Fin r → Family V)
    (w : Draw (Role k) F) (i : Fin k) (R : Finset V) :=
  ∃ U ∈ A, block (rest i) w ⊆ U ∧ label w (x i) ∉ U ∧ endpoint w i ∉ U ∧
    ∀ z ∈ U, z ∉ core w → deny W L w i z R

lemma witness (hw : Function.Injective (value w))
    (hr : Ready N F (4*k-3) K δ ρ ν A W) {R : Finset V} (hg : R ⊆ ground N w i)
    (hf : failures A W L w i R < 1)
    (he : special (L j) i w) (ha : label w (x i) ∈ (W j).active) :
    Witness (A j) W L w i R := by
  let v := label w (x i)
  let D := (W j).get v R
  have hj := single_le_sum (s := univ) (f := fun j => test (special (L j) i w)*
    penalty (A j) (W j) w i R)
    (fun _ _ => mul_nonneg (test_nn _) (penalty_nn _ _ _ _ _)) (mem_univ j)
  have hh := hj.trans_lt hf
  simp only [yes he,one_mul,penalty,ite_eq_left ha] at hh
  have h₁ : endpoint w i ∉ D := by
    intro hz
    exact not_lt.mpr (le_add_of_le_of_nonneg (yes hz).ge (test_nn _)) hh
  have h₂ : ¬Miss (A j) (R ∪ D) (block (rest i) w) := by
    intro hm
    exact not_lt.mpr (le_add_of_nonneg_of_le (test_nn _) (yes hm).ge) hh
  obtain ⟨U,hu,hc,hs⟩ := not_not.mp h₂
  obtain ⟨hx,hy⟩ := mask_omit hg
  refine ⟨U,hu,hc,fun hv => ?_,fun hv => ?_,fun z hz hn => ?_⟩
  · have hm := hs hv
    have hn : v ∉ block (rest i) w := by rw [show v = value w (mid (x i)) from rfl,value_mem hw]; simp [rest]
    exact ((mem_union.mp ((mem_union.mp hm).resolve_right hn)).resolve_left hx)
      |> (hr.valid j).get_omit ha R
  · have hm := hs hv
    have hn : endpoint w i ∉ block (rest i) w := by rw [endpoint,value_mem hw]; simp [rest]
    exact h₁ ((mem_union.mp ((mem_union.mp hm).resolve_right hn)).resolve_left hy)
  · have hsub : block (rest i) w ⊆ core w := image_mono _ (subset_univ _)
    rcases mem_union.mp ((mem_union.mp (hs hz)).resolve_right (fun hh => hn (hsub hh))) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨j,he,Bank.get_used ha R h⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
