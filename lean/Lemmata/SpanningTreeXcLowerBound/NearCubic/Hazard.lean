module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Greedy

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Average over every position except the pair deciding exceptionality.
The witness test uses the single rule chosen for the omitted label.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} {F : Finset V} {w : Draw (Role k) F}
  {L : Family V} {P θ : ℝ} {i : Fin k} {T : Bank V} {ρ : ℝ}

def special (L : Family V) (i : Fin k) (w : Draw (Role k) F) := Hit L 2 (pair i) w

lemma special_prob (F : Finset V) [Nonempty ↥F] (hθ : 0 < θ)
    (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ) (i : Fin k) :
    avg (fun w : Draw (Role k) F => test (special L i w)) ≤ cost P θ F.card 2 2 :=
  hit_prob F hθ hl 2 _ (card_pair i).le (by push_cast; linarith)

def endpoint (w : Draw (Role k) F) (i : Fin k) := value w (ep i)

def missProb (N : Finset V) (B : Family V) (D : Rule V) (C : Finset V) :=
  ber N (7/8) (fun R => test (Miss B (R ∪ D R) C))

def hazard (N : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (w : Draw (Role k) F) :=
  ber N (7/8) (fun R => test (endpoint w i ∈ D R)) + lifted (rest i) (missProb N B D) w

def activeCost (N : Finset V) (B : Family V) (T : Bank V) (i : Fin k) (w : Draw (Role k) F) :=
  if label w (x i) ∈ T.active then hazard N B (T.get (label w (x i))) i w else 0

lemma hazard_nn (N : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (w : Draw (Role k) F) :
    0 ≤ hazard N B D i w :=
  add_nonneg (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => test_nn _))
    (mul_nonneg (test_nn _) (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => test_nn _)))

lemma active_nn (N : Finset V) (B : Family V) (T : Bank V) (i : Fin k) (w : Draw (Role k) F) :
    0 ≤ activeCost N B T i w := by
  unfold activeCost
  split
  · exact hazard_nn _ _ _ _ _
  · exact le_rfl

lemma hazard_bound [Nonempty ↥F] (ha : 4*k-3 ≤ F.card)
    (ht : T.Valid N F (4*k-3) K ((F.card.choose (4*k-3):ℝ)*ρ) B) {v : V} (hv : v ∈ T.active)
    (i : Fin k) :
    avg (hazard (F := F) N B (T.get v) i) ≤ (K:ℝ)/F.card + 2*ρ := by
  unfold hazard
  rw [avg_add]
  refine add_le_add ?_ ?_
  · rw [ber_swap_avg N (fun w R => test (endpoint w i ∈ T.get v R))]
    refine le_trans ?_ (ber_const N (7/8) ((K:ℝ)/F.card)).le
    apply ber_mono (by norm_num) (by norm_num)
    intro R _
    exact (hit_label F (ep i) _).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ht.get_card hv R)) (by positivity))
  · refine (image_average _ _ (by rwa [card_rest]) _
      (fun _ => ber_nonneg (by norm_num) (by norm_num) fun _ _ => test_nn _)).trans ?_
    rw [card_rest,layer,div_le_iff₀ (by exact_mod_cast Nat.choose_pos ha)]
    show risk N F (4*k-3) B (T.get v) ≤ _
    exact (ht.get_risk hv).trans (by apply le_of_eq; ring)

lemma new_others (N : Finset V) (B : Family V) (T : Bank V) (i : Fin k)
    (w v : Draw (Role k) F) :
    activeCost N B T i (splice (others i) w v) =
      if label w (x i) ∈ T.active then hazard N B (T.get (label w (x i))) i v else 0 := by
  have hx : label (splice (others i) w v) (x i) = label w (x i) := by
    simp [label,value,splice,others,pair]
  have he : endpoint (splice (others i) w v) i = endpoint v i := by
    simp [endpoint,value,splice]
  simp only [activeCost,hx,hazard,lifted,he,block_in (rest_others i)]

lemma joint_bound [Nonempty ↥F] (ha : 4*k-3 ≤ F.card)
    (ht : T.Valid N F (4*k-3) K ((F.card.choose (4*k-3):ℝ)*ρ) B)
    (hr : 0 ≤ ρ) (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ)
    (i : Fin k) :
    avg (fun w : Draw (Role k) F => test (special L i w) * activeCost N B T i w) ≤
      cost P θ F.card 2 2 * ((K:ℝ)/F.card + 2*ρ) := by
  refine (average_product (others i) (fun w => test (special L i w)) (activeCost N B T i)
    ((K:ℝ)/F.card + 2*ρ) (fun _ => test_nn _) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (special_prob F hθ hl hs i) (by positivity))
  · intro w v
    have hd : Disjoint (pair i) (others i) := by simp [others,disjoint_left]
    simp only [special,Hit,block_out hd]
  · intro w
    simp only [new_others]
    by_cases hv : label w (x i) ∈ T.active
    · simp only [ite_eq_left hv]
      exact hazard_bound ha ht hv i
    · simp only [ite_eq_right hv,avg_const]
      positivity

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
