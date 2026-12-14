module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Penalty

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
One core, one choice of owners, and witnesses for all the active
exceptions simultaneously. All comparisons use this same column.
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
variable [NeZero k] {o : V → Fin k}

def expense (k r b K : ℕ) (P Q θ ξ ρ : ℝ) :=
  (4*k:ℝ)*((4*k:ℝ)/b) +
  (r:ℝ)*(fourPrice Q ξ b (4*k) + (3*k:ℝ)*((4*k:ℝ)*cost P θ b 3 3)) +
  (k:ℝ)*((r:ℝ)*(64*(cost P θ b 2 2*((K:ℝ)/b+2*ρ)))) + (b:ℝ)*(15/16)^k

def issues (L M : Fin r → Family V) (w : Draw (Role k) F) :=
  test (¬Function.Injective (value w)) +
  ∑ j, (test (crowd (M j) (core w)) + test (blocked (L j) w))

def billCore (N : Finset V) (A : Fin r → Family V) (W : Fin r → Bank V)
    (L M : Fin r → Family V) (w : Draw (Role k) F) :=
  issues L M w + (∑ i, allowance N A W L w i) + ∑ z ∈ F, ∏ i, denial N W L w i z

lemma issues_nn (L M : Fin r → Family V) (w : Draw (Role k) F) :
    0 ≤ issues L M w :=
  add_nonneg (test_nn _) (sum_nonneg fun _ _ => add_nonneg (test_nn _) (test_nn _))

lemma issues_prob [Nonempty ↥F] (h : Counts L M k F.card P Q θ ξ) :
    avg (issues (F := F) (k := k) L M) ≤
      (4*k:ℝ)*((4*k:ℝ)/F.card) +
      (r:ℝ)*(fourPrice Q ξ F.card (4*k) + (3*k:ℝ)*((4*k:ℝ)*cost P θ F.card 3 3)) := by
  unfold issues
  rw [avg_add,avg_sum _ (fun j w => test (crowd (M j) (core w)) + test (blocked (L j) w))]
  refine add_le_add (by simpa only [card_role,Nat.cast_mul,Nat.cast_ofNat] using collision F (Role k)) ?_
  have hh j :
      avg (fun w : Draw (Role k) F => test (crowd (M j) (core w)) + test (blocked (L j) w)) ≤
      fourPrice Q ξ F.card (4*k) + (3*k:ℝ)*((4*k:ℝ)*cost P θ F.card 3 3) := by
    rw [avg_add]
    refine add_le_add ?_ (positions3_prob k F h.tp (h.combined j) h.size)
    have hb := crowd_prob F h.xp h.xu (h.wide j) (univ : Finset (Role k))
      (by simpa only [card_univ,card_role,Nat.cast_mul,Nat.cast_ofNat] using h.fit)
    rwa [card_univ,card_role] at hb
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

lemma billCore_bound [Nonempty ↥F] (h : Counts L M k F.card P Q θ ξ)
    (hr : Ready N F (4*k-3) K δ ρ ν A W) (ha : 4*k-3 ≤ F.card) (hp : 0 ≤ ρ)
    (hδ : 7/8 + 64 * cost P θ F.card 2 2 * δ ≤ 15/16) :
    avg (billCore (F := F) (k := k) N A W L M) ≤ expense k r F.card K P Q θ ξ ρ := by
  unfold billCore expense
  rw [avg_add,avg_add,avg_sum _ (fun i w => allowance N A W L w i),
    avg_sum F (fun z w => ∏ i, denial N W L w i z)]
  refine add_le_add (add_le_add (issues_prob h) ?_) ?_
  · refine (sum_le_sum (fun i _ => allowance_bound h hr ha hp i)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  · refine (sum_le_sum (fun z hz => denial_prod h (hr.load z hz) hδ univ)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

structure ColumnData (A L M : Fin r → Family V) (W : Fin r → Bank V)
    (w : Draw (Role k) F) (o : V → Fin k) : Prop where
  inject : Function.Injective (value w)
  regular : ∀ j, Regular (L j) (M j) w
  row : ∀ i j, special (L j) i w → label w (x i) ∈ (W j).active →
    ∃ U ∈ A j, block (rest i) w ⊆ U ∧ label w (x i) ∉ U ∧ endpoint w i ∉ U ∧
      ∀ z ∈ U, z ∈ F → z ∉ core w → o z ≠ i

lemma sound_of_bill (h : Counts L M k F.card P Q θ ξ)
    (hr : Ready N F (4*k-3) K δ ρ ν A W)
    (hc : billCore N A W L M w < 1) : ∃ o : V → Fin k, ColumnData A L M W w o := by
  have ha : 0 ≤ ∑ i, allowance N A W L w i := sum_nonneg fun _ _ => allowance_nn _ _ _ _ _ _
  have hb : 0 ≤ ∑ z ∈ F, ∏ i, denial N W L w i z :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => denial_nn _ _ _ _ _ _
  unfold billCore at hc
  have hs : issues L M w < 1 := by linarith
  have hn j (_ : j ∈ univ) : 0 ≤ test (crowd (M j) (core w)) + test (blocked (L j) w) :=
    add_nonneg (test_nn _) (test_nn _)
  have hw : Function.Injective (value w) := by
    by_contra hm
    exact not_lt.mpr (le_add_of_le_of_nonneg (yes hm).ge (sum_nonneg hn)) hs
  have hg j : Regular (L j) (M j) w := by
    have hh := (le_add_of_nonneg_of_le (test_nn _) (single_le_sum hn (mem_univ j))).trans_lt hs
    refine ⟨hw,?_,h.sub j,?_⟩
    · by_contra hn'
      exact not_lt.mpr (le_add_of_le_of_nonneg (yes hn').ge (test_nn _)) hh
    · intro hn'
      exact not_lt.mpr (le_add_of_nonneg_of_le (test_nn _) (yes hn').ge) hh
  obtain ⟨R,hm,hc'⟩ := masks_exist (failures_nn A W L w)
    (failures_bound hw N A W L) (deny_prob N W L w)
    (I := univ) (F := F) (by linarith [issues_nn L M w])
  have ho z : ∃ i, z ∈ F → ¬ deny W L w i z (R i) := by
    by_cases hz : z ∈ F
    · obtain ⟨i,_,hi⟩ := hc' z hz
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose o ho using ho
  refine ⟨o,hw,hg,?_⟩
  intro i j he hv
  obtain ⟨U,hu,hu',hx,hy,hz⟩ := witness hw hr (hm i (mem_univ _)).1 (hm i (mem_univ _)).2 he hv
  refine ⟨U,hu,hu',hx,hy,fun z hzu hzf hn hzi => ?_⟩
  apply ho z hzf
  rw [hzi]
  exact hz z hzu hn

theorem select [Nonempty ↥F] (h : Counts L M k F.card P Q θ ξ)
    (hr : Ready N F (4*k-3) K δ ρ ν A W) (ha : 4*k-3 ≤ F.card) (hp : 0 ≤ ρ)
    (hδ : 7/8 + 64 * cost P θ F.card 2 2 * δ ≤ 15/16)
    (hc : expense k r F.card K P Q θ ξ ρ < 1) :
    ∃ (w : Draw (Role k) F) (o : V → Fin k), ColumnData A L M W w o := by
  obtain ⟨w,hw⟩ := avg_lt ((billCore_bound h hr ha hp hδ).trans_lt hc)
  exact ⟨w,sound_of_bill h hr hw⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
