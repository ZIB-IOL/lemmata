module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Mask

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Choose all masks by successive averaging. Costs add over branches
while a label left without an endpoint pays the product of its
individual upper bounds.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {ι : Type} [DecidableEq ι]
  {F : Finset V} {I : Finset ι} {M : ι → Finset V}
  {fail : ι → Finset V → ℝ} {deny : ι → V → Finset V → Prop}
  {e : ι → ℝ} {b : ι → V → ℝ}

omit [DecidableEq ι] in
lemma mask_step (F : Finset V) (i : ι) (t : V → ℝ)
    (hn : ∀ z, 0 ≤ t z) (he : ber (M i) (7/8) (fail i) ≤ e i)
    (hb : ∀ z, ber (M i) (7/8) (fun R => test (deny i z R)) ≤ b i z) :
    ber (M i) (7/8) (fun R => fail i R + ∑ z ∈ F, t z * test (deny i z R)) ≤
      e i + ∑ z ∈ F, b i z * t z := by
  rw [ber_plus,ber_sum F (fun z R => t z * test (deny i z R))]
  refine add_le_add he (sum_le_sum ?_)
  intro z _
  rw [ber_scale,mul_comm (b i z)]
  exact mul_le_mul_of_nonneg_left (hb z) (hn z)

lemma masks_exist
    (hfail : ∀ i R, 0 ≤ fail i R)
    (he : ∀ i, ber (M i) (7/8) (fail i) ≤ e i)
    (hb : ∀ i z, ber (M i) (7/8) (fun R => test (deny i z R)) ≤ b i z)
    (h : (∑ i ∈ I, e i) + (∑ z ∈ F, ∏ i ∈ I, b i z) < 1) :
    ∃ R : ι → Finset V, (∀ i ∈ I, R i ⊆ M i ∧ fail i (R i) < 1) ∧
      ∀ z ∈ F, ∃ i ∈ I, ¬deny i z (R i) := by
  have hn (i) (z) : 0 ≤ b i z :=
    (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => test_nn _)).trans (hb i z)
  have hep (i) : 0 ≤ e i :=
    (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => hfail i _)).trans (he i)
  induction I using Finset.induction_on generalizing F with
  | empty =>
    simp only [sum_empty,prod_empty,sum_const,nsmul_eq_mul,mul_one,zero_add] at h
    have hf : F = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
      exact Nat.le_of_lt_succ (show F.card < 1 by exact_mod_cast h)))
    exact ⟨fun _ => ∅,by simp [hf]⟩
  | @insert i I hi ih =>
    let t := fun z => ∏ j ∈ I, b j z
    have ht z : 0 ≤ t z := prod_nonneg (fun j _ => hn j z)
    have hh := mask_step F i t ht (he i) (hb i)
    rw [sum_insert hi] at h
    simp only [prod_insert hi] at h
    obtain ⟨U,hu,hc⟩ := ber_pick (hh.trans_lt (show e i + (∑ z ∈ F, b i z * t z)
      < 1 - ∑ j ∈ I, e j by unfold t; linarith))
    have h1 : fail i U < 1 := by
      have ht' : 0 ≤ ∑ z ∈ F, t z * test (deny i z U) :=
        sum_nonneg (fun z _ => mul_nonneg (ht z) (test_nn _))
      have he' : 0 ≤ ∑ j ∈ I, e j := sum_nonneg (fun j _ => hep j)
      linarith
    let G := F.filter (fun z => deny i z U)
    have hr : (∑ j ∈ I, e j) + (∑ z ∈ G, ∏ j ∈ I, b j z) < 1 := by
      have hh' : (∑ z ∈ G, t z) = ∑ z ∈ F, t z * test (deny i z U) := by
        simp [G,sum_filter,test]
      change (∑ j ∈ I, e j) + (∑ z ∈ G, t z) < 1
      rw [hh']
      linarith [hfail i U]
    obtain ⟨R,hr,hg⟩ := ih hr
    refine ⟨fun j => if j = i then U else R j,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using And.intro hu h1
      · have hji : j ≠ i := by rintro rfl; contradiction
        simpa only [ite_eq_right hji] using hr j hj
    · intro z hz
      by_cases hd : deny i z U
      · obtain ⟨j,hj,hz'⟩ := hg z (mem_filter.mpr ⟨hz,hd⟩)
        refine ⟨j,mem_insert_of_mem hj,?_⟩
        have hji : j ≠ i := by rintro rfl; contradiction
        simpa only [ite_eq_right hji] using hz'
      · exact ⟨i,mem_insert_self _ _,by simpa using hd⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
