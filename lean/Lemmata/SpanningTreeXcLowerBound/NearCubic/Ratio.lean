module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Num

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Uniform comparison across two assignments. The nonzero terms use
the finer estimate only if their corresponding sets are absent.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
open BranchingLists BranchingMoment
variable {q : ℕ} {τ w u t : ℝ} {F I D X Y Z : Finset V}
  {f : Finset V → ℝ}

lemma quiet_total (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : X.card ≤ 3)
    (hsmall : H.card*w ≤ 1/2) :
    (∑ J ∈ H.powerset.erase ∅, (w^J.card + if J ∈ X.powerset then 1 else 0)) ≤ 9 := by
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter]
  have h8 : ((H.powerset.erase ∅ ∩ X.powerset).card : ℝ) ≤ 8 := by
    have h := card_le_card (show H.powerset.erase ∅ ∩ X.powerset ⊆ X.powerset from inter_subset_right)
    rw [card_powerset] at h
    exact_mod_cast (h.trans (show (2:ℕ)^X.card ≤ 2^3 from pow_le_pow_right₀ (by decide) hx))
  have hb := bill_nonempty hw hw' hsmall
  unfold bill at hb
  linarith

lemma Chosen.noise (h : Chosen G I X D f d τ w u) (hw : 0 < w)
    (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2) (ht : 1 ≤ t) (htu : t ≤ u)
    (hf : ∀ W, 0 ≤ f W) (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (g : Finset V → ℝ)
    (he : ∀ J ⊆ I \ D, g J ≠ 0 → t = 1 ∨ D ∪ J ∉ extra G f d τ 1 u)
    (hb : ∀ J, g J ≤ 2 * |fourier G (masked D Y f) J|) :
    1000*t * (∑ J ∈ (I \ D).powerset.erase ∅, g J) ≤ 18*mean G (masked D Y f) := by
  have hcard : ((I \ D).card:ℝ) ≤ d := by
    exact_mod_cast (card_le_card (show I \ D ⊆ I from sdiff_subset)).trans h.core.le
  have hq := quiet_total hw.le hw' h.cover.1 ((mul_le_mul_of_nonneg_right hcard hw.le).trans hsmall)
  have hn := mean_nn G (masked_nn D Y hf)
  have hstep : ∀ J ∈ (I \ D).powerset.erase ∅, 1000*t * g J ≤ 2*mean G (masked D Y f) *
      (w^J.card + if J ∈ X.powerset then 1 else 0) := by
    intro J hj
    by_cases heq : g J = 0
    · rw [heq,mul_zero]
      split <;> positivity
    obtain ⟨hne,hsub⟩ := mem_erase.mp hj
    have hv := mem_powerset.mp hsub
    have hl := h.fourier_small hw ht htu hf hv hne hy (he J hv heq)
    have hn' := mul_le_mul_of_nonneg_left (hb J) (show 0 ≤ 1000*t by linarith)
    linarith
  rw [mul_sum]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hq hn]

lemma cond_series (G H Y : Finset V) (f : Finset V → ℝ) :
    BranchingLists.cond G H Y f = mean G f +
      ∑ J ∈ H.powerset.erase ∅, fourier G f J * chi J Y := by
  rw [conditional_fourier,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset H))]
  simp only [show fourier G f ∅ * chi ∅ Y = mean G f by simp [fourier,chi,mean]]

lemma Chosen.compare (h : Chosen G I X D f d τ w u) (hw : 0 < w)
    (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2) (ht : 1 ≤ t) (htu : t ≤ u)
    (hf : ∀ W, 0 ≤ f W) (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (he : ∀ J ⊆ I \ D, chi J Y ≠ chi J Z → t = 1 ∨ D ∪ J ∉ extra G f d τ 1 u) :
    BranchingLists.cond G (I \ D) Y (masked D Y f) ≤
      (1+1/(50*t))*BranchingLists.cond G (I \ D) Z (masked D Y f) := by
  let g := masked D Y f
  have hlow : 1000 * (mean G g - BranchingLists.cond G (I \ D) Z g) ≤ 18*mean G g := by
    have hh := h.noise hw hw' hsmall (t := 1) le_rfl (ht.trans htu) hf hy
      (fun J => -(fourier G g J * chi J Z)) (fun _ _ _ => Or.inl rfl) (by
        intro J
        refine (neg_le_abs _).trans ?_
        rw [abs_mul,chi_abs,mul_one]
        exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    rw [cond_series,sub_add_cancel_left]
    simpa only [mul_one,sum_neg_distrib] using hh
  have hdiff : 1000*t*(BranchingLists.cond G (I \ D) Y g -
      BranchingLists.cond G (I \ D) Z g) ≤ 18*mean G g := by
    rw [cond_series,cond_series G _ Z,add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply h.noise hw hw' hsmall ht htu hf hy
    · intro J hj hj'
      exact he J hj (fun hh => hj' (by simp [hh]))
    · intro J
      refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
      rw [abs_mul,abs_mul,chi_abs,chi_abs,mul_one,two_mul]
  have hn : 0 ≤ mean G g := mean_nn G (masked_nn D Y hf)
  have hp : 0 < 50*t := by linarith
  rw [add_mul,one_mul,← sub_le_iff_le_add',div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
  linarith

def Clear (I D : Finset V) (v : V) (L : Family V) :=
  ∀ E ∈ L, E ⊆ I → D ⊆ E → v ∉ E

lemma Chosen.adj {v : V} (h : Chosen G I X D f d τ w u) (hw : 0 < w)
    (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2) (ht : 1 ≤ t) (htu : t ≤ u)
    (hf : ∀ W, 0 ≤ f W) (hτ : 0 ≤ τ)
    (hv : v ∉ D) (he : t = 1 ∨ Clear I D v (extra G f d τ 1 u))
    (hc : ∀ i ∈ I, i ≠ v → (i ∈ Y ↔ i ∈ Z)) :
    BranchingLists.cond G I Y f ≤ (1+1/(50*t))*BranchingLists.cond G I Z f + τ := by
  have hpos : 0 ≤ BranchingLists.cond G I Z f :=
    mul_nonneg (by positivity) (mean_nn G (masked_nn I Z hf))
  have hdi := h.sub
  by_cases hy : τ < (2:ℝ)^d * mean G (masked D Y f)
  · have heq : masked D Z f = masked D Y f := by
      have hz : Z ∩ D = Y ∩ D := by
        ext i
        by_cases hi' : i ∈ D
        · have hne : i ≠ v := fun h => hv (h ▸ hi')
          simp [hi',hc i (hdi hi') hne]
        · simp [hi']
      funext W
      simp [masked,hz]
    have hh := h.compare (Y := Y) (Z := Z) hw hw' hsmall ht htu hf hy (by
      intro J hj hne
      rcases he with rfl | hx
      · exact Or.inl rfl
      refine Or.inr fun hit => hne (chi_eq _ fun i hi => hc i (sdiff_subset (hj hi)) ?_)
      intro hiv
      exact hx _ hit (union_subset hdi (hj.trans sdiff_subset)) subset_union_left
        (mem_union_right _ (hiv ▸ hi)))
    rw [split_cond hdi Y,split_cond hdi Z,heq]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^D.card by positivity)]
  · have hle : mean G (masked I Y f) ≤ mean G (masked D Y f) := by
      apply ber_mono (by norm_num) (by norm_num)
      intro W _
      by_cases hw : W ∩ I = Y ∩ I
      · have hh : W ∩ D = Y ∩ D := by
          simpa only [inter_assoc,inter_eq_right.mpr hdi] using congrArg (fun s => s ∩ D) hw
        simp [masked,hw,hh]
      · rw [masked,ite_eq_right hw]
        exact masked_nn D Y hf W
    rw [BranchingLists.cond, h.core]
    have hmult := mul_le_mul_of_nonneg_left hle (show 0 ≤ (2:ℝ)^d by positivity)
    exact (hmult.trans (le_of_not_gt hy)).trans (le_add_of_nonneg_left (by positivity))

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
