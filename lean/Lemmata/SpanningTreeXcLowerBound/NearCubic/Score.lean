module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Cross

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The numerical inequality for a single product. In the absence of
an internal edge a non-tip can average over one extra incidence.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} [NeZero k] {F : Finset V} {w : Draw (Role k) F}
  {L M : Family V} {p q : Pos k} {P θ : ℝ}
variable {D X : Finset V} {g : Finset (Pos k) → ℝ} {τ : ℝ}

def mult (k : ℕ) : ℝ := 1+1/(50*(10*k))
lemma mult_one (k : ℕ) : 1 ≤ mult k := le_add_of_nonneg_right (by positivity)
lemma mult_nn (k : ℕ) : 0 ≤ mult k := zero_le_one.trans (mult_one k)

structure Comparison (L M : Family V) (w : Draw (Role k) F) (D : Finset V)
    (g : Finset (Pos k) → ℝ) (τ : ℝ) : Prop where
  regular : Regular L M w
  start : D ∈ L
  sub : D ⊆ core w
  nn : ∀ J, 0 ≤ g J
  outside : ∀ p, label w p ∉ D → g {p} ≤ τ
  except : ∀ i, special L i w → g {x i} ≤ τ
  coarse : ∀ p t, label w t ∉ D → g {p} ≤ (1+1/50)*g (insert t {p}) + τ
  precise : ∀ p t, label w t ∉ D → Clear (core w) D (label w t) L →
    g {p} ≤ mult k*g (insert t {p}) + τ

lemma Comparison.skip (h : Comparison L M w D g τ) (hs : g {p} ≤ τ) :
    coeff p*g {p} ≤ mult k*spend w D g p + coeff p*τ :=
  le_add_of_nonneg_of_le (mul_nonneg (mult_nn _) (spend_nn _ _ h.nn _))
    (mul_le_mul_of_nonneg_left hs (coeff_nn p))

lemma Comparison.tip (h : Comparison L M w D g τ) {i : Fin k} (hp : label w (x i) ∈ D) :
    coeff (x i)*g {x i} ≤ mult k*spend w D g (x i) + coeff (x i)*τ := by
  by_cases he : special L i w
  · exact h.skip (h.except i he)
  obtain ⟨hy,hh⟩ := clear_tip h.regular h.start h.sub hp he
  have hq : ¬lab w (ends (x i)) ⊆ D := by
    intro ha
    apply hy
    exact ha (mem_image_of_mem _ (show y i ∈ ends (x i) from mem_insert_of_mem (mem_singleton_self _)))
  rw [spend,ite_eq_left hp,crossing,inc_x,filter_singleton,ite_eq_left hq,sum_singleton,
    coeff_x,one_mul,one_mul,ends,pair_comm]
  exact h.precise _ _ hy hh

lemma Comparison.inside (h : Comparison L M w D g τ)
    (hp : label w p ∈ D) (hn : ¬Tip p) (hq : q ∈ inc p) (hd : lab w (ends q) ⊆ D) :
    coeff p*g {p} ≤ mult k*spend w D g p + coeff p*τ := by
  have he := h.regular.edge_eq (mem_filter.mp hq).1 h.start h.sub hd
  have hc : ((crossing w D p).card:ℝ) = coeff p := by
    rw [cut_crossing h.regular.inj hq he,card_erase_of_mem hq,coeff,no hn,add_zero,
      Nat.cast_sub (card_pos.mpr ⟨q,hq⟩),Nat.cast_one]
  have hh : ∀ u ∈ crossing w D p, g {p} ≤ mult k*g (ends u) + τ := by
    intro u hu
    obtain ⟨t,ht,heq⟩ := cross_bit hp hu
    rw [heq]
    exact h.precise p t ht (clear_edge h.regular (mem_filter.mp hq).1 he ht)
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at hs
  rwa [spend,ite_eq_left hp]

lemma Comparison.out (h : Comparison L M w D g τ)
    (hp : label w p ∈ D) (hn : ¬Tip p) (ho : ¬∃ q ∈ inc p, lab w (ends q) ⊆ D) :
    coeff p*g {p} ≤ mult k*spend w D g p + coeff p*τ := by
  have hc : ((crossing w D p).card:ℝ) = coeff p + 1 := by
    rw [full_crossing ho,coeff,no hn]
    ring
  have hh : ∀ u ∈ crossing w D p, g {p} ≤ (1+1/50)*g (ends u) + τ := by
    intro u hu
    obtain ⟨t,ht,heq⟩ := cross_bit hp hu
    rw [heq]
    exact h.coarse p t ht
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at hs
  have hn' := spend_nn w D h.nn p
  rw [spend,ite_eq_left hp] at hn' ⊢
  have hd := coeff_nn p
  have hz : coeff p*(1+1/50) ≤ (coeff p+1)*mult k := by
    linarith [mul_le_mul_of_nonneg_left (mult_one k) (show 0 ≤ coeff p+1 by linarith),coeff_le p]
  apply le_of_mul_le_mul_left _ (show 0 < coeff p+1 by linarith)
  linarith [mul_le_mul_of_nonneg_left hs hd,mul_le_mul_of_nonneg_right hz hn']

lemma Comparison.point (h : Comparison L M w D g τ) (p : Pos k) :
    coeff p*g {p} ≤ mult k*spend w D g p + coeff p*τ := by
  by_cases hp : label w p ∈ D
  · by_cases hn : Tip p
    · obtain ⟨i,rfl⟩ := hn
      exact h.tip hp
    by_cases hi : ∃ q ∈ inc p, lab w (ends q) ⊆ D
    · obtain ⟨q,hq,hd⟩ := hi
      exact h.inside hp hn hq hd
    · exact h.out hp hn hi
  · exact h.skip (h.outside p hp)

theorem Comparison.score (h : Comparison L M w D g τ) :
    (∑ p, coeff p*g {p}) ≤ mult k*(∑ q ∈ edges k, g (ends q)) + (4*k-2)*τ := by
  refine (sum_le_sum (s := univ) (fun p _ => h.point p)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,coeff_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (spend_sum _ _ h.nn) (mult_nn _)) le_rfl

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
