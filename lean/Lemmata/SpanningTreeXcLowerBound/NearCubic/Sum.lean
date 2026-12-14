module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Actual

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A single inequality for the putative factorization. Its left side
comes from the exact unit gap on the chain.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
open BranchingMean (peak normalized peak_nn peak_norm norm_nn norm_le peak_place supports
  support_size condition on_layer union_inter)
variable {s r k : ℕ} [NeZero k] {F H S : Finset (Fin n)}
variable {f : Left n r} {v : Right n k r} {t : Layout n k} {j : Fin r}
  {J : Finset (Pos k)} {w : Draw (Role k) F} {o : Fin n → Fin k}
  {W : Fin r → Bank (Fin n)} {N : Finset (Fin n)} {K : ℕ} {δ ρ ν τ : ℝ}

lemma Products.total_single (p : Products H s f v) (t : Layout n k) (hf : t.pool ⊆ H)
    (hs : 4*k ≤ s) (hb : t.pool.card = 2*s) :
    (∑ j, ∑ u, coeff u * term f v t j {u}) = (pairSum k + 1) * LinearLayer.mass s k 1 := by
  rw [sum_comm,← coeff_gap,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum,p.mass t hf hs hb,card_singleton,omitted_one]
  ring

lemma Products.total_pairs (p : Products H s f v) (t : Layout n k) (hf : t.pool ⊆ H)
    (hs : 4*k ≤ s) (hb : t.pool.card = 2*s) :
    (∑ j, ∑ q ∈ edges k, term f v t j (ends q)) = pairSum k * LinearLayer.mass s k 2 := by
  rw [sum_comm,pairSum,sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [p.mass t hf hs hb,ends_card hq,omitted_pair hq]

theorem Products.test (p : Products H s f v) (t : Layout n k) (hf : t.pool ⊆ H)
    (hs : 4*k ≤ s) (hb : t.pool.card = 2*s)
    (hr : Ready N t.pool (4*k-3) K δ ρ ν (supports H s f) W)
    (ht : (2:ℝ)^(4*k)*ν ≤ τ) (ht' : 0 ≤ τ) (c : Prepared H s f τ t W) :
    (pairSum k + 1) * LinearLayer.mass s k 1 ≤
      mult k * (pairSum k * LinearLayer.mass s k 2) + r*((4*k-2)*τ*n) := by
  have hh := sum_le_sum (s := univ) (fun j _ => p.local_score hf hr ht ht' c j)
  rwa [p.total_single t hf hs hb,sum_add_distrib,← mul_sum,
    p.total_pairs t hf hs hb,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh

lemma contradiction_of_mass (hpos : 0 < LinearLayer.mass s k 1)
    (hratio : 500*k*LinearLayer.mass s k 2 ≤ (500*(k:ℝ)+1)*LinearLayer.mass s k 1)
    (herr : (r:ℝ)*((4*k-2)*τ*n) ≤ LinearLayer.mass s k 1/4)
    (htest : (pairSum k + 1) * LinearLayer.mass s k 1 ≤
      mult k * (pairSum k * LinearLayer.mass s k 2) + r*((4*k-2)*τ*n)) : False := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hk' : 0 < (k:ℝ) := by linarith
  have h2 : LinearLayer.mass s k 2 ≤ 2*LinearLayer.mass s k 1 := by
    apply le_of_mul_le_mul_left _ hk'
    linarith [mul_le_mul_of_nonneg_right hk hpos.le]
  have hm : mult k * LinearLayer.mass s k 2 ≤ (1+1/(100*k))*LinearLayer.mass s k 1 := by
    rw [mult]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hratio hk'.le,
      mul_le_mul_of_nonneg_right hk hpos.le]
  have hh : pairSum k * (mult k * LinearLayer.mass s k 2) ≤ pairSum k * LinearLayer.mass s k 1 + LinearLayer.mass s k 1/4 := by
    refine (mul_le_mul_of_nonneg_left hm (pairSum_nn k)).trans ?_
    field_simp
    linarith [pairSum_bound k]
  linarith

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
