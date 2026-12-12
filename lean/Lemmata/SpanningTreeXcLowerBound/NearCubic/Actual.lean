module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Mass

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Under one chosen tree a positive right coefficient precludes any
active exception. Inactive exceptions are small on the final pool.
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

def stage (f : Left n r) (τ : ℝ) (F : Finset (Fin n)) (k : ℕ) :=
  fun j => thin k τ F (f j)
def guardSets (f : Left n r) (τ : ℝ) (F : Finset (Fin n)) (k : ℕ) :=
  fun j => wide k τ F (f j)

def Prepared (H : Finset (Fin n)) (s : ℕ) (f : Left n r) (τ : ℝ)
    (t : Layout n k) (W : Fin r → Bank (Fin n)) :=
  ColumnData (supports H s f) (stage f τ t.pool k) (guardSets f τ t.pool k) W t.points t.owner

lemma Products.inactive (p : Products H s f v)
    (h : 0 < v j t) (c : Prepared H s f τ t W) {i : Fin k}
    (he : special (thin k τ t.pool (f j)) i t.points) :
    label t.points (x i) ∉ (W j).active := by
  intro ha
  obtain ⟨U,hu,hz⟩ := ColumnData.zero c he ha
  obtain ⟨hc,hp⟩ := mem_filter.mp hu
  exact hp.ne' (p.one t h (mem_powersetCard.mp hc).1 hz)

lemma Products.dominated (p : Products H s f v) (hf : F ⊆ H) (w : Draw (Role k) F)
    (j : Fin r) (i : Fin k) (S : Finset (Fin n)) (hs : S ⊆ F) :
    BranchingLists.masked (core w) (pattern w {x i}) (f j) S ≤
      event (omitLabel (supports H s f j) (label w (x i))) S := by
  have hn := BranchingMean.event_nn (omitLabel (supports H s f j) (label w (x i))) S
  unfold BranchingLists.masked
  split
  next hh =>
    rcases (p.left j S).eq_or_lt with hzero | hp
    · rw [← hzero]
      exact hn
    have hsh := hs.trans hf
    have hc : S.card = s := by by_contra he; exact hp.ne' (p.off j S hsh he)
    have hx : label w (x i) ∉ S := by
      intro hx
      have hy : label w (x i) ∈ pattern w {x i} ∩ core w := by
        rw [← hh]
        exact mem_inter.mpr ⟨hx,mem_image_of_mem _ (mem_univ (mid (x i)))⟩
      exact (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_image_of_mem _ (mem_singleton_self _))
    rw [event,ite_eq_left (show S ∈ omitLabel (supports H s f j) (label w (x i))
      from mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsh,hc⟩,hp⟩,hx⟩)]
    exact p.left_le _ _
  next => exact hn

theorem Products.exception (p : Products H s f v) (hf : t.pool ⊆ H)
    (hr : Ready N t.pool (4*k-3) K δ ρ ν (supports H s f) W)
    (ht : (2:ℝ)^(4*k)*ν ≤ τ)
    (h : 0 < v j t) (c : Prepared H s f τ t W) (i : Fin k)
    (he : special (thin k τ t.pool (f j)) i t.points) :
    gain t.points (f j) {x i} ≤ τ := by
  have hv := p.inactive h c he
  have hb := hr.small j _ (t.points (mid (x i))).property hv
  rw [gain,BranchingLists.cond,core_size t.inject]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
  exact (ber_mono (by norm_num) (by norm_num) (p.dominated hf t.points j i)).trans hb

theorem Products.local_score (p : Products H s f v) (hf : t.pool ⊆ H)
    (hr : Ready N t.pool (4*k-3) K δ ρ ν (supports H s f) W)
    (ht : (2:ℝ)^(4*k)*ν ≤ τ) (ht' : 0 ≤ τ) (c : Prepared H s f τ t W) (j : Fin r) :
    (∑ p, coeff p * term f v t j {p}) ≤
      mult k * (∑ q ∈ edges k, term f v t j (ends q)) + (4*k-2)*τ*n := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have he := mul_le_mul_of_nonneg_left (p.right_le j t)
    (mul_nonneg (show 0 ≤ 4*(k:ℝ)-2 by linarith) ht')
  rcases (p.right j t).eq_or_lt with hzero | h
  · simpa [term,← hzero] using he
  have hh := factor_score (ColumnData.regular c j) (p.left j) ht' (p.full t hf h)
    (p.exception hf hr ht h c)
  unfold term
  simp_rw [mul_left_comm (coeff _) (v j t),← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hh h.le]

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
