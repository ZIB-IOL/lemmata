module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Normalize

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Sum over the same right coefficients for each set of omissions.
The free bits give the exact binomial mass at the needed layer.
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

omit [NeZero k] in
lemma core_sub (w : Draw (Role k) F) : core w ⊆ F := block_sub _ _

omit [NeZero k] in
lemma pattern_sub (w : Draw (Role k) F) (J : Finset (Pos k)) : pattern w J ⊆ core w := sdiff_subset

def mass (s k m : ℕ) := bin (2*s-4*k) (1/2) (s-4*k+m)

def term (f : Left n r) (v : Right n k r) (t : Layout n k) (j : Fin r) (J : Finset (Pos k)) :=
  v j t * gain t.points (f j) J

omit [NeZero k] in
lemma term_average (f : Left n r) (v : Right n k r) (t : Layout n k) (J : Finset (Pos k))
    (j : Fin r) : term f v t j J =
    ber (t.pool \ core t.points) (1/2) (fun Z => v j t * f j (pattern t.points J ∪ Z)) := by
  rw [term,gain,condition (core_sub _) (pattern_sub _ _),ber_scale]

omit [NeZero k] in
lemma fixed_size (hw : Function.Injective (value w))
    (J : Finset (Pos k)) (hz : S ⊆ F \ core w) :
    (pattern w J ∪ S).card = 4*k-J.card+S.card := by
  have hd : Disjoint (pattern w J) S :=
    (subset_sdiff.mp hz).2.symm.mono_left sdiff_subset
  rw [card_union_of_disjoint hd,pattern,card_sdiff_of_subset (lab_sub w _),core_size hw,lab_size hw]

omit [NeZero k] in
lemma free_size (hw : Function.Injective (value w)) : (F \ core w).card = F.card-4*k := by
  rw [card_sdiff_of_subset (core_sub _),core_size hw]

theorem Products.mass (p : Products H s f v) (t : Layout n k) (hf : t.pool ⊆ H)
    (hs : 4*k ≤ s) (hb : t.pool.card = 2*s) (J : Finset (Pos k)) :
    (∑ j, term f v t j J) = omitted J * mass s k J.card := by
  have hj' : J.card ≤ 3*k := (card_le_univ J).trans (card_interior _).le
  have hn : s-4*k+J.card ≤ (t.pool \ core t.points).card := by
    rw [free_size t.inject,hb]
    omega
  simp_rw [term_average f v t J]
  rw [← ber_sum,LinearLayer.mass,← hb,← free_size t.inject]
  apply on_layer _ hn
  intro Z hz
  have hm : pattern t.points J ∪ Z ⊆ t.pool :=
    union_subset (sdiff_subset.trans (block_sub _ _)) (hz.trans sdiff_subset)
  have hc := fixed_size t.inject J hz
  have he : (pattern t.points J ∪ Z).card = s ↔ Z.card = s-4*k+J.card := by omega
  rw [p.eqn _ _ (hm.trans hf),Layout.tree,comparison_slack t.inject t.owner hm
    (union_inter sdiff_subset hz)]
  simp only [he]

lemma Products.one (p : Products H s f v) (t : Layout n k)
    (h : 0 < v j t) (hs : S ⊆ H) (hz : subtourSlack t.tree S = 0) : f j S = 0 := by
  have hh : v j t * f j S ≤ 0 := by
    refine (single_le_sum (fun i _ => mul_nonneg (p.right i t) (p.left i S)) (mem_univ j)).trans ?_
    rw [p.eqn t S hs,hz,ite_self]
  exact le_antisymm (nonpos_of_mul_nonpos_right hh h) (p.left j S)

lemma Products.full (p : Products H s f v) (t : Layout n k) (hf : t.pool ⊆ H)
    (h : 0 < v j t) : gain t.points (f j) ∅ = 0 := by
  rw [gain,condition (core_sub _) (pattern_sub _ _)]
  refine (BranchingMean.ber_congr (g := fun _ => 0) ?_ _).trans (ber_const _ _ _)
  intro Z hz
  have hm : pattern t.points ∅ ∪ Z ⊆ t.pool :=
    union_subset (sdiff_subset.trans (block_sub _ _)) (hz.trans sdiff_subset)
  exact p.one t h (hm.trans hf) (all_zero t.inject t.owner hm (union_inter sdiff_subset hz))

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
