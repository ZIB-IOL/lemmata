module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Lists

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The conditional row value of one function under a prescribed set
of omissions. Comparison applies after one global choice of the core.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
open BranchingLists
variable {k r q : ℕ} [NeZero k] {F : Finset V} {w : Draw (Role k) F}
  {f : Finset V → ℝ} {τ : ℝ} {D X : Finset V} {J : Finset (Pos k)}

def pattern (w : Draw (Role k) F) (J : Finset (Pos k)) := core w \ lab w J
def gain (w : Draw (Role k) F) (f : Finset V → ℝ) (J : Finset (Pos k)) :=
  BranchingLists.cond F (core w) (pattern w J) f

omit [NeZero k] in
lemma gain_nn (w : Draw (Role k) F) (hf : ∀ W, 0 ≤ f W) (J : Finset (Pos k)) :
    0 ≤ gain w f J :=
  mul_nonneg (by positivity) (mean_nn _ (masked_nn _ _ hf))

omit [NeZero k] in
lemma switch (w : Draw (Role k) F) (J : Finset (Pos k)) (p : Pos k)
    (z : V) (_ : z ∈ core w) (hne : z ≠ label w p) :
    z ∈ pattern w (insert p J) ↔ z ∈ pattern w J := by
  simp [pattern,lab,hne]

theorem factor_score (h : Regular (thin k τ F f) (wide k τ F f) w)
    (hf : ∀ W, 0 ≤ f W) (ht : 0 ≤ τ) (h₀ : gain w f ∅ = 0)
    (hex : ∀ i, special (thin k τ F f) i w → gain w f {x i} ≤ τ) :
    (∑ p, coeff p * gain w f {p}) ≤
      mult k * (∑ q ∈ edges k, gain w f (ends q)) + (4*k-2)*τ := by
  obtain ⟨D,X,hd⟩ := choose_set h
  have hc : Comparison (thin k τ F f) (wide k τ F f) w D (gain w f) τ := by
    refine ⟨h,strong_sub hd.init,hd.sub,gain_nn w hf,?_,hex,?_,?_⟩
    · intro p hp
      have hh := hd.adj (width_pos k) (width_le k) (width_mul k) (t := 1) le_rfl (fine_one k)
        hf ht hp (Or.inl rfl) (switch w ∅ p)
      unfold gain at h₀
      simpa only [gain,insert_empty_eq,h₀,mul_zero,zero_add] using hh
    · intro p t ht'
      have hh := hd.adj (width_pos k) (width_le k) (width_mul k) (t := 1) le_rfl (fine_one k)
        hf ht ht' (Or.inl rfl) (fun i hi hne => (switch w {p} t i hi hne).symm)
      simpa only [gain,mul_one] using hh
    · intro p t ht' hq
      exact hd.adj (width_pos k) (width_le k) (width_mul k) (fine_one k) le_rfl
        hf ht ht' (Or.inr hq) (fun i hi hne => (switch w {p} t i hi hne).symm)
  exact hc.score

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
