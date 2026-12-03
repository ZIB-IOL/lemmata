module

public import Lemmata.StrongReductions.Defs

@[expose] public section

/-!
# Strong reductions for extended formulations: the statements

Fractional optimization problems: the factorization theorem, reductions with distortion, and the
case of a constant denominator. The matching problem on a 3-regular graph.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations
open Lemmata.MatchingSchemes hiding IsPerfectMatching crossing insideEdges matchingSlack
  fcMatchingOddSets
open Matrix

universe u v w x

/-! ### Fractional optimization problems -/

/-- **Fractional formulation complexity through formulations.** For a sign `τ ≠ 0`, the LP
formulation complexity of a fractional problem is at most `r` exactly when the problem has an LP
formulation with `r` inequalities in some `ℝ^d`, and its SDP formulation complexity is at most
`r` exactly when it has an SDP formulation of size `r`. -/
def FcFracSpec : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (valn vald : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (r : ℕ),
    (fcFracLP τ valn vald C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsFractionalLPFormulation τ valn vald C Sd L s p wn wd) ∧
    (fcFracSDP τ valn vald C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsFractionalSDPFormulation τ valn vald C Sd L G p wn wd)

/-- **The factorization theorem for fractional optimization problems.** For a sign `τ ≠ 0`, the
LP formulation complexity of a fractional optimization problem is the LP rank of its slack
matrix, and its SDP formulation complexity is the SDP rank of its slack matrix. -/
def FractionalFactorization : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (valn vald : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    fcFracLP τ valn vald C Sd = lpRank (fractionalSlack τ valn vald C Sd) ∧
      fcFracSDP τ valn vald C Sd = sdpRank (fractionalSlack τ valn vald C Sd)

/-- **Reductions between fractional problems.** Let two fractional problems have signs
`τ₁, τ₂ ≠ 0`. Let the instances and the solutions of the first problem be mapped to those of the
second, such that every instance `f` that satisfies the first soundness guarantee is mapped to
an instance that satisfies the second, with
`τ₁ (C₁ f · vald₁ f s - valn₁ f s) = τ₂ (C₂ f* · vald₂ f* s* - valn₂ f* s*) · Nn₁ f s + Nn₂ f s`
and `vald₁ f s = vald₂ f* s* · Nd₁ f s + Nd₂ f s`. Then, with the matrices `N₁` and `N₂`
obtained by stacking `Nn₁` on `Nd₁` and `Nn₂` on `Nd₂`,
`fc_LP 𝒫₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * fc_LP 𝒫₂` and
`fc_SDP 𝒫₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * fc_SDP 𝒫₂`. -/
def FractionalReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (valn₁ vald₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (valn₂ vald₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (Nn₁ Nd₁ Nn₂ Nd₂ : Matrix Inst₁ Sol₁ ℝ),
    (∀ f, IsSoundFractional τ₁ valn₁ vald₁ Sd₁ f →
      IsSoundFractional τ₂ valn₂ vald₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f * vald₁ f s - valn₁ f s) =
          τ₂ * (C₂ (inst f) * vald₂ (inst f) (sol s) - valn₂ (inst f) (sol s)) * Nn₁ f s +
            Nn₂ f s ∧
        vald₁ f s = vald₂ (inst f) (sol s) * Nd₁ f s + Nd₂ f s) →
      fcFracLP τ₁ valn₁ vald₁ C₁ Sd₁ ≤
          lpRank (stack Nn₂ Nd₂) + lpRank (stack Nn₁ Nd₁) +
            nonnegRank (stack Nn₁ Nd₁) * fcFracLP τ₂ valn₂ vald₂ C₂ Sd₂ ∧
        fcFracSDP τ₁ valn₁ vald₁ C₁ Sd₁ ≤
          sdpRank (stack Nn₂ Nd₂) + sdpRank (stack Nn₁ Nd₁) +
            psdRank (stack Nn₁ Nd₁) * fcFracSDP τ₂ valn₂ vald₂ C₂ Sd₂

/-- **Constant denominators.** For a sign `τ ≠ 0`, a fractional problem with the constant
denominator `1` has the formulation complexities of the optimization problem with the numerator
as objective. -/
def FractionalUnit : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ),
    fcFracLP τ val (fun _ _ => 1) C Sd = fcLP τ val C Sd ∧
      fcFracSDP τ val (fun _ _ => 1) C Sd = fcSDP τ val C Sd

/-! ### Matching on a 3-regular graph -/

/-- **The graph `D` is 3-regular.** For `m ≥ 1` every vertex of the graph `D` on
`(2m + 2)(2m + 1)` vertices has exactly three neighbours. -/
def CycleMatchingGraphRegular : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ a : Fin (2 * m + 1 + 1) × Fin (2 * m + 1),
    ((cycleMatchingGraph m).neighborSet a).ncard = 3

/-- **From the complete graph to the graph `D`.** The matching problem on the complete graph on
`2m + 2` points, restricted to the complete graphs on the sets of odd size, with the guarantee
`(|U| - 1 + (1 - ε)) / 2`, reduces to the matching problem on the graph `D` with the guarantee
`⌊|U| / 2⌋ + (1 - ε) / 2`. -/
def MatchingToThreeRegular : Prop :=
  ∀ (m : ℕ) (ε : ℝ),
    fcMatchingOddSets (Fin (2 * m + 1 + 1)) (1 - ε) ≤ fcMatchingGraph (cycleMatchingGraph m) ε

/-- **Matching on a 3-regular graph.** For every `0 < ε ≤ 1` there are a constant `c > 0` and a
number `m₀` such that for `m ≥ m₀` every linear program for the matching problem on the
3-regular graph `D` on `(2m + 2)(2m + 1)` vertices, with the completeness guarantee
`⌊|U| / 2⌋ + (1 - ε) / 2` and the optimum as soundness guarantee, has at least
`2 ^ (c (2m + 2)) - 1` inequalities. -/
def MatchingThreeRegular : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ (c * (2 * m + 2)) →
      (k : ℕ∞) < fcMatchingGraph (cycleMatchingGraph m) ε

/-- **The guarantee `⌊|U| / 2⌋ + 1 / 2` is easy.** For `ε = 0` the matching problem on a graph
with `n` vertices has a linear program with at most `n²` inequalities. -/
def MatchingEasyGuarantee : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    fcMatchingGraph G 0 ≤ ((Fintype.card W ^ 2 : ℕ) : ℕ∞)

end Lemmata.StrongReductions
