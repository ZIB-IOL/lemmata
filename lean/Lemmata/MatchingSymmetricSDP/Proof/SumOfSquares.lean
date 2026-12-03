module

public import Lemmata.MatchingSymmetricSDP.Proof.Junta

@[expose] public section

/-!
# Symmetric SDP formulations of the matching problem give sums of squares of juntas

The sum of squares lemma of the core turns a symmetric SDP formulation of size `d` into an
invariant set of at most `(d + 1 choose 2)` functions on the perfect matchings. If this number is
less than `C(n, k)`, the functions are juntas of size less than `k`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sums of squares of juntas.** -/
theorem sumOfSquares_juntas {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup V) κ] (ε : ℝ) (k : ℕ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F))
    (hn : 10 ≤ Fintype.card V) (hk : 4 * k ≤ Fintype.card V)
    (hd : (Fintype.card κ + 1).choose 2 < (Fintype.card V).choose k)
    (hsdp : IsSymmetricMatchingSDP ε L P p w ρ) (U : Finset V) (hU : Odd U.card) :
    ∃ (q : κ → κ → {μ : V → V // IsPerfectMatching μ} → ℝ) (c : ℝ), 0 ≤ c ∧
      (∀ a b, q a b ∈ Submodule.span ℝ {h | IsJunta k h}) ∧
      ∀ M : {μ : V → V // IsPerfectMatching μ},
        ((U.card : ℝ) - 1 + ε) / 2 - insideEdges M.1 U = ∑ a, ∑ b, q a b M ^ 2 + c := by
  obtain ⟨H, hfin, hcard, hinv, hsq⟩ := symmetric_sdp_sum_of_squares _ _ _ _ L P p w ρ hsdp
  have hjunta := isJunta_of_invariant k H hn hk hfin (hcard.trans_lt hd) hinv
  obtain ⟨q, c, hc, hq, hrep⟩ := hsq ⟨U, hU⟩ (isSoundInstance_oddSet ⟨U, hU⟩)
  refine ⟨q, c, hc, fun a b => Submodule.span_mono (fun h hh => hjunta h hh) (hq a b),
    fun M => ?_⟩
  have h1 := hrep M
  rwa [one_mul] at h1

end Lemmata.MatchingSymmetricSDP
