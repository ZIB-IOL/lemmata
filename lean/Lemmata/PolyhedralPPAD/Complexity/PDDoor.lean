module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPG
public import Lemmata.PolyhedralPPAD.Complexity.PDColour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# End-of-Line endpoints of the signed primal–dual colouring

Composition of the door instance (`WeakCirc.doorEOL`, any colour circuit `ColCirc` for the
signed colouring `PDColour.sCol (pdF M.apply A b B) N`) with `PDColour.matching_endpoint`:
every End-of-Line solution decodes (`WeakCirc.qDec`, values `x.q`) to a base whose primal block
`x̄ = (q_i / N)_{i<n}` lies in the cube, has gain at most `(n+m)C/N` against every feasible
point, and violates every row by at most `((n+m)C/N + n)/B` (stated multiplied by `B`).

The colour circuit is kept abstract: the concrete sign circuit, its code and its `Poly`
generator, and the exact repair of `x̄`, are separate obligations.
-/

namespace Lemmata.PolyhedralPPAD
namespace PDColour

open WeakEOL WeakCirc WeakBits

variable {n m : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ} {B H : ℝ}

/-- **Every endpoint of the door instance of the signed primal–dual colouring** decodes, by the
`Poly` map `qDec`, to grid coordinates `q` (`(qDec …).map bv = List.ofFn q`, `q i < N`) whose
primal block `x̄ = (q_i/N)_{i<n}` satisfies the gain and row bounds of `matching_endpoint`. -/
theorem door_endpoint (M : Matching (Fin n)) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hA : ∀ j i, |A j i| ≤ H) (hbH : ∀ j, |b j| ≤ H) {C : ℝ}
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C) {N : ℕ} (hN : 0 < N) (hd : 0 < n + m)
    (Cc : ColCirc (n + m) N (sCol (pdF M.apply A b B) N)) {nb : List Bool}
    (hNb : Complexity.bv nb = N) (w : Word (width (n + m) N))
    (hw : (doorEOL (sCol_colouring hN) hN hd Cc).IsSolution w) :
    ∃ q : Fin (n + m) → ℕ, (∀ i, q i < N) ∧
      (qDec (n + m) nb (List.ofFn w)).map Complexity.bv = List.ofFn q ∧
      xP (sc N q) ∈ cube (Fin n) ∧
      (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) →
        Gain M (xP (sc N q)) u ≤ (n + m : ℕ) * (C * (1 / N))) ∧
      (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) → ∀ j,
        B * (rows A (xP (sc N q)) j - b j) ≤ (n + m : ℕ) * (C * (1 / N)) + n) := by
  obtain ⟨x, -, hv, -, he, hfc, -, hq⟩ := doorEOL_qDec (sCol_colouring hN) hN hd Cc hNb w hw
  exact ⟨x.q, fun i => hv.q_lt i (by rw [he]; exact i.isLt), hq,
    matching_endpoint M hB hH hA hbH hC hN hv he hfc⟩

end PDColour
end Lemmata.PolyhedralPPAD
