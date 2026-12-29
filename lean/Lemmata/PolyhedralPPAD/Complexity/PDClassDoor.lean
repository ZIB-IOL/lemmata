module

public import Lemmata.PolyhedralPPAD.Complexity.PDDoor
public import Lemmata.PolyhedralPPAD.Complexity.PDSystems

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Door-instance endpoints of the two concrete classes

For either class, with the explicit scales of `PDScales` and any colour circuit `ColCirc` for the
signed primal–dual colouring of the concrete system of `PDSystems`, every End-of-Line solution
`w` of the door instance encodes a node whose base `q` is read by the `Poly` decoder `qDec`, and
which yields an integer vector `num` (`num_n > 0`) with `SolvesVI P M ρ (num_{<n}/num_n)`.

The colour circuit stays abstract; its construction, the computable repair decoder and their
`Poly` costs are separate.
-/

namespace Lemmata.PolyhedralPPAD
namespace PDSystems

open WeakEOL WeakCirc WeakBits PDColour PDRepair PDScales

/-- **Class (1): every door endpoint gives an exact rational VI solution.** -/
theorem class1_door (A : MatchingInstance) (ρ : ℚ) (hρ : 0 < ρ) :
    let n := A.H.ne
    let m := (A.H.ne + A.H.ne) + (A.H.nv + A.H.nv)
    let l := Nat.size (n + m + 1)
    let r := Nat.size ρ.den
    let N := 2 ^ nE n m l r
    ∀ (hd : 0 < n + m)
      (Cc : ColCirc (n + m) N (sCol (pdF A.M.apply (rA (A1 A)) (rb (b1 A)) (2 ^ bE n m l r)) N))
      {nb : List Bool}, Complexity.bv nb = N → ∀ w : Word (width (n + m) N),
      (doorEOL (sCol_colouring (Nat.pos_of_ne_zero (by positivity))) (Nat.pos_of_ne_zero
        (by positivity)) hd Cc).IsSolution w →
      ∃ x : Node (n + m), (qDec (n + m) nb (List.ofFn w)).map Complexity.bv = List.ofFn x.q ∧
        ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
          SolvesVI A.H.matchingPolytope A.M ρ (repPt num) := by
  intro n m l r N hd Cc nb hNb w hw
  obtain ⟨x, -, hv, -, he, hfc, -, hq⟩ := doorEOL_qDec _ _ hd Cc hNb w hw
  exact ⟨x, hq, class1_endpoint A ρ hρ x hv he hfc⟩

/-- **Class (2): every door endpoint gives an exact rational VI solution.** -/
theorem class2_door (A : FullInstance) (ρ : ℚ) (hρ : 0 < ρ) :
    let n := A.n
    let m := (A.n + A.n) + (A.sets.length + A.sets.length)
    let l := Nat.size (n + m + H2 A)
    let r := Nat.size ρ.den
    let N := 2 ^ nE n m l r
    ∀ (hd : 0 < n + m)
      (Cc : ColCirc (n + m) N (sCol (pdF A.M.apply (rA (A2 A)) (rb (b2 A)) (2 ^ bE n m l r)) N))
      {nb : List Bool}, Complexity.bv nb = N → ∀ w : Word (width (n + m) N),
      (doorEOL (sCol_colouring (Nat.pos_of_ne_zero (by positivity))) (Nat.pos_of_ne_zero
        (by positivity)) hd Cc).IsSolution w →
      ∃ x : Node (n + m), (qDec (n + m) nb (List.ofFn w)).map Complexity.bv = List.ofFn x.q ∧
        ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
          SolvesVI A.polytope A.M ρ (repPt num) := by
  intro n m l r N hd Cc nb hNb w hw
  obtain ⟨x, -, hv, -, he, hfc, -, hq⟩ := doorEOL_qDec _ _ hd Cc hNb w hw
  exact ⟨x, hq, class2_endpoint A ρ hρ x hv he hfc⟩

end PDSystems
end Lemmata.PolyhedralPPAD
