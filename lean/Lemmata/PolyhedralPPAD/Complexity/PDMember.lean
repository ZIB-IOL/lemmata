module

public import Lemmata.PolyhedralPPAD.Complexity.PDSignCirc
public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPG

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The membership instance of a `PDCode`: the door EndOfLine instance and its solutions

For an agreeing code `d` and tolerance exponent `r`, the door EndOfLine instance of the sign
colouring circuit `pdColCirc` (`WeakCircE.doorEOL`) has the bytes
`eolEnc (d.1 + pdM d) (pow2B (pdN (d, r))) (pdColR d r)`, computed in polynomial time from
`(d, r)` (**`poly_pdEnc`**); every solution `b` reads (`qDec`) the base point `q` of a valid,
fully coloured top node, whence an exact integral point `num` that is feasible with every gain
at most `2^{-r}` (**`pd_member`**, via `code_endpoint`).

* `pow2B e`: the bits of `2^e` (`bv_pow2B`), `Poly`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDCirc

open Circ WeakBits WeakEOL WeakCirc PDColour PDSign PDData PDSystems Repair PDRepair
open Superstring.BitCode Superstring.BitCode.Poly

/-- The bits of `2^e`, least significant first. -/
def pow2B (e : ℕ) : List Bool := (List.range e).map (fun _ => false) ++ [true]

lemma bv_pow2B : ∀ e, Complexity.bv (pow2B e) = 2 ^ e
  | 0 => rfl
  | e + 1 => by
    have : pow2B (e + 1) = false :: pow2B e := by
      simp [pow2B, List.range_succ_eq_map, List.map_map, Function.comp_def]
    rw [this, Complexity.bv, bv_pow2B e, pow_succ]
    simp; ring

theorem poly_pow2B : Poly pow2B := by
  unfold pow2B
  have : Poly (fun e : ℕ => (List.range e).map (fun _ => false)) :=
    mapFnC (f := fun _ _ => false) (const false) Poly.range
  exact Poly.append.comp (this.pair (const [true]))

/-- **The bytes of the membership instance**, from `(d, r)`. -/
def pdEnc (q : PDCode × ℕ) : BitString :=
  eolEnc (q.1.1 + pdM q.1) (pow2B (pdN q)) (pdColR q.1 q.2)

/-- **The membership instance's bytes are computed in polynomial time.** -/
theorem poly_pdEnc : Poly pdEnc := by
  unfold pdEnc
  have h1 : Poly (fun q : PDCode × ℕ => q.1.1 + pdM q.1) := by fun_prop
  have h2 := poly_pow2B.comp poly_pdN
  have := poly_eolEnc.comp (h1.pair (h2.pair poly_pdColR))
  simp only [Function.comp_def] at this
  exact this

/-- **The membership reduction of an agreeing code**: the door EndOfLine instance of the sign
circuit has the bytes `pdEnc (d, r)`, and every solution reads (`qDec`) the base point of a node
that yields an exact feasible integral point with every gain at most `2^{-r}`. -/
theorem pd_member {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ} (h : PDAgree d n s M S c U V) (r : ℕ) (hD : 0 < n + mOf n s)
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid (sysA c S) (sysB U V) u₀ j ≤ 0) :
    (doorEOL (sCol_colouring (pow_pos two_pos (pdN (d, r)))) (pow_pos two_pos _) hD
      (pdColCirc h r)).encode = pdEnc (d, r) ∧
    ∀ b, (doorEOL (sCol_colouring (pow_pos two_pos (pdN (d, r)))) (pow_pos two_pos _) hD
      (pdColCirc h r)).IsSolution b →
      ∃ x : Node (n + mOf n s),
        (qDec (d.1 + pdM d) (pow2B (pdN (d, r))) (List.ofFn b)).map Complexity.bv =
          List.ofFn x.q ∧
        ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
          (∀ j, resid (sysA c S) (sysB U V) (repPt num) j ≤ 0) ∧
          ∀ u : Fin n → ℝ, (∀ j, resid (sysA c S) (sysB U V) u j ≤ 0) →
            Gain M (repPt num) u ≤ 1 / 2 ^ r := by
  have hD' : d.1 + pdM d = n + mOf n s := by rw [h.dim, pdM_eq h]; rfl
  constructor
  · rw [doorEOL_encode _ _ hD _ (rep_pdColCirc h r) (bv_pow2B _), pdEnc, hD']
  · intro b hb
    obtain ⟨x, -, hv, -, he, hfc, -, hq⟩ := doorEOL_qDec _ _ hD _ (bv_pow2B _) b hb
    refine ⟨x, by rw [hD']; exact hq, ?_⟩
    exact code_endpoint h r hu₀ hv he hfc

end PDCirc
end Lemmata.PolyhedralPPAD
