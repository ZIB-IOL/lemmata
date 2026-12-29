module

public import Lemmata.PolyhedralPPAD.Complexity.KQE
public import Lemmata.PolyhedralPPAD.Complexity.SignCost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The cost of `kQ` from `E.encode`

**`kqE` is `Poly`** (`poly_kqE`), on every input `(l, vc, wc)`, malformed codes
included. With `kqE_rk` (`Complexity/KQE.lean`), the matrix `kQ` of the instance of `E` is
computed from `E.encode` and the codes of its indices by an actual bit-stack program in
polynomial time.

* `gcdF F L` is the fold of `Nat.gcd` over the list of values `L.map F` (`gcdF_map`); the gcd
  fold is size additive (`gcd a x ≤ a + x`), and `Nat.gcd` is `IntPoly.gcd`.
* `gqE`: the gcd of `dA · m` and the gcd fold of `|nqE|` over the uniform enumeration `enumP`.
* `mE`: lengths of the enumerations `enumOA`, `enumVA`.
* `kxE = mE · nqE / gqE`, by `IntPoly.mulInt` and `IntPoly.edivNat`; `kqE` dispatches on the tags.
-/

namespace Lemmata.PolyhedralPPAD.KQE

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE RowsE SignE
open Superstring.BitCode Superstring.BitCode.Poly IntPoly GraphData LenE

/-! ### The gcd fold -/

lemma gcdF_map (F : List ℕ → ℕ) (L : List (List ℕ)) :
    gcdF F L = (L.map F).foldl (fun a x => Nat.gcd a x) 0 := by
  rw [gcdF, List.foldl_map]

lemma gcd_le_add (a x : ℕ) : Nat.gcd a x ≤ a + x := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.gcd_le_left x ha).trans (Nat.le_add_right a x)

/-- **The gcd fold over a list of naturals.** -/
theorem gcdFold : Poly (fun xs : List ℕ => xs.foldl (fun a x => Nat.gcd a x) 0) := by
  have hf := foldl_additive (f := fun a x : ℕ => Nat.gcd a x) IntPoly.gcd Polynomial.X (by
    intro a x
    have := gcd_le_add a x
    simp only [bitSize_nat, Polynomial.eval_X]
    omega)
  exact hf.comp (id.pair (const 0))

/-! ### `g`, the factor `|O| + |V| + 1`, `kX`, `kQ` -/

attribute [local irreducible] nqE pfst psnd mOf enumP in
theorem poly_gqE : Poly gqE := by
  unfold gqE
  simp only [gcdF_map]
  have hv := mapFn (f := fun q : List Bool × List ℕ => (nqE q.1 (pfst q.2) (psnd q.2)).natAbs)
    (natAbs.comp (nqEFn fst (pfstFn snd) (psndFn snd))) enumP.poly
  exact gcdFn (Poly.mul.comp ((const dA).pair poly_mOf)) (gcdFold.comp hv)

attribute [local irreducible] enumOA enumVA in
theorem poly_mE : Poly mE := by
  unfold mE
  have hO : Poly (fun l => (enumOA.f l).length) :=
    Poly.comp (g := List.length) Poly.length enumOA.poly
  have hV : Poly (fun l => (enumVA.f l).length) :=
    Poly.comp (g := List.length) Poly.length enumVA.poly
  exact Poly.add.comp ((Poly.add.comp (hO.pair hV)).pair (const 1))

attribute [local irreducible] nqE gqE mE in
/-- **`kX` from `E.encode` and the codes is `Poly`.** -/
theorem poly_kxE : Poly (fun p : List Bool × List ℕ × List ℕ => kxE p.1 p.2.1 p.2.2) := by
  unfold kxE
  exact edivNatFn (mulIntFn (natCastIntFn (poly_mE.comp fst)) poly_nqE) (poly_gqE.comp fst)

attribute [local irreducible] kxE in
@[fun_prop] theorem kxEFn {α : Type} [Coded α] {l : α → List Bool} {r x : α → List ℕ}
    (hl : Poly l) (hr : Poly r) (hx : Poly x) : Poly (fun a => kxE (l a) (r a) (x a)) :=
  Poly.comp (g := fun p : List Bool × List ℕ × List ℕ => kxE p.1 p.2.1 p.2.2) poly_kxE
    (hl.pair (hr.pair hx))

attribute [local irreducible] kxE AllowE.entry in
/-- **`kQ` from `E.encode` and the codes is `Poly`**, on all inputs. -/
theorem poly_kqE : Poly (fun p : List Bool × List ℕ × List ℕ => kqE p.1 p.2.1 p.2.2) := by
  unfold kqE
  exact iteP (andP (eqFn (entryFn (fst.comp snd) (const 0)) (const 0))
      (eqFn (entryFn (snd.comp snd) (const 0)) (const 0)))
    (kxEFn fst (Poly.drop.comp ((const 1).pair (fst.comp snd)))
      (Poly.drop.comp ((const 1).pair (snd.comp snd))))
    (const 0)

/-- **`kQ` of the instance of `E` is computed from `E.encode` and the codes, in polynomial
time.** `kqE` is an actual bit-stack program (`poly_kqE`) and agrees with `kQ` (`kqE_rk`). -/
theorem kQ_poly : Poly (fun p : List Bool × List ℕ × List ℕ => kqE p.1 p.2.1 p.2.2) ∧
    ∀ (E : EndOfLine) (v w : (Sys (encE E) (progA (encE E).m)).V),
      kqE E.encode (rk v) (rk w) = kQ (encE E) (progA (encE E).m) (recip E) v w :=
  ⟨poly_kqE, kqE_rk⟩

end Lemmata.PolyhedralPPAD.KQE
