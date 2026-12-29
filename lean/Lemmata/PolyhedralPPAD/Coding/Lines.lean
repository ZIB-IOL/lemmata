module

public import Lemmata.PolyhedralPPAD.Coding.TensorEnc
public import Lemmata.PolyhedralPPAD.Lookup.Enc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Axis lines of `F^n`

Manuscript: Section 5.3, the line tables of the lookup polytope ("a table on the `q^κ` words
of degree less than `κ` for every axis line").

`Line F n` indexes the axis lines of `Sites F n`, matching the recursion of `QT`: a line of
`Sites F (n+1) = Sites F n × F` is a line of `Sites F n` with a fixed last coordinate, or the
last-coordinate line through a point of `Sites F n`. `onLine ℓ t` is the site of `ℓ` at
parameter `t`.

* `QT_of_lines`: a family of probability laws whose restriction to every axis line lies in
  the hull of the Reed–Solomon words lies in `QT`.
* `TC_line`: a tensor-code word restricts to a Reed–Solomon word on every axis line.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

open Lemmata.PolyhedralPPAD.Lookup (instDecEqSites)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Axis lines of `Sites F n`. -/
def Line (F : Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => (Line F n × F) ⊕ Sites F n

instance instFintypeLine (F : Type) [Fintype F] : (n : ℕ) → Fintype (Line F n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => @instFintypeSum _ _ (@instFintypeProd _ _ (instFintypeLine F n) _)
      (instFintypeSites F n)

/-- Ranks of axis lines. -/
instance instRankedLine (F : Type) [Ranked F] : (n : ℕ) → Ranked (Line F n)
  | 0 => inferInstanceAs (Ranked Empty)
  | n + 1 => letI := instRankedLine F n
      inferInstanceAs (Ranked ((Line F n × F) ⊕ Sites F n))

instance instDecEqLine (F : Type) [DecidableEq F] : (n : ℕ) → DecidableEq (Line F n)
  | 0 => fun a => nomatch a
  | n + 1 => @instDecidableEqSum _ _ (@instDecidableEqProd _ _ (instDecEqLine F n) _)
      (instDecEqSites F n)

/-- The site of a line at a parameter. -/
def onLine : {n : ℕ} → Line F n → F → Sites F n
  | 0, ℓ, _ => nomatch ℓ
  | _ + 1, Sum.inl (ℓ, y), t => (onLine ℓ t, y)
  | _ + 1, Sum.inr x, t => (x, t)

/-- A family whose site laws are probabilities and whose restriction to every axis line lies
in the Reed–Solomon hull lies in `QT`. -/
theorem QT_of_lines (k : ℕ) :
    ∀ {n : ℕ} (p : Fam (Sites F n) F), (∀ i, IsProb (p i)) →
      (∀ ℓ : Line F n, (fun t => p (onLine ℓ t)) ∈ hull (rsCode k)) → p ∈ QT F k n
  | 0, _, hp, _ => hp
  | n + 1, p, hp, hl =>
    ⟨fun y => QT_of_lines k (fun x => p (x, y)) (fun x => hp (x, y))
        (fun ℓ => hl (Sum.inl (ℓ, y))),
      fun x => hl (Sum.inr x)⟩

/-- A tensor-code word restricts to a Reed–Solomon word on every axis line. -/
theorem TC_line (k : ℕ) : ∀ {n : ℕ} {w : Sites F n → F}, w ∈ TC k n →
    ∀ ℓ : Line F n, (fun t => w (onLine ℓ t)) ∈ rsCode k
  | 0, _, _, ℓ => nomatch ℓ
  | _ + 1, _, hw, Sum.inl (ℓ, y) => TC_line k (hw.1 y) ℓ
  | _ + 1, _, hw, Sum.inr x => hw.2 x

end Lemmata.PolyhedralPPAD.Coding
