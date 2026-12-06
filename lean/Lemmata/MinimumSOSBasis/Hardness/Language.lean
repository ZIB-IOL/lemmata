module

public import Lemmata.MinimumSOSBasis.Definitions
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.Classes
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.SAT

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity
open scoped BigOperators

abbrev Row := SAT.Clause

/-- The first row records the number of variables and the absolute support threshold. -/
def header (n t : ℕ) : Row := [⟨n, true⟩, ⟨t, true⟩]

/-- A term record contains a signed numerator, a positive denominator, and at most four
variable indices, with repetition encoding powers. All numbers use unary codes. -/
def ValidTerm (n : ℕ) (r : Row) : Prop :=
  ∃ (a d : ℕ) (sign : Bool) (v : List (Fin n)),
    0 < a ∧ 0 < d ∧ v.length ≤ 4 ∧
    r = ⟨a, sign⟩ :: ⟨d, true⟩ :: v.map (fun i => ⟨i.val, true⟩)

def termExponent (n : ℕ) (r : Row) : Exponent n :=
  ((r.drop 2).map (fun l => if h : l.var < n then Finsupp.single ⟨l.var, h⟩ 1 else 0)).sum

def termCoefficient (r : Row) : ℝ :=
  match r with
  | a :: d :: _ => (if a.positive then (a.var : ℝ) else -(a.var : ℝ)) / (d.var : ℝ)
  | _ => 0

def termPolynomial (n : ℕ) (r : Row) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.monomial (termExponent n r) (termCoefficient r)

def termsPolynomial (n : ℕ) (rs : List Row) : MvPolynomial (Fin n) ℝ :=
  (rs.map (termPolynomial n)).sum

/-- The target language on binary strings. Malformed strings are rejected.
The matrix witnesses remain arbitrary real PSD matrices. -/
def SparseGramLanguage (input : Word) : Prop :=
  ∃ (n t : ℕ) (rs : List Row),
    SAT.encode (header n t :: rs) = input ∧ (∀ r ∈ rs, ValidTerm n r) ∧
    ∃ Q : Gram n, Q.PosSemidef ∧ gramPolynomial Q = termsPolynomial n rs ∧
      (diagonalSupport Q).card ≤ t

/-- Valid term-list encodings of graph quartics, independently of the
support threshold. Each such polynomial is homogeneous of degree four and SOS. -/
def GraphQuarticInput (input : Word) : Prop :=
  ∃ (n t : ℕ) (rows : List Row) (G : SimpleGraph (Fin n)),
    SAT.encode (header n t :: rows) = input ∧ (∀ r ∈ rows, ValidTerm n r) ∧
      termsPolynomial n rows = graphPolynomial G

def GraphQuarticLanguage (input : Word) : Prop :=
  GraphQuarticInput input ∧ SparseGramLanguage input


end Lemmata.MinimumSOSBasis.Hardness
