module

public import Lemmata.MinimumSOSBasis.Hardness.Language
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace Lemmata.MinimumSOSBasis

open Dependency.Complexity

/-- A single set of at most `t` distinct monomials supports every summand of a
real SOS decomposition. Neither the exponents nor the summand degrees are bounded. -/
def HasSOSBasis {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (t : ℕ) : Prop :=
  ∃ S : Finset (Exponent n), S.card ≤ t ∧
    ∃ (r : ℕ) (h : Fin r → MvPolynomial (Fin n) ℝ),
      (∀ i, (h i).support ⊆ S) ∧ ∑ i, (h i) ^ 2 = p

/-- Inputs representing a rational polynomial of degree at most four that admits a global
SOS monomial basis of size at most the encoded threshold. -/
def GlobalSOSBasisLanguage (input : Word) : Prop :=
  ∃ (n t : ℕ) (rows : List Hardness.Row),
    SAT.encode (Hardness.header n t :: rows) = input ∧
    (∀ row ∈ rows, Hardness.ValidTerm n row) ∧ HasSOSBasis (Hardness.termsPolynomial n rows) t

/-- Global minimum SOS basis selection at degree at most four is NP-hard. -/
def GlobalSOSBasisNPHard : Prop := NPHard GlobalSOSBasisLanguage

/-- The same problem restricted to graph quartics. -/
def GraphQuarticGlobalSOSBasisNPHard : Prop :=
  NPHard (fun input => Hardness.GraphQuarticInput input ∧ GlobalSOSBasisLanguage input)

/-- A unit monomial square is encoded by the indices `i,i,j,j` in a quartic
term. The same record gives the rational square summand `X i * X j`. -/
def IsUnitSquareRow (n : ℕ) (row : Hardness.Row) : Prop :=
  ∃ i j : Fin n,
    row = [⟨1,true⟩, ⟨1,true⟩, ⟨i.val,true⟩, ⟨i.val,true⟩, ⟨j.val,true⟩, ⟨j.val,true⟩]

/-- Read one rational square root from a term by keeping the first index
of each repeated pair. Only its values on unit-square records are used. -/
def rationalSquareRoot (n : ℕ) (row : Hardness.Row) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.monomial (Hardness.termExponent n
    (row.take 2 ++ (row.drop 2).take 1 ++ (row.drop 4).take 1)) 1

/-- The output itself encodes both the quartic and an explicit rational SOS.
Every promised polynomial is a graph quartic on at least one vertex. -/
def ExplicitGraphQuartic (input : Word) : Prop :=
  ∃ (n t : ℕ) (rows : List Hardness.Row) (G : SimpleGraph (Fin n)),
    0 < n ∧ SAT.encode (Hardness.header n t :: rows) = input ∧
    (∀ row ∈ rows, IsUnitSquareRow n row) ∧
    Hardness.termsPolynomial n rows = graphPolynomial G ∧
    (graphPolynomial G).IsHomogeneous 4 ∧ (graphPolynomial G).totalDegree = 4 ∧
    (∀ a ∈ (graphPolynomial G).support,
      (graphPolynomial G).coeff a = 1 ∨ (graphPolynomial G).coeff a = 2) ∧
    (rows.map (fun row => (MvPolynomial.map (Rat.castHom ℝ) (rationalSquareRoot n row)) ^ 2)).sum =
      Hardness.termsPolynomial n rows

/-- A polynomial-time many-one reduction whose every output carries the
promised graph quartic and its rational SOS, on both yes- and no-inputs. -/
def ExplicitGlobalSOSBasisHardness : Prop :=
  ∀ L : Language, InNP L → ∃ f : Word → Word, PolyTime f ∧
    ∀ w, ExplicitGraphQuartic (f w) ∧ (L w ↔ GlobalSOSBasisLanguage (f w))

/-- Every machine-defined NP language reduces in polynomial time to canonical
Gram diagonal support, using the rational term-list encoding. -/
def SparseGramNPHard : Prop :=
  Dependency.Complexity.NPHard Hardness.SparseGramLanguage

/-- The same hardness holds when the interpreted input polynomial is a graph
quartic, hence a homogeneous quartic sum of squares. -/
def GraphQuarticNPHard : Prop :=
  Dependency.Complexity.NPHard Hardness.GraphQuarticLanguage

end Lemmata.MinimumSOSBasis
