module

public import Lemmata.MinimumSOSBasis.Reduction
public import Lemmata.MinimumSOSBasis.Hardness.Language

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness

open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity
open scoped BigOperators

theorem sparseGramLanguage_encode (n t : ℕ) (rs : List Row)
    (hv : ∀ r ∈ rs, ValidTerm n r) :
    SparseGramLanguage (SAT.encode (header n t :: rs)) ↔
      ∃ Q : Gram n, Q.PosSemidef ∧ gramPolynomial Q = termsPolynomial n rs ∧
        (diagonalSupport Q).card ≤ t := by
  constructor
  · rintro ⟨n', t', rs', he, _, hQ⟩
    have hs := SAT.encode_injective _ _ he
    have hhead := (List.cons.inj hs).1
    have hn : n' = n := by
      have h := congrArg (fun r : Row => r[0]?.map SAT.Literal.var) hhead
      simpa [header] using h
    have ht : t' = t := by
      have h := congrArg (fun r : Row => r[1]?.map SAT.Literal.var) hhead
      simpa [header] using h
    subst n'; subst t'
    exact (List.cons.inj hs).2 ▸ hQ
  · exact fun h => ⟨n, t, rs, rfl, hv, h⟩

def vertexTerm (i : ℕ) : Row :=
  [⟨1,true⟩, ⟨1,true⟩, ⟨i,true⟩, ⟨i,true⟩, ⟨i,true⟩, ⟨i,true⟩]

def edgeTerm (i j : ℕ) : Row :=
  [⟨2,true⟩, ⟨1,true⟩, ⟨i,true⟩, ⟨i,true⟩, ⟨j,true⟩, ⟨j,true⟩]

theorem valid_vertexTerm {n : ℕ} (i : Fin n) : ValidTerm n (vertexTerm i.val) := by
  exact ⟨1, 1, true, [i,i,i,i], by decide, by decide, by simp, rfl⟩

theorem valid_edgeTerm {n : ℕ} (i j : Fin n) : ValidTerm n (edgeTerm i.val j.val) := by
  exact ⟨2, 1, true, [i,i,j,j], by decide, by decide, by simp, rfl⟩

theorem polynomial_vertexTerm {n : ℕ} (i : Fin n) :
    termPolynomial n (vertexTerm i.val) = MvPolynomial.monomial (Finsupp.single i 4) 1 := by
  simp [termPolynomial, termExponent, termCoefficient, vertexTerm, i.isLt,
    ← Finsupp.single_add]

theorem polynomial_edgeTerm {n : ℕ} (i j : Fin n) :
    termPolynomial n (edgeTerm i.val j.val) =
      MvPolynomial.monomial (Finsupp.single i 2 + Finsupp.single j 2) 2 := by
  simp [termPolynomial, termExponent, termCoefficient, edgeTerm, i.isLt, j.isLt,
    ← add_assoc, ← Finsupp.single_add]

end Lemmata.MinimumSOSBasis.Hardness
