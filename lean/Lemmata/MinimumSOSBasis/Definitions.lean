module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Canonical Gram matrices on all monomials of degree at most two. -/

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section

namespace Lemmata.MinimumSOSBasis

local notation "single" => Finsupp.single

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Basis (n : ℕ) := {a : Exponent n // a.degree ≤ 2}

instance (n : ℕ) : Fintype (Basis n) :=
  (Finsupp.finite_of_degree_le 2).fintype

def zero (n : ℕ) : Basis n := ⟨0, by simp⟩
def linear {n : ℕ} (i : Fin n) : Basis n := ⟨single i 1, by simp⟩
def square {n : ℕ} (i : Fin n) : Basis n := ⟨single i 2, by simp⟩
def mixed {n : ℕ} (i j : Fin n) : Basis n :=
  ⟨single i 1 + single j 1, by simp⟩

abbrev Gram (n : ℕ) := Matrix (Basis n) (Basis n) ℝ

def coefficient {n : ℕ} (d : Exponent n) (p : MvPolynomial (Fin n) ℝ) : ℝ := p.coeff d

/-- The literal polynomial `z₂ᵀ Q z₂`, including every ordered collision. -/
def gramPolynomial {n : ℕ} (Q : Gram n) : MvPolynomial (Fin n) ℝ :=
  ∑ a, ∑ b, MvPolynomial.monomial (a.val + b.val) (Q a b)

def diagonalSupport {n : ℕ} (Q : Gram n) : Finset (Basis n) :=
  univ.filter (fun a => Q a a ≠ 0)

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

instance (n : ℕ) : Fintype (Pair n) := by unfold Pair; infer_instance

def graphPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) : MvPolynomial (Fin n) ℝ :=
  by
    classical
    exact (∑ i, MvPolynomial.monomial (single i 4) 1) +
      ∑ (p : Pair n), MvPolynomial.monomial
        (single p.val.1 2 + single p.val.2 2) (if G.Adj p.val.1 p.val.2 then 2 else 0)

def Feasible {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Gram n) : Prop :=
  Q.PosSemidef ∧ gramPolynomial Q = graphPolynomial G


end Lemmata.MinimumSOSBasis
