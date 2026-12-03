module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Constraint satisfaction problems

A constraint satisfaction problem is given by a family of constraints, Boolean functions of a
solution. Its instances are the finite sets of constraints (weights `0` and `1`), and the value
of an instance at a solution is the number of satisfied constraints, in the maximization
problem, or the number of unsatisfied constraints, in the minimization problem. The guarantees
are proportional to the number of constraints of the instance.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

variable {Γ S : Type*} {n k : ℕ}

/-- The number of constraints of `L` that the solution `s` satisfies: the value of the instance
`L` of a **maximum constraint satisfaction problem**. -/
def satCount (holds : Γ → S → Bool) (L : Finset Γ) (s : S) : ℝ :=
  ((L.filter fun c => holds c s = true).card : ℝ)

/-- The number of constraints of `L` that the solution `s` violates: the value of the instance
`L` of a **minimum constraint satisfaction problem**. -/
def unsatCount (holds : Γ → S → Bool) (L : Finset Γ) (s : S) : ℝ :=
  ((L.filter fun c => holds c s = false).card : ℝ)

/-- The guarantee `τ |L|`, proportional to the number of constraints of the instance `L`. -/
def scaled (τ : ℝ) (L : Finset Γ) : ℝ :=
  τ * L.card

/-- The **LP formulation complexity** `fc(𝒫, τ, σ)` of the maximum constraint satisfaction
problem with the constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee
`σ |L|`. -/
noncomputable def fcMax (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcLP 1 (satCount holds) (scaled τ) (scaled σ)

/-- The **SDP formulation complexity** of the maximum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMaxSDP (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcSDP 1 (satCount holds) (scaled τ) (scaled σ)

/-- The **LP formulation complexity** of the minimum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMin (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcLP (-1) (unsatCount holds) (scaled τ) (scaled σ)

/-- The **SDP formulation complexity** of the minimum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMinSDP (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcSDP (-1) (unsatCount holds) (scaled τ) (scaled σ)

/-! ### Constraint families on Boolean variables -/

/-- An assignment of truth values to `n` Boolean variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- The edges of the complete graph on `n` vertices: the pairs `i < j`. A set of edges is a
simple graph on `n` vertices. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- **MaxCUT.** The edge `{i, j}` is cut by the assignment `s` if `s i ≠ s j`. -/
def cutHolds (e : Edge n) (s : Assignment n) : Bool :=
  s e.1.1 != s e.1.2

/-- **Max-2-XOR.** The constraint `x_i ⊕ x_j = b`, for a pair `i < j` and a bit `b`. -/
def xorHolds (c : Edge n × Bool) (s : Assignment n) : Bool :=
  (s c.1.1.1 != s c.1.1.2) == c.2

/-- A literal: a variable `x_i`, written `(i, true)`, or its negation, written `(i, false)`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- The literal `l` is true under the assignment `s`. -/
def litHolds (l : Literal n) (s : Assignment n) : Bool :=
  s l.1 == l.2

/-- **Max-2-CONJSAT.** The conjunction of two literals. -/
def conjHolds (c : Literal n × Literal n) (s : Assignment n) : Bool :=
  litHolds c.1 s && litHolds c.2 s

/-- The clauses with at most `k` literals. -/
abbrev Clause (n k : ℕ) := {A : Finset (Literal n) // A.card ≤ k}

/-- **Max-`k`-SAT.** A clause, the disjunction of its literals, is satisfied if one of its
literals is true. -/
def satHolds (c : Clause n k) (s : Assignment n) : Bool :=
  decide (∃ l ∈ c.1, litHolds l s = true)

/-- The arcs of the complete directed graph on `n` vertices. -/
abbrev Arc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- **MaxDICUT.** The arc `(i, j)` is cut by the assignment `s` if `s i` is false and `s j` is
true: the constraint `¬x_i ∧ x_j`. -/
def dicutHolds (a : Arc n) (s : Assignment n) : Bool :=
  !s a.1.1 && s a.1.2

/-- The constraint `C` **depends only on the variables in** `A`. -/
def DependsOn (C : Assignment n → Bool) (A : Finset (Fin n)) : Prop :=
  ∀ s t : Assignment n, (∀ i ∈ A, s i = t i) → C s = C t

/-- The constraints that depend on at most two variables. -/
abbrev BinaryConstraint (n : ℕ) :=
  {C : Assignment n → Bool // ∃ A : Finset (Fin n), A.card ≤ 2 ∧ DependsOn C A}

/-- **Max-2-CSP.** All constraints that depend on at most two variables. -/
def binaryHolds (C : BinaryConstraint n) (s : Assignment n) : Bool :=
  C.1 s

/-! ### Graphs of bounded degree -/

/-- The degree of the vertex `v` in the graph with the edges `L`. -/
def edgeDegree (L : Finset (Edge n)) (v : Fin n) : ℕ :=
  (L.filter fun e => e.1.1 = v ∨ e.1.2 = v).card

/-- The LP formulation complexity of **MaxCUT on graphs of maximum degree at most `Δ`**, with
completeness guarantee `τ |E|` and soundness guarantee `σ |E|`. -/
noncomputable def fcMaxCutDeg (n Δ : ℕ) (τ σ : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (L : {L : Finset (Edge n) // ∀ v, edgeDegree L v ≤ Δ}) (s : Assignment n) =>
      satCount cutHolds L.1 s)
    (fun L => τ * L.1.card) (fun L => σ * L.1.card)

/-- The SDP formulation complexity of MaxCUT on graphs of maximum degree at most `Δ`. -/
noncomputable def fcMaxCutDegSDP (n Δ : ℕ) (τ σ : ℝ) : ℕ∞ :=
  fcSDP 1
    (fun (L : {L : Finset (Edge n) // ∀ v, edgeDegree L v ≤ Δ}) (s : Assignment n) =>
      satCount cutHolds L.1 s)
    (fun L => τ * L.1.card) (fun L => σ * L.1.card)

section Graph

variable {V : Type*}

open Classical in
/-- The subgraph of `G` induced on the vertex set `W` has **maximum degree at most `Δ`**. -/
def InducedDegreeLE (G : SimpleGraph V) (W : Finset V) (Δ : ℕ) : Prop :=
  ∀ v ∈ W, (W.filter fun w => G.Adj v w).card ≤ Δ

/-- The LP formulation complexity of **vertex cover on the induced subgraphs of `G` of maximum
degree at most `Δ`**: the feasible solutions are the vertex covers `U` of `G`, the instances are
the vertex sets `W` whose induced subgraph has maximum degree at most `Δ`, with the cost
`|U ∩ W|`, and the guarantees are `τ |W|` and `σ |W|`. -/
noncomputable def fcVertexCoverDeg [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ) (τ σ : ℝ) : ℕ∞ :=
  fcLP (-1)
    (fun (W : {W : Finset V // InducedDegreeLE G W Δ}) (U : {U : Finset V // IsVertexCover G U}) =>
      ((U.1 ∩ W.1).card : ℝ))
    (fun W => τ * W.1.card) (fun W => σ * W.1.card)

/-- The SDP formulation complexity of vertex cover on the induced subgraphs of `G` of maximum
degree at most `Δ`. -/
noncomputable def fcVertexCoverDegSDP [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ) (τ σ : ℝ) :
    ℕ∞ :=
  fcSDP (-1)
    (fun (W : {W : Finset V // InducedDegreeLE G W Δ}) (U : {U : Finset V // IsVertexCover G U}) =>
      ((U.1 ∩ W.1).card : ℝ))
    (fun W => τ * W.1.card) (fun W => σ * W.1.card)

/-- The LP formulation complexity of **independent set on the induced subgraphs of `G` of maximum
degree at most `Δ`**: the feasible solutions are the independent sets `I` of `G`, the instances
are the vertex sets `W` whose induced subgraph has maximum degree at most `Δ`, with the value
`|I ∩ W|`, and the guarantees are `τ |W|` and `σ |W|`. -/
noncomputable def fcIndependentSetDeg [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ) (τ σ : ℝ) :
    ℕ∞ :=
  fcLP 1
    (fun (W : {W : Finset V // InducedDegreeLE G W Δ})
        (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W.1).card : ℝ))
    (fun W => τ * W.1.card) (fun W => σ * W.1.card)

/-- The SDP formulation complexity of independent set on the induced subgraphs of `G` of maximum
degree at most `Δ`. -/
noncomputable def fcIndependentSetDegSDP [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ)
    (τ σ : ℝ) : ℕ∞ :=
  fcSDP 1
    (fun (W : {W : Finset V // InducedDegreeLE G W Δ})
        (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W.1).card : ℝ))
    (fun W => τ * W.1.card) (fun W => σ * W.1.card)

end Graph

/-- The vertex `(e, b)` of the conflict graph, for an edge `e = {i, j}` with `i < j`, is the
partial assignment `x_i = b`, `x_j = ¬b`, one of the two that satisfy `x_i ⊕ x_j = 1`. It
**assigns** the value `a` to the variable `k` if `k = i` and `a = b`, or `k = j` and `a = ¬b`. -/
def Assigns (v : Edge n × Bool) (k : Fin n) (a : Bool) : Prop :=
  (k = v.1.1.1 ∧ a = v.2) ∨ (k = v.1.1.2 ∧ a = !v.2)

/-- The **conflict graph** of the constraints `x_i ⊕ x_j = 1` on `n` variables. Its vertices are
the partial assignments of two variables `x_i`, `x_j` that satisfy `x_i ⊕ x_j = 1`, and two of
them are adjacent if they assign different values to some variable. -/
def conflictGraph (n : ℕ) : SimpleGraph (Edge n × Bool) where
  Adj v w := ∃ k a, Assigns v k a ∧ Assigns w k (!a)
  symm := ⟨fun v w ⟨k, a, h1, h2⟩ => ⟨k, !a, h2, by simpa using h1⟩⟩
  loopless := ⟨fun v ⟨k, a, h1, h2⟩ => by
    obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := v
    have hne : i ≠ j := ne_of_lt hij
    simp only [Assigns] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp at h'
    · exact hne h
    · exact hne h.symm
    · simp at h'⟩

/-! ### The uniform model for independent sets, and juntas -/

/-- A graph with vertices among `0, …, n - 1`: a set of vertices and a set of edges between
them. -/
abbrev SubGraph (n : ℕ) :=
  {G : Finset (Fin n) × Finset (Edge n) // ∀ e ∈ G.2, e.1.1 ∈ G.1 ∧ e.1.2 ∈ G.1}

/-- The value of the vertex set `S` for the graph `G` in the **uniform model of the maximum
independent set problem**: the number of vertices of `G` in `S` minus the number of edges of `G`
with both end points in `S`. -/
def indepValue (G : SubGraph n) (S : Finset (Fin n)) : ℝ :=
  ((G.1.1 ∩ S).card : ℝ) - ((G.1.2.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S).card : ℝ)

/-- The optimum of the graph `G` in the uniform model: the largest value of a vertex set. -/
noncomputable def indepOpt (G : SubGraph n) : ℝ :=
  ⨆ S : Finset (Fin n), indepValue G S

/-- The **nonnegative `k`-juntas**: the nonnegative functions of `n` Boolean variables that
depend on at most `k` of them. -/
abbrev Junta (n k : ℕ) :=
  {f : Assignment n → ℝ // (∀ s, 0 ≤ f s) ∧
    ∃ A : Finset (Fin n), A.card ≤ k ∧ ∀ s t : Assignment n, (∀ i ∈ A, s i = t i) → f s = f t}

/-- The maximum of a junta. -/
noncomputable def juntaMax (f : Junta n k) : ℝ :=
  ⨆ s : Assignment n, f.1 s

end Lemmata.AffineReductions
