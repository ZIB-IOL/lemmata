module

public import Lemmata.MinimumSOSBasis.Coefficients

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis
attribute [local instance] Classical.propDecidable
variable {n : ℕ}

theorem graph_coefficient_degree (G : SimpleGraph (Fin n)) (d : Exponent n)
    (hd : d.degree ≠ 4) : coefficient d (graphPolynomial G) = 0 := by
  have h₁ : ∀ i : Fin n, Finsupp.single i 4 ≠ d := by
    intro i he
    apply hd
    simpa using (congrArg Finsupp.degree he).symm
  have h₂ : ∀ p : Pair n, Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 ≠ d := by
    intro p he
    apply hd
    simpa using (congrArg Finsupp.degree he).symm
  simp [coefficient, graphPolynomial, h₁, h₂]

theorem graphPolynomial_homogeneous (G : SimpleGraph (Fin n)) :
    ∀ d ∈ (graphPolynomial G).support, d.degree = 4 := by
  intro d hd
  by_contra hn
  exact (MvPolynomial.mem_support_iff.mp hd) (graph_coefficient_degree G d hn)

theorem zero_collision (a b : Basis n) :
    a.val + b.val = 0 ↔ a = zero n ∧ b = zero n := by
  simp only [add_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨Subtype.ext ha, Subtype.ext hb⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem second_collision (a b : Basis n) (i : Fin n) :
    a.val + b.val = Finsupp.single i 2 ↔
      (a = zero n ∧ b = square i) ∨ (a = square i ∧ b = zero n) ∨
      (a = linear i ∧ b = linear i) := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := single_decompose h
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    have hai : a.val i ≤ 2 := by omega
    interval_cases h_ai : a.val i
    · have h_bi : b.val i = 2 := by omega
      left
      constructor <;> apply Subtype.ext
      · simpa [zero, h_ai] using ha
      · simpa [square, h_bi] using hb
    · have h_bi : b.val i = 1 := by omega
      right; right
      constructor <;> apply Subtype.ext
      · simpa [linear, h_ai] using ha
      · simpa [linear, h_bi] using hb
    · have h_bi : b.val i = 0 := by omega
      right; left
      constructor <;> apply Subtype.ext
      · simpa [square, h_ai] using ha
      · simpa [zero, h_bi] using hb
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      simp [zero, square, linear, ← Finsupp.single_add]

theorem feasible_constant_zero {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) : Q (zero n) (zero n) = 0 := by
  have hc : coefficient 0 (gramPolynomial Q) = Q (zero n) (zero n) := by
    rw [gram_coefficient_of_collisions Q _ {(zero n,zero n)}]
    · simp
    · intro a b; simpa using zero_collision a b
  rw [hQ.2, graph_coefficient_degree G 0 (by simp)] at hc
  exact hc.symm

theorem feasible_linear_zero {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) (i : Fin n) : Q (linear i) (linear i) = 0 := by
  have hzs : zero n ≠ square i := by
    intro he
    have := congrArg (fun a : Basis n => a.val.degree) he
    simp [zero, square] at this
  have hzl : zero n ≠ linear i := by
    intro he
    have := congrArg (fun a : Basis n => a.val.degree) he
    simp [zero, linear] at this
  have hsl : square i ≠ linear i := by
    intro he
    have := congrArg (fun a : Basis n => a.val.degree) he
    simp [square, linear] at this
  have hc := gram_coefficient_of_collisions Q (Finsupp.single i 2)
    {(zero n,square i), (square i,zero n), (linear i,linear i)}
    (fun a b => by simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using second_collision a b i)
  have hz := zero_row hQ.1 (zero n) (feasible_constant_zero hQ) (square i)
  have hz' := symmetric hQ.1 (zero n) (square i)
  rw [hQ.2, graph_coefficient_degree G _ (by simp)] at hc
  simp [hzs, hzl, hsl, hz, hz'] at hc
  exact hc.symm

/-- Every constant and linear column vanishes, using positive semidefiniteness. -/
theorem feasible_lower_columns_zero {G : SimpleGraph (Fin n)} {Q : Gram n}
    (hQ : Feasible G Q) :
    (∀ a, Q a (zero n) = 0) ∧ ∀ i a, Q a (linear i) = 0 :=
  ⟨zero_row hQ.1 _ (feasible_constant_zero hQ),
    fun i => zero_row hQ.1 _ (feasible_linear_zero hQ i)⟩

end Lemmata.MinimumSOSBasis
