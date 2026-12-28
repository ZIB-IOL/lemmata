module

public import Lemmata.DasUnitaryZumkeller.Statement

@[expose] public section

/-!
# Divisor partitions and unitary subset sums

The sequence predicates refer to membership, with natural numbers as arguments.
For unitary divisors and equal-sum partitions we use the definitions of
`Lemmata.DasUnitaryZumkeller`.
-/

namespace Lemmata.DoubleZumkellerFamilies

open Finset
open Lemmata.DasUnitaryZumkeller (unitary Balanced)

/-- A partition into two parts with the same sum and the same size. -/
def DoubleBalanced (D : Finset ℕ) : Prop :=
  ∃ A ⊆ D, A.card = (D \ A).card ∧ (∑ x ∈ A, x) = ∑ x ∈ D \ A, x

/-- Double Zumkeller numbers. -/
def A347063 (n : ℕ) : Prop := 0 < n ∧ DoubleBalanced n.divisors

/-- Unitary Zumkeller numbers that are also double Zumkeller numbers. -/
def A376862 (n : ℕ) : Prop :=
  A347063 n ∧ Balanced (unitary n)

/-- Unitary double Zumkeller numbers. -/
def A380289 (n : ℕ) : Prop := 0 < n ∧ DoubleBalanced (unitary n)

/-- A sum of distinct proper unitary divisors, possibly using 1. -/
def A293188 (n : ℕ) : Prop :=
  0 < n ∧ ∃ A ⊆ (unitary n).erase n, (∑ x ∈ A, x) = n

/-- A sum of distinct proper unitary divisors greater than 1. -/
def A342398 (n : ℕ) : Prop :=
  0 < n ∧ ∃ A ⊆ ((unitary n).erase n).erase 1, (∑ x ∈ A, x) = n

end Lemmata.DoubleZumkellerFamilies
