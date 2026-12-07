module

public import Lemmata.GF128Rank.Extension
public import Lemmata.GF128Rank.MatrixReduction
public import Lemmata.GF128Rank.RankTwoSieve

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- A rank-two incidence records a projected direction and the nonzero difference
of two rank-one lifts. A certificate can enumerate these incidences by factoring
rank-two matrices in the larger span outside the restricted span. -/
def fibreIncidence (B : Fin 14 → Operator) :
    Set ((Operator ⧸ SumWithSlices B) × (Operator ⧸ RestrictedSpan B)) :=
  {p | ∃ A C : Operator, IsRankOne A ∧ IsRankOne C ∧
    A + C ∈ SumWithSlices B ∧ A + C ∉ RestrictedSpan B ∧
    p.1 = (SumWithSlices B).mkQ A ∧ p.2 = (RestrictedSpan B).mkQ (A + C)}

private theorem bin_add_self {M : Type*} [AddCommGroup M] [Module F₂ M] (a : M) :
    a + a = 0 := by
  simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]

private theorem bin_add_eq_zero_iff {M : Type*} [AddCommGroup M] [Module F₂ M]
    {a b : M} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [bin_add_self, add_zero]
      _ = b := by rw [← add_assoc, h, zero_add]
  · rintro rfl
    exact bin_add_self _

/-- Rank at most one is equivalent to being a single pure operator, including zero. -/
theorem rankOne_iff_finrank_range_le_one (A : Operator) :
    IsRankOne A ↔ finrank F₂ (LinearMap.range A) ≤ 1 := by
  refine ⟨rankOne_rank_le_one, ?_⟩
  intro h
  by_cases h0 : A = 0
  · subst A
    exact ⟨0, 0, by simp⟩
  have hr : finrank F₂ (LinearMap.range A) = 1 := by
    have hn : finrank F₂ (LinearMap.range A) ≠ 0 := by
      intro hz
      exact h0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    omega
  let β := finBasisOfFinrankEq F₂ (LinearMap.range A) hr
  refine ⟨(β.coord 0).comp (A.codRestrict (LinearMap.range A) fun x => ⟨x, rfl⟩), β 0, ?_⟩
  simpa only [Fin.sum_univ_one] using split_of_image_basis A β

theorem fibreIncidence_iff_lifts (B : Fin 14 → Operator)
    (q : Operator ⧸ SumWithSlices B) (d : Operator ⧸ RestrictedSpan B) :
    (q, d) ∈ fibreIncidence B ↔
      ∃ a ∈ rankOneLifts B, ∃ b ∈ rankOneLifts B,
        project B a = q ∧ project B b = q ∧ a ≠ b ∧ d = a + b := by
  let U := RestrictedSpan B
  let S := SumWithSlices B
  have proj (A : Operator) : project B (U.mkQ A) = S.mkQ A := rfl
  constructor
  · rintro ⟨A, C, hA, hC, hS, hU, hq, hd⟩
    have hproj : S.mkQ A = S.mkQ C := by
      apply bin_add_eq_zero_iff.mp
      rw [← map_add]
      exact (Quotient.mk_eq_zero S).2 hS
    refine ⟨U.mkQ A, ⟨A, hA, rfl⟩, U.mkQ C, ⟨C, hC, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact (proj A).trans hq.symm
    · exact (proj C).trans (hproj.symm.trans hq.symm)
    · intro hab
      apply hU
      apply (Quotient.mk_eq_zero U).mp
      change U.mkQ (A + C) = 0
      rw [map_add]
      exact bin_add_eq_zero_iff.mpr hab
    · exact hd.trans (U.mkQ.map_add A C)
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, ha, hc, hne, hd⟩
    have hproj : S.mkQ A = S.mkQ C := (proj A).symm.trans (ha.trans (hc.symm.trans (proj C)))
    refine ⟨A, C, hA, hC, ?_, ?_, ha.symm.trans (proj A), ?_⟩
    · apply (Quotient.mk_eq_zero S).mp
      change S.mkQ (A + C) = 0
      rw [map_add]
      exact bin_add_eq_zero_iff.mpr hproj
    · intro hz
      apply hne
      apply bin_add_eq_zero_iff.mp
      rw [← map_add]
      exact (Quotient.mk_eq_zero U).mpr hz
    · exact hd.trans (U.mkQ.map_add A C).symm

/-- Once there are no external rank-one matrices, every genuine fibre
incidence has a representative of rank exactly two. -/
theorem fibreIncidence_rank_two (B : Fin 14 → Operator)
    (hzero : ∀ A, IsRankOne A → A ∈ SumWithSlices B → A ∈ RestrictedSpan B)
    {p : (Operator ⧸ SumWithSlices B) × (Operator ⧸ RestrictedSpan B)}
    (hp : p ∈ fibreIncidence B) :
    ∃ A C : Operator, IsRankOne A ∧ IsRankOne C ∧
      A + C ∈ SumWithSlices B ∧ A + C ∉ RestrictedSpan B ∧
      finrank F₂ (LinearMap.range (A + C)) = 2 ∧
      p.1 = (SumWithSlices B).mkQ A ∧ p.2 = (RestrictedSpan B).mkQ (A + C) := by
  obtain ⟨A, C, hA, hC, hS, hU, hq, hd⟩ := hp
  refine ⟨A, C, hA, hC, hS, hU, ?_, hq, hd⟩
  have hle := rankOne_add_rankOne_le_two hA hC
  have hn : ¬ finrank F₂ (LinearMap.range (A + C)) ≤ 1 := fun h =>
    hU (hzero _ ((rankOne_iff_finrank_range_le_one _).mpr h) hS)
  omega

/-- A covering list of the rank-two incidences suffices for checking the
pair-fibre obstruction. The list may include extra entries. -/
theorem pairFibreConditions_of_incidence (B : Fin 14 → Operator)
    (L : Set ((Operator ⧸ SumWithSlices B) × (Operator ⧸ RestrictedSpan B)))
    (coverage : fibreIncidence B ⊆ L)
    (hzero : ∀ A, IsRankOne A → A ∈ SumWithSlices B → A ∈ RestrictedSpan B)
    (unique : ∀ q a b, (q, a) ∈ L → (q, b) ∈ L → a = b)
    (lines : ∀ q r, q ≠ 0 → r ≠ 0 → q ≠ r →
      ∀ d : Fin 3 → Operator ⧸ RestrictedSpan B,
        (∀ j, (linePoints q r j, d j) ∈ L) → ¬ LinearIndependent F₂ d) :
    PairFibreConditions B := by
  refine ⟨hzero, ?_, ?_⟩
  · intro q a b c d ha hb hc hd hqa hqb hqc hqd hab hcd
    exact unique q (a + b) (c + d)
      (coverage ((fibreIncidence_iff_lifts _ _ _).mpr ⟨a, ha, b, hb, hqa, hqb, hab, rfl⟩))
      (coverage ((fibreIncidence_iff_lifts _ _ _).mpr ⟨c, hc, d, hd, hqc, hqd, hcd, rfl⟩))
  · intro q r hq hr hqr a b h
    apply lines q r hq hr hqr
    intro j
    obtain ⟨ha, hb, hqa, hqb, hab⟩ := h j
    exact coverage ((fibreIncidence_iff_lifts _ _ _).mpr ⟨a j, ha, b j, hb, hqa, hqb, hab, rfl⟩)

end Lemmata.GF128Rank
