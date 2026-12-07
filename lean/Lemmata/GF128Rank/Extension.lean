module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Lemmata.GF128Rank.Slices
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! PairFibre -/

public section

namespace Lemmata.GF128Rank

open Finset

variable {M Q : Type*} [AddCommGroup M] [Module (ZMod 2) M]
  [AddCommGroup Q] [Module (ZMod 2) Q]

/-- Passing the pair-fibre test rules out six independent lifts occupying the points
of a projected line. The lifts live in the quotient by the restricted span. -/
theorem pairFibre_excludes_line (π : M →ₗ[ZMod 2] Q) (allowed : Set M)
    (line : Fin 3 → Q) (v : Fin 6 → M) (hv : ∀ i, v i ∈ allowed)
    (onLine : ∀ i, ∃ j, π (v i) = line j)
    (uniqueDifference : ∀ (j : Fin 3) (a b c d : M),
      a ∈ allowed → b ∈ allowed → c ∈ allowed → d ∈ allowed →
      π a = line j → π b = line j → π c = line j → π d = line j →
      a ≠ b → c ≠ d → a + b = c + d)
    (dependentDifferences : ∀ a b : Fin 3 → M,
      (∀ j, a j ∈ allowed ∧ b j ∈ allowed ∧ π (a j) = line j ∧
        π (b j) = line j ∧ a j ≠ b j) →
      ¬ LinearIndependent (ZMod 2) (fun j => a j + b j)) :
    ¬ LinearIndependent (ZMod 2) v := by
  classical
  intro hi
  choose colour hcolour using onLine
  let fibre (j : Fin 3) : Finset (Fin 6) := univ.filter (fun i => colour i = j)
  have hc : ∀ j, (fibre j).card ≤ 2 := by
    intro j
    by_contra! h
    obtain ⟨i, hiF⟩ := card_pos.mp (by omega : 0 < (fibre j).card)
    have h₁ : ({i} : Finset (Fin 6)).card < (fibre j).card := by simpa using (by omega : 1 < (fibre j).card)
    obtain ⟨k, hkF, hki⟩ := not_subset.mp (fun hsub => (not_le_of_gt h₁) (card_le_card hsub))
    have h₂ : ({i, k} : Finset (Fin 6)).card < (fibre j).card := card_le_two.trans_lt h
    obtain ⟨l, hlF, hlik⟩ := not_subset.mp (fun hsub => (not_le_of_gt h₂) (card_le_card hsub))
    have hab : i ≠ k := by simpa [ne_comm] using hki
    have hac : i ≠ l := by
      exact fun he => hlik (by simp [he])
    have hbc : k ≠ l := by
      exact fun he => hlik (by simp [he])
    have image (s) (hs : s ∈ fibre j) : π (v s) = line j :=
      (hcolour s).trans (congrArg line (mem_filter.mp hs).2)
    have he := uniqueDifference j (v i) (v k) (v i) (v l)
      (hv i) (hv k) (hv i) (hv l) (image i hiF) (image k hkF) (image i hiF) (image l hlF)
      (hi.injective.ne hab) (hi.injective.ne hac)
    exact hbc (hi.injective (add_left_cancel he))
  have hsum : ∑ j, (fibre j).card = 6 := by
    have he := card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin 6))) (t := (univ : Finset (Fin 3)))
      (f := colour) (fun _ _ => mem_univ _)
    simpa [fibre] using he.symm
  have hevery : ∀ j, (fibre j).card = 2 := by
    intro j
    have h₀ := hc 0
    have h₁ := hc 1
    have h₂ := hc 2
    rw [Fin.sum_univ_three] at hsum
    have ha : (fibre 0).card = 2 := by omega
    have hb : (fibre 1).card = 2 := by omega
    have hd : (fibre 2).card = 2 := by omega
    fin_cases j
    · exact ha
    · exact hb
    · exact hd
  choose a b hab hpair using fun j => card_eq_two.mp (hevery j)
  have ha (j) : colour (a j) = j := by
    have h : a j ∈ fibre j := by simp [hpair j]
    exact (mem_filter.mp h).2
  have hb (j) : colour (b j) = j := by
    have h : b j ∈ fibre j := by simp [hpair j]
    exact (mem_filter.mp h).2
  have hp := dependentDifferences (v ∘ a) (v ∘ b) fun j =>
    ⟨hv _, hv _, (hcolour _).trans (congrArg line (ha j)),
      (hcolour _).trans (congrArg line (hb j)), hi.injective.ne (hab j)⟩
  apply hp
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  change (∑ j, w j • (v (a j) + v (b j))) = 0 at hw
  have hrewrite (j) :
      ∑ i ∈ fibre j, w (colour i) • v i = w j • (v (a j) + v (b j)) := by
    rw [hpair j, sum_insert (by simpa using hab j), sum_singleton, ha j, hb j, smul_add]
  have htotal : ∑ i, w (colour i) • v i = 0 := by
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin 3)))
      (g := colour) (fun _ _ => mem_univ _)]
    rwa [sum_congr rfl (fun j _ => hrewrite j)]
  intro j
  simpa only [ha j] using Fintype.linearIndependent_iff.mp hi _ htotal (a j)

end Lemmata.GF128Rank

end

/-! Extension -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

noncomputable abbrev RestrictedSpan (B : Fin 14 → Operator) : Submodule F₂ Operator :=
  span F₂ (Set.range B)

noncomputable def SumWithSlices (B : Fin 14 → Operator) : Submodule F₂ Operator :=
  RestrictedSpan B ⊔ sliceSpace

/-- Projection from the quotient by the restricted span to the quotient by its
sum with the field slice space. -/
noncomputable def project (B : Fin 14 → Operator) :
    (Operator ⧸ RestrictedSpan B) →ₗ[F₂] (Operator ⧸ SumWithSlices B) :=
  (RestrictedSpan B).mapQ (SumWithSlices B) LinearMap.id (by simp [SumWithSlices])

def rankOneLifts (B : Fin 14 → Operator) : Set (Operator ⧸ RestrictedSpan B) :=
  (RestrictedSpan B).mkQ '' {A | IsRankOne A}

/-- The three nonzero points of the line generated by distinct nonzero `q` and `r`. -/
def linePoints {Q : Type*} [Add Q] (q r : Q) (j : Fin 3) : Q :=
  if j = 0 then q else if j = 1 then r else q + r

/-- Conditions for the rank-two incidence and pair-difference certificate. -/
structure PairFibreConditions (B : Fin 14 → Operator) : Prop where
  zero : ∀ A, IsRankOne A → A ∈ SumWithSlices B → A ∈ RestrictedSpan B
  uniqueDifference : ∀ q (a b c d : Operator ⧸ RestrictedSpan B),
    a ∈ rankOneLifts B → b ∈ rankOneLifts B → c ∈ rankOneLifts B → d ∈ rankOneLifts B →
    project B a = q → project B b = q → project B c = q → project B d = q →
    a ≠ b → c ≠ d → a + b = c + d
  lineDependent : ∀ q r, q ≠ 0 → r ≠ 0 → q ≠ r →
    ∀ a b : Fin 3 → Operator ⧸ RestrictedSpan B,
      (∀ j, a j ∈ rankOneLifts B ∧ b j ∈ rankOneLifts B ∧
        project B (a j) = linePoints q r j ∧ project B (b j) = linePoints q r j ∧ a j ≠ b j) →
      ¬ LinearIndependent F₂ (fun j => a j + b j)

theorem plane_points {Q : Type*} [AddCommGroup Q] [Module F₂ Q] [Module.Finite F₂ Q]
    (L : Submodule F₂ Q) (hdim : finrank F₂ L = 2) :
    ∃ (q r : Q), q ≠ 0 ∧ r ≠ 0 ∧ q ≠ r ∧
      ∀ v ∈ L, v ≠ 0 → ∃ j, v = linePoints q r j := by
  let β := (Module.finBasis F₂ L).reindex (finCongr hdim)
  let q : Q := β 0
  let r : Q := β 1
  have hq : q ≠ 0 := fun h => β.ne_zero 0 (Subtype.ext h)
  have hr : r ≠ 0 := fun h => β.ne_zero 1 (Subtype.ext h)
  have hqr : q ≠ r := fun h => (by decide : (0 : Fin 2) ≠ 1) (β.injective (Subtype.ext h))
  refine ⟨q, r, hq, hr, hqr, ?_⟩
  intro v hv hv0
  let v' : L := ⟨v, hv⟩
  have he := congrArg L.subtype (β.sum_repr v')
  rw [map_sum, Fin.sum_univ_two, map_smul, map_smul] at he
  change β.repr v' 0 • q + β.repr v' 1 • r = v at he
  rcases eq_zero_or_one (β.repr v' 0) with h₀ | h₀ <;>
    rcases eq_zero_or_one (β.repr v' 1) with h₁ | h₁ <;> simp only [h₀, h₁, zero_smul,
      one_smul, zero_add, add_zero] at he
  · exact (hv0 he.symm).elim
  · exact ⟨1, by simpa [linePoints] using he.symm⟩
  · exact ⟨0, by simpa [linePoints] using he.symm⟩
  · exact ⟨2, by simpa [linePoints] using he.symm⟩

/-- The six added terms remain independent modulo the seed and project
into a two-dimensional space after also quotienting by the slices. -/
theorem rank14_extension_projection (B : Fin 14 → Operator) (C : Fin 6 → Operator)
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)))
    (hinter : finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (hli : LinearIndependent F₂ (Sum.elim B C)) :
    ∃ L : Submodule F₂ (Operator ⧸ SumWithSlices B), finrank F₂ L = 2 ∧
      LinearIndependent F₂ ((RestrictedSpan B).mkQ ∘ C) ∧
      ∀ i, (SumWithSlices B).mkQ (C i) ∈ L := by
  let U := RestrictedSpan B
  let S := SumWithSlices B
  let W := span F₂ (Set.range (Sum.elim B C))
  have hU_W : U ≤ W := by
    apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  have hS_W : S ≤ W := sup_le hU_W hspan
  have hW : finrank F₂ W = 20 := by
    rw [finrank_span_eq_card hli]
    decide
  obtain ⟨hB, hCind, hDisj⟩ := linearIndependent_sum.mp hli
  change LinearIndependent F₂ B at hB
  change LinearIndependent F₂ C at hCind
  have hU : finrank F₂ U = 14 := by
    rw [finrank_span_eq_card hB, Fintype.card_fin]
  have hS : finrank F₂ S = 18 := by
    have hh := finrank_sup_add_finrank_inf_eq U sliceSpace
    change finrank F₂ S + finrank F₂ (U ⊓ sliceSpace : Submodule F₂ Operator) = _ at hh
    rw [hinter, hU, finrank_sliceSpace] at hh
    omega
  let p := S.mkQ.domRestrict W
  let L := LinearMap.range p
  have hp : finrank F₂ (LinearMap.ker p) = 18 := by
    rw [LinearMap.ker_domRestrict, ker_mkQ, (comapSubtypeEquivOfLe hS_W).finrank_eq, hS]
  have hL : finrank F₂ L = 2 := by
    have hh := LinearMap.finrank_range_add_finrank_ker (K := F₂) (V := W) (V₂ := Operator ⧸ S) p
    change finrank F₂ L + finrank F₂ (LinearMap.ker p) = finrank F₂ W at hh
    omega
  let v := U.mkQ ∘ C
  have hind : LinearIndependent F₂ v := by
    apply (U.mkQ.linearIndependent_iff_of_disjoint ?_).2 hCind
    rw [ker_mkQ]
    exact hDisj.symm
  exact ⟨L, hL, hind, fun i => ⟨⟨C i, subset_span ⟨Sum.inr i, rfl⟩⟩, rfl⟩⟩

/-- A rank-14 restricted span satisfying the pair-fibre conditions has no
twenty-dimensional extension with an independent rank-one basis containing the seed. -/
theorem rank14_extension_excluded (B : Fin 14 → Operator)
    (C : Fin 6 → Operator) (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)))
    (hinter : finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) = 3)
    (cert : PairFibreConditions B) :
    ¬ LinearIndependent F₂ (Sum.elim B C) := by
  intro hli
  let U := RestrictedSpan B
  let S := SumWithSlices B
  obtain ⟨L, hL, hind, hmem⟩ := rank14_extension_projection B C hspan hinter hli
  let v := U.mkQ ∘ C
  have hallow (i) : v i ∈ rankOneLifts B := ⟨C i, hC i, rfl⟩
  have hproj (i) : project B (v i) = S.mkQ (C i) := by
    simp [project, v, mapQ_apply]
  obtain ⟨q, r, hq, hr, hqr, hline⟩ := plane_points L hL
  have hon (i) : ∃ j, project B (v i) = linePoints q r j := by
    rw [hproj]
    apply hline
    · exact hmem i
    · intro he
      have hS_mem : C i ∈ S := (Quotient.mk_eq_zero S).mp he
      have hU_mem := cert.zero _ (hC i) hS_mem
      exact hind.ne_zero i ((Quotient.mk_eq_zero U).mpr hU_mem)
  exact pairFibre_excludes_line (project B) (rankOneLifts B) _ v hallow hon
    (fun j => cert.uniqueDifference (linePoints q r j)) (cert.lineDependent q r hq hr hqr) hind

end Lemmata.GF128Rank

end
