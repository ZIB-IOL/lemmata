module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.GF128Rank

open Polynomial

abbrev F₂ := ZMod 2

/-- The polynomial defining the field and the ordering of its power basis. -/
noncomputable def modulus : F₂[X] := X ^ 7 + X + 1

theorem modulus_degree : modulus.natDegree = 7 := by
  unfold modulus
  have h₁ : (X : F₂[X]).natDegree < (X ^ 7 : F₂[X]).natDegree := by simp
  have h₂ : (X ^ 7 + X : F₂[X]).natDegree = 7 := by
    rw [natDegree_add_eq_left_of_natDegree_lt h₁]
    simp
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp [h₂]), h₂]

theorem modulus_monic : modulus.Monic := by
  unfold modulus
  rw [add_assoc]
  apply monic_X_pow_add
  have h : (X + 1 : F₂[X]).degree ≤ 1 := by
    simpa using (degree_add_le (X : F₂[X]) 1)
  exact h.trans_lt (by decide)

theorem eq_zero_or_one (a : F₂) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl (by simpa [h] using (ZMod.natCast_zmod_val a).symm)
  · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val a).symm)

private theorem small_divisors {q : F₂[X]} (hm : q.Monic)
    (hdeg : q.natDegree ∈ Finset.Ioc 0 3) (hdvd : q ∣ modulus) :
    1 < q.natDegree ∧
      (q = X ^ 2 + X + 1 ∨ q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1) := by
  have hn := Finset.mem_Ioc.mp hdeg
  have hzero : q.coeff 0 = 1 := by
    have hz : q.eval 0 ≠ 0 := by
      obtain ⟨r, hr⟩ := hdvd
      intro he
      have hh := congrArg (eval (0 : F₂)) hr
      simp [modulus, he] at hh
    rw [coeff_zero_eq_eval_zero]
    exact (eq_zero_or_one _).resolve_left hz
  have hone : q.eval 1 ≠ 0 := by
    obtain ⟨r, hr⟩ := hdvd
    intro he
    have hh := congrArg (eval (1 : F₂)) hr
    simp [modulus, he, CharTwo.add_self_eq_zero] at hh
  have hc := hm.coeff_natDegree
  have hs := q.as_sum_range_C_mul_X_pow
  obtain hd | hd | hd : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  · rw [hd] at hc hs
    simp [Finset.sum_range_succ, hzero, hc] at hs
    rw [hs] at hone
    simp [CharTwo.add_self_eq_zero] at hone
  · rw [hd] at hc hs
    simp [Finset.sum_range_succ, hzero, hc] at hs
    rcases (eq_zero_or_one (q.coeff 1)) with ha | ha
    · rw [hs] at hone
      simp [ha, CharTwo.add_self_eq_zero] at hone
    · exact ⟨by omega, Or.inl (by simpa [ha, add_comm, add_left_comm, add_assoc] using hs)⟩
  · rw [hd] at hc hs
    simp [Finset.sum_range_succ, hzero, hc] at hs
    rcases (eq_zero_or_one (q.coeff 1)) with ha | ha <;>
      rcases (eq_zero_or_one (q.coeff 2)) with hb | hb
    · rw [hs] at hone
      simp [ha, hb, CharTwo.add_self_eq_zero] at hone
    · exact ⟨by omega, Or.inr (Or.inr (by simpa [ha, hb, add_comm, add_left_comm, add_assoc] using hs))⟩
    · exact ⟨by omega, Or.inr (Or.inl (by simpa [ha, hb, add_comm, add_left_comm, add_assoc] using hs))⟩
    · rw [hs] at hone
      simp [ha, hb, CharTwo.add_self_eq_zero] at hone

theorem modulus_irreducible : Irreducible modulus := by
  have hm1 : modulus ≠ 1 := by
    intro h
    simpa [h] using modulus_degree
  apply (modulus_monic.irreducible_iff_lt_natDegree_lt hm1).2
  intro q hq hdeg hdvd
  rw [modulus_degree] at hdeg
  change q.natDegree ∈ Finset.Ioc 0 3 at hdeg
  have hz := (modByMonic_eq_zero_iff_dvd hq).2 hdvd
  obtain ⟨hn, hsplit⟩ := small_divisors hq hdeg hdvd
  have hqd : (1 : WithBot ℕ) < q.degree := by
    rw [degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hn
  have hthree : (3 : F₂[X]) = 1 := by
    rw [show (3 : F₂[X]) = 2 + 1 by ring, (CharTwo.two_eq_zero (R := F₂[X])), zero_add]
  rcases hsplit with h | h | h
  · have he := (div_modByMonic_unique (X ^ 5 + X ^ 4 + X ^ 2 + X) 1 hq
      (f := modulus) ⟨by rw [h, modulus]; ring_nf; simp [CharTwo.two_eq_zero],
        by rw [degree_one]; exact (by decide : (0 : WithBot ℕ) < 1).trans hqd⟩).2
    exact one_ne_zero (he.symm.trans hz)
  · have he := (div_modByMonic_unique (X ^ 4 + X ^ 2 + X + 1) X hq
      (f := modulus) ⟨by rw [h, modulus]; ring_nf; simp [CharTwo.two_eq_zero, hthree],
        by simpa using hqd⟩).2
    exact X_ne_zero (he.symm.trans hz)
  · have he := (div_modByMonic_unique (X ^ 4 + X ^ 3 + X ^ 2 + 1) X hq
      (f := modulus) ⟨by rw [h, modulus]; ring_nf; simp [CharTwo.two_eq_zero],
        by simpa using hqd⟩).2
    exact X_ne_zero (he.symm.trans hz)

instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩

/-- The field with 128 elements, realized as the quotient by `modulus`. -/
abbrev GF128 := AdjoinRoot modulus

instance : CharP GF128 2 := charP_of_injective_algebraMap (algebraMap F₂ GF128).injective 2

/-- The residue class of the polynomial variable. -/
noncomputable def t : GF128 := AdjoinRoot.root modulus

/-- The ordered basis `1, t, …, t^6`. -/
noncomputable def powerBasis : Module.Basis (Fin 7) F₂ GF128 :=
  (AdjoinRoot.powerBasis' modulus_monic).basis.reindex (finCongr modulus_degree)

theorem card_GF128 : Nat.card GF128 = 128 := by
  rw [Nat.card_congr powerBasis.equivFun.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

end Lemmata.GF128Rank
