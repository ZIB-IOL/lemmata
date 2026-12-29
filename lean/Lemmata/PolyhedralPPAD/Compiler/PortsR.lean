module

public import Lemmata.PolyhedralPPAD.Compiler.Relax
public import Lemmata.PolyhedralPPAD.Compiler.Ports

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Replicated ports with relaxed rows

Manuscript: proof of `thm:core`, part 2: "the representatives satisfy every scalar constraint
… within `ω` … For a comparison replace exactly the components that change by exact
solutions and leave all other coordinates as they are."

* `RowSys.SolW S p δ`: values in `[0,1]` and every row within `δ`.
* `forcedW`: complements, target and source ports are within `δ`, `2δ`, `2δ` of their values
  at an exact solution.
* Components: an owner map `own : S.V → C` such that each row lies in one component
  (`RowSys.Owned`). `ownP` extends it to the port system, which is again owned.
* `gainW`: if `P` satisfies the rows of the port system within `δ` and `P'` replaces the
  changed components by `extend q`, the port gain is within `4δ · units` of
  `bilinGain k (restrict P) (pw ch own q (restrict P))`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

namespace RowSys

variable (S : RowSys)

/-- Values in `[0,1]`, every row within `δ`. -/
def SolW (p : S.V → ℝ) (δ : ℝ) : Prop :=
  (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧
    ∀ r, |∑ o ∈ univ.filter (fun o => S.row o = r), p (S.var o) - 1| ≤ δ

/-- Every row lies in one component. -/
def Owned {C : Type} (own : S.V → C) : Prop :=
  ∀ o o', S.row o = S.row o' → own (S.var o) = own (S.var o')

end RowSys

/-- Replace the values on the changed components. -/
def pw {V C : Type} (ch : C → Prop) [DecidablePred ch] (own : V → C) (q p : V → ℝ) : V → ℝ :=
  fun v => if ch (own v) then q v else p v

namespace Ports

variable {S : RowSys} {k : S.V → S.V → ℤ}

lemma rowW_comp {P : V' S k → ℝ} {δ : ℝ} (hP : (portSys S k).SolW P δ) (v : S.V) :
    |P (orig v) + P (comp v) - 1| ≤ δ := by
  have h := hP.2 (.inr (.inl v))
  have e := sum_comp (S := S) (k := k) (fun o => P (var' S k o)) v
  rw [show (∑ o ∈ univ.filter (fun o => (portSys S k).row o = .inr (.inl v)),
    P ((portSys S k).var o)) = _ from e] at h
  simpa [var'] using h

lemma rowW_tgt {P : V' S k → ℝ} {δ : ℝ} (hP : (portSys S k).SolW P δ) (u : Unit' S k) :
    |P (tgt u) + (if 0 < k u.1.1 u.1.2 then P (comp u.1.1) else P (orig u.1.1)) - 1| ≤ δ := by
  have h := hP.2 (.inr (.inr (.inl u)))
  have e := sum_tgt (S := S) (k := k) (fun o => P (var' S k o)) u
  rw [show (∑ o ∈ univ.filter (fun o => (portSys S k).row o = .inr (.inr (.inl u))),
    P ((portSys S k).var o)) = _ from e] at h
  simp only [var', if_true, Fin.one_eq_zero_iff, one_ne_zero, if_false] at h
  split_ifs at h ⊢ <;> exact h

lemma rowW_src {P : V' S k → ℝ} {δ : ℝ} (hP : (portSys S k).SolW P δ) (u : Unit' S k) :
    |P (srcv u) + P (comp u.1.2) - 1| ≤ δ := by
  have h := hP.2 (.inr (.inr (.inr u)))
  have e := sum_src (S := S) (k := k) (fun o => P (var' S k o)) u
  rw [show (∑ o ∈ univ.filter (fun o => (portSys S k).row o = .inr (.inr (.inr u))),
    P ((portSys S k).var o)) = _ from e] at h
  simpa [var'] using h

/-- **Forced values with tolerance.** -/
lemma forcedW {P : V' S k → ℝ} {δ : ℝ} (hP : (portSys S k).SolW P δ) :
    (∀ v, |P (comp v) - (1 - P (orig v))| ≤ δ) ∧
      (∀ u : Unit' S k, |P (tgt u) -
        (if 0 < k u.1.1 u.1.2 then P (orig u.1.1) else 1 - P (orig u.1.1))| ≤ 2 * δ) ∧
      ∀ u : Unit' S k, |P (srcv u) - P (orig u.1.2)| ≤ 2 * δ := by
  have hc : ∀ v, |P (comp v) - (1 - P (orig v))| ≤ δ := fun v => by
    have := rowW_comp hP v
    rw [show P (comp v) - (1 - P (orig v)) = P (orig v) + P (comp v) - 1 by ring]; exact this
  refine ⟨hc, fun u => ?_, fun u => ?_⟩
  · have h := rowW_tgt hP u
    have hδ : 0 ≤ δ := (abs_nonneg _).trans h
    have h1 := hc u.1.1
    split_ifs at h ⊢
    · rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h1.1, h1.2]
    · rw [abs_le] at *; constructor <;> linarith [h.1, h.2]
  · have h := rowW_src hP u
    have h1 := hc u.1.2
    rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h1.1, h1.2]

/-! ### Components of the port system -/

section Owners

variable {C : Type} (own : S.V → C)

/-- Owners of the port variables: a complement and a target port belong to the variable they
copy, a source port to the variable it reads. -/
def ownP : V' S k → C
  | .inl v => own v
  | .inr (.inl v) => own v
  | .inr (.inr (.inl u)) => own u.1.1
  | .inr (.inr (.inr u)) => own u.1.2

lemma ownP_var (o : O' S k) : ownP own (var' S k o) =
    match o with
    | .inl o => own (S.var o)
    | .inr (.inl (v, _)) => own v
    | .inr (.inr (.inl (u, _))) => own u.1.1
    | .inr (.inr (.inr (u, _))) => own u.1.2 := by
  rcases o with o | ⟨v, j⟩ | ⟨u, j⟩ | ⟨u, j⟩
  · rfl
  · simp only [var']; split_ifs <;> rfl
  · simp only [var']; split_ifs <;> rfl
  · simp only [var']; split_ifs <;> rfl

variable {own}

lemma owned_ports (h : S.Owned own) : (portSys S k).Owned (ownP own) := by
  intro o o' hr
  show ownP own (var' S k o) = ownP own (var' S k o')
  rw [ownP_var, ownP_var]
  rcases o with o | ⟨v, j⟩ | ⟨u, j⟩ | ⟨u, j⟩ <;>
    rcases o' with o' | ⟨v', j'⟩ | ⟨u', j'⟩ | ⟨u', j'⟩ <;>
    simp only [portSys, row', reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hr
  · exact h o o' hr
  · rw [hr]
  · rw [hr]
  · rw [hr]

end Owners

/-! ### The gain with relaxed rows -/

lemma Gain_units (P Q : V' S k → ℝ) :
    Gain (M S k) P Q = ∑ u : Unit' S k, (Q (tgt u) - P (tgt u)) * P (srcv u) := by
  unfold Gain dot
  simp only [M_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mul_zero, sum_const_zero, zero_add, add_zero, Pi.sub_apply]

lemma bilin_units (p q : S.V → ℝ) :
    bilinGain k p q = ∑ u : Unit' S k,
      (if 0 < k u.1.1 u.1.2 then 1 else -1) * (q u.1.1 - p u.1.1) * p u.1.2 := by
  unfold bilinGain
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_congr _ (fun _ => (if 0 < k i j then (1 : ℝ) else -1) * (q i - p i) * p j)
    (fun y => rfl)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases lt_trichotomy (k i j) 0 with h | h | h
  · rw [if_neg (by omega)]
    have : ((k i j).natAbs : ℝ) = -(k i j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this]; ring
  · simp [h]
  · rw [if_pos h]
    have : ((k i j).natAbs : ℝ) = (k i j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
    rw [this]; ring

/-- **The port gain with relaxed rows.** -/
theorem gainW {C : Type} {own : S.V → C} {ch : C → Prop} [DecidablePred ch]
    {P : V' S k → ℝ} {δ : ℝ} (hP : (portSys S k).SolW P δ) {q : S.V → ℝ}
    (hq : ∀ v, ch (own v) → 0 ≤ q v ∧ q v ≤ 1) :
    |Gain (M S k) P (pw ch (ownP own) (extend q) P) -
      bilinGain k (restrict P) (pw ch own q (restrict P))| ≤ 4 * δ * units k := by
  obtain ⟨-, ht, hs⟩ := forcedW hP
  rw [Gain_units, bilin_units, ← sum_sub_distrib, ← card_unit,
    show 4 * δ * (Fintype.card (Unit' S k) : ℝ) = ∑ _u : Unit' S k, 4 * δ by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (rowW_src hP u)
  have hb := hP.1
  simp only [pw, ownP, restrict]
  by_cases hc : ch (own u.1.1)
  swap
  · simp only [hc, ite_false, sub_self, zero_mul, mul_zero, abs_zero]; positivity
  simp only [hc, ite_true]
  by_cases h0 : 0 < k u.1.1 u.1.2
  · simp only [extend, ite_cond_eq_true _ _ (eq_true h0)]
    have h1 := ht u; rw [ite_cond_eq_true _ _ (eq_true h0)] at h1
    have h2 := hs u
    have e : (q u.1.1 - P (tgt u)) * P (srcv u) - 1 * (q u.1.1 - P (orig u.1.1)) *
        P (orig u.1.2) = (P (orig u.1.1) - P (tgt u)) * P (srcv u) +
          (q u.1.1 - P (orig u.1.1)) * (P (srcv u) - P (orig u.1.2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |P (orig u.1.1) - P (tgt u)| ≤ 2 * δ := by rw [abs_sub_comm]; exact h1
    have a2 : |P (srcv u)| ≤ 1 := abs_le.2 ⟨by linarith [(hb (srcv u)).1], (hb _).2⟩
    have a3 : |q u.1.1 - P (orig u.1.1)| ≤ 1 := abs_le.2
      ⟨by linarith [(hq _ hc).1, (hb (orig u.1.1)).2], by linarith [(hq _ hc).2, (hb (orig u.1.1)).1]⟩
    nlinarith [abs_nonneg (P (orig u.1.1) - P (tgt u)), abs_nonneg (P (srcv u)),
      abs_nonneg (q u.1.1 - P (orig u.1.1)), abs_nonneg (P (srcv u) - P (orig u.1.2))]
  · simp only [extend, ite_cond_eq_false _ _ (eq_false h0)]
    have h1 := ht u; rw [ite_cond_eq_false _ _ (eq_false h0)] at h1
    have h2 := hs u
    have e : (1 - q u.1.1 - P (tgt u)) * P (srcv u) - -1 * (q u.1.1 - P (orig u.1.1)) *
        P (orig u.1.2) = (1 - P (orig u.1.1) - P (tgt u)) * P (srcv u) -
          (q u.1.1 - P (orig u.1.1)) * (P (srcv u) - P (orig u.1.2)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |1 - P (orig u.1.1) - P (tgt u)| ≤ 2 * δ := by rw [abs_sub_comm]; exact h1
    have a2 : |P (srcv u)| ≤ 1 := abs_le.2 ⟨by linarith [(hb (srcv u)).1], (hb _).2⟩
    have a3 : |q u.1.1 - P (orig u.1.1)| ≤ 1 := abs_le.2
      ⟨by linarith [(hq _ hc).1, (hb (orig u.1.1)).2], by linarith [(hq _ hc).2, (hb (orig u.1.1)).1]⟩
    nlinarith [abs_nonneg (1 - P (orig u.1.1) - P (tgt u)), abs_nonneg (P (srcv u)),
      abs_nonneg (q u.1.1 - P (orig u.1.1)), abs_nonneg (P (srcv u) - P (orig u.1.2))]

end Ports

end Lemmata.PolyhedralPPAD.Compiler
