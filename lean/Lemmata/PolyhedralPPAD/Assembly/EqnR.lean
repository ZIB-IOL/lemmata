module

public import Lemmata.PolyhedralPPAD.Assembly.Eqn

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Equations from rows that hold approximately

Manuscript: proof of `thm:core`, part 2: "The original rows then hold within `40ne`,
eliminating a complement at most doubles this, and a sum tree adds at most `n` such errors
without multiplication."

* `EqSys.holdsW_of_rows`: if every compiled row of `Q.sys` holds within `δ`, every equation
  holds within `2(len e + 1)δ` on the primary variables (the partial sums of the chain drift by
  at most `2δ` per step).
* `EqSys.ext_rows`: the extension of an assignment with values in `[0,1]` satisfies the rows of
  every equation it satisfies, and its auxiliary values of such an equation lie in `[0,1]`
  (the local form of `ext_sol`, used for comparisons that change one component).
* `EqFam.HoldsW`: a family holds within `δ`; `EqFam.holdsW_toSys`, `holdsW_map`, `holdsW_add`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lemmata.PolyhedralPPAD.Compiler

namespace EqSys

variable {X : Type} [Fintype X] [DecidableEq X] [Ranked X] {Q : EqSys X}

/-- The equations hold within `δ`. -/
def HoldsW (Q : EqSys X) (a : X → ℝ) (δ : ℝ) : Prop :=
  ∀ e, |∑ k, a (Q.term e k) - Q.val a e| ≤ 2 * (Q.len e + 1) * δ

section Rows

variable {p : Q.V → ℝ} {δ : ℝ} (hr : ∀ r : Q.R, |((Q.rowList r).map p).sum - 1| ≤ δ)
include hr

lemma rowsW_psum (e : Q.E) :
    ∀ (n : ℕ) (hn : n < Q.len e),
      |p (Q.sv e ⟨n, hn⟩ true) - Q.psum (p ∘ Sum.inl) e n| ≤ 2 * (n + 1) * δ := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h1 := hr ⟨e, some (⟨0, hn⟩, true)⟩
    have h2 := hr ⟨e, some (⟨0, hn⟩, false)⟩
    simp [rowList] at h1 h2
    rw [Q.psum_zero]; simp only [Function.comp]
    rw [abs_le] at *
    constructor <;> push_cast <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | succ n ih =>
    intro hn
    have h1 := hr ⟨e, some (⟨n + 1, hn⟩, true)⟩
    have h2 := hr ⟨e, some (⟨n + 1, hn⟩, false)⟩
    simp [rowList, prev] at h1 h2
    have ih' := ih (by omega)
    rw [Q.psum_succ _ e n hn]
    simp only [Function.comp, sv] at h1 h2 ih' ⊢
    rw [abs_le] at *
    constructor <;> push_cast <;> linarith [h1.1, h1.2, h2.1, h2.2, ih'.1, ih'.2]

lemma rowsW_cpl (e : Q.E) (k : Fin (Q.len e)) :
    |p (Q.sv e k false) - (1 - p (Q.sv e k true))| ≤ δ := by
  have h2 := hr ⟨e, some (k, false)⟩
  simp [rowList] at h2
  rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2]

/-- **Equations from approximate rows.** -/
theorem holdsW_of_rows (hδ : 0 ≤ δ) : Q.HoldsW (p ∘ Sum.inl) δ := by
  intro e
  have hl := Q.psum_last (p ∘ Sum.inl) e
  have hs := rowsW_psum hr e (Q.len e - 1) (by have := Q.len_pos e; omega)
  have h1 := hr ⟨e, none⟩
  have hc := rowsW_cpl hr e (Q.last e)
  have hlen : ((Q.len e - 1 : ℕ) : ℝ) + 1 = Q.len e := by
    have := Q.len_pos e; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hlen] at hs
  have hlast : Q.last e = ⟨Q.len e - 1, by have := Q.len_pos e; omega⟩ := rfl
  rw [← hl]
  unfold val
  simp only [rowList] at h1
  split <;> rename_i heq <;> rw [heq] at h1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    rw [hlast] at h1
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, hs.1, hs.2]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    rw [hlast] at h1 hc
    simp only [Function.comp]
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, hs.1, hs.2, hc.1, hc.2]

end Rows

/-- The extension satisfies the rows of every equation that holds, with auxiliary values in
`[0,1]`. -/
theorem ext_rows {a : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) {e : Q.E}
    (he : ∑ k, a (Q.term e k) = Q.val a e) :
    (∀ o : Option (Fin (Q.len e) × Bool), ((Q.rowList ⟨e, o⟩).map (Q.ext a)).sum = 1) ∧
      ∀ k b, 0 ≤ Q.ext a (Q.sv e k b) ∧ Q.ext a (Q.sv e k b) ≤ 1 := by
  have hnn : ∀ x, 0 ≤ a x := fun x => (ha x).1
  have hps : ∀ k, 0 ≤ Q.psum a e k ∧ Q.psum a e k ≤ 1 := fun k =>
    ⟨Q.psum_nonneg hnn e k, (Q.psum_le_total hnn e k).trans (by rw [he]; exact (val_mem ha e).2)⟩
  refine ⟨fun o => ?_, fun k b => ?_⟩
  · rcases o with _ | ⟨k, _ | _⟩
    · have hl := Q.psum_last a e
      have h := he
      simp only [rowList]
      unfold val at h
      split <;> rename_i heq <;> rw [heq] at h <;>
        simp [sv, ext, last, hl, h]
    · simp [rowList, sv, ext]
    · simp only [rowList]
      split_ifs with h0
      · have : k = ⟨0, Q.len_pos e⟩ := Fin.ext h0
        subst this
        simp [sv, ext, Q.psum_zero]
      · have hk : (Q.prev e k).val + 1 = k.val := by simp [prev]; omega
        have := Q.psum_succ a e (Q.prev e k).val (by rw [hk]; exact k.isLt)
        simp only [hk] at this
        have hk' : (⟨k.val, k.isLt⟩ : Fin (Q.len e)) = k := rfl
        rw [hk'] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sv, ext]
        rw [this]; ring
  · cases b
    · have := hps k.val; simp only [sv, ext]; constructor <;> linarith
    · exact hps k.val

end EqSys

namespace EqFam

variable {X Y : Type} [Fintype X] [DecidableEq X] [Ranked X] [Fintype Y] [DecidableEq Y] [Ranked Y]

/-- The equations hold within `δ`. -/
def HoldsW (Q : EqFam X) (a : X → ℝ) (δ : ℝ) : Prop :=
  ∀ e, |∑ x ∈ Q.lhs e, a x - Q.val a e| ≤ δ

lemma sum_toSys (Q : EqFam X) (a : X → ℝ) (e : Q.E) :
    ∑ k, a (Q.toSys.term e k) = ∑ x ∈ Q.lhs e, a x := Ranked.sum_ordGet (Q.lhs e) a

/-- Approximate rows of the compiled family give approximate equations, with the error
multiplied by `2(|X| + 1)`. -/
theorem holdsW_of_rows (Q : EqFam X) {p : Q.toSys.V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ r : Q.toSys.R, |((Q.toSys.rowList r).map p).sum - 1| ≤ δ) :
    Q.HoldsW (p ∘ Sum.inl) (2 * (Fintype.card X + 1) * δ) := by
  intro e
  have h := EqSys.holdsW_of_rows hr hδ e
  rw [sum_toSys] at h
  refine h.trans ?_
  have hc : (Q.toSys.len e : ℝ) ≤ Fintype.card X := by
    exact_mod_cast card_le_univ (Q.lhs e)
  nlinarith

lemma holdsW_map (Q : EqFam X) (f : X ↪ Y) (a : Y → ℝ) (δ : ℝ) :
    (Q.map f).HoldsW a δ ↔ Q.HoldsW (a ∘ f) δ := by
  refine forall_congr' fun e => ?_
  have hv : (Q.map f).val a e = Q.val (a ∘ f) e := by
    unfold val map; simp only
    cases Q.rhs e <;> rfl
  rw [hv]; simp only [map, sum_map, Function.comp]

lemma holdsW_add (Q R : EqFam X) (a : X → ℝ) (δ : ℝ) :
    (Q.add R).HoldsW a δ ↔ Q.HoldsW a δ ∧ R.HoldsW a δ := by
  constructor
  · intro h
    exact ⟨fun e => h (Sum.inl e), fun e => h (Sum.inr e)⟩
  · rintro ⟨h1, h2⟩ (e | e)
    · exact h1 e
    · exact h2 e

end EqFam

end Lemmata.PolyhedralPPAD.Asm
