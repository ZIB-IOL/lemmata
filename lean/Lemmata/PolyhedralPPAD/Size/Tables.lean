module

public import Lemmata.PolyhedralPPAD.Size.Enc
public import Lemmata.PolyhedralPPAD.Assembly.Eqn

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The sizes of the lookup polytope and of the compiled row systems

Exact or upper bounds on the cardinalities that enter
`K`, `n` and `ζ`, for an arbitrary local graph `Γ` and encoding `𝔈` whose predicate lists have
length at most `Pm`.

* `card_branch`: `|B| = 64 L`.
* `card_LkV_le`: `|LkV| ≤ 64L(1 + 2m² + 8Pm) + 6m + 5`.
* `card_LkE_le`: `|LkE| ≤ 64L(m + 2m³ + 14Pm) + 6m + 6`.
* `EqSys.card_V`: `|V| = |X| + 2∑ len`; `EqSys.card_R`: `|R| = ∑ (2 len + 1)`;
  `EqSys.card_O_le`: `|O| ≤ 3|R|`; `EqFam.sum_len_le`: `∑ len ≤ |E|·|X|`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Lookup

open Coding LG

variable {Γ : LocalGraph} (𝔈 : Enc Γ)

lemma card_branch : Fintype.card (Branch Γ) = 64 * Γ.L := by
  simp [Branch, Fintype.card_prod, Fintype.card_fun]; ring

lemma card_outK : Fintype.card 𝔈.OutK = 3 * 𝔈.m + 2 := by
  simp [Enc.OutK, Fintype.card_sum, Fintype.card_prod]

variable {Pm : ℕ} (hPm : ∀ s, (Γ.preds s).length ≤ Pm)
include hPm

lemma card_preds_sigma (k : ℕ) :
    Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin k) ≤ 64 * Γ.L * (Pm * k) := by
  rw [Fintype.card_sigma, ← card_branch]
  calc ∑ β : Branch Γ, Fintype.card (Fin (Γ.preds β.1).length × Fin k)
      ≤ ∑ _β : Branch Γ, Pm * k := sum_le_sum fun β _ => by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (hPm _)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- **The variables of a lookup block.** -/
theorem card_LkV_le : Fintype.card 𝔈.LkV ≤
    64 * Γ.L * (1 + 𝔈.m * 𝔈.m + 𝔈.m * 𝔈.m + 8 * Pm) + 6 * 𝔈.m + 5 := by
  have h1 : Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool)) ≤
      64 * Γ.L * (Pm * 8) := by
    have e : Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool)) =
        Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 8) := by
      rw [Fintype.card_sigma, Fintype.card_sigma]
      refine sum_congr rfl fun β _ => ?_
      simp [Fintype.card_prod, Fintype.card_fun]
    rw [e]; exact card_preds_sigma hPm 8
  have hS := card_sites_le_m 𝔈
  have hF := card_F_le_m 𝔈
  have hL := card_line_le_m 𝔈
  have hR := card_RSW_le_m 𝔈
  have hB := card_branch (Γ := Γ)
  have hc : Fintype.card (Fin 3 → Bool) = 8 := by simp
  simp only [Enc.LkV, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, card_outK,
    Fintype.card_bool, Fintype.card_fin, hc]
  have a1 : Fintype.card (Sites 𝔈.F 𝔈.κ) * Fintype.card 𝔈.F ≤ 𝔈.m * 𝔈.m :=
    Nat.mul_le_mul hS hF
  have a2 : Fintype.card (Line 𝔈.F 𝔈.κ) * Fintype.card 𝔈.RSW ≤ 𝔈.m * 𝔈.m := Nat.mul_le_mul hL hR
  have b1 := Nat.mul_le_mul_left (64 * Γ.L) a1
  have b2 := Nat.mul_le_mul_left (64 * Γ.L) a2
  nlinarith

/-- **The equations of a lookup block.** -/
theorem card_LkE_le : Fintype.card 𝔈.LkE ≤
    64 * Γ.L * (𝔈.m + 𝔈.m * 𝔈.m * 𝔈.m + 𝔈.m * 𝔈.m * 𝔈.m + 14 * Pm) + 6 * 𝔈.m + 6 := by
  classical
  have hS := card_sites_le_m 𝔈
  have hF := card_F_le_m 𝔈
  have hL := card_line_le_m 𝔈
  have hB := card_branch (Γ := Γ)
  have s1 : Fintype.card {x : Branch Γ × Sites 𝔈.F 𝔈.κ × 𝔈.F // ¬ 𝔈.allowT x.1 x.2.1 x.2.2} ≤
      64 * Γ.L * (𝔈.m * 𝔈.m * 𝔈.m) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 1 ≤ 𝔈.m := 𝔈.m_pos
    have c : Fintype.card (Sites 𝔈.F 𝔈.κ) * Fintype.card 𝔈.F ≤ 𝔈.m * 𝔈.m * 𝔈.m :=
      (Nat.mul_le_mul hS hF).trans (Nat.le_mul_of_pos_right _ this)
    have := Nat.mul_le_mul_left (64 * Γ.L) c
    norm_num
    nlinarith
  have s2 : Fintype.card {x : Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool) //
      ((Γ.preds x.1.1).get x.2.1).ok x.2.2 = false} ≤ 64 * Γ.L * (Pm * 8) := by
    refine (Fintype.card_subtype_le _).trans ?_
    have e : Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool)) =
        Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 8) := by
      rw [Fintype.card_sigma, Fintype.card_sigma]
      refine sum_congr rfl fun β _ => ?_
      simp [Fintype.card_prod]
    rw [e]; exact card_preds_sigma hPm 8
  have s3 : Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 3 × Bool) ≤
      64 * Γ.L * (Pm * 6) := by
    have e : Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 3 × Bool) =
        Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 6) := by
      rw [Fintype.card_sigma, Fintype.card_sigma]
      refine sum_congr rfl fun β _ => ?_
      simp [Fintype.card_prod]
    rw [e]; exact card_preds_sigma hPm 6
  have hLE : Fintype.card 𝔈.LkE =
      1 + 64 * Γ.L * Fintype.card (Sites 𝔈.F 𝔈.κ) +
        64 * Γ.L * (Fintype.card (Line 𝔈.F 𝔈.κ) * (Fintype.card 𝔈.F * Fintype.card 𝔈.F)) +
        Fintype.card {x : Branch Γ × Sites 𝔈.F 𝔈.κ × 𝔈.F // ¬ 𝔈.allowT x.1 x.2.1 x.2.2} +
        Fintype.card (Σ β : Branch Γ, Fin (Γ.preds β.1).length × Fin 3 × Bool) +
        Fintype.card {x : Σ β : Branch Γ, Fin (Γ.preds β.1).length × (Fin 3 → Bool) //
          ((Γ.preds x.1.1).get x.2.1).ok x.2.2 = false} + 1 + (3 * 𝔈.m + 2) * 2 := by
    simp only [Enc.LkE, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
      Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, card_outK]
    ring
  rw [hLE]
  have a2 : Fintype.card (Line 𝔈.F 𝔈.κ) * (Fintype.card 𝔈.F * Fintype.card 𝔈.F) ≤
      𝔈.m * 𝔈.m * 𝔈.m := by
    rw [mul_assoc]; exact Nat.mul_le_mul hL (Nat.mul_le_mul hF hF)
  have b2 := Nat.mul_le_mul_left (64 * Γ.L) a2
  have b1 := Nat.mul_le_mul_left (64 * Γ.L) hS
  nlinarith

end Lemmata.PolyhedralPPAD.Lookup

namespace Lemmata.PolyhedralPPAD.Asm

open Finset

namespace EqSys

variable {X : Type} [Fintype X] [DecidableEq X] [Ranked X] (Q : EqSys X)

lemma card_V : Fintype.card Q.sys.V = Fintype.card X + 2 * ∑ e, Q.len e := by
  show Fintype.card (X ⊕ Q.Aux) = _
  rw [Fintype.card_sum, Fintype.card_sigma, mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp [Fintype.card_prod]; ring

lemma card_R : Fintype.card Q.sys.R = ∑ e, (2 * Q.len e + 1) := by
  show Fintype.card (Σ e : Q.E, Option (Fin (Q.len e) × Bool)) = _
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun e _ => ?_
  simp [Fintype.card_option, Fintype.card_prod]; ring

lemma card_O_le : Fintype.card Q.sys.O ≤ 3 * Fintype.card Q.sys.R := by
  show Fintype.card (Σ r : Q.R, Fin (Q.rowList r).length) ≤ _
  rw [Fintype.card_sigma]
  calc ∑ r : Q.R, Fintype.card (Fin (Q.rowList r).length) ≤ ∑ _r : Q.R, 3 :=
        sum_le_sum fun r _ => by rw [Fintype.card_fin]; exact Q.rowList_length_le r
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

end EqSys

lemma EqFam.sum_len_le {X : Type} [Fintype X] [DecidableEq X] [Ranked X] (Q : EqFam X) :
    ∑ e, Q.toSys.len e ≤ Fintype.card Q.E * Fintype.card X := by
  calc ∑ e, Q.toSys.len e ≤ ∑ _e : Q.E, Fintype.card X :=
        sum_le_sum fun e _ => Finset.card_le_univ _
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

end Lemmata.PolyhedralPPAD.Asm
