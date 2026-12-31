module

public import Lemmata.RollingBallRegret.Unknown.Charges
public import Mathlib.Tactic

/-! Core and gain invariants on a path of the actual list algorithm. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Refresh Finset
variable {n m T : ℕ} {U : Units T m} {G : Grid U} {A : ListRule G n}
  {a : Space n} {C : Body a A.D A.b} {O : Oracle C} {X : Inputs G n} {i j k : ℕ}

structure Valid (A : ListRule G n) {C : Body a A.D A.b} (O : Oracle C) (X : Inputs G n) : Prop where
  fits : Fits U A.D A.b
  origin : X.1 ∈ C.core
  reply : ∀ i j, X.2.2.2 i j = O.answer (A.ask i j X)

variable (A) in
noncomputable def callEntry (i : ℕ) (r : Row n) (j : ℕ) : Entry n :=
  (r.2.2.2 j, -A.query i r j)

variable (A) in
noncomputable def gainAt (i : ℕ) (r : Row n) (k j : ℕ) :=
  gain (A.axis i r k (A.progress i r k)) (G.coeff i) (r.2.1.2.2 j)
    (A.core r.1 (A.callEntry i r j))

variable (A) in
noncomputable def gains (i : ℕ) (r : Row n) (k : ℕ) :=
  A.gainAt i r k (2*k) + A.gainAt i r k (2*k+1)

namespace Valid
variable (h : A.Valid O X)
include h

theorem actual (hi : i ≤ G.d) (hj : j < G.calls i) :
    (A.row X i).2.2.2 j = O.answer (A.query i (A.row X i) j) := by
  let l : Fin (G.d + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (A.row_reply X l ⟨j,hj⟩).trans (h.reply l ⟨j,hj⟩)

theorem entry_core (hi : i ≤ G.d) (hj : j < G.calls i) :
    let e := A.callEntry i (A.row X i) j
    e.1 - A.b • e.2 ∈ C.core ∧ ‖A.core X.1 e‖ ≤ 1 := by
  have hv : ‖-A.query i (A.row X i) j‖ = 1 := by rw [norm_neg,A.direction_query]
  obtain ⟨hc,hn,_⟩ := local_support O h.fits h.origin hv
  rw [neg_neg] at hc hn
  simp only [callEntry,core,h.actual hi hj]
  exact ⟨hc,hn⟩

theorem kept (hi : i ≤ G.d) (hk : k < G.pairs i) :
    let e := (A.result i (A.row X i) k).1
    e.1 - A.b • e.2 ∈ C.core ∧ ‖A.core X.1 e‖ ≤ 1 := by
  rcases (A.result_cases i (A.row X i) k).1 with he | he
  · rw [he]; exact h.entry_core hi (j := 2*k) (by unfold Grid.calls; omega)
  · rw [he]; exact h.entry_core hi (j := 2*k+1) (by unfold Grid.calls; omega)

theorem incoming (hi : i ≤ G.d) (hj : j < G.calls i) :
    let x := (A.row X i).2.1.2.2 j
    (∃ p ∈ C.core, x = localPoint A.D A.b X.1 p) ∧ ‖x‖ ≤ 1 := by
  cases i with
  | zero =>
    exact ⟨⟨X.1,h.origin,by simp [localPoint,row,source]⟩,by simp [row,source]⟩
  | succ i =>
    have he := h.kept (i := i) (by omega) (parentIndex_lt i j hj)
    exact ⟨⟨_,he.1,rfl⟩,he.2⟩

theorem rotated (hi : i ≤ G.d) (hj : j < G.calls i) (he : j/2 = k) :
    let r := A.row X i
    let g := A.axis i r k (A.progress i r k)
    (A.callEntry i r j).2 = unitDirection (g + G.coeff i • r.2.1.2.2 j) ∧
      0 ≤ A.gainAt i r k j := by
  obtain ⟨⟨p,hp,hx⟩,hn⟩ := h.incoming hi hj
  let r := A.row X i
  let g := A.axis i r k (A.progress i r k)
  have hg : ‖g‖ = 1 := A.unit_direction _
  have hd : g + G.coeff i • r.2.1.2.2 j ≠ 0 :=
    safe_tilt G hi hg (hn.trans (by linarith [U.pos]))
  have hv : -A.query i r j = unitDirection (g + G.coeff i • r.2.1.2.2 j) := by
    rw [query, neg_neg, he, ray, direction, ite_eq_right hd]
  refine ⟨hv,?_⟩
  change r.2.1.2.2 j = _ at hx
  have ha : r.2.2.2 j = O.answer (-unitDirection (g + G.coeff i • r.2.1.2.2 j)) := by
    rw [← hv,neg_neg]
    exact h.actual hi hj
  change 0 ≤ gain g (G.coeff i) (r.2.1.2.2 j)
    (localPoint A.D A.b X.1 (r.2.2.2 j - A.b • (-A.query i r j)))
  rw [ha,hv,hx]
  rw [hx] at hd
  exact (local_gain O h.fits h.origin hp hd).2

theorem final_bound :
    ‖(A.row X G.d).2.2.1 - A.unsealed X‖ ≤ A.energy X (G.d+1) 0 := by
  rw [A.energy_next, energy, ListRule.target_end, A.final_balance, A.charges_end]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun k hk => ?_
  have hn := (h.kept le_rfl (mem_range.mp hk)).2
  unfold fresh charge
  apply mul_nonneg (mul_nonneg (G.weight_pos _).le (coeff_pos _ _).le)
  exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hn)

end Valid
end Lemmata.RollingBallRegret.Unknown.ListRule
