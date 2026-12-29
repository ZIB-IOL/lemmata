module

public import Lemmata.SparseEquilibria.FinEnum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Structural indices of the slack letters

A slack coordinate belongs to an occurrence, even if several rows coincide.
We count occurrences with arbitrary row weights. This identifies the filtered
product list with the two indexed systems, preserving the row at each coordinate.
The three conditional inequality families use just the active cells.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size

set_option synthInstance.maxSize 2000

section Counts
variable {V W : Type} (f : SRow W → ℕ)

/-- Weight of a row after the two filters in the alphabet. -/
def liveWeight (r : SRow W) : ℕ :=
  if r.eq = false ∧ r ≠ trivRow then f r else 0

lemma liveWeight_le {l : List (W × ℝ)} (hl : l ≠ []) (c : ℝ) :
    liveWeight f (leRow l c) = f (leRow l c) := by
  have hn : leRow l c ≠ trivRow := fun h => hl (congrArg SRow.terms h)
  exact ite_eq_left ⟨rfl, hn⟩

lemma liveWeight_eq (l : List (W × ℝ)) (c : ℝ) : liveWeight f (eqRow l c) = 0 :=
  ite_eq_right (fun h => Bool.noConfusion h.1)

lemma liveWeight_triv : liveWeight f trivRow = 0 := ite_eq_right (fun h => h.2 rfl)

lemma sum_ineq_filter (rs : List (SRow W)) :
    ∑ i : Ineq (rs.filter fun r => decide (r ≠ trivRow)),
      f ((rs.filter fun r => decide (r ≠ trivRow)).get i.val) = (rs.map (liveWeight f)).sum := by
  have aux (l : List (SRow W)) :
      ∑ i : Ineq l, f (l.get i.val) = (l.map fun r => if r.eq = false then f r else 0).sum := by
    rw [← sum_subtype (univ.filter fun i => (l.get i).eq = false) (by simp) (fun i => f (l.get i)),
      sum_filter, ← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [aux]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r = trivRow
    · subst r
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, liveWeight_triv, zero_add]
      exact ih
    · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons, ih, liveWeight, and_true]

lemma sum_live_append (g : SRow V → ℕ) (rs ts : List (SRow V)) :
    ((rs ++ ts).map g).sum = (rs.map g).sum + (ts.map g).sum := by
  rw [List.map_append, List.sum_append]

lemma sum_live_fam {I : Type} [Fintype I] (g : SRow V → ℕ) (u : I → SRow V) :
    ((fam u).map g).sum = ∑ i, g (u i) := by
  rw [fam, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

lemma sum_live_prod (rs ts : List (SRow V)) (g : SRow (V ⊕ V) → ℕ) :
    ∑ i : Ineq (prodRows rs ts), g ((prodRows rs ts).get i.val) =
      (rs.map (liveWeight g ∘ SRow.mapV Sum.inl)).sum +
      (ts.map (liveWeight g ∘ SRow.mapV Sum.inr)).sum := by
  rw [prodRows, sum_ineq_filter, List.map_append, List.sum_append, List.map_map, List.map_map]

end Counts

variable {n H m : ℕ}

abbrev Active (H : ℕ) := {w : (Signs H × Signs H) × Table H // chi w.1 w.2 = 1}
abbrev LiveCell (n H : ℕ) := Addr n H × Active H

def cellOf (x : LiveCell n H) : Cell n H := (x.1, x.2.val)

/-- The seven unconditional inequality families before the cell constraints. -/
abbrev BasicSlot (n H m : ℕ) :=
  (Addr n H × Table H) ⊕ (LHist n H × Fin m) ⊕ (LHist n H × Fin n) ⊕
    (LHist n H × Fin n) ⊕ LHist n H ⊕ LHist n H ⊕ (LHist n H × Fin m)

/-- The five sign and quadratic families. -/
abbrev ScoreSlot (n H : ℕ) :=
  (LHist n H × Fin n × Fin (devLines H).plus.N) ⊕
    (LHist n H × Fin n × Fin (devLines H).minus.N) ⊕ (LHist n H × Fin n × Bool) ⊕
    (LHist n H × Fin n × Fin (devLines H).quad.N) ⊕ (LHist n H × Fin n)

abbrev LiftSlot (n H m : ℕ) :=
  BasicSlot n H m ⊕ LiveCell n H ⊕ ScoreSlot n H ⊕
    (LiveCell n H × Fin (devLines H).rest.N) ⊕ LiveCell n H

variable (R : Rows n m)

def basicSlotRow : BasicSlot n H m → SRow (LVar n H m) :=
  Sum.elim lawLowR (Sum.elim (memR R) (Sum.elim tloR (Sum.elim thiR
    (Sum.elim hboxR (Sum.elim mu0R muR)))))

def scoreSlotRow : ScoreSlot n H → SRow (LVar n H m) :=
  Sum.elim (gpPlusR (devLines H)) (Sum.elim (gpMinusR (devLines H))
    (Sum.elim (gpLowR (devLines H)) (Sum.elim (gqLeR (devLines H)) (gqGeR (devLines H)))))

def liftSlotRow : LiftSlot n H m → SRow (LVar n H m) :=
  Sum.elim (basicSlotRow R) (Sum.elim (fun x => dLowR (cellOf x))
    (Sum.elim scoreSlotRow (Sum.elim (fun x => rrLeR (devLines H) (cellOf x.1, x.2))
      (fun x => rrGeR (devLines H) (cellOf x)))))

lemma sum_live_cell (f : Cell n H → ℕ) :
    (∑ x : Cell n H, if chi x.2.1 x.2.2 = 1 then f x else 0) =
      ∑ x : LiveCell n H, f (cellOf x) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  exact sum_subtype _ (by simp) (fun w => f (a, w))

lemma sum_live_cell_prod {α : Type} [Fintype α] (f : Cell n H × α → ℕ) :
    (∑ x : Cell n H × α, if chi x.1.2.1 x.1.2.2 = 1 then f x else 0) =
      ∑ x : LiveCell n H × α, f (cellOf x.1, x.2) := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (sum_live_cell (fun x => ∑ i, f (x, i)))
  exact sum_congr rfl fun x _ => by by_cases h : chi x.2.1 x.2.2 = 1 <;> simp [h]

section OneLift
variable {W : Type} (g : SRow W → ℕ) (u : LVar n H m → W)

lemma live_le_map {l : List (LVar n H m × ℝ)} (hl : l ≠ []) (c : ℝ) :
    liveWeight g ((leRow l c).mapV u) = g ((leRow l c).mapV u) :=
  liveWeight_le g (by simpa [leRow] using hl) _

lemma live_eq_map (l : List (LVar n H m × ℝ)) (c : ℝ) :
    liveWeight g ((eqRow l c).mapV u) = 0 := liveWeight_eq g _ _

lemma live_dLow (x : Cell n H) :
    liveWeight g ((dLowR x).mapV u) =
      if chi x.2.1 x.2.2 = 1 then g ((dLowR x).mapV u) else 0 := by
  unfold dLowR
  split
  · exact live_le_map _ _ (by simp) _
  · exact liveWeight_triv _

lemma live_rrGe (x : Cell n H) :
    liveWeight g ((rrGeR (devLines H) x).mapV u) =
      if chi x.2.1 x.2.2 = 1 then g ((rrGeR (devLines H) x).mapV u) else 0 := by
  unfold rrGeR
  split
  · exact live_le_map _ _ (by simp) _
  · exact liveWeight_triv _

lemma live_rrLe (x : Cell n H × Fin (devLines H).rest.N) :
    liveWeight g ((rrLeR (devLines H) x).mapV u) =
      if chi x.1.2.1 x.1.2.2 = 1 then g ((rrLeR (devLines H) x).mapV u) else 0 := by
  unfold rrLeR
  split
  · exact live_le_map _ _ (by simp) _
  · exact liveWeight_triv _

lemma live_dOff (x : Cell n H) : liveWeight g ((dOffR x).mapV u) = 0 := by
  unfold dOffR
  split
  · exact live_eq_map _ _ _ _
  · exact liveWeight_triv _

lemma live_rrOff (x : Cell n H) : liveWeight g ((rrOffR x).mapV u) = 0 := by
  unfold rrOffR
  split
  · exact live_eq_map _ _ _ _
  · exact liveWeight_triv _

attribute [local irreducible] devLines
theorem sum_liftSlot (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ((liftRows R A (devLines H)).map (liveWeight g ∘ SRow.mapV u)).sum =
      ∑ x : LiftSlot n H m, g ((liftSlotRow R x).mapV u) := by
  unfold liftRows
  simp only [sum_live_append, sum_live_fam, Function.comp_apply,
    live_dLow, live_dOff, live_rrGe, live_rrLe, live_rrOff, sum_live_cell, sum_live_cell_prod]
  simp only [LiftSlot, BasicSlot, ScoreSlot, Fintype.sum_sum_type, liftSlotRow, basicSlotRow,
    scoreSlotRow, Sum.elim_inl, Sum.elim_inr]
  simp (disch := simp) only [lawLowR, lawSumR, reachR, plusR, memR, tloR, thiR, hboxR, mu0R,
    muR, dualTR, dualHR, dSumR, gpPlusR, gpMinusR, gpLowR, gqLeR, gqGeR,
    live_eq_map, live_le_map, sum_const_zero, add_zero, add_assoc]

end OneLift

/-- Match identical rows within each fibre, counting repetitions separately. -/
theorem match_occurrences {X Y Z : Type} [Fintype X] [Fintype Y] (a : X → Z) (b : Y → Z)
    (h : ∀ f : Z → ℕ, ∑ x, f (a x) = ∑ y, f (b y)) :
    ∃ e : X ≃ Y, ∀ x, b (e x) = a x := by
  have he (z : Z) : Fintype.card {x // a x = z} = Fintype.card {y // b y = z} := by
    simpa only [sum_boole, Nat.cast_id, Fintype.card_subtype] using
      h (fun u => if u = z then 1 else 0)
  let d := fun z => Fintype.equivOfCardEq (he z)
  exact ⟨Equiv.ofFiberEquiv d, Equiv.ofFiberEquiv_map d⟩

abbrev SlackSlot (A : FullInstance) (H : ℕ) :=
  LiftSlot A.n H (fullRows A).length ⊕ LiftSlot A.n H (fullRows A).length

variable (A : FullInstance)

def slotRow : SlackSlot A H → SRow (FVar A H ⊕ FVar A H) :=
  Sum.elim (fun x => (liftSlotRow (fullR A) x).mapV Sum.inl)
    (fun x => (liftSlotRow (fullR A) x).mapV Sum.inr)

theorem slot_occurrences (H : ℕ) :
    ∃ e : SlackSlot A H ≃ Ineq (finRows A H), ∀ x,
      (finRows A H).get (e x).val = slotRow A x := by
  apply match_occurrences (slotRow A) (fun j : Ineq (finRows A H) => (finRows A H).get j.val)
  intro g
  rw [Fintype.sum_sum_type, finRows, sum_live_prod, sum_liftSlot, sum_liftSlot]
  rfl

/-- Only the correspondence between indistinguishable duplicate occurrences is arbitrary. -/
def slotIndex (H : ℕ) : SlackSlot A H ≃ Ineq (finRows A H) :=
  (slot_occurrences A H).choose

theorem slotIndex_row (x : SlackSlot A H) :
    (finRows A H).get (slotIndex A H x).val = slotRow A x :=
  (slot_occurrences A H).choose_spec x

end Lemmata.SparseEquilibria.Exchange
