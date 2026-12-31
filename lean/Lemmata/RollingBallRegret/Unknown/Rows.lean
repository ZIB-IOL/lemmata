module

public import Lemmata.RollingBallRegret.Unknown.Job
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

/-! Composition of the rows along a path. Queries are invariant under
changes to the unobserved part of the arrays. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid
variable {n m T : ℕ} {U : Units T m} {G : Grid U} (A : ListRule G n)

@[fun_prop] theorem measurable_direction : Measurable A.direction := by
  unfold direction
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  unfold unitDirection
  fun_prop

theorem measurable_sort {α : Type*} [MeasurableSpace α] {o : α → Space n} {e f : α → Entry n}
    (ho : Measurable o) (he : Measurable e) (hf : Measurable f) :
    Measurable fun u => A.sort (o u) (e u) (f u) := by
  unfold sort core localPoint
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (hf.prodMk he) (he.prodMk hf)

theorem measurable_pair (i k : ℕ) {y : Row n → Space n} (hy : Measurable y) :
    Measurable fun r => A.pair i r k (y r) := by
  unfold pair raw ray axis target step
  apply A.measurable_sort <;> fun_prop

theorem measurable_progress (i k : ℕ) : Measurable fun r => A.progress i r k := by
  induction k with
  | zero => simp only [progress]; fun_prop
  | succ k ih =>
    have hp := A.measurable_pair i k ih
    simp only [progress, move, core, localPoint]
    fun_prop

theorem measurable_child (i : ℕ) : Measurable (A.child i) := by
  refine Measurable.prodMk (A.measurable_progress i _) (Measurable.prodMk (by fun_prop) ?_)
  apply Measurable.of_eval
  intro j
  have hp := A.measurable_pair i (parentIndex G i j) (A.measurable_progress i (parentIndex G i j))
  unfold core localPoint result
  fun_prop

theorem measurable_query (i j : ℕ) : Measurable fun r => A.query i r j := by
  have hp := A.measurable_progress i (j/2)
  unfold query ray axis target step
  fun_prop

/-- Only indices up to d have jobs. Outside the call range use a fixed
value so the recursion has a simple nondependent codomain. -/
def dest (X : Inputs G n) (i : ℕ) :=
  if h : i < G.d + 1 then X.2.2.1 ⟨i,h⟩ else 0

def answers (X : Inputs G n) (i j : ℕ) :=
  if h : i < G.d + 1 then
    if hj : j < G.calls i then X.2.2.2 ⟨i,h⟩ ⟨j,hj⟩ else 0
  else 0

noncomputable def source (X : Inputs G n) : ℕ → Source n
  | 0 => (0,X.2.1,fun _ => 0)
  | i+1 => A.child i (X.1, source X i, dest X i, answers X i)

noncomputable def row (X : Inputs G n) (i : ℕ) : Row n :=
  (X.1, A.source X i, dest X i, answers X i)

theorem source_next (X : Inputs G n) (i : ℕ) :
    A.source X (i+1) = A.child i (A.row X i) := rfl

theorem row_reply (X : Inputs G n) (i : Fin (G.d + 1)) (j : Fin (G.calls i)) :
    (A.row X i).2.2.2 j = X.2.2.2 i j := by simp only [row, answers, dite_eq_left i.isLt, dite_eq_left j.isLt]

theorem row_target (X : Inputs G n) (i : Fin (G.d + 1)) :
    (A.row X i).2.2.1 = X.2.2.1 i := by simp only [row, dest, dite_eq_left i.isLt]

theorem measurable_dest (i : ℕ) : Measurable fun X : Inputs G n => dest X i := by
  unfold dest
  split <;> fun_prop

theorem measurable_answers (i : ℕ) : Measurable fun X : Inputs G n => answers X i := by
  apply Measurable.of_eval
  intro j
  unfold answers
  split_ifs <;> fun_prop

theorem measurable_row (i : ℕ) : Measurable fun X => A.row X i := by
  induction i with
  | zero =>
    simp only [row, source]
    exact measurable_fst.prodMk ((by fun_prop : Measurable fun X : Inputs G n =>
      ((0 : Space n),X.2.1,fun _ : ℕ => (0 : Space n))).prodMk
        ((measurable_dest _).prodMk (measurable_answers _)))
  | succ i ih =>
    unfold row
    simp only [A.source_next]
    exact measurable_fst.prodMk (((A.measurable_child i).comp ih).prodMk
      ((measurable_dest _).prodMk (measurable_answers _)))

noncomputable def ask (i : Fin (G.d + 1)) (j : Fin (G.calls i)) (X : Inputs G n) :=
  A.query i (A.row X i) j

theorem measurable_ask (i : Fin (G.d + 1)) (j : Fin (G.calls i)) :
    Measurable (A.ask i j) :=
  (A.measurable_query i j).comp (A.measurable_row i)

theorem visible (i : Fin (G.d + 1)) (j : Fin (G.calls i)) (X Y : Inputs G n)
    (h : Visible i j X Y) : A.ask i j X = A.ask i j Y := by
  obtain ⟨ho,hq,ht,hr,hj⟩ := h
  have hd (k : ℕ) (hk : k ≤ i.val) : dest X k = dest Y k := by
    have hh := hk.trans_lt i.isLt
    rw [dest,dest,dite_eq_left hh,dite_eq_left hh]
    exact ht _ hk
  have hs (k : ℕ) (hk : k ≤ i.val) : A.source X k = A.source Y k := by
    induction k with
    | zero => simp [source,hq]
    | succ k ih =>
      have he : answers X k = answers Y k := by
        funext l
        have hki : k < i.val := hk
        have h' := hki.trans i.isLt
        simp only [answers, dite_eq_left h', hr ⟨k,h'⟩ hki]
      rw [source, source, ho, ih (by omega), hd _ (by omega), he]
  unfold ask row
  rw [ho,hs _ le_rfl,hd _ le_rfl]
  apply A.query_eq
  intro l hl
  have hlj := hl.trans j.isLt
  simp only [answers, dite_eq_left i.isLt, dite_eq_left hlj]
  exact hj _ hl

end Lemmata.RollingBallRegret.Unknown.ListRule
