module

public import Lemmata.RollingBallRegret.Unknown.Rows
public import Lemmata.RollingBallRegret.Unknown.Recipe
public import Mathlib.Tactic

/-! The measurable phase recipe and its unconditional certification.
The worker uses only entries attached to actual calls. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown.ListRule
open Grid Strategy
open scoped RealInnerProductSpace
variable {n m T : ℕ} {U : Units T m} {G : Grid U} (A : ListRule G n)
  {a : Space n} {D b : ℝ} {S : Set (Space n)}

noncomputable def pick (X : Inputs G n) : G.Entries → Entry n
  | .inl ⟨i,k⟩ => (A.result i (A.row X i) k).2
  | .inr k => (A.result G.d (A.row X G.d) k).1

noncomputable def output (X : Inputs G n) :=
  G.readout fun j => A.full X.1 (A.pick X j)

theorem measurable_result (i k : ℕ) :
    Measurable fun X => A.result i (A.row X i) k :=
  (A.measurable_pair i k (A.measurable_progress i k)).comp (A.measurable_row i)

theorem measurable_pick (j : G.Entries) : Measurable fun X => A.pick X j := by
  rcases j with ⟨i,k⟩ | k
  · exact (A.measurable_result i k).snd
  · exact (A.measurable_result G.d k).fst

theorem measurable_output : Measurable A.output := by
  apply G.measured
  intro j
  have := A.measurable_pick j
  unfold full core localPoint
  fun_prop

noncomputable def recipe : Recipe G n where
  v₀ := A.v₀
  unit := A.unit
  ask := A.ask
  face := Face.select A.D A.b (A.ask 0)
  output := A.output
  measurable_ask := A.measurable_ask
  measurable_face := Face.measurable_select _ _ (A.measurable_ask 0)
  measurable_output := A.measurable_output
  visible := A.visible

theorem result_mem (X : Inputs G n) (hs : ∀ i k, X.2.2.2 i k ∈ S)
    (i : Fin (G.d + 1)) (k : Fin (G.pairs i)) :
    let p := A.result i (A.row X i) k
    (p.1.1 ∈ S ∧ ‖p.1.2‖ = 1) ∧ (p.2.1 ∈ S ∧ ‖p.2.2‖ = 1) := by
  have h (j : ℕ) (hj : j < G.calls i) :
      (A.row X i).2.2.2 j ∈ S ∧ ‖-A.query i (A.row X i) j‖ = 1 := by
    refine ⟨?_, by rw [norm_neg,A.direction_query]⟩
    exact (A.row_reply X i ⟨j,hj⟩).symm ▸ hs i ⟨j,hj⟩
  have hk := k.isLt
  have he := h (2*k) (by unfold Grid.calls; omega)
  have hf := h (2*k+1) (by unfold Grid.calls; omega)
  rcases (A.result_cases i (A.row X i) k).1 with hp | hp
  · rw [hp]; exact ⟨he,hf⟩
  · rw [hp]; exact ⟨hf,he⟩

theorem pick_mem (X : Inputs G n) (hs : ∀ i k, X.2.2.2 i k ∈ S) (j : G.Entries) :
    (A.pick X j).1 ∈ S ∧ ‖(A.pick X j).2‖ = 1 := by
  rcases j with ⟨i,k⟩ | k
  · exact (A.result_mem X hs i k).2
  · exact (A.result_mem X hs (Fin.last G.d) k).1

/-- This includes arbitrary padded arrays and in particular wrong guesses.
The tie fallback always outputs a unit vector. -/
theorem mixture (X : Inputs G n) (hs : ∀ i k, X.2.2.2 i k ∈ S) :
    A.output X ∈ coupled S A.D A.b U.a X.1 := by
  unfold output
  exact G.readout_coupled (fun j => (A.pick_mem X hs j).1)
    (fun j => ⟨(A.pick X j).2, (A.pick_mem X hs j).2, rfl⟩)

theorem safe (X : Inputs G n) (hs : ∀ i k, X.2.2.2 i k ∈ S) :
    (A.output X).1 ∈ convexHull ℝ S :=
  coupled_actual (A.mixture X hs)

/-- Aggregate just before the retained bottom cores acquire their last
direction. This definition uses the list itself, independent of progress. -/
noncomputable def unsealed (X : Inputs G n) :=
  G.readout fun j => match j with
    | .inl _ => (A.full X.1 (A.pick X j)).2
    | .inr _ => A.core X.1 (A.pick X j)

theorem last_freeze (X : Inputs G n) :
    ‖A.unsealed X - (A.output X).2‖ ≤ U.a * mass G.d / 2 := by
  unfold unsealed output
  apply G.freeze (hf := fun _ => rfl)
  intro k
  have hv := (A.pick_mem X (S := Set.univ) (fun _ _ => Set.mem_univ _) (.inr k)).2
  simp only [full, sub_add_cancel_left, norm_neg, norm_smul, hv,
    Real.norm_eq_abs, abs_of_nonneg U.pos.le, mul_one, le_refl]

theorem face_support {C : Body a A.D A.b} (O : Oracle C) (f : Fits U A.D A.b)
    (X : Inputs G n) (ho : X.1 ∈ C.core)
    (hr : ∀ i k, X.2.2.2 i k = O.answer (A.recipe.ask i k X)) :
    ‖(A.recipe.face X).1‖ = 1 ∧ ∀ k ∈ C.core,
      ⟪(A.recipe.face X).1,localPoint A.D A.b X.1 k - (A.recipe.face X).2⟫ ≤ 0 :=
  Face.support O f ho (Q := A.ask 0) (fun _ => A.direction_query ..) (hr 0)

/-- Concrete single-guess algorithm on the original finite transcript. -/
noncomputable def phase (P : Plan G) (a : Space n) (L : ℝ) :=
  (Feedback.worker (P := P) ⟨A.b,L,A.recipe⟩).strategy a

theorem phase_work (P : Plan G) (a : Space n) (L : ℝ) :
    ∀ i, i % 2 = 0 → ∀ j x, (A.phase P a L).query i j x = 0 :=
  (Feedback.worker (P := P) ⟨A.b,L,A.recipe⟩).work_only

theorem phase_hull (P : Plan G) (a : Space n) (L : ℝ) (ω : Trace n m) (t : ℕ) :
    (A.phase P a L).position a ω t ∈ hull a (prefixReply ω (t + 1)) := by
  let F : Feedback P n := ⟨A.b,L,A.recipe⟩
  change (F.worker.strategy a).position a ω t ∈ _
  rw [F.worker.position]
  split
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · rename_i h
    have ht := le_of_not_gt h
    simp only [Feedback.worker, dite_eq_left ht]
    exact A.safe (F.path ht ω) (fun i k => Set.mem_insert_of_mem _ (F.reply_mem ht ω i k))

theorem phase_certified (P : Plan G) (a : Space n) (D L r : ℝ) :
    (A.phase P a L).Certified a D r := by
  intro C O ω t hc
  exact hull_subset O ((consistent_iff _ _ _ O).mp hc) (A.phase_hull P a L ω t)

end Lemmata.RollingBallRegret.Unknown.ListRule
