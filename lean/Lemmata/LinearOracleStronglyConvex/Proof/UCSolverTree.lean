module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverTree
public import Lemmata.LinearOracleStronglyConvex.Proof.UCDefs
public import Mathlib.Tactic

@[expose] public section

/-! The solver for uniformly convex sets (`ucSlidingSolve`, with `levelsG`, `innerSolveG`,
`slidingStepG`, `slidingRunG`) written as adaptive query trees over the paired oracle, as in
`SolverTree`: each tree computes the original function, and the number of queries on the path of
the oracle equals the original counters (`ucSlidingSolveT_spec`: exactly `atoms + grads`). -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open QTree

section UCSolverTree
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def levelsGT (y c x u : E) (D : ℝ) (Bf : ℝ → ℝ) :
    ℕ → QTree (E × E) (ℝ × E × E) (StageState E × ℕ)
  | 0 =>
    (stageRunT y c u (halfProj u D (y-x)) D (Bf D) (ucLength (Bf D))).bind fun s =>
      .done (s, s.calls)
  | j + 1 => (levelsGT y c x u D Bf j).bind fun prev =>
    (stageRunT y c u prev.1.w (height D (j+1)) (Bf (height D (j+1)))
        (ucLength (Bf (height D (j+1))))).bind fun s => .done (s, prev.2 + s.calls)

lemma levelsGT_spec (O : E × E → ℝ × E × E) (y c x u : E) (D : ℝ) (Bf : ℝ → ℝ) (j : ℕ) :
    eval O (levelsGT y c x u D Bf j) = levelsG (atomOf O) y c x u D Bf j ∧
    calls O (levelsGT y c x u D Bf j) = (levelsG (atomOf O) y c x u D Bf j).2 := by
  induction j with
  | zero =>
    have hs := stageRunT_spec O y c u (halfProj u D (y-x)) D (Bf D) (ucLength (Bf D))
    refine ⟨?_, ?_⟩
    · rw [levelsGT, eval_bind, hs.1, eval_done]; rfl
    · rw [levelsGT, calls_bind, hs.2, hs.1, calls_done, add_zero]; rfl
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := stageRunT_spec O y c u (levelsG (atomOf O) y c x u D Bf j).1.w (height D (j+1))
      (Bf (height D (j+1))) (ucLength (Bf (height D (j+1))))
    refine ⟨?_, ?_⟩
    · rw [levelsGT, eval_bind, h1, eval_bind, hs.1, eval_done]; rfl
    · rw [levelsGT, calls_bind, h2, h1, calls_bind, hs.2, hs.1, calls_done, add_zero]; rfl

noncomputable def innerSolveGT (y c x : E) (r D e : ℝ) (Bf : ℝ → ℝ) :
    QTree (E × E) (ℝ × E × E) (E × ℕ) := by
  classical
  exact if y = c then .done (c, 0) else
    (levelsGT y c x (‖y-c‖⁻¹ • (y-c)) D Bf (lastLevel D (e/((D/r)*((D/r)+2))))).bind fun s =>
      .done (segProj y c s.1.avg, s.2)

lemma innerSolveGT_spec (O : E × E → ℝ × E × E) (y c x : E) (r D e : ℝ) (Bf : ℝ → ℝ) :
    eval O (innerSolveGT y c x r D e Bf) = innerSolveG (atomOf O) y c x r D e Bf ∧
    calls O (innerSolveGT y c x r D e Bf) = (innerSolveG (atomOf O) y c x r D e Bf).2 := by
  classical
  by_cases hyc : y = c
  · simp [innerSolveGT, innerSolveG, hyc]
  · have hl := levelsGT_spec O y c x (‖y-c‖⁻¹ • (y-c)) D Bf (lastLevel D (e/((D/r)*((D/r)+2))))
    simp only [innerSolveGT, innerSolveG, hyc, ite_false]
    refine ⟨?_, ?_⟩
    · rw [eval_bind, hl.1, eval_done]
    · rw [calls_bind, hl.2, hl.1, calls_done, add_zero]

/-- One outer step with an inner routine given as a query tree. -/
noncomputable def slidingStepGT (innerT : E → E → ℝ → QTree (E × E) (ℝ × E × E) (E × ℕ))
    (L η D : ℝ) (i : ℕ) (prev : SlidingState E) : QTree (E × E) (ℝ × E × E) (SlidingState E) := by
  classical
  exact if prev.halted then .done prev else
    (gradT prev.point).bind fun grad =>
    if grad = 0 then .done ⟨prev.point, prev.atoms, prev.grads+1, true⟩ else
    (atomT (-grad)).bind fun s =>
    (innerT (prev.point-L⁻¹ • grad) (segProj (prev.point-L⁻¹ • grad) prev.point s)
        (outerTol D η i)).bind fun out =>
    .done ⟨segProj (prev.point-L⁻¹ • grad) (segProj (prev.point-L⁻¹ • grad) prev.point s) out.1,
      prev.atoms+1+out.2, prev.grads+1, false⟩

lemma slidingStepGT_spec (O : E × E → ℝ × E × E)
    (innerT : E → E → ℝ → QTree (E × E) (ℝ × E × E) (E × ℕ)) (inner : E → E → ℝ → E × ℕ)
    (hin : ∀ y x e, eval O (innerT y x e) = inner y x e ∧ calls O (innerT y x e) = (inner y x e).2)
    (L η D : ℝ) (i : ℕ) (prev : SlidingState E) :
    eval O (slidingStepGT innerT L η D i prev) =
      slidingStepG (atomOf O) (gradOf O) inner L η D i prev ∧
    calls O (slidingStepGT innerT L η D i prev) + prev.atoms + prev.grads =
      (slidingStepG (atomOf O) (gradOf O) inner L η D i prev).atoms +
      (slidingStepG (atomOf O) (gradOf O) inner L η D i prev).grads := by
  classical
  by_cases hh : prev.halted = true
  · simp [slidingStepGT, slidingStepG, hh]
  · by_cases hg : gradOf O prev.point = 0
    · simp only [slidingStepGT, slidingStepG, hh, Bool.false_eq_true, ite_false]
      rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
      rw [ite_eq_left hg, ite_eq_left hg, eval_done, calls_done]
      exact ⟨rfl, by show 0 + 1 + prev.atoms + prev.grads = prev.atoms + (prev.grads + 1); omega⟩
    · simp only [slidingStepGT, slidingStepG, hh, Bool.false_eq_true, ite_false]
      rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
      simp only [hg, ite_false]
      have hi := hin (prev.point-L⁻¹ • gradOf O prev.point)
        (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
        (outerTol D η i)
      rw [eval_bind, calls_bind, eval_atomT, calls_atomT, eval_bind, calls_bind, hi.1, hi.2,
        eval_done, calls_done]
      refine ⟨rfl, ?_⟩
      show 1 + (1 + ((inner (prev.point-L⁻¹ • gradOf O prev.point)
          (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
          (outerTol D η i)).2 + 0)) + prev.atoms + prev.grads =
        (prev.atoms + 1 + (inner (prev.point-L⁻¹ • gradOf O prev.point)
          (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
          (outerTol D η i)).2) + (prev.grads + 1)
      omega

noncomputable def slidingRunGT (innerT : E → E → ℝ → QTree (E × E) (ℝ × E × E) (E × ℕ))
    (start : E) (L η D : ℝ) : ℕ → QTree (E × E) (ℝ × E × E) (SlidingState E)
  | 0 => .done ⟨start, 3, 2, false⟩
  | i + 1 => (slidingRunGT innerT start L η D i).bind (slidingStepGT innerT L η D i)

lemma slidingRunGT_spec (O : E × E → ℝ × E × E)
    (innerT : E → E → ℝ → QTree (E × E) (ℝ × E × E) (E × ℕ)) (inner : E → E → ℝ → E × ℕ)
    (hin : ∀ y x e, eval O (innerT y x e) = inner y x e ∧ calls O (innerT y x e) = (inner y x e).2)
    (start : E) (L η D : ℝ) (i : ℕ) :
    eval O (slidingRunGT innerT start L η D i) =
      slidingRunG (atomOf O) (gradOf O) inner start L η D i ∧
    calls O (slidingRunGT innerT start L η D i) + 5 =
      (slidingRunG (atomOf O) (gradOf O) inner start L η D i).atoms +
      (slidingRunG (atomOf O) (gradOf O) inner start L η D i).grads := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := slidingStepGT_spec O innerT inner hin L η D i
      (slidingRunG (atomOf O) (gradOf O) inner start L η D i)
    refine ⟨?_, ?_⟩
    · rw [slidingRunGT, eval_bind, h1, hs.1]; rfl
    · rw [slidingRunGT, calls_bind, h1]
      have : slidingRunG (atomOf O) (gradOf O) inner start L η D (i + 1) =
          slidingStepG (atomOf O) (gradOf O) inner L η D i
            (slidingRunG (atomOf O) (gradOf O) inner start L η D i) := rfl
      rw [this, ← hs.2]; omega

noncomputable def ucSlidingSolveT (xin : E) (L μ α q D ε : ℝ) :
    QTree (E × E) (ℝ × E × E) (SlidingState E) := by
  classical
  exact (gradT xin).bind fun gin =>
    if gin = 0 then .done ⟨xin, 0, 1, true⟩ else
    (atomT (-gin)).bind fun a => (atomT gin).bind fun b =>
    (gradT ((1/2:ℝ) • a + (1/2:ℝ) • b)).bind fun gc =>
    if gc = 0 then .done ⟨(1/2:ℝ) • a + (1/2:ℝ) • b, 2, 2, true⟩ else
    (atomT (-gc)).bind fun s =>
    slidingRunGT (fun y xt e => innerSolveGT y ((1/2:ℝ) • a + (1/2:ℝ) • b) xt (α*‖b-a‖^q/4) D e
        (ucB q α))
      (segProj (((1/2:ℝ) • a + (1/2:ℝ) • b)-L⁻¹ • gc) ((1/2:ℝ) • a + (1/2:ℝ) • b) s)
      L (μ/L/2) D (outerLength (L*D^2/2) (1-μ/L/2) ε)

/-- The query tree computes `ucSlidingSolve` with exactly `atoms + grads` oracle calls. -/
theorem ucSlidingSolveT_spec (O : E × E → ℝ × E × E) (xin : E) (L μ α q D ε : ℝ) :
    eval O (ucSlidingSolveT xin L μ α q D ε) =
      ucSlidingSolve (atomOf O) (gradOf O) xin L μ α q D ε ∧
    calls O (ucSlidingSolveT xin L μ α q D ε) =
      (ucSlidingSolve (atomOf O) (gradOf O) xin L μ α q D ε).atoms +
      (ucSlidingSolve (atomOf O) (gradOf O) xin L μ α q D ε).grads := by
  classical
  simp only [ucSlidingSolveT, ucSlidingSolve]
  rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
  by_cases h0 : gradOf O xin = 0
  · simp [h0]
  · simp only [h0, ite_false]
    rw [eval_bind, calls_bind, eval_atomT, calls_atomT, eval_bind, calls_bind, eval_atomT,
      calls_atomT, eval_bind, calls_bind, eval_gradT, calls_gradT]
    set a := atomOf O (-gradOf O xin)
    set b := atomOf O (gradOf O xin)
    by_cases h1 : gradOf O ((1/2:ℝ) • a + (1/2:ℝ) • b) = 0
    · rw [ite_eq_left h1, ite_eq_left h1, eval_done, calls_done]
      exact ⟨rfl, rfl⟩
    · simp only [h1, ite_false]
      rw [eval_bind, calls_bind, eval_atomT, calls_atomT]
      have hr := slidingRunGT_spec O
        (fun y xt e => innerSolveGT y ((1/2:ℝ) • a + (1/2:ℝ) • b) xt (α*‖b-a‖^q/4) D e (ucB q α))
        (fun y xt e => innerSolveG (atomOf O) y ((1/2:ℝ) • a + (1/2:ℝ) • b) xt (α*‖b-a‖^q/4) D e
          (ucB q α))
        (fun y x e => innerSolveGT_spec O y ((1/2:ℝ) • a + (1/2:ℝ) • b) x (α*‖b-a‖^q/4) D e
          (ucB q α))
        (segProj (((1/2:ℝ) • a + (1/2:ℝ) • b)-L⁻¹ • gradOf O ((1/2:ℝ) • a + (1/2:ℝ) • b))
          ((1/2:ℝ) • a + (1/2:ℝ) • b) (atomOf O (-gradOf O ((1/2:ℝ) • a + (1/2:ℝ) • b))))
        L (μ/L/2) D (outerLength (L*D^2/2) (1-μ/L/2) ε)
      refine ⟨hr.1, ?_⟩
      rw [← hr.2]; ring

end UCSolverTree
end Lemmata.LinearOracleStronglyConvex.Proof
