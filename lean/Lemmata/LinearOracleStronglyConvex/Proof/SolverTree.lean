module

public import Lemmata.LinearOracleStronglyConvex.Proof.QueryTree
public import Lemmata.LinearOracleStronglyConvex.Proof.SlidingDefs
public import Mathlib.Tactic

@[expose] public section

/-! The exact-real solver of `thm:upper` (`slidingSolve`, with `stageRun`, `levels`, `innerSolve`)
written as adaptive query trees over the paired oracle `(x, p) ↦ (f(x), ∇f(x), LMO(p))`: a
gradient query is `(x, 0)`, an atom query in support convention is `(0, -p)`. Each tree computes
the original function, and the number of queries on the path of the oracle equals the original
counters (`slidingSolveT_spec`: exactly `atoms + grads`). -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open QTree

section SolverTree
variable {E : Type} [NormedAddCommGroup E]

/-- One oracle call used for a gradient: query `(x, 0)`, keep `∇f(x)`. -/
def gradT (x : E) : QTree (E × E) (ℝ × E × E) E := .ask (x, 0) fun a => .done a.2.1
/-- One oracle call used for an atom in support convention: query `(0, -p)`, keep `LMO(-p)`. -/
def atomT (p : E) : QTree (E × E) (ℝ × E × E) E := .ask (0, -p) fun a => .done a.2.2

/-- The gradient and the support-convention atom read off a paired oracle. -/
def gradOf (O : E × E → ℝ × E × E) (x : E) : E := (O (x, 0)).2.1
def atomOf (O : E × E → ℝ × E × E) (p : E) : E := (O (0, -p)).2.2

@[simp] lemma eval_gradT (O : E × E → ℝ × E × E) (x : E) : eval O (gradT x) = gradOf O x := rfl
@[simp] lemma eval_atomT (O : E × E → ℝ × E × E) (p : E) : eval O (atomT p) = atomOf O p := rfl
@[simp] lemma calls_gradT (O : E × E → ℝ × E × E) (x : E) : calls O (gradT x) = 1 := rfl
@[simp] lemma calls_atomT (O : E × E → ℝ × E × E) (p : E) : calls O (atomT p) = 1 := rfl

variable [InnerProductSpace ℝ E]

noncomputable def stageRunT (y c u p₀ : E) (h B : ℝ) : ℕ → QTree (E × E) (ℝ × E × E) (StageState E)
  | 0 => .done ⟨p₀, p₀, c, 0⟩
  | i + 1 => (stageRunT y c u p₀ h B i).bind fun prev =>
    (atomT ((mass B i / (mass B i + ((i:ℝ)+1)/(2*B))) • prev.w
        + ((((i:ℝ)+1)/(2*B)) / (mass B i + ((i:ℝ)+1)/(2*B))) • prev.z)).bind fun s =>
    .done
      (let A := mass B i
       let a := ((i:ℝ)+1)/(2*B)
       let p := (A/(A+a)) • prev.w + (a/(A+a)) • prev.z
       let avg := (A/(A+a)) • prev.avg + (a/(A+a)) • s
       ⟨halfProj u h (p-B⁻¹ • (p+s-y)),
        halfProj u h ((1+(A+a))⁻¹ • (p₀+(A+a) • (y-avg))), avg, prev.calls+1⟩)

lemma stageRunT_spec (O : E × E → ℝ × E × E) (y c u p₀ : E) (h B : ℝ) (i : ℕ) :
    eval O (stageRunT y c u p₀ h B i) = stageRun (atomOf O) y c u p₀ h B i ∧
    calls O (stageRunT y c u p₀ h B i) = (stageRun (atomOf O) y c u p₀ h B i).calls := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [stageRunT, eval_bind, h1, eval_bind, eval_atomT, eval_done]
      rfl
    · rw [stageRunT, calls_bind, h2, h1, calls_bind, eval_atomT, calls_atomT, calls_done]
      rfl

noncomputable def levelsT (y c x u : E) (R D : ℝ) : ℕ → QTree (E × E) (ℝ × E × E) (StageState E × ℕ)
  | 0 =>
    (stageRunT y c u (halfProj u D (y-x)) D (1+R/D) (stageLength (1+R/D))).bind fun s =>
      .done (s, s.calls)
  | j + 1 => (levelsT y c x u R D j).bind fun prev =>
    (stageRunT y c u prev.1.w (height D (j+1)) (1+R/height D (j+1))
        (stageLength (1+R/height D (j+1)))).bind fun s => .done (s, prev.2 + s.calls)

lemma levelsT_spec (O : E × E → ℝ × E × E) (y c x u : E) (R D : ℝ) (j : ℕ) :
    eval O (levelsT y c x u R D j) = levels (atomOf O) y c x u R D j ∧
    calls O (levelsT y c x u R D j) = (levels (atomOf O) y c x u R D j).2 := by
  induction j with
  | zero =>
    have hs := stageRunT_spec O y c u (halfProj u D (y-x)) D (1+R/D) (stageLength (1+R/D))
    refine ⟨?_, ?_⟩
    · rw [levelsT, eval_bind, hs.1, eval_done]; rfl
    · rw [levelsT, calls_bind, hs.2, hs.1, calls_done, add_zero]; rfl
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := stageRunT_spec O y c u (levels (atomOf O) y c x u R D j).1.w (height D (j+1))
      (1+R/height D (j+1)) (stageLength (1+R/height D (j+1)))
    refine ⟨?_, ?_⟩
    · rw [levelsT, eval_bind, h1, eval_bind, hs.1, eval_done]; rfl
    · rw [levelsT, calls_bind, h2, h1, calls_bind, hs.2, hs.1, calls_done, add_zero]; rfl

noncomputable def innerSolveT (y c x : E) (r D α e : ℝ) : QTree (E × E) (ℝ × E × E) (E × ℕ) := by
  classical
  exact if y = c then .done (c, 0) else
    (levelsT y c x (‖y-c‖⁻¹ • (y-c)) α⁻¹ D (lastLevel D (e/((D/r)*((D/r)+2))))).bind fun s =>
      .done (segProj y c s.1.avg, s.2)

lemma innerSolveT_spec (O : E × E → ℝ × E × E) (y c x : E) (r D α e : ℝ) :
    eval O (innerSolveT y c x r D α e) = innerSolve (atomOf O) y c x r D α e ∧
    calls O (innerSolveT y c x r D α e) = (innerSolve (atomOf O) y c x r D α e).2 := by
  classical
  by_cases hyc : y = c
  · simp [innerSolveT, innerSolve, hyc]
  · have hl := levelsT_spec O y c x (‖y-c‖⁻¹ • (y-c)) α⁻¹ D (lastLevel D (e/((D/r)*((D/r)+2))))
    simp only [innerSolveT, innerSolve, hyc, ite_false]
    refine ⟨?_, ?_⟩
    · rw [eval_bind, hl.1, eval_done]
    · rw [calls_bind, hl.2, hl.1, calls_done, add_zero]

noncomputable def slidingStepT (c : E) (r L η α D : ℝ) (i : ℕ) (prev : SlidingState E) :
    QTree (E × E) (ℝ × E × E) (SlidingState E) := by
  classical
  exact if prev.halted then .done prev else
    (gradT prev.point).bind fun grad =>
    if grad = 0 then .done ⟨prev.point, prev.atoms, prev.grads+1, true⟩ else
    (atomT (-grad)).bind fun s =>
    (innerSolveT (prev.point-L⁻¹ • grad) c (segProj (prev.point-L⁻¹ • grad) prev.point s) r D α
        (outerTol D η i)).bind fun out =>
    .done ⟨segProj (prev.point-L⁻¹ • grad) (segProj (prev.point-L⁻¹ • grad) prev.point s) out.1,
      prev.atoms+1+out.2, prev.grads+1, false⟩

lemma slidingStepT_spec (O : E × E → ℝ × E × E) (c : E) (r L η α D : ℝ) (i : ℕ)
    (prev : SlidingState E) :
    eval O (slidingStepT c r L η α D i prev) = slidingStep (atomOf O) (gradOf O) c r L η α D i prev ∧
    calls O (slidingStepT c r L η α D i prev) + prev.atoms + prev.grads =
      (slidingStep (atomOf O) (gradOf O) c r L η α D i prev).atoms +
      (slidingStep (atomOf O) (gradOf O) c r L η α D i prev).grads := by
  classical
  by_cases hh : prev.halted = true
  · simp [slidingStepT, slidingStep, hh]
  · by_cases hg : gradOf O prev.point = 0
    · simp only [slidingStepT, slidingStep, hh, Bool.false_eq_true, ite_false]
      rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
      rw [ite_eq_left hg, ite_eq_left hg, eval_done, calls_done]
      exact ⟨rfl, by show 0 + 1 + prev.atoms + prev.grads = prev.atoms + (prev.grads + 1); omega⟩
    · simp only [slidingStepT, slidingStep, hh, Bool.false_eq_true, ite_false]
      rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
      simp only [hg, ite_false]
      have hi := innerSolveT_spec O (prev.point-L⁻¹ • gradOf O prev.point) c
        (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
        r D α (outerTol D η i)
      rw [eval_bind, calls_bind, eval_atomT, calls_atomT, eval_bind, calls_bind, hi.1, hi.2,
        eval_done, calls_done]
      refine ⟨rfl, ?_⟩
      show 1 + (1 + ((innerSolve (atomOf O) (prev.point-L⁻¹ • gradOf O prev.point) c
          (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
          r D α (outerTol D η i)).2 + 0)) + prev.atoms + prev.grads =
        (prev.atoms + 1 + (innerSolve (atomOf O) (prev.point-L⁻¹ • gradOf O prev.point) c
          (segProj (prev.point-L⁻¹ • gradOf O prev.point) prev.point (atomOf O (-gradOf O prev.point)))
          r D α (outerTol D η i)).2) + (prev.grads + 1)
      omega

noncomputable def slidingRunT (c start : E) (r L η α D : ℝ) :
    ℕ → QTree (E × E) (ℝ × E × E) (SlidingState E)
  | 0 => .done ⟨start, 3, 2, false⟩
  | i + 1 => (slidingRunT c start r L η α D i).bind (slidingStepT c r L η α D i)

lemma slidingRunT_spec (O : E × E → ℝ × E × E) (c start : E) (r L η α D : ℝ) (i : ℕ) :
    eval O (slidingRunT c start r L η α D i) = slidingRun (atomOf O) (gradOf O) c start r L η α D i ∧
    calls O (slidingRunT c start r L η α D i) + 5 =
      (slidingRun (atomOf O) (gradOf O) c start r L η α D i).atoms +
      (slidingRun (atomOf O) (gradOf O) c start r L η α D i).grads := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := slidingStepT_spec O c r L η α D i (slidingRun (atomOf O) (gradOf O) c start r L η α D i)
    refine ⟨?_, ?_⟩
    · rw [slidingRunT, eval_bind, h1, hs.1]; rfl
    · rw [slidingRunT, calls_bind, h1]
      have : slidingRun (atomOf O) (gradOf O) c start r L η α D (i + 1) =
          slidingStep (atomOf O) (gradOf O) c r L η α D i
            (slidingRun (atomOf O) (gradOf O) c start r L η α D i) := rfl
      rw [this, ← hs.2]; omega

noncomputable def slidingSolveT (xin : E) (L μ α D ε : ℝ) :
    QTree (E × E) (ℝ × E × E) (SlidingState E) := by
  classical
  exact (gradT xin).bind fun gin =>
    if gin = 0 then .done ⟨xin, 0, 1, true⟩ else
    (atomT (-gin)).bind fun a => (atomT gin).bind fun b =>
    (gradT ((1/2:ℝ) • a + (1/2:ℝ) • b)).bind fun gc =>
    if gc = 0 then .done ⟨(1/2:ℝ) • a + (1/2:ℝ) • b, 2, 2, true⟩ else
    (atomT (-gc)).bind fun s =>
    slidingRunT ((1/2:ℝ) • a + (1/2:ℝ) • b)
      (segProj (((1/2:ℝ) • a + (1/2:ℝ) • b)-L⁻¹ • gc) ((1/2:ℝ) • a + (1/2:ℝ) • b) s)
      (α*‖b-a‖^2/8) L (μ/L/2) α D (outerLength (L*D^2/2) (1-μ/L/2) ε)

/-- The query tree computes `slidingSolve` with exactly `atoms + grads` oracle calls. -/
theorem slidingSolveT_spec (O : E × E → ℝ × E × E) (xin : E) (L μ α D ε : ℝ) :
    eval O (slidingSolveT xin L μ α D ε) = slidingSolve (atomOf O) (gradOf O) xin L μ α D ε ∧
    calls O (slidingSolveT xin L μ α D ε) =
      (slidingSolve (atomOf O) (gradOf O) xin L μ α D ε).atoms +
      (slidingSolve (atomOf O) (gradOf O) xin L μ α D ε).grads := by
  classical
  simp only [slidingSolveT, slidingSolve]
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
      have hr := slidingRunT_spec O ((1/2:ℝ) • a + (1/2:ℝ) • b)
        (segProj (((1/2:ℝ) • a + (1/2:ℝ) • b)-L⁻¹ • gradOf O ((1/2:ℝ) • a + (1/2:ℝ) • b))
          ((1/2:ℝ) • a + (1/2:ℝ) • b) (atomOf O (-gradOf O ((1/2:ℝ) • a + (1/2:ℝ) • b))))
        (α*‖b-a‖^2/8) L (μ/L/2) α D (outerLength (L*D^2/2) (1-μ/L/2) ε)
      refine ⟨hr.1, ?_⟩
      rw [← hr.2]; ring

end SolverTree
end Lemmata.LinearOracleStronglyConvex.Proof
