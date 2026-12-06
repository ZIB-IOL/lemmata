module

public import Lemmata.MinimumSOSBasis.Hardness.GraphEmit

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def verticesExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) : NumExpr m :=
  .mul (.add (countExpr p (boundAt bound len)) (.const 1)) (.const (width p))
def boostersExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) : NumExpr m :=
  .add (.mul (verticesExpr p bound len) (verticesExpr p bound len)) (.const 1)
def variablesExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) : NumExpr m :=
  .add (verticesExpr p bound len) (boostersExpr p bound len)
def thresholdExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) : NumExpr m :=
  .add (variablesExpr p bound len)
    (.add (.mul (boostersExpr p bound len)
      (.sub (verticesExpr p bound len) (.add (countExpr p (boundAt bound len)) (.const 1))))
      (.mul (verticesExpr p bound len) (verticesExpr p bound len)))

@[simp] theorem eval_verticesExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) (env : Env m) :
    (verticesExpr p bound len).eval env = vertexCount p (bound.eval (fun _ => len.eval env)) := by
  simp [verticesExpr,NumExpr.eval,vertexCount]
@[simp] theorem eval_boostersExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) (env : Env m) :
    (boostersExpr p bound len).eval env = boosterCount p (bound.eval (fun _ => len.eval env)) := by
  simp [boostersExpr,NumExpr.eval,boosterCount]
@[simp] theorem eval_variablesExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) (env : Env m) :
    (variablesExpr p bound len).eval env = outputVariables p (bound.eval (fun _ => len.eval env)) := by
  simp [variablesExpr,NumExpr.eval,outputVariables]
@[simp] theorem eval_thresholdExpr {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) (env : Env m) :
    (thresholdExpr p bound len).eval env = outputThreshold p (bound.eval (fun _ => len.eval env)) := by
  simp [thresholdExpr,NumExpr.eval,outputThreshold,outputBudget]

@[simp] theorem extend_one {m : ℕ} (i : ℕ) (env : Env (m+1)) :
    extend i env (1 : Fin (m+2)) = env 0 := extend_succ i env 0

def joinCode {m : ℕ} (n M : NumExpr m) : ClauseProgram m :=
  .forDown n (.forDown (raiseNum M)
    (.seq (arcCode (.var 1) (.add (raiseNum (raiseNum n)) (.var 0)))
      (arcCode (.add (raiseNum (raiseNum n)) (.var 0)) (.var 1))))

def boosterEdgesCode {m : ℕ} (n M : NumExpr m) : ClauseProgram m :=
  .forDown M (.forDown (raiseNum M)
    ((Test.not (eqTest (.var 0) (.var 1))).guard
      (arcCode (.add (raiseNum (raiseNum n)) (.var 1))
        (.add (raiseNum (raiseNum n)) (.var 0))) .skip))

theorem joinCode_sum {m : ℕ} {A : Type*} [AddCommMonoid A] (f : Row → A)
    (n M : NumExpr m) (input : Word) (env : Env m) :
    rowSum f ((joinCode n M).emit input env) =
      ∑ i : Fin (n.eval env), ∑ b : Fin (M.eval env),
        (f (rawArc i.val (n.eval env+b.val)) + f (rawArc (n.eval env+b.val) i.val)) := by
  simp only [joinCode,ClauseProgram.emit_forDown,rowSum_loop]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [eval_raiseNum]
  apply sum_congr rfl
  intro b _
  simp [ClauseProgram.emit_seq,rowSum,NumExpr.eval]

theorem boosterEdgesCode_sum {m : ℕ} {A : Type*} [AddCommMonoid A] (f : Row → A)
    (n M : NumExpr m) (input : Word) (env : Env m) :
    rowSum f ((boosterEdgesCode n M).emit input env) =
      ∑ b : Fin (M.eval env), ∑ c : Fin (M.eval env),
        if b ≠ c then f (rawArc (n.eval env+b.val) (n.eval env+c.val)) else 0 := by
  simp only [boosterEdgesCode,ClauseProgram.emit_forDown,rowSum_loop]
  apply sum_congr rfl
  intro b _
  conv_lhs => rw [eval_raiseNum]
  apply sum_congr rfl
  intro c _
  simp only [emit_guard,Test.holds,holds_eqTest]
  by_cases h : b = c
  · subst c
    simp [NumExpr.eval,ClauseProgram.skip,ClauseProgram.emit,rowSum]
  · have hv : b.val ≠ c.val := fun he => h (Fin.ext he)
    simp [NumExpr.eval,hv.symm,h,rowSum]

lemma boost_graphSum {n M : ℕ} {A : Type*} [AddCommMonoid A] (f : Row → A) (G : SimpleGraph (Fin n)) :
    graphSum f Fin.val (boost (M:=M) G) =
      (∑ i : Fin (n+M), f (rawVertex i.val)) +
        ((∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then f (rawArc i.val j.val) else 0) +
          ((∑ i : Fin n, ∑ b : Fin M, (f (rawArc i.val (n+b.val)) + f (rawArc (n+b.val) i.val))) +
            (∑ b : Fin M, ∑ c : Fin M, if b ≠ c then f (rawArc (n+b.val) (n+c.val)) else 0))) := by
  unfold graphSum
  congr 1
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  simp only [boost_original,boost_join,ite_true,boost_clique,Fin.val_castAdd,Fin.val_natAdd]
  have hrev : ∀ (b : Fin M) (i : Fin n), (boost G).Adj (b.natAdd n) (i.castAdd M) :=
    fun b i => (boost_join G i b).symm
  simp only [hrev,ite_true,sum_add_distrib]
  rw [sum_comm (f := fun b : Fin M => fun i : Fin n => f (rawArc (n+b.val) i.val))]
  abel

def polynomialBody (p : ClauseProgram 1) (bound : NumExpr 1) : ClauseProgram 1 :=
  .seq (.forDown (variablesExpr p bound (.var 0)) (vertexCode (.var 0)))
    (.seq (graphEdgesCode p bound (.var 0))
      (.seq (joinCode (verticesExpr p bound (.var 0)) (boostersExpr p bound (.var 0)))
        (boosterEdgesCode (verticesExpr p bound (.var 0)) (boostersExpr p bound (.var 0)))))

theorem polynomialBody_correct {A : Type*} [AddCommMonoid A] (f : Row → A)
    (p : ClauseProgram 1) (bound : NumExpr 1) (input : Word) (len : ℕ) :
    rowSum f ((polynomialBody p bound).emit input (fun _ => len)) =
      graphSum f Fin.val (boost (M:=boosterCount p (bound.eval (fun _ => len)))
        (emittedGraph p (bound.eval (fun _ => len)) input (fun _ => len))) := by
  simp only [polynomialBody,ClauseProgram.emit_seq,rowSum_append]
  rw [graphEdgesCode_correct,joinCode_sum,boosterEdgesCode_sum,boost_graphSum]
  simp only [ClauseProgram.emit_forDown,rowSum_loop]
  rw [eval_variablesExpr,eval_verticesExpr,eval_boostersExpr]
  dsimp +instances only [NumExpr.eval,outputVariables]
  simp [rowSum,NumExpr.eval]

def polynomialProgram (p : ClauseProgram 1) (bound : NumExpr 1) : ClauseProgram 1 :=
  .seq (.clause [⟨variablesExpr p bound (.var 0),true⟩,⟨thresholdExpr p bound (.var 0),true⟩])
    (polynomialBody p bound)

@[simp] theorem polynomialProgram_emit (p : ClauseProgram 1) (bound : NumExpr 1) (input : Word) (len : ℕ) :
    (polynomialProgram p bound).emit input (fun _ => len) =
      header (outputVariables p (bound.eval (fun _ => len))) (outputThreshold p (bound.eval (fun _ => len))) ::
        (polynomialBody p bound).emit input (fun _ => len) := by
  simp [polynomialProgram,ClauseProgram.emit,LiteralExpr.eval,NumExpr.eval,header]

end Lemmata.MinimumSOSBasis.Hardness
