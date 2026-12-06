module

/-
Adapted from RBarish-UTokyo/NPCompleteness-Lean4, commit
3e603e795b44fedcf7d6dd65b7d1e30547ead925, under Apache-2.0.
Only the module/namespace prefix and import visibility are adapted.
See ../UPSTREAM.md for source and license details.
-/

public import Lemmata.MinimumSOSBasis.Dependency.Complexity.MachineEmitter
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.EmitterTableauTools
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.CookLevin

/-!
First-order emission of the final accepting-control constraint.
-/

@[expose] public section

namespace Lemmata.MinimumSOSBasis.Dependency.Complexity.FinalEmitter

open StackTableauEmitter

def program {n : Nat} (M : Machine) (width steps : NumExpr n) : ClauseProgram n :=
  (ConstraintEmitter.Tree.value (FiniteRows.decisionValue M true)).program
    (MachineEmitter.rowIndex width steps (.const 0))

theorem program_correct {n : Nat} (M : Machine) (width steps : NumExpr n)
    (input : Word) (env : Env n) :
    (program M width steps).emit input env =
      (Tableau.mapInstance (Tableau.cell (Fin.last (steps.eval env)))
        (CookLevin.accepting M (width.eval env))).map CSPSAT.forbiddenClause := by
  rw [program, ConstraintEmitter.Tree.emit_program, CookLevin.accepting, mapInstance_pin]
  simp only [ConstraintEmitter.Tree.eval, MachineEmitter.eval_rowIndex, NumExpr.eval]
  exact RawConstraint.encode_ofTree_val
    (LocalConstraint.Tree.value (FiniteRows.decisionValue M true))
    (Tableau.cell (Fin.last (steps.eval env)) (FiniteRows.stateSlot (width.eval env)))

end Lemmata.MinimumSOSBasis.Dependency.Complexity.FinalEmitter
