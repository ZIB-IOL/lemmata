module

public import Lemmata.MinimumSOSBasis.Hardness.Slots

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness

open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def numSubst {n m : ℕ} (σ : Fin n → NumExpr m) : NumExpr n → NumExpr m
  | .var i => σ i
  | .const c => .const c
  | .add a b => .add (numSubst σ a) (numSubst σ b)
  | .mul a b => .mul (numSubst σ a) (numSubst σ b)
  | .sub a b => .sub (numSubst σ a) (numSubst σ b)
  | .pred a => .pred (numSubst σ a)

@[simp] theorem eval_numSubst {n m : ℕ} (σ : Fin n → NumExpr m) (e : NumExpr n) (env : Env m) :
    (numSubst σ e).eval env = e.eval (fun i => (σ i).eval env) := by
  induction e <;> simp [numSubst, NumExpr.eval, *]

def raiseNum {n : ℕ} (e : NumExpr n) : NumExpr (n+1) := numSubst (fun i => .var i.succ) e

@[simp] theorem eval_raiseNum {n : ℕ} (e : NumExpr n) (i : ℕ) (env : Env n) :
    (raiseNum e).eval (extend i env) = e.eval env := by simp [raiseNum, NumExpr.eval]

def literalSubst {n m : ℕ} (σ : Fin n → NumExpr m) (l : LiteralExpr n) : LiteralExpr m :=
  ⟨numSubst σ l.index,l.positive⟩

inductive Test (n : ℕ) where
  | yes
  | le (a b : NumExpr n)
  | input (i : NumExpr n) (b : Option Bool)
  | and (a b : Test n)
  | not (a : Test n)

def Test.holds {n : ℕ} : Test n → Word → Env n → Prop
  | .yes, _, _ => True
  | .le a b, _, env => a.eval env ≤ b.eval env
  | .input i b, w, env => w[i.eval env]? = b
  | .and a b, w, env => a.holds w env ∧ b.holds w env
  | .not a, w, env => ¬ a.holds w env

def Test.subst {n m : ℕ} (σ : Fin n → NumExpr m) : Test n → Test m
  | .yes => .yes
  | .le a b => .le (numSubst σ a) (numSubst σ b)
  | .input i b => .input (numSubst σ i) b
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .not a => .not (a.subst σ)

def Test.raise {n : ℕ} (t : Test n) : Test (n+1) := t.subst (fun i => .var i.succ)

@[simp] theorem holds_subst {n m : ℕ} (σ : Fin n → NumExpr m) (t : Test n)
    (input : Word) (env : Env m) :
    (t.subst σ).holds input env = t.holds input (fun i => (σ i).eval env) := by
  induction t <;> simp [Test.subst, Test.holds, *]

@[simp] theorem holds_raise {n : ℕ} (t : Test n) (input : Word) (env : Env n) (i : ℕ) :
    t.raise.holds input (extend i env) = t.holds input env := by
  simp [Test.raise, NumExpr.eval]

/-- Compile tests entirely into the already verified first-order emitter syntax. -/
def Test.guard {n : ℕ} (t : Test n) (yes no : ClauseProgram n) : ClauseProgram n :=
  match t with
  | .yes => yes
  | .le a b => .ifLe a b yes no
  | .input i none => .ifInput i yes no no
  | .input i (some false) => .ifInput i no yes no
  | .input i (some true) => .ifInput i no no yes
  | .and a b => a.guard (b.guard yes no) no
  | .not a => a.guard no yes

@[simp] theorem emit_guard {n : ℕ} (t : Test n) (yes no : ClauseProgram n)
    (input : Word) (env : Env n) :
    (t.guard yes no).emit input env =
      if t.holds input env then yes.emit input env else no.emit input env := by
  induction t generalizing yes no with
  | yes => simp [Test.guard,Test.holds]
  | le a b => simp [Test.guard,Test.holds,ClauseProgram.emit]
  | input i b =>
    cases b with
    | none =>
      cases h : input[i.eval env]? with
      | none => simp [Test.guard,Test.holds,ClauseProgram.emit,h]
      | some b => cases b <;> simp [Test.guard,Test.holds,ClauseProgram.emit,h]
    | some b =>
      cases b <;> cases h : input[i.eval env]? with
      | none => simp [Test.guard,Test.holds,ClauseProgram.emit,h]
      | some b => cases b <;> simp [Test.guard,Test.holds,ClauseProgram.emit,h]
  | and a b iha ihb =>
    by_cases ha : a.holds input env <;> simp [Test.guard,Test.holds,iha,ihb,ha]
  | not a ih =>
    by_cases ha : a.holds input env <;> simp [Test.guard,Test.holds,ih,ha]

def countExpr {n m : ℕ} (p : ClauseProgram n) (B : NumExpr m) : NumExpr m :=
  match p with
  | .clause _ => .const 1
  | .seq p q => .add (countExpr p B) (countExpr q B)
  | .forDown _ p => .mul B (countExpr p B)
  | .ifLe _ _ p q => .add (countExpr p B) (countExpr q B)
  | .ifInput _ p q r => .add (countExpr p B) (.add (countExpr q B) (countExpr r B))

@[simp] theorem eval_countExpr {n m : ℕ} (p : ClauseProgram n) (B : NumExpr m) (env : Env m) :
    (countExpr p B).eval env = slotCount p (B.eval env) := by
  induction p <;> simp [countExpr,slotCount,NumExpr.eval, *]

def shiftedLiterals {n m : ℕ} (σ : Fin n → NumExpr m) (ls : List (LiteralExpr n)) :
    List (LiteralExpr m) :=
  ls.map (fun l => ⟨.add (numSubst σ l.index) (.const 1),l.positive⟩)

def dummyLiterals (n : ℕ) : List (LiteralExpr n) := [⟨.const 0,true⟩]

/-- Enumerate the padded slots. The continuation receives ordinary numeric
expressions and literals; it can be instantiated with a sparse-term emitter. -/
def visit {d : ℕ}
    (K : ∀ m, (Fin d → NumExpr m) → NumExpr m → List (LiteralExpr m) → ClauseProgram m)
    {n m : ℕ} (p : ClauseProgram n) (ρ : Fin d → NumExpr m) (σ : Fin n → NumExpr m)
    (B base : NumExpr m) (active : Test m) : ClauseProgram m :=
  match p with
  | .clause ls => active.guard (K m ρ base (shiftedLiterals σ ls)) (K m ρ base (dummyLiterals m))
  | .seq p q => .seq (visit K p ρ σ B base active)
      (visit K q ρ σ B (.add base (countExpr p B)) active)
  | .forDown e p => .forDown B
      (visit K p (fun i => raiseNum (ρ i))
        (Fin.cases (.var 0) (fun i => raiseNum (σ i)))
        (raiseNum B) (.add (raiseNum base) (.mul (countExpr p (raiseNum B)) (.var 0)))
        (.and active.raise (.le (.add (.var 0) (.const 1)) (raiseNum (numSubst σ e)))))
  | .ifLe l r p q => .seq
      (visit K p ρ σ B base (.and active (.le (numSubst σ l) (numSubst σ r))))
      (visit K q ρ σ B (.add base (countExpr p B))
        (.and active (.not (.le (numSubst σ l) (numSubst σ r)))))
  | .ifInput i p q r => .seq
      (visit K p ρ σ B base (.and active (.input (numSubst σ i) none)))
      (.seq (visit K q ρ σ B (.add base (countExpr p B))
        (.and active (.input (numSubst σ i) (some false))))
      (visit K r ρ σ B (.add base (.add (countExpr p B) (countExpr q B)))
        (.and active (.input (numSubst σ i) (some true)))))

def rowSum {M : Type*} [AddCommMonoid M] (f : Row → M) (rs : List Row) : M := (rs.map f).sum

@[simp] theorem rowSum_append {M : Type*} [AddCommMonoid M] (f : Row → M) (a b : List Row) :
    rowSum f (a ++ b) = rowSum f a + rowSum f b := by simp [rowSum]

theorem rowSum_loop {M : Type*} [AddCommMonoid M] (f : Row → M) (B : ℕ) (g : ℕ → List Row) :
    rowSum f ((List.range B).reverse.flatMap g) = ∑ i : Fin B, rowSum f (g i.val) := by
  induction B with
  | zero => simp [rowSum]
  | succ B ih =>
    rw [range_reverse_succ_flatMap, rowSum_append, ih, Fin.sum_univ_castSucc]
    simp [add_comm]

@[simp] theorem eval_shiftedLiterals {n m : ℕ} (σ : Fin n → NumExpr m)
    (ls : List (LiteralExpr n)) (env : Env m) :
    (shiftedLiterals σ ls).map (fun l => l.eval env) =
      (ls.map (fun l => l.eval (fun i => (σ i).eval env))).map shiftLiteral := by
  simp only [shiftedLiterals,List.map_map]
  apply List.map_congr_left
  intro l _
  simp [LiteralExpr.eval,shiftLiteral,NumExpr.eval]

@[simp] theorem eval_dummyLiterals {n : ℕ} (env : Env n) :
    (dummyLiterals n).map (fun l => l.eval env) = [⟨0,true⟩] := rfl

theorem eval_extend_subst {n m : ℕ} (σ : Fin n → NumExpr m) (i : ℕ) (env : Env m) :
    (fun k : Fin (n+1) => (Fin.cases (motive := fun _ : Fin (n+1) => NumExpr (m+1)) (NumExpr.var (0 : Fin (m+1))) (fun j => raiseNum (σ j)) k).eval (extend i env)) =
      extend i (fun j => (σ j).eval env) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [NumExpr.eval]

/-- Exact output sum of the slot visitor, for every additive interpretation of
the emitted rows. This is used for both polynomial equality and syntax checks. -/
theorem visit_sum {d : ℕ} {M : Type*} [AddCommMonoid M]
    (K : ∀ m, (Fin d → NumExpr m) → NumExpr m → List (LiteralExpr m) → ClauseProgram m)
    (f : Row → M) (A : Env d → ℕ → SAT.Clause → M) (input : Word)
    (hK : ∀ m ρ base ls env,
      rowSum f ((K m ρ base ls).emit input env) =
        A (fun i => (ρ i).eval env) (base.eval env) (ls.map (fun l => l.eval env)))
    {n : ℕ} (p : ClauseProgram n) :
    ∀ {m : ℕ} (ρ : Fin d → NumExpr m) (σ : Fin n → NumExpr m)
      (B base : NumExpr m) (active : Test m) (env : Env m),
    rowSum f ((visit K p ρ σ B base active).emit input env) =
      ∑ s : Slots p (B.eval env),
        A (fun i => (ρ i).eval env) (base.eval env + (slotEquiv p (B.eval env) s).val)
          (if active.holds input env then
            paddedClause (slotValue p (B.eval env) input (fun i => (σ i).eval env) s)
           else [⟨0,true⟩]) := by
  induction p with
  | clause ls =>
      intro m ρ σ B base active env
      by_cases h : active.holds input env
      · simp [visit,emit_guard,h,hK,Slots,slotEquiv,slotValue,paddedClause]
      · simp [visit,emit_guard,h,hK,Slots,slotEquiv]
  | seq p q ihp ihq =>
      intro m ρ σ B base active env
      simp only [visit,ClauseProgram.emit_seq,rowSum_append]
      rw [ihp,ihq]
      simp [Slots,Fintype.sum_sum_type,paddedClause,slotValue,NumExpr.eval,add_assoc]; simp! [add_assoc]
  | forDown e p ih =>
      intro m ρ σ B base active env
      simp only [visit,ClauseProgram.emit_forDown,rowSum_loop]
      simp_rw [ih]
      simp_rw [eval_raiseNum]
      simp only [Slots,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [eval_raiseNum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : active.holds input env <;>
        by_cases hi : i.val < e.eval (fun j => (σ j).eval env) <;>
        simp! [eval_raiseNum,eval_extend_subst,NumExpr.eval,Test.holds,slotValue,ha,hi,Nat.succ_le_iff,
          paddedClause,add_assoc,add_comm,add_left_comm]

  | ifLe l r p q ihp ihq =>
      intro m ρ σ B base active env
      simp only [visit,ClauseProgram.emit_seq,rowSum_append]
      rw [ihp,ihq]
      by_cases h : l.eval (fun i => (σ i).eval env) ≤ r.eval (fun i => (σ i).eval env) <;>
        simp [Slots,Fintype.sum_sum_type,paddedClause,slotValue,Test.holds,NumExpr.eval,h,add_assoc] <;> simp! [add_assoc]
  | ifInput i p q r ihp ihq ihr =>
      intro m ρ σ B base active env
      simp only [visit,ClauseProgram.emit_seq,rowSum_append]
      rw [ihp,ihq,ihr]
      cases h : input[i.eval (fun j => (σ j).eval env)]? with
      | none => simp [Slots,Fintype.sum_sum_type,paddedClause,slotValue,Test.holds,NumExpr.eval,h,add_assoc]; simp! [add_assoc]
      | some b => cases b <;>
        simp [Slots,Fintype.sum_sum_type,paddedClause,slotValue,Test.holds,NumExpr.eval,h,add_assoc] <;> simp! [add_assoc]

def familyEquiv {n B : ℕ} (p : ClauseProgram n) :
    Slots p B ⊕ Fin 1 ≃ Fin (slotCount p B + 1) :=
  (Equiv.sumCongr (slotEquiv p B) (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem familyEquiv_left {n B : ℕ} (p : ClauseProgram n) (s : Slots p B) :
    (familyEquiv p (.inl s)).val = (slotEquiv p B s).val := rfl
@[simp] theorem familyEquiv_right {n B : ℕ} (p : ClauseProgram n) (s : Fin 1) :
    (familyEquiv (B:=B) p (.inr s)).val = slotCount p B := by
  have hs : s.val = 0 := by omega
  change slotCount p B + s.val = slotCount p B
  omega

def visitFamily {d n m : ℕ}
    (K : ∀ m, (Fin d → NumExpr m) → NumExpr m → List (LiteralExpr m) → ClauseProgram m)
    (p : ClauseProgram n) (ρ : Fin d → NumExpr m) (σ : Fin n → NumExpr m) (B : NumExpr m) :
    ClauseProgram m :=
  .seq (visit K p ρ σ B (.const 0) .yes) (K m ρ (countExpr p B) (dummyLiterals m))

theorem visitFamily_sum {d n m : ℕ} {M : Type*} [AddCommMonoid M]
    (K : ∀ m, (Fin d → NumExpr m) → NumExpr m → List (LiteralExpr m) → ClauseProgram m)
    (f : Row → M) (A : Env d → ℕ → SAT.Clause → M) (input : Word)
    (hK : ∀ m ρ base ls env,
      rowSum f ((K m ρ base ls).emit input env) =
        A (fun i => (ρ i).eval env) (base.eval env) (ls.map (fun l => l.eval env)))
    (p : ClauseProgram n) (ρ : Fin d → NumExpr m) (σ : Fin n → NumExpr m) (B : NumExpr m) (env : Env m) :
    rowSum f ((visitFamily K p ρ σ B).emit input env) =
      ∑ s : Slots p (B.eval env) ⊕ Fin 1,
        A (fun i => (ρ i).eval env) (familyEquiv p s).val
          (slotFamily p (B.eval env) input (fun i => (σ i).eval env) s) := by
  simp only [visitFamily,ClauseProgram.emit_seq,rowSum_append]
  rw [visit_sum K f A input hK, hK]
  simp [Test.holds,NumExpr.eval,Fintype.sum_sum_type,slotFamily]

def emitMany {n : ℕ} (ps : List (ClauseProgram n)) : ClauseProgram n :=
  ps.foldr ClauseProgram.seq ClauseProgram.skip

@[simp] theorem rowSum_emitMany {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Row → M) (ps : List (ClauseProgram n)) (input : Word) (env : Env n) :
    rowSum f ((emitMany ps).emit input env) =
      (ps.map (fun p => rowSum f (p.emit input env))).sum := by
  induction ps with
  | nil => simp [emitMany,ClauseProgram.skip,ClauseProgram.emit,rowSum,NumExpr.eval]
  | cons p ps ih => simpa [emitMany,ClauseProgram.emit,rowSum] using congrArg (rowSum f (p.emit input env) + ·) ih

end Lemmata.MinimumSOSBasis.Hardness
