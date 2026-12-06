module

public import Lemmata.MinimumSOSBasis.Hardness.Rows

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def litSum {M : Type*} [AddCommMonoid M] (A : ℕ → SAT.Literal → M) (ls : SAT.Clause) : M :=
  ∑ i : Fin ls.length, A i.val ls[i.val]

lemma litSum_map {m : ℕ} {M : Type*} [AddCommMonoid M] (A : ℕ → SAT.Literal → M)
    (ls : List (LiteralExpr m)) (env : Env m) :
    litSum A (ls.map (fun l => l.eval env)) = ∑ i : Fin ls.length, A i.val (ls[i.val].eval env) := by
  let e : Fin ls.length ≃ Fin (ls.map (fun l => l.eval env)).length :=
    (finCongr (List.length_map (f := fun l : LiteralExpr m => l.eval env) (as := ls))).symm
  calc
    _ = ∑ i : Fin ls.length, A (e i).val ((ls.map (fun l => l.eval env))[(e i).val]) :=
      (Equiv.sum_comp e _).symm
    _ = _ := by apply sum_congr rfl; intro i _; simp [e]

def innerSum {M : Type*} [AddCommMonoid M] (f : Row → M) (W : ℕ) (sign : Bool)
    (env : Env 4) (base : ℕ) (ls : SAT.Clause) : M :=
  litSum (fun k r => if env 1 ≠ base ∧ Compatible ⟨env 3,sign⟩ r then
    f (rawArc (env 2) (k+W*base)) else 0) ls

def innerCode (W : ℕ) (sign : Bool) (m : ℕ) (ρ : Fin 4 → NumExpr m)
    (base : NumExpr m) (ls : List (LiteralExpr m)) : ClauseProgram m :=
  forLits (fun k r =>
    (Test.and (.not (eqTest (ρ 1) base)) (compatibleTest ⟨ρ 3,sign⟩ r)).guard
      (arcCode (ρ 2) (.add (.const k) (.mul (.const W) base))) .skip) 0 ls

theorem innerCode_sum {M : Type*} [AddCommMonoid M] (f : Row → M) (W : ℕ) (sign : Bool)
    (input : Word) (m : ℕ) (ρ : Fin 4 → NumExpr m) (base : NumExpr m)
    (ls : List (LiteralExpr m)) (env : Env m) :
    rowSum f ((innerCode W sign m ρ base ls).emit input env) =
      innerSum f W sign (fun i => (ρ i).eval env) (base.eval env) (ls.map (fun l => l.eval env)) := by
  unfold innerCode innerSum
  rw [forLits_sum,litSum_map]
  apply sum_congr rfl
  intro k _
  simp only [emit_guard,Test.holds,holds_eqTest,holds_compatibleTest,LiteralExpr.eval]
  split_ifs <;> simp [NumExpr.eval,LiteralExpr.eval,ClauseProgram.skip,ClauseProgram.emit,rowSum]

def boundAt {m : ℕ} (bound : NumExpr 1) (len : NumExpr m) : NumExpr m := numSubst (fun _ => len) bound
@[simp] theorem eval_boundAt {m : ℕ} (bound : NumExpr 1) (len : NumExpr m) (env : Env m) :
    (boundAt bound len).eval env = bound.eval (fun _ => len.eval env) := by simp [boundAt]

def outerSum {M : Type*} [AddCommMonoid M] (f : Row → M) (p : ClauseProgram 1)
    (bound : NumExpr 1) (input : Word) (env : Env 1) (base : ℕ) (ls : SAT.Clause) : M :=
  litSum (fun j l => ∑ s : Slots p (bound.eval env) ⊕ Fin 1,
    innerSum f (width p) l.positive ![env 0,base,j+width p*base,l.var]
      (familyEquiv p s).val (slotFamily p (bound.eval env) input env s)) ls

def outerCode (p : ClauseProgram 1) (bound : NumExpr 1) (m : ℕ) (ρ : Fin 1 → NumExpr m)
    (base : NumExpr m) (ls : List (LiteralExpr m)) : ClauseProgram m :=
  forLits (fun j l =>
    visitFamily (innerCode (width p) l.positive) p
      ![ρ 0,base,.add (.const j) (.mul (.const (width p)) base),l.index]
      (fun _ => ρ 0) (boundAt bound (ρ 0))) 0 ls

theorem outerCode_sum {M : Type*} [AddCommMonoid M] (f : Row → M) (p : ClauseProgram 1)
    (bound : NumExpr 1) (input : Word) (m : ℕ) (ρ : Fin 1 → NumExpr m) (base : NumExpr m)
    (ls : List (LiteralExpr m)) (env : Env m) :
    rowSum f ((outerCode p bound m ρ base ls).emit input env) =
      outerSum f p bound input (fun i => (ρ i).eval env) (base.eval env) (ls.map (fun l => l.eval env)) := by
  unfold outerCode outerSum
  rw [forLits_sum,litSum_map]
  apply sum_congr rfl
  intro j _
  rw [visitFamily_sum _ f _ input (innerCode_sum f _ _ input)]
  have hρ : (fun i => (ρ i).eval env) = (fun _ : Fin 1 => (ρ 0).eval env) := by
    funext i; rw [Fin.eq_zero i]
  rw [hρ]
  conv_lhs => rw [eval_boundAt]
  apply sum_congr rfl
  intro s _
  congr 1
  funext i
  fin_cases i <;> simp [NumExpr.eval,LiteralExpr.eval]

def graphEdgesCode {m : ℕ} (p : ClauseProgram 1) (bound : NumExpr 1) (len : NumExpr m) : ClauseProgram m :=
  visitFamily (outerCode p bound) p (fun _ => len) (fun _ => len) (boundAt bound len)

theorem graphEdgesCode_sum {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Row → M)
    (p : ClauseProgram 1) (bound : NumExpr 1) (input : Word) (len : NumExpr m) (env : Env m) :
    rowSum f ((graphEdgesCode p bound len).emit input env) =
      ∑ s : Slots p (bound.eval (fun _ => len.eval env)) ⊕ Fin 1,
        outerSum f p bound input (fun _ => len.eval env) (familyEquiv p s).val
          (slotFamily p (bound.eval (fun _ => len.eval env)) input (fun _ => len.eval env) s) := by
  unfold graphEdgesCode
  rw [visitFamily_sum _ f _ input (outerCode_sum f p bound input)]
  conv_lhs => rw [eval_boundAt]

/-- A bounded padded list sum agrees with the sum over its enabled positions. -/
lemma sum_getElem? {M : Type*} [AddCommMonoid M] (W : ℕ) (ls : SAT.Clause)
    (hW : ls.length ≤ W) (A : ℕ → SAT.Literal → M) :
    (∑ i : Fin W, match ls[i.val]? with | none => 0 | some l => A i.val l) = litSum A ls := by
  induction W generalizing ls A with
  | zero =>
    have he : ls = [] := List.length_eq_zero_iff.mp (by omega)
    subst ls
    simp [litSum]
  | succ W ih =>
    cases ls with
    | nil => simp [litSum]
    | cons l ls =>
      simp only [List.length_cons] at hW
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,List.getElem?_cons_zero,Fin.val_succ,List.getElem?_cons_succ]
      rw [ih ls (by omega) (fun i l => A (i+1) l)]
      simp [litSum,Fin.sum_univ_succ]

lemma clauseEdges_sum {M : Type*} [AddCommMonoid M] (f : Row → M) (W a b : ℕ)
    (ls ms : SAT.Clause) (hls : ls.length ≤ W) (hms : ms.length ≤ W) (enabled : Prop) :
    (∑ i : Fin W, ∑ j : Fin W,
      if enabled ∧ ∃ l r, ls[i.val]? = some l ∧ ms[j.val]? = some r ∧ Compatible l r then
        f (rawArc (i.val+W*a) (j.val+W*b)) else 0) =
      litSum (fun i l => litSum (fun j r => if enabled ∧ Compatible l r then
        f (rawArc (i+W*a) (j+W*b)) else 0) ms) ls := by
  trans ∑ i : Fin W, match ls[i.val]? with
    | none => 0
    | some l => ∑ j : Fin W, match ms[j.val]? with
      | none => 0
      | some r => if enabled ∧ Compatible l r then f (rawArc (i.val+W*a) (j.val+W*b)) else 0
  · apply sum_congr rfl
    intro i _
    cases hl : ls[i.val]? with
    | none => simp
    | some l =>
      apply sum_congr rfl
      intro j _
      cases hr : ms[j.val]? <;> simp
  · let A := fun i l => ∑ j : Fin W, match ms[j.val]? with
        | none => 0 | some r => if enabled ∧ Compatible l r then f (rawArc (i+W*a) (j.val+W*b)) else 0
    trans litSum A ls
    · exact sum_getElem? W ls hls A
    · unfold litSum
      apply sum_congr rfl
      intro i _
      exact sum_getElem? W ms hms (fun j r => if enabled ∧ Compatible ls[i.val] r then
        f (rawArc (i.val+W*a) (j+W*b)) else 0)

lemma doubleSum_equiv {V W : Type*} [Fintype V] [Fintype W] {M : Type*} [AddCommMonoid M]
    (e : V ≃ W) (F : W → W → M) :
    (∑ i, ∑ j, F (e i) (e j)) = ∑ i, ∑ j, F i j := by
  trans ∑ i : V, ∑ j : W, F (e i) j
  · apply sum_congr rfl; intro i _; exact Equiv.sum_comp e (F (e i))
  · exact Equiv.sum_comp e (fun i => ∑ j, F i j)

@[simp] lemma familyEquiv_val_eq {n B : ℕ} (p : ClauseProgram n) (s t : Slots p B ⊕ Fin 1) :
    (familyEquiv p s).val = (familyEquiv p t).val ↔ s = t := by
  exact Fin.val_injective.eq_iff.trans (familyEquiv p).injective.eq_iff

theorem graphEdgesCode_correct {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Row → M)
    (p : ClauseProgram 1) (bound : NumExpr 1) (input : Word) (len : NumExpr m) (env : Env m) :
    rowSum f ((graphEdgesCode p bound len).emit input env) =
      ∑ i : Fin (vertexCount p (bound.eval (fun _ => len.eval env))),
        ∑ j : Fin (vertexCount p (bound.eval (fun _ => len.eval env))),
          if (emittedGraph p (bound.eval (fun _ => len.eval env)) input (fun _ => len.eval env)).Adj i j then
            f (rawArc i.val j.val) else 0 := by
  rw [graphEdgesCode_sum,← doubleSum_equiv (vertexEquiv p)]
  simp only [emittedGraph,SimpleGraph.comap_adj,Equiv.symm_apply_apply,vertexEquiv_val,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  unfold outerSum litSum
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let F := slotFamily p (bound.eval (fun _ => len.eval env)) input (fun _ => len.eval env)
  change (∑ i : Fin (F s).length,
    litSum (fun j r => if (familyEquiv p s).val ≠ (familyEquiv p t).val ∧ Compatible (F s)[i.val] r then
      f (rawArc (i.val+width p*(familyEquiv p s).val) (j+width p*(familyEquiv p t).val)) else 0) (F t)) = _
  simp only [ne_eq,familyEquiv_val_eq]
  symm
  have hh := clauseEdges_sum f (width p)
    (familyEquiv p s).val (familyEquiv p t).val (F s) (F t)
    (slotFamily_width p input _ s) (slotFamily_width p input _ t) (s ≠ t)
  unfold litSum at hh ⊢
  convert hh using 1 <;>
    apply sum_congr rfl <;> intro i _ <;>
    apply sum_congr rfl <;> intro j _
  all_goals simp only [familyGraph,F]
  all_goals split_ifs <;> rfl

end Lemmata.MinimumSOSBasis.Hardness
