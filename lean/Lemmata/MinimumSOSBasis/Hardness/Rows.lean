module

public import Lemmata.MinimumSOSBasis.Hardness.MathReduction

@[expose] public section
noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def rawVertex (i : ℕ) : Row := [⟨1,true⟩,⟨1,true⟩,⟨i,true⟩,⟨i,true⟩,⟨i,true⟩,⟨i,true⟩]
def rawArc (i j : ℕ) : Row := [⟨1,true⟩,⟨1,true⟩,⟨i,true⟩,⟨i,true⟩,⟨j,true⟩,⟨j,true⟩]

def vertexCode {m : ℕ} (i : NumExpr m) : ClauseProgram m :=
  .clause [⟨.const 1,true⟩,⟨.const 1,true⟩,⟨i,true⟩,⟨i,true⟩,⟨i,true⟩,⟨i,true⟩]
def arcCode {m : ℕ} (i j : NumExpr m) : ClauseProgram m :=
  .clause [⟨.const 1,true⟩,⟨.const 1,true⟩,⟨i,true⟩,⟨i,true⟩,⟨j,true⟩,⟨j,true⟩]

@[simp] theorem emit_vertexCode {m : ℕ} (i : NumExpr m) (input : Word) (env : Env m) :
    (vertexCode i).emit input env = [rawVertex (i.eval env)] := rfl
@[simp] theorem emit_arcCode {m : ℕ} (i j : NumExpr m) (input : Word) (env : Env m) :
    (arcCode i j).emit input env = [rawArc (i.eval env) (j.eval env)] := rfl

lemma valid_rawVertex {n : ℕ} (i : Fin n) : ValidTerm n (rawVertex i.val) := valid_vertexTerm i
lemma valid_rawArc {n : ℕ} (i j : Fin n) : ValidTerm n (rawArc i.val j.val) := by
  refine ⟨1,1,true,[i,i,j,j],by omega,by omega,by simp,?_⟩
  rfl

lemma polynomial_rawArc {n : ℕ} (i j : Fin n) :
    termPolynomial n (rawArc i.val j.val) =
      MvPolynomial.monomial (Finsupp.single i 2 + Finsupp.single j 2) 1 := by
  simp [termPolynomial,termExponent,termCoefficient,rawArc,i.isLt,j.isLt,
    ← add_assoc,← Finsupp.single_add]

def graphSum {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M]
    (f : Row → M) (index : V → ℕ) (G : SimpleGraph V) : M :=
  (∑ i, f (rawVertex (index i))) + ∑ i, ∑ j, if G.Adj i j then f (rawArc (index i) (index j)) else 0

lemma graphSum_equiv {V W : Type*} [Fintype V] [Fintype W] {M : Type*} [AddCommMonoid M]
    (f : Row → M) (index : W → ℕ) (G : SimpleGraph W) (e : V ≃ W) :
    graphSum f (index ∘ e) (G.comap e) = graphSum f index G := by
  simp only [graphSum,Function.comp_apply,SimpleGraph.comap_adj]
  congr 1
  · exact Equiv.sum_comp e (fun i : W => f (rawVertex (index i)))
  · trans ∑ i : V, ∑ j : W, if G.Adj (e i) j then f (rawArc (index (e i)) (index j)) else 0
    · apply sum_congr rfl; intro i _
      exact Equiv.sum_comp e (fun j : W => if G.Adj (e i) j then f (rawArc (index (e i)) (index j)) else 0)
    · exact Equiv.sum_comp e (fun i : W => ∑ j : W, if G.Adj i j then f (rawArc (index i) (index j)) else 0)

lemma graphSum_polynomial {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphSum (termPolynomial n) Fin.val G = graphPolynomial G := by
  unfold graphSum
  simp only [show ∀ i : Fin n, termPolynomial n (rawVertex i.val) =
    MvPolynomial.monomial (Finsupp.single i 4) 1 from polynomial_vertexTerm]
  rw [sum_pairs]
  simp only [G.loopless.irrefl,ite_false,sum_const_zero,zero_add]
  unfold graphPolynomial
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h : G.Adj p.val.1 p.val.2
  · have hs := h.symm
    simp only [h,hs,ite_true,polynomial_rawArc]
    rw [add_comm (Finsupp.single p.val.2 2),← map_add]
    norm_num
  · have hs : ¬ G.Adj p.val.2 p.val.1 := by simpa only [G.adj_comm] using h
    simp [h,hs]

lemma rows_valid_of_graphSum {n : ℕ} (G : SimpleGraph (Fin n)) (rows : List Row)
    (hrows : ∀ (M : Type) [AddCommMonoid M] (f : Row → M),
      rowSum f rows = graphSum f Fin.val G) : ∀ r ∈ rows, ValidTerm n r := by
  let f : Row → ℕ := fun r => if ValidTerm n r then 0 else 1
  have hz : rowSum f rows = 0 := by
    rw [hrows]
    simp [graphSum,f,valid_rawVertex,valid_rawArc]
  have hall : ∀ r ∈ rows, f r = 0 := by
    clear hrows
    induction rows with
    | nil => simp
    | cons a rows ih =>
      simp only [rowSum,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at hz
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hz.1
      · exact ih hz.2 r hr
  intro r hr
  have hh := hall r hr
  simpa [f] using hh

lemma language_of_graphSum {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (rows : List Row)
    (hrows : ∀ (M : Type) [AddCommMonoid M] (f : Row → M),
      rowSum f rows = graphSum f Fin.val G) :
    SparseGramLanguage (SAT.encode (header n t :: rows)) ↔ SparseGramDecision G t := by
  rw [sparseGramLanguage_encode n t rows (rows_valid_of_graphSum G rows hrows)]
  have hp : termsPolynomial n rows = graphPolynomial G := by
    exact (hrows _ _).trans (graphSum_polynomial G)
  simp only [hp,SparseGramDecision,Feasible,and_assoc]

/-- Static list iteration is expanded when constructing the fixed machine program. -/
def forLits {m : ℕ} (K : ℕ → LiteralExpr m → ClauseProgram m) :
    ℕ → List (LiteralExpr m) → ClauseProgram m
  | _, [] => .skip
  | j, l::ls => .seq (K j l) (forLits K (j+1) ls)

theorem forLits_sum {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Row → M) (K : ℕ → LiteralExpr m → ClauseProgram m) (ls : List (LiteralExpr m))
    (input : Word) (env : Env m) (j : ℕ) :
    rowSum f ((forLits K j ls).emit input env) =
      ∑ i : Fin ls.length, rowSum f ((K (j+i.val) ls[i.val]).emit input env) := by
  induction ls generalizing j with
  | nil => simp [forLits,ClauseProgram.skip,ClauseProgram.emit,rowSum,NumExpr.eval]
  | cons l ls ih =>
    simp only [forLits,ClauseProgram.emit_seq,rowSum_append,ih]
    simp! [Fin.sum_univ_succ,add_assoc,add_comm,add_left_comm]

def eqTest {m : ℕ} (i j : NumExpr m) : Test m := .and (.le i j) (.le j i)
@[simp] theorem holds_eqTest {m : ℕ} (i j : NumExpr m) (input : Word) (env : Env m) :
    (eqTest i j).holds input env ↔ i.eval env = j.eval env := by
  simp only [eqTest,Test.holds,le_antisymm_iff]

def compatibleTest {m : ℕ} (l r : LiteralExpr m) : Test m :=
  if l.positive = r.positive then .yes else .not (eqTest l.index r.index)
@[simp] theorem holds_compatibleTest {m : ℕ} (l r : LiteralExpr m) (input : Word) (env : Env m) :
    (compatibleTest l r).holds input env ↔ Compatible (l.eval env) (r.eval env) := by
  by_cases h : l.positive = r.positive <;>
    simp [compatibleTest,Test.holds,h,Compatible,LiteralExpr.eval]

end Lemmata.MinimumSOSBasis.Hardness
