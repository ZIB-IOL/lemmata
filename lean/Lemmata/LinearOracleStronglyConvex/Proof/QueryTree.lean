module

public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController
public import Mathlib.Tactic

@[expose] public section

/-! Adaptive query trees (a free monad for one query type) and their conversion to Lemmata's
deterministic adaptive strategies. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-- An adaptive query tree: a leaf with a value, or a query with a continuation for every
answer. -/
inductive QTree (Q A : Type) (α : Type) where
  | done : α → QTree Q A α
  | ask : Q → (A → QTree Q A α) → QTree Q A α

namespace QTree
variable {Q A α β : Type}

/-- Sequential composition. -/
def bind : QTree Q A α → (α → QTree Q A β) → QTree Q A β
  | done a, f => f a
  | ask q k, f => ask q fun x => bind (k x) f

/-- The value of a tree against the oracle `O`. -/
def eval (O : Q → A) : QTree Q A α → α
  | done a => a
  | ask q k => eval O (k (O q))

/-- The number of queries on the path of `O`. -/
def calls (O : Q → A) : QTree Q A α → ℕ
  | done _ => 0
  | ask q k => calls O (k (O q)) + 1

@[simp] lemma eval_done (O : Q → A) (a : α) : eval O (done a : QTree Q A α) = a := rfl
@[simp] lemma eval_ask (O : Q → A) (q : Q) (k : A → QTree Q A α) :
    eval O (ask q k) = eval O (k (O q)) := rfl
@[simp] lemma calls_done (O : Q → A) (a : α) : calls O (done a : QTree Q A α) = 0 := rfl
@[simp] lemma calls_ask (O : Q → A) (q : Q) (k : A → QTree Q A α) :
    calls O (ask q k) = calls O (k (O q)) + 1 := rfl
@[simp] lemma done_bind (a : α) (f : α → QTree Q A β) : (done a : QTree Q A α).bind f = f a := rfl

lemma eval_bind (O : Q → A) (t : QTree Q A α) (f : α → QTree Q A β) :
    eval O (t.bind f) = eval O (f (eval O t)) := by
  induction t with
  | done a => rfl
  | ask q k ih => exact ih (O q)

lemma calls_bind (O : Q → A) (t : QTree Q A α) (f : α → QTree Q A β) :
    calls O (t.bind f) = calls O t + calls O (f (eval O t)) := by
  induction t with
  | done a => simp [bind]
  | ask q k ih =>
    simp only [bind, calls_ask, eval_ask]
    rw [ih (O q)]; ring

/-- Descend along a list of answers. -/
def follow : QTree Q A α → List A → QTree Q A α
  | t, [] => t
  | done a, _ :: _ => done a
  | ask _ k, x :: xs => follow (k x) xs

/-- The pending query (or a dummy at a leaf). -/
def headQuery (q₀ : Q) : QTree Q A α → Q
  | done _ => q₀
  | ask q _ => q

/-- The value at a leaf (or a default before the leaf is reached). -/
def leafVal (d : α) : QTree Q A α → α
  | done a => a
  | ask _ _ => d

/-- One step along an answer. -/
def step1 : QTree Q A α → A → QTree Q A α
  | done a, _ => done a
  | ask _ k, x => k x

lemma follow_append_single (t : QTree Q A α) (l : List A) (x : A) :
    follow t (l ++ [x]) = step1 (follow t l) x := by
  induction l generalizing t with
  | nil => cases t <;> simp [follow, step1]
  | cons y ys ih =>
    cases t with
    | done a => simp [follow, step1]
    | ask q k => simpa [follow] using ih (k y)

/-- The subtree reached after `n` steps on the path of `O`. -/
def advance (O : Q → A) : QTree Q A α → ℕ → QTree Q A α
  | t, 0 => t
  | done a, _ + 1 => done a
  | ask q k, n + 1 => advance O (k (O q)) n

lemma advance_done (O : Q → A) (a : α) (n : ℕ) : advance O (done a) n = done a := by
  cases n <;> simp [advance]

lemma advance_succ (O : Q → A) (q₀ : Q) (t : QTree Q A α) (n : ℕ) :
    advance O t (n + 1) = step1 (advance O t n) (O (headQuery q₀ (advance O t n))) := by
  induction n generalizing t with
  | zero => cases t <;> simp [advance, step1, headQuery]
  | succ n ih =>
    cases t with
    | done a => simp [advance_done, step1]
    | ask q k => simpa [advance] using ih (k (O q))

lemma advance_of_calls_le (O : Q → A) (t : QTree Q A α) {n : ℕ} (h : calls O t ≤ n) :
    advance O t n = done (eval O t) := by
  induction t generalizing n with
  | done a => exact advance_done O a n
  | ask q k ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [calls_ask] at h
      simpa [advance] using ih (O q) (n := n) (by omega)

/-- The strategy that follows a query tree; after the leaf it repeats the dummy query `q₀`. -/
def toStrategy (t : QTree Q A α) (q₀ : Q) (d : α) : DeterministicAdaptiveStrategy Q A α where
  nextQuery _ h := headQuery q₀ (follow t h)
  output h := leafVal d (follow t h)

@[simp] lemma toStrategy_nextQuery (t : QTree Q A α) (q₀ : Q) (d : α) (n : ℕ) (h : List A) :
    (toStrategy t q₀ d).nextQuery n h = headQuery q₀ (follow t h) := rfl
@[simp] lemma toStrategy_output (t : QTree Q A α) (q₀ : Q) (d : α) (h : List A) :
    (toStrategy t q₀ d).output h = leafVal d (follow t h) := rfl

lemma follow_transcript {Ω : Type} (t : QTree Q A α) (q₀ : Q) (d : α) (O : Ω → Q → A) (ω : Ω)
    (n : ℕ) : follow t ((toStrategy t q₀ d).transcript O ω n) = advance (O ω) t n := by
  induction n with
  | zero => simp [follow, advance]
  | succ n ih =>
    rw [DeterministicAdaptiveStrategy.transcript_succ, follow_append_single, advance_succ _ q₀,
      toStrategy_nextQuery, ih]

/-- A tree with at most `T` queries on the path of the oracle is a `T`-call strategy with the
same output. -/
theorem toStrategy_run {Ω : Type} (t : QTree Q A α) (q₀ : Q) (d : α) (O : Ω → Q → A) (ω : Ω)
    {T : ℕ} (hT : calls (O ω) t ≤ T) : (toStrategy t q₀ d).run O ω T = eval (O ω) t := by
  simp only [DeterministicAdaptiveStrategy.run, toStrategy_output]
  rw [follow_transcript, advance_of_calls_le _ _ hT]
  simp [leafVal]

end QTree
end Lemmata.LinearOracleStronglyConvex.Proof
