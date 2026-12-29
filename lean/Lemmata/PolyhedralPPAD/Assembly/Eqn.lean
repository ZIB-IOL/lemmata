module

public import Lemmata.PolyhedralPPAD.Compiler.Ports
public import Lemmata.PolyhedralPPAD.Basic.Ranked

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Linear equations as rows of arity at most three

Manuscript: Section 8, "Rows of arity three and replicated ports", first paragraph:
"To impose `a + b = c` use `a + b + c̄ = 1`; sum a table or a subset of a table by a binary
tree of such rows; equate two totals by `p + q̄ = 1`; pin a variable to one by the singleton
row `p = 1`."

An `EqSys X` is a finite family of equations `∑_{k < len e} a(term e k) = rhs e`, where the
right side is a variable or the constant `1`. `sys` compiles it to a row system on
`X ⊕ Aux`: equation `e` gets partial sums `s_k` and their complements `s̄_k` with the rows

* `x₀ + s̄₀ = 1`, and `s_{k-1} + x_k + s̄_k = 1` for `k > 0` (a sum tree that is a chain);
* `s_k + s̄_k = 1`;
* `s̄_{n-1} + r = 1` if the right side is `r`, and `s_{n-1} = 1` if it is `1`.

Every row has one to three entries. `sol_holds`: a solution satisfies the equations on `X`;
`sol_eq_ext`: the auxiliary values are determined (`ext`); `ext_sol`: every assignment on
`X` with values in `[0,1]` that satisfies the equations extends to a solution; `extB_ind`:
a zero-one assignment extends to a zero-one solution.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Asm

open Lemmata.PolyhedralPPAD.Compiler

/-- A finite family of linear equations with unit coefficients. -/
structure EqSys (X : Type) where
  E : Type
  [fE : Fintype E]
  [dE : DecidableEq E]
  [rE : Ranked E]
  len : E → ℕ
  len_pos : ∀ e, 0 < len e
  term : (e : E) → Fin (len e) → X
  rhs : E → Option X

attribute [instance] EqSys.fE EqSys.dE EqSys.rE

namespace EqSys

variable {X : Type} [Fintype X] [DecidableEq X] [Ranked X] (Q : EqSys X)

/-- The value of the right side. -/
def val (a : X → ℝ) (e : Q.E) : ℝ :=
  match Q.rhs e with
  | none => 1
  | some r => a r

/-- The equations hold. -/
def Holds (a : X → ℝ) : Prop := ∀ e, ∑ k, a (Q.term e k) = Q.val a e

/-- Auxiliary variables: partial sums (`true`) and their complements (`false`). -/
abbrev Aux : Type := Σ e : Q.E, Fin (Q.len e) × Bool

abbrev V : Type := X ⊕ Q.Aux

/-- Rows: `none` is the final row; `some (k, true)` the sum row, `some (k, false)` the
complement row of `s_k`. -/
abbrev R : Type := Σ e : Q.E, Option (Fin (Q.len e) × Bool)

def last (e : Q.E) : Fin (Q.len e) := ⟨Q.len e - 1, by have := Q.len_pos e; omega⟩

def sv (e : Q.E) (k : Fin (Q.len e)) (b : Bool) : Q.V := Sum.inr ⟨e, (k, b)⟩

def prev (e : Q.E) (k : Fin (Q.len e)) : Fin (Q.len e) := ⟨k.val - 1, by have := k.isLt; omega⟩

/-- The variables of a row. -/
def rowList : Q.R → List Q.V
  | ⟨e, none⟩ =>
    match Q.rhs e with
    | none => [Q.sv e (Q.last e) true]
    | some r => [Q.sv e (Q.last e) false, Sum.inl r]
  | ⟨e, some (k, true)⟩ =>
    if k.val = 0 then [Sum.inl (Q.term e k), Q.sv e k false]
    else [Q.sv e (Q.prev e k) true, Sum.inl (Q.term e k), Q.sv e k false]
  | ⟨e, some (k, false)⟩ => [Q.sv e k true, Q.sv e k false]

/-- The compiled row system. -/
abbrev sys : RowSys where
  V := Q.V
  R := Q.R
  O := Σ r : Q.R, Fin (Q.rowList r).length
  var o := (Q.rowList o.1).get o.2
  row o := o.1

lemma rowList_length_pos (r : Q.R) : 1 ≤ (Q.rowList r).length := by
  rcases r with ⟨e, _ | ⟨k, _ | _⟩⟩
  · simp only [rowList]; split <;> simp
  · simp [rowList]
  · simp only [rowList]; split_ifs <;> simp

lemma rowList_length_le (r : Q.R) : (Q.rowList r).length ≤ 3 := by
  rcases r with ⟨e, _ | ⟨k, _ | _⟩⟩
  · simp only [rowList]; split <;> simp
  · simp [rowList]
  · simp only [rowList]; split_ifs <;> simp

lemma size_eq (r : Q.R) : Q.sys.size r = (Q.rowList r).length := by
  show (univ.filter fun o : (Σ r : Q.R, Fin (Q.rowList r).length) => o.1 = r).card = _
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (Equiv.sigmaSubtype r)).trans (Fintype.card_fin _)

lemma size_pos (r : Q.R) : 1 ≤ Q.sys.size r := by rw [size_eq]; exact Q.rowList_length_pos r
lemma size_le (r : Q.R) : Q.sys.size r ≤ 3 := by rw [size_eq]; exact Q.rowList_length_le r

lemma rowsum (p : Q.V → ℝ) (r : Q.R) :
    ∑ o ∈ univ.filter (fun o => Q.sys.row o = r), p (Q.sys.var o) = ((Q.rowList r).map p).sum := by
  show ∑ o ∈ univ.filter (fun o : (Σ r : Q.R, Fin (Q.rowList r).length) => o.1 = r),
    p ((Q.rowList o.1).get o.2) = _
  rw [sum_filter, Fintype.sum_sigma]
  rw [sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

/-! ### Partial sums -/

/-- `∑_{j ≤ k} a(term e j)`. -/
def psum (a : X → ℝ) (e : Q.E) (k : ℕ) : ℝ :=
  ∑ j : Fin (Q.len e), if j.val ≤ k then a (Q.term e j) else 0

lemma psum_zero (a : X → ℝ) (e : Q.E) :
    Q.psum a e 0 = a (Q.term e ⟨0, Q.len_pos e⟩) := by
  unfold psum
  rw [sum_eq_single ⟨0, Q.len_pos e⟩]
  · simp
  · intro j _ hj
    rw [if_neg]; intro h; exact hj (Fin.ext (by simp; omega))
  · simp

lemma psum_succ (a : X → ℝ) (e : Q.E) (k : ℕ) (hk : k + 1 < Q.len e) :
    Q.psum a e (k + 1) = Q.psum a e k + a (Q.term e ⟨k + 1, hk⟩) := by
  have h1 : a (Q.term e ⟨k + 1, hk⟩) =
      ∑ j : Fin (Q.len e), if j = ⟨k + 1, hk⟩ then a (Q.term e j) else 0 := by
    simp
  unfold psum
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h2 : j.val = k + 1
  · have : j = ⟨k + 1, hk⟩ := Fin.ext h2
    subst this; simp
  · have h3 : j ≠ ⟨k + 1, hk⟩ := fun h => h2 (by rw [h])
    rw [if_neg h3, add_zero]
    by_cases h4 : j.val ≤ k
    · rw [if_pos h4, if_pos (by omega)]
    · rw [if_neg h4, if_neg (by omega)]

lemma psum_last (a : X → ℝ) (e : Q.E) :
    Q.psum a e (Q.len e - 1) = ∑ k, a (Q.term e k) := by
  unfold psum
  exact sum_congr rfl fun j _ => by rw [if_pos (by have := j.isLt; omega)]

lemma psum_nonneg {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (e : Q.E) (k : ℕ) : 0 ≤ Q.psum a e k :=
  sum_nonneg fun j _ => by split_ifs <;> simp [ha]

lemma psum_le_total {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (e : Q.E) (k : ℕ) :
    Q.psum a e k ≤ ∑ k, a (Q.term e k) :=
  sum_le_sum fun j _ => by split_ifs <;> simp [ha]

/-! ### The extension -/

/-- The extension of an assignment on `X` by partial sums and complements. -/
def ext (a : X → ℝ) : Q.V → ℝ
  | Sum.inl x => a x
  | Sum.inr ⟨e, (k, true)⟩ => Q.psum a e k.val
  | Sum.inr ⟨e, (k, false)⟩ => 1 - Q.psum a e k.val

variable {Q}

lemma val_mem {a : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (e : Q.E) :
    0 ≤ Q.val a e ∧ Q.val a e ≤ 1 := by
  unfold val; split
  · norm_num
  · exact ha _

theorem ext_sol {a : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hQ : Q.Holds a) :
    Q.sys.Sol (Q.ext a) := by
  have hnn : ∀ x, 0 ≤ a x := fun x => (ha x).1
  have hps : ∀ e k, 0 ≤ Q.psum a e k ∧ Q.psum a e k ≤ 1 := fun e k =>
    ⟨Q.psum_nonneg hnn e k, (Q.psum_le_total hnn e k).trans (by rw [hQ e]; exact (val_mem ha e).2)⟩
  refine ⟨fun v => ?_, fun r => ?_⟩
  · rcases v with x | ⟨e, k, _ | _⟩
    · exact ha x
    · have := hps e k.val; simp only [ext]; constructor <;> linarith
    · exact hps e k.val
  · rw [rowsum]
    rcases r with ⟨e, _ | ⟨k, _ | _⟩⟩
    · have hl := Q.psum_last a e
      have h := hQ e
      simp only [rowList]
      unfold val at h
      split <;> rename_i heq <;> rw [heq] at h <;>
        simp [sv, ext, last, hl, h]
    · simp [rowList, sv, ext]
    · simp only [rowList]
      split_ifs with h0
      · have : k = ⟨0, Q.len_pos e⟩ := Fin.ext h0
        subst this
        simp [sv, ext, Q.psum_zero]
      · have hk : (Q.prev e k).val + 1 = k.val := by simp [prev]; omega
        have := Q.psum_succ a e (Q.prev e k).val (by rw [hk]; exact k.isLt)
        simp only [hk] at this
        have hk' : (⟨k.val, k.isLt⟩ : Fin (Q.len e)) = k := rfl
        rw [hk'] at this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sv, ext]
        rw [this]; ring

/-- A solution satisfies the bounds on `X`. -/
lemma sol_bounds {p : Q.V → ℝ} (hp : Q.sys.Sol p) (x : X) : 0 ≤ p (Sum.inl x) ∧ p (Sum.inl x) ≤ 1 :=
  hp.1 (Sum.inl x)

lemma sol_row {p : Q.V → ℝ} (hp : Q.sys.Sol p) (r : Q.R) : ((Q.rowList r).map p).sum = 1 := by
  rw [← rowsum]; exact hp.2 r

/-- In a solution the partial sums are the partial sums. -/
lemma sol_psum {p : Q.V → ℝ} (hp : Q.sys.Sol p) (e : Q.E) :
    ∀ (n : ℕ) (hn : n < Q.len e), p (Q.sv e ⟨n, hn⟩ true) = Q.psum (p ∘ Sum.inl) e n := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h1 := sol_row hp ⟨e, some (⟨0, hn⟩, true)⟩
    have h2 := sol_row hp ⟨e, some (⟨0, hn⟩, false)⟩
    simp [rowList] at h1 h2
    rw [Q.psum_zero]; simp only [Function.comp]; linarith
  | succ n ih =>
    intro hn
    have h1 := sol_row hp ⟨e, some (⟨n + 1, hn⟩, true)⟩
    have h2 := sol_row hp ⟨e, some (⟨n + 1, hn⟩, false)⟩
    simp [rowList, prev] at h1 h2
    have ih' := ih (by omega)
    rw [Q.psum_succ _ e n hn, ← ih']
    simp only [Function.comp, sv] at h1 h2 ⊢
    linarith

lemma sol_cpl {p : Q.V → ℝ} (hp : Q.sys.Sol p) (e : Q.E) (k : Fin (Q.len e)) :
    p (Q.sv e k false) = 1 - p (Q.sv e k true) := by
  have h2 := sol_row hp ⟨e, some (k, false)⟩
  simp [rowList] at h2; linarith

/-- A solution satisfies the equations. -/
theorem sol_holds {p : Q.V → ℝ} (hp : Q.sys.Sol p) : Q.Holds (p ∘ Sum.inl) := by
  intro e
  have hl := Q.psum_last (p ∘ Sum.inl) e
  have hs := sol_psum hp e (Q.len e - 1) (by have := Q.len_pos e; omega)
  have h1 := sol_row hp ⟨e, none⟩
  have hc := sol_cpl hp e (Q.last e)
  unfold val
  simp only [rowList] at h1
  split <;> rename_i heq <;> rw [heq] at h1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    rw [← hl, ← hs]; exact h1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    rw [hc] at h1
    rw [← hl, ← hs]; simp only [Function.comp]
    have : Q.last e = ⟨Q.len e - 1, by have := Q.len_pos e; omega⟩ := rfl
    rw [this] at h1; linarith

/-- In a solution the auxiliary values are those of the extension. -/
theorem sol_eq_ext {p : Q.V → ℝ} (hp : Q.sys.Sol p) : p = Q.ext (p ∘ Sum.inl) := by
  funext v
  rcases v with x | ⟨e, k, _ | _⟩
  · rfl
  · have := sol_cpl hp e k
    have h2 := sol_psum hp e k.val k.isLt
    simp only [ext]; simp only [sv] at this h2; rw [this, h2]
  · exact sol_psum hp e k.val k.isLt

/-! ### Zero-one extensions -/

/-- The zero-one extension. -/
def extB (b : X → Bool) : Q.V → Bool
  | Sum.inl x => b x
  | Sum.inr ⟨e, (k, true)⟩ => decide (∃ j : Fin (Q.len e), j.val ≤ k.val ∧ b (Q.term e j))
  | Sum.inr ⟨e, (k, false)⟩ => !decide (∃ j : Fin (Q.len e), j.val ≤ k.val ∧ b (Q.term e j))

def ind (b : Bool) : ℝ := if b then 1 else 0

lemma psum_ind (b : X → Bool) (e : Q.E) (k : ℕ) (hle : Q.psum (fun x => ind (b x)) e k ≤ 1) :
    Q.psum (fun x => ind (b x)) e k =
      ind (decide (∃ j : Fin (Q.len e), j.val ≤ k ∧ b (Q.term e j))) := by
  have hc : Q.psum (fun x => ind (b x)) e k =
      ((univ.filter fun j : Fin (Q.len e) => j.val ≤ k ∧ b (Q.term e j)).card : ℝ) := by
    unfold psum ind
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val ≤ k <;> by_cases h2 : b (Q.term e j) = true <;> simp [h1, h2]
  rw [hc] at hle ⊢
  have hle' : (univ.filter fun j : Fin (Q.len e) => j.val ≤ k ∧ b (Q.term e j)).card ≤ 1 := by
    exact_mod_cast hle
  by_cases hex : ∃ j : Fin (Q.len e), j.val ≤ k ∧ b (Q.term e j)
  · obtain ⟨j, hj⟩ := hex
    have : 1 ≤ (univ.filter fun j : Fin (Q.len e) => j.val ≤ k ∧ b (Q.term e j)).card :=
      card_pos.2 ⟨j, by simpa using hj⟩
    have : (univ.filter fun j : Fin (Q.len e) => j.val ≤ k ∧ b (Q.term e j)).card = 1 := by
      omega
    rw [this, ind, decide_eq_true ⟨j, hj⟩]; simp
  · have : (univ.filter fun j : Fin (Q.len e) => j.val ≤ k ∧ b (Q.term e j)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j _ hj; exact hex ⟨j, hj⟩
    rw [this, ind, decide_eq_false hex]; simp

/-- A zero-one solution of the equations extends to a zero-one solution of the rows. -/
theorem extB_ind {b : X → Bool} (hQ : Q.Holds fun x => ind (b x)) :
    (fun v => ind (Q.extB b v)) = Q.ext fun x => ind (b x) := by
  have hnn : ∀ x, 0 ≤ ind (b x) := fun x => by unfold ind; split <;> norm_num
  have h01 : ∀ x, 0 ≤ ind (b x) ∧ ind (b x) ≤ 1 := fun x => by
    unfold ind; split <;> norm_num
  have hle : ∀ e k, Q.psum (fun x => ind (b x)) e k ≤ 1 := fun e k =>
    (Q.psum_le_total hnn e k).trans (by rw [hQ e]; exact (val_mem h01 e).2)
  funext v
  rcases v with x | ⟨e, k, _ | _⟩
  · rfl
  · simp only [extB, ext]
    rw [psum_ind b e k.val (hle e k.val)]
    cases decide (∃ j : Fin (Q.len e), j.val ≤ k.val ∧ b (Q.term e j)) <;> simp [ind]
  · simp only [extB, ext]
    rw [psum_ind b e k.val (hle e k.val)]

end EqSys

/-! ### Families of equations on finite sets of distinct variables -/

/-- Equations `∑_{x ∈ lhs e} a x = rhs e` with nonempty sets of distinct variables. -/
structure EqFam (X : Type) where
  E : Type
  [fE : Fintype E]
  [dE : DecidableEq E]
  [rE : Ranked E]
  lhs : E → Finset X
  rhs : E → Option X
  ne : ∀ e, (lhs e).Nonempty

attribute [instance] EqFam.fE EqFam.dE EqFam.rE

namespace EqFam

variable {X Y : Type} [Fintype X] [DecidableEq X] [Ranked X] [Fintype Y] [DecidableEq Y] [Ranked Y]

/-- The value of the right side. -/
def val (Q : EqFam X) (a : X → ℝ) (e : Q.E) : ℝ :=
  match Q.rhs e with
  | none => 1
  | some r => a r

def Holds (Q : EqFam X) (a : X → ℝ) : Prop := ∀ e, ∑ x ∈ Q.lhs e, a x = Q.val a e

/-- The family as a list system: the terms of each equation in increasing rank
(`Ranked.ordGet`), an explicit order. -/
def toSys (Q : EqFam X) : EqSys X where
  E := Q.E
  len e := (Q.lhs e).card
  len_pos e := card_pos.2 (Q.ne e)
  term e k := Ranked.ordGet (Q.lhs e) k
  rhs := Q.rhs

lemma term_toSys_mem (Q : EqFam X) (e : Q.E) (k : Fin (Q.toSys.len e)) :
    Q.toSys.term e k ∈ Q.lhs e := Ranked.ordGet_mem _ _

lemma holds_toSys (Q : EqFam X) (a : X → ℝ) : Q.toSys.Holds a ↔ Q.Holds a := by
  refine forall_congr' fun e => ?_
  have : ∑ k, a (Q.toSys.term e k) = ∑ x ∈ Q.lhs e, a x := Ranked.sum_ordGet (Q.lhs e) a
  rw [this]; rfl

/-- Transport along an embedding. -/
def map (Q : EqFam X) (f : X ↪ Y) : EqFam Y where
  E := Q.E
  lhs e := (Q.lhs e).map f
  rhs e := (Q.rhs e).map f
  ne e := (Q.ne e).map

lemma holds_map (Q : EqFam X) (f : X ↪ Y) (a : Y → ℝ) :
    (Q.map f).Holds a ↔ Q.Holds (a ∘ f) := by
  refine forall_congr' fun e => ?_
  have hv : (Q.map f).val a e = Q.val (a ∘ f) e := by
    unfold val map; simp only
    cases Q.rhs e <;> rfl
  rw [hv]; simp only [map, sum_map, Function.comp]

/-- The union of two families. -/
def add (Q R : EqFam X) : EqFam X where
  E := Q.E ⊕ R.E
  lhs := Sum.elim Q.lhs R.lhs
  rhs := Sum.elim Q.rhs R.rhs
  ne e := by cases e <;> simp [Q.ne, R.ne]

lemma holds_add (Q R : EqFam X) (a : X → ℝ) :
    (Q.add R).Holds a ↔ Q.Holds a ∧ R.Holds a := by
  constructor
  · intro h
    exact ⟨fun e => h (Sum.inl e), fun e => h (Sum.inr e)⟩
  · rintro ⟨h1, h2⟩ (e | e)
    · exact h1 e
    · exact h2 e

/-- No equations. -/
def empty : EqFam X where
  E := Empty
  lhs e := nomatch e
  rhs e := nomatch e
  ne e := nomatch e

lemma holds_empty (a : X → ℝ) : (empty : EqFam X).Holds a := fun e => nomatch e

end EqFam

end Lemmata.PolyhedralPPAD.Asm
