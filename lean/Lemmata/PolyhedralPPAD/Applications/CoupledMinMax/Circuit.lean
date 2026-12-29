module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Compose

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: arithmetic circuits for the payoff and its gradient

Manuscript: `thm:minmax`, "The circuits for `f` and `∇f` have constant multiplication depth and
polynomial size".

**Circuit format.** A circuit is a list of gates `(op, a, b, c)` evaluated in order on a stack of
values (newest first): `op = 0, 1` reads the input `x_a`, `y_a`; `op = 2` is the rational
constant `c` (`qval`); `op = 3, 4, 5, 6, 7` is `u + v`, `u − v`, `u · v`, `max u v`, `min u v`
of the values `u`, `v` found `a` and `b` places below the top. The output is the top value; a
vector-valued circuit is a list of circuits (one per output coordinate). Every gate value is
kept, so a list of gates is a circuit (a straight-line program) of size its length.

One evaluator `Sem.run` serves two semantics: `rsem x y` (exact real values) and `dsem`
(multiplication depth: every product gate, constant factors included, adds one).

**Formulas.** `bin op e f = e ++ f ++ [(op, |f|, 0, ·)]` composes closed gate lists; `sumG`
sums a list of them. `val_bin`, `val_sumG` evaluate; `DepthLE` bounds the depth.

**The circuits of `thm:minmax`.** From a source list `src` (entry `0` for a non-target `i`,
`j + 1` for a pair `i ← j`, as in `Agree1.src`, `Agree2.src`): `payG γ src` and
`gradG γ src`. **`payG_val`**, **`gradG_val`**: exact evaluation to `payoff`, `gradX`, `gradY`;
**`payG_depth`**, **`gradG_depth`**: multiplication depth `≤ 2`; **`poly_payG`**,
**`poly_gradG`**: the builders are `Poly`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval)
open Superstring.BitCode Superstring.BitCode.Poly

/-- A gate `(op, a, b, c)`. -/
abbrev Gate := ℕ × ℕ × ℕ × QEnt

/-- A semantics of gates: a default value, the value of an input or constant gate, and the
operation of an inner gate on its two arguments. -/
structure Sem (α : Type) where
  d : α
  leaf : Gate → α
  node : ℕ → α → α → α

namespace Sem

variable {α : Type} (S : Sem α)

/-- The value of gate `g` on the stack `st`. -/
def step (st : List α) (g : Gate) : α :=
  if g.1 ≤ 2 then S.leaf g else S.node g.1 (st.getD g.2.1 S.d) (st.getD g.2.2.1 S.d)

/-- Run the gates in order, pushing each value. -/
def run (st : List α) (C : List Gate) : List α := C.foldl (fun st g => S.step st g :: st) st

/-- The output (top value) of a circuit. -/
def val (C : List Gate) : α := (S.run [] C).getD 0 S.d

@[simp] lemma run_nil (st : List α) : S.run st [] = st := rfl

@[simp] lemma run_cons (st : List α) (g : Gate) (C : List Gate) :
    S.run st (g :: C) = S.run (S.step st g :: st) C := rfl

lemma run_append (st : List α) (C D : List Gate) : S.run st (C ++ D) = S.run (S.run st C) D :=
  List.foldl_append

lemma length_run (st : List α) (C : List Gate) : (S.run st C).length = C.length + st.length := by
  induction C generalizing st with
  | nil => simp
  | cons g C ih => simp only [run_cons, ih, List.length_cons]; omega

end Sem

/-- A gate list is **closed** if, under every semantics, it only reads its own values. -/
def Closed (C : List Gate) : Prop :=
  ∀ (α : Type) (S : Sem α) (st : List α), S.run st C = S.run [] C ++ st

/-- A formula: a closed nonempty gate list. -/
def Fm (C : List Gate) : Prop := Closed C ∧ C ≠ []

lemma Sem.getD_run_append {α : Type} (S : Sem α) {C : List Gate} (hC : C ≠ []) (l : List α) :
    (S.run [] C ++ l).getD 0 S.d = S.val C := by
  have : 0 < (S.run [] C).length := by
    rw [S.length_run]; exact Nat.lt_of_lt_of_le (List.length_pos_iff.2 hC) (Nat.le_add_right _ _)
  rw [List.getD_append _ _ _ _ this]; rfl

lemma Sem.val_mem {α : Type} (S : Sem α) {C : List Gate} (hC : C ≠ []) : S.val C ∈ S.run [] C := by
  have : 0 < (S.run [] C).length := by
    rw [S.length_run]; exact Nat.lt_of_lt_of_le (List.length_pos_iff.2 hC) (Nat.le_add_right _ _)
  unfold Sem.val
  rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _

/-! ### Leaves and binary gates -/

/-- An input or constant gate. -/
lemma fm_leaf {g : Gate} (hg : g.1 ≤ 2) : Fm [g] := by
  refine ⟨fun α S st => ?_, List.cons_ne_nil _ _⟩
  simp [Sem.step, hg]

lemma Sem.val_leaf {α : Type} (S : Sem α) {g : Gate} (hg : g.1 ≤ 2) : S.val [g] = S.leaf g := by
  simp [Sem.val, Sem.step, hg]

/-- The binary gate `op` applied to the outputs of `e` and `f`. -/
def bin (op : ℕ) (e f : List Gate) : List Gate := e ++ f ++ [(op, f.length, 0, Complexity.dflt)]

lemma Sem.run_bin {α : Type} (S : Sem α) {op : ℕ} (hop : 3 ≤ op) {e f : List Gate} (he : Fm e)
    (hf : Fm f) (st : List α) :
    S.run st (bin op e f) = S.node op (S.val e) (S.val f) :: (S.run [] f ++ S.run [] e ++ st) := by
  unfold bin
  rw [S.run_append, S.run_append, he.1, hf.1]
  have hlen : (S.run [] f).length = f.length := by rw [S.length_run]; rfl
  have h1 : (S.run [] f ++ (S.run [] e ++ st)).getD f.length S.d = S.val e := by
    rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self, S.getD_run_append he.2]
  have h2 : (S.run [] f ++ (S.run [] e ++ st)).getD 0 S.d = S.val f := S.getD_run_append hf.2 _
  simp only [Sem.run_cons, Sem.run_nil, Sem.step, show ¬ op ≤ 2 by omega, ite_false, h1, h2,
    List.append_assoc]

lemma fm_bin {op : ℕ} (hop : 3 ≤ op) {e f : List Gate} (he : Fm e) (hf : Fm f) :
    Fm (bin op e f) := by
  refine ⟨fun α S st => ?_, by simp [bin]⟩
  rw [S.run_bin hop he hf, S.run_bin hop he hf]; simp

lemma Sem.val_bin {α : Type} (S : Sem α) {op : ℕ} (hop : 3 ≤ op) {e f : List Gate} (he : Fm e)
    (hf : Fm f) : S.val (bin op e f) = S.node op (S.val e) (S.val f) := by
  rw [Sem.val, S.run_bin hop he hf]; rfl

/-! ### Sums -/

/-- The rational `0` with denominator `1`. -/
def zq : QEnt := ((false, []), [true])

@[simp] lemma qval_zq : qval zq = 0 := by simp [zq, qval]

/-- Add the output of `t` to the value below it. -/
def addG (t : List Gate) : List Gate := t ++ [(3, t.length, 0, Complexity.dflt)]

/-- The sum of the outputs of a list of formulas. -/
def sumG (ts : List (List Gate)) : List Gate := (2, 0, 0, zq) :: (ts.map addG).flatten

lemma Sem.run_addG {α : Type} (S : Sem α) {t : List Gate} (ht : Fm t) {p : List α} (hp : p ≠ [])
    (st : List α) :
    S.run (p ++ st) (addG t) = (S.node 3 (p.getD 0 S.d) (S.val t) :: (S.run [] t ++ p)) ++ st := by
  unfold addG
  rw [S.run_append, ht.1]
  have hlen : (S.run [] t).length = t.length := by rw [S.length_run]; rfl
  have h1 : (S.run [] t ++ (p ++ st)).getD t.length S.d = p.getD 0 S.d := by
    rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self,
      List.getD_append _ _ _ _ (List.length_pos_iff.2 hp)]
  have h2 : (S.run [] t ++ (p ++ st)).getD 0 S.d = S.val t := S.getD_run_append ht.2 _
  simp only [Sem.run_cons, Sem.run_nil, Sem.step, show ¬ (3 : ℕ) ≤ 2 by omega, ite_false, h1, h2,
    List.append_assoc, List.cons_append]

lemma Sem.run_addGs {α : Type} (S : Sem α) {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t)
    {p : List α} (hp : p ≠ []) (st : List α) :
    S.run (p ++ st) (ts.map addG).flatten = S.run p (ts.map addG).flatten ++ st ∧
      S.run p (ts.map addG).flatten ≠ [] ∧
      (S.run p (ts.map addG).flatten).getD 0 S.d =
        ts.foldl (fun a t => S.node 3 a (S.val t)) (p.getD 0 S.d) := by
  induction ts generalizing p with
  | nil => simp [hp]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hts' : ∀ u ∈ ts, Fm u := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    have e1 := S.run_addG ht hp st
    have e0 := S.run_addG ht hp []
    rw [List.append_nil] at e0
    simp only [List.map_cons, List.flatten_cons, S.run_append, e1, e0, List.foldl_cons]
    obtain ⟨i1, i2, i3⟩ := ih hts' (p := S.node 3 (p.getD 0 S.d) (S.val t) :: (S.run [] t ++ p))
      (List.cons_ne_nil _ _)
    simp only [List.append_nil]
    refine ⟨i1, i2, ?_⟩
    rw [i3]; rfl

lemma fm_sumG {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t) : Fm (sumG ts) := by
  refine ⟨fun α S st => ?_, List.cons_ne_nil _ _⟩
  simp only [sumG, Sem.run_cons, Sem.step, show (2 : ℕ) ≤ 2 from le_rfl, ite_true]
  exact (S.run_addGs hts (p := [S.leaf (2, 0, 0, zq)]) (List.cons_ne_nil _ _) st).1

lemma Sem.val_sumG {α : Type} (S : Sem α) {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t) :
    S.val (sumG ts) = ts.foldl (fun a t => S.node 3 a (S.val t)) (S.leaf (2, 0, 0, zq)) := by
  simp only [Sem.val, sumG, Sem.run_cons, Sem.step, show (2 : ℕ) ≤ 2 from le_rfl, ite_true]
  exact (S.run_addGs hts (p := [S.leaf (2, 0, 0, zq)]) (List.cons_ne_nil _ _) []).2.2

/-! ### Input and constant gates -/

def inX (i : ℕ) : List Gate := [(0, i, 0, Complexity.dflt)]
def inY (i : ℕ) : List Gate := [(1, i, 0, Complexity.dflt)]
def cst (c : QEnt) : List Gate := [(2, 0, 0, c)]

lemma fm_inX (i : ℕ) : Fm (inX i) := fm_leaf (by simp)
lemma fm_inY (i : ℕ) : Fm (inY i) := fm_leaf (by simp)
lemma fm_cst (c : QEnt) : Fm (cst c) := fm_leaf (by simp)

/-! ### The two semantics -/

/-- Exact real values, with inputs `x`, `y`. -/
noncomputable def rsem (x y : ℕ → ℝ) : Sem ℝ where
  d := 0
  leaf g := if g.1 = 0 then x g.2.1 else if g.1 = 1 then y g.2.1 else (qval g.2.2.2 : ℝ)
  node op u v :=
    if op = 3 then u + v else if op = 4 then u - v else if op = 5 then u * v
    else if op = 6 then max u v else min u v

/-- Multiplication depth. -/
def dsem : Sem ℕ where
  d := 0
  leaf _ := 0
  node op u v := if op = 5 then max u v + 1 else max u v

/-- Every gate of `C` has multiplication depth at most `k`. -/
def DepthLE (k : ℕ) (C : List Gate) : Prop := ∀ v ∈ dsem.run [] C, v ≤ k

section Values

variable (x y : ℕ → ℝ)

@[simp] lemma val_inX (i : ℕ) : (rsem x y).val (inX i) = x i := by
  rw [inX, Sem.val_leaf _ (by simp)]; simp [rsem]
@[simp] lemma val_inY (i : ℕ) : (rsem x y).val (inY i) = y i := by
  rw [inY, Sem.val_leaf _ (by simp)]; simp [rsem]
@[simp] lemma val_cst (c : QEnt) : (rsem x y).val (cst c) = (qval c : ℝ) := by
  rw [cst, Sem.val_leaf _ (by simp)]; simp [rsem]

lemma val_add {e f : List Gate} (he : Fm e) (hf : Fm f) :
    (rsem x y).val (bin 3 e f) = (rsem x y).val e + (rsem x y).val f := by
  rw [Sem.val_bin _ (by norm_num) he hf]; simp [rsem]
lemma val_sub {e f : List Gate} (he : Fm e) (hf : Fm f) :
    (rsem x y).val (bin 4 e f) = (rsem x y).val e - (rsem x y).val f := by
  rw [Sem.val_bin _ (by norm_num) he hf]; simp [rsem]
lemma val_mul {e f : List Gate} (he : Fm e) (hf : Fm f) :
    (rsem x y).val (bin 5 e f) = (rsem x y).val e * (rsem x y).val f := by
  rw [Sem.val_bin _ (by norm_num) he hf]; simp [rsem]
lemma val_max {e f : List Gate} (he : Fm e) (hf : Fm f) :
    (rsem x y).val (bin 6 e f) = max ((rsem x y).val e) ((rsem x y).val f) := by
  rw [Sem.val_bin _ (by norm_num) he hf]; simp [rsem]
lemma val_min {e f : List Gate} (he : Fm e) (hf : Fm f) :
    (rsem x y).val (bin 7 e f) = min ((rsem x y).val e) ((rsem x y).val f) := by
  rw [Sem.val_bin _ (by norm_num) he hf]; simp [rsem]

lemma foldl_add_eq {β : Type} (g : β → ℝ) (c : ℝ) (L : List β) :
    L.foldl (fun a t => a + g t) c = c + (L.map g).sum := by
  induction L generalizing c with
  | nil => simp
  | cons t L ih => rw [List.foldl_cons, ih]; simp; ring

lemma val_sumG {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t) :
    (rsem x y).val (sumG ts) = (ts.map (rsem x y).val).sum := by
  rw [Sem.val_sumG _ hts]
  have : (fun a t => (rsem x y).node 3 a ((rsem x y).val t)) = fun a t => a + (rsem x y).val t := by
    funext a t; simp [rsem]
  rw [this, foldl_add_eq]; simp [rsem, zq, qval]

end Values

/-! ### Depth bounds -/

lemma DepthLE.mono {k k' : ℕ} {C : List Gate} (h : DepthLE k C) (hk : k ≤ k') : DepthLE k' C :=
  fun v hv => (h v hv).trans hk

lemma depth_leaf {g : Gate} (hg : g.1 ≤ 2) (k : ℕ) : DepthLE k [g] := by
  intro v hv; simp [Sem.step, hg, dsem] at hv; omega

lemma depth_inX (i k : ℕ) : DepthLE k (inX i) := depth_leaf (by simp) k
lemma depth_inY (i k : ℕ) : DepthLE k (inY i) := depth_leaf (by simp) k
lemma depth_cst (c : QEnt) (k : ℕ) : DepthLE k (cst c) := depth_leaf (by simp) k

lemma DepthLE.val_le {k : ℕ} {C : List Gate} (h : DepthLE k C) (hC : C ≠ []) : dsem.val C ≤ k :=
  h _ (dsem.val_mem hC)

lemma depth_bin {op k : ℕ} (hop : 3 ≤ op) (h5 : op ≠ 5) {e f : List Gate} (he : Fm e) (hf : Fm f)
    (hde : DepthLE k e) (hdf : DepthLE k f) : DepthLE k (bin op e f) := by
  intro v hv
  rw [dsem.run_bin hop he hf] at hv
  simp only [List.mem_cons, List.append_nil, List.mem_append] at hv
  rcases hv with h0 | hv | hv
  · rw [h0]; simp only [dsem, h5, ite_false]
    exact max_le (hde.val_le he.2) (hdf.val_le hf.2)
  · exact hdf v hv
  · exact hde v hv

lemma depth_mul {k : ℕ} {e f : List Gate} (he : Fm e) (hf : Fm f) (hde : DepthLE k e)
    (hdf : DepthLE k f) : DepthLE (k + 1) (bin 5 e f) := by
  intro v hv
  rw [dsem.run_bin (by norm_num) he hf] at hv
  simp only [List.mem_cons, List.append_nil, List.mem_append] at hv
  rcases hv with h0 | hv | hv
  · rw [h0]; change max (dsem.val e) (dsem.val f) + 1 ≤ k + 1
    have := max_le (hde.val_le he.2) (hdf.val_le hf.2); omega
  · exact (hdf v hv).trans (Nat.le_succ k)
  · exact (hde v hv).trans (Nat.le_succ k)

lemma depth_addGs {k : ℕ} {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t)
    (hd : ∀ t ∈ ts, DepthLE k t) {p : List ℕ} (hp : p ≠ []) (hpk : ∀ v ∈ p, v ≤ k) :
    ∀ v ∈ dsem.run p (ts.map addG).flatten, v ≤ k := by
  induction ts generalizing p with
  | nil => simpa using hpk
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have e0 := dsem.run_addG ht hp []
    rw [List.append_nil] at e0
    simp only [List.map_cons, List.flatten_cons, dsem.run_append, e0]
    refine ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      (fun u hu => hd u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _) ?_
    intro v hv
    simp only [List.append_nil, List.mem_cons, List.mem_append] at hv
    rcases hv with hv0 | hv | hv
    · rw [hv0]
      have h0 : p.getD 0 dsem.d ≤ k := by
        rw [List.getD_eq_getElem _ _ (List.length_pos_iff.2 hp)]; exact hpk _ (List.getElem_mem _)
      simp only [dsem, show (3 : ℕ) ≠ 5 by omega, ite_false]
      exact max_le h0 ((hd t List.mem_cons_self).val_le ht.2)
    · exact hd t List.mem_cons_self v hv
    · exact hpk v hv

lemma depth_sumG {k : ℕ} {ts : List (List Gate)} (hts : ∀ t ∈ ts, Fm t)
    (hd : ∀ t ∈ ts, DepthLE k t) : DepthLE k (sumG ts) := by
  intro v hv
  simp only [sumG, Sem.run_cons, Sem.step, show (2 : ℕ) ≤ 2 from le_rfl, ite_true] at hv
  exact depth_addGs hts hd (p := [dsem.leaf (2, 0, 0, zq)]) (List.cons_ne_nil _ _)
    (by simp [dsem]) v hv

/-! ### Poly builders of formulas -/

section PolyB

variable {α : Type} [Coded α]

theorem poly_bin : Poly (fun p : ℕ × List Gate × List Gate => bin p.1 p.2.1 p.2.2) := by
  unfold bin; fun_prop

@[fun_prop] theorem poly_binFn {op : α → ℕ} {e f : α → List Gate} (ho : Poly op) (he : Poly e)
    (hf : Poly f) : Poly (fun a => bin (op a) (e a) (f a)) :=
  poly_bin.comp (ho.pair (he.pair hf))

theorem poly_addG : Poly addG := by unfold addG; fun_prop

theorem poly_sumG : Poly sumG := by
  unfold sumG
  exact Superstring.BitCode.Poly.cons.comp (Superstring.BitCode.Poly.pair (Superstring.BitCode.Poly.const _) (Superstring.BitCode.Poly.flatten.comp (Superstring.BitCode.Poly.map poly_addG)))

@[fun_prop] theorem poly_sumGFn {ts : α → List (List Gate)} (h : Poly ts) :
    Poly (fun a => sumG (ts a)) := poly_sumG.comp h

@[fun_prop] theorem poly_inXFn {i : α → ℕ} (h : Poly i) : Poly (fun a => inX (i a)) := by
  unfold inX; fun_prop
@[fun_prop] theorem poly_inYFn {i : α → ℕ} (h : Poly i) : Poly (fun a => inY (i a)) := by
  unfold inY; fun_prop
@[fun_prop] theorem poly_cstFn {c : α → QEnt} (h : Poly c) : Poly (fun a => cst (c a)) := by
  unfold cst; fun_prop

end PolyB

/-! ### The circuits of `thm:minmax` -/

/-- The input vector of a point of `ℝ^n`, extended by `0`. -/
def extV {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0

/-- `src` lists the matching `M` (as `Agree1.src`, `Agree2.src`). -/
structure SrcOK {n : ℕ} (src : List ℕ) (M : Matching (Fin n)) : Prop where
  len : src.length = n
  src : ∀ i : Fin n, src.getD i.val 0 = ((M.src i).map (fun j => j.val + 1)).getD 0

/-- `(M v)_i` for coordinate formulas `F j` of `v`: `F j` for a pair `i ← j`, else `0`. -/
def mG (src : List ℕ) (F : ℕ → List Gate) (i : ℕ) : List Gate :=
  if src.getD i 0 = 0 then cst zq else F (src.getD i 0 - 1)

/-- `(Mᵀ v)_i` for coordinate formulas `F p` of `v`: `F p` for the pair `p ← i`, else `0`. -/
def tG (src : List ℕ) (F : ℕ → List Gate) (i : ℕ) : List Gate :=
  if Number.posOf src (i + 1) < src.length then F (Number.posOf src (i + 1)) else cst zq

/-- `(M x)_i`. -/
def mxG (src : List ℕ) (i : ℕ) : List Gate := mG src inX i

/-- `(Mᵀ (y − x))_i`. -/
def mtG (src : List ℕ) (i : ℕ) : List Gate := tG src (fun p => bin 4 (inY p) (inX p)) i

/-- The summand `(y_i − x_i) (M x)_i`. -/
def termG (src : List ℕ) (i : ℕ) : List Gate := bin 5 (bin 4 (inY i) (inX i)) (mxG src i)

/-- **The payoff circuit** `γ (y − x)ᵀ M x`. -/
def payG (γ : QEnt) (src : List ℕ) : List Gate :=
  bin 5 (cst γ) (sumG ((List.range src.length).map (termG src)))

/-- `x`-block of the gradient: `γ ((Mᵀ(y − x))_i − (M x)_i)`. -/
def gxG (γ : QEnt) (src : List ℕ) (i : ℕ) : List Gate := bin 5 (cst γ) (bin 4 (mtG src i) (mxG src i))

/-- `y`-block of the gradient: `γ (M x)_i`. -/
def gyG (γ : QEnt) (src : List ℕ) (i : ℕ) : List Gate := bin 5 (cst γ) (mxG src i)

/-- **The gradient circuit**: the `2n` coordinate circuits, `x`-block first. -/
def gradG (γ : QEnt) (src : List ℕ) : List (List Gate) :=
  (List.range src.length).map (gxG γ src) ++ (List.range src.length).map (gyG γ src)

lemma fm_mG (src : List ℕ) {F : ℕ → List Gate} (hF : ∀ j, Fm (F j)) (i : ℕ) : Fm (mG src F i) := by
  unfold mG; split_ifs; exacts [fm_cst _, hF _]
lemma fm_tG (src : List ℕ) {F : ℕ → List Gate} (hF : ∀ j, Fm (F j)) (i : ℕ) : Fm (tG src F i) := by
  unfold tG; split_ifs; exacts [hF _, fm_cst _]
lemma fm_mxG (src : List ℕ) (i : ℕ) : Fm (mxG src i) := fm_mG src fm_inX i
lemma fm_mtG (src : List ℕ) (i : ℕ) : Fm (mtG src i) :=
  fm_tG src (fun _ => fm_bin (by norm_num) (fm_inY _) (fm_inX _)) i
lemma fm_termG (src : List ℕ) (i : ℕ) : Fm (termG src i) :=
  fm_bin (by norm_num) (fm_bin (by norm_num) (fm_inY _) (fm_inX _)) (fm_mxG _ _)
lemma fm_payG (γ : QEnt) (src : List ℕ) : Fm (payG γ src) :=
  fm_bin (by norm_num) (fm_cst _) (fm_sumG (by simp [fm_termG]))
lemma fm_gxG (γ : QEnt) (src : List ℕ) (i : ℕ) : Fm (gxG γ src i) :=
  fm_bin (by norm_num) (fm_cst _) (fm_bin (by norm_num) (fm_mtG _ _) (fm_mxG _ _))
lemma fm_gyG (γ : QEnt) (src : List ℕ) (i : ℕ) : Fm (gyG γ src i) :=
  fm_bin (by norm_num) (fm_cst _) (fm_mxG _ _)

section Eval

variable {n : ℕ} {src : List ℕ} {M : Matching (Fin n)} (h : SrcOK src M) (x y : Fin n → ℝ)
include h

omit x y in
lemma val_mG {X Y : ℕ → ℝ} {F : ℕ → List Gate} {v : Fin n → ℝ}
    (hF : ∀ j : Fin n, (rsem X Y).val (F j) = v j) (i : Fin n) :
    (rsem X Y).val (mG src F i) = M.apply v i := by
  have hs := h.src i
  unfold mG Matching.apply
  rcases hM : M.src i with _ | j
  · rw [hM] at hs; simp at hs; simp [hs]
  · rw [hM] at hs
    have hs' : src.getD i.val 0 = j.val + 1 := by simpa using hs
    rw [hs', if_neg (by omega), Nat.add_sub_cancel]
    exact hF j

lemma val_mxG (i : Fin n) : (rsem (extV x) (extV y)).val (mxG src i) = M.apply x i :=
  val_mG h (fun j => by simp [extV, j.isLt]) i

lemma posOf_src_of (i j : Fin n) (hj : M.src j = some i) : Number.posOf src (i.val + 1) = j.val := by
  have hl : j.val < src.length := h.len ▸ j.isLt
  have hj' : src[j.val] = i.val + 1 := by
    have := h.src j; rw [hj, List.getD_eq_getElem _ _ hl] at this; simpa using this
  have hmem : i.val + 1 ∈ src := hj' ▸ List.getElem_mem hl
  unfold Number.posOf
  have hk : List.idxOf (i.val + 1) src < src.length := List.idxOf_lt_length_iff.2 hmem
  have hget : src[List.idxOf (i.val + 1) src] = i.val + 1 := List.getElem_idxOf hk
  have hkn : List.idxOf (i.val + 1) src < n := h.len ▸ hk
  have := h.src ⟨_, hkn⟩
  simp only [List.getD_eq_getElem _ _ hk, hget] at this
  rcases hMk : M.src ⟨_, hkn⟩ with _ | i'
  · rw [hMk] at this; simp at this
  · rw [hMk] at this; simp at this
    have hii : i' = i := Fin.ext (by omega)
    subst hii
    have := M.inj _ _ _ hMk hj
    rw [Fin.ext_iff] at this; exact this

lemma posOf_src_none (i : Fin n) (hi : ∀ j, M.src j ≠ some i) :
    ¬ Number.posOf src (i.val + 1) < src.length := by
  intro hk
  unfold Number.posOf at hk
  have hget : src[List.idxOf (i.val + 1) src] = i.val + 1 := List.getElem_idxOf hk
  have hkn : List.idxOf (i.val + 1) src < n := h.len ▸ hk
  have := h.src ⟨_, hkn⟩
  simp only [List.getD_eq_getElem _ _ hk, hget] at this
  rcases hMk : M.src ⟨_, hkn⟩ with _ | i'
  · rw [hMk] at this; simp at this
  · rw [hMk] at this; simp at this
    exact hi _ (hMk.trans (congrArg some (Fin.ext (by omega))))

omit h in
lemma applyT_eq (v : Fin n → ℝ) (i : Fin n) :
    M.applyT v i = if h' : ∃ j, M.src j = some i then v h'.choose else 0 := by
  unfold Matching.applyT Matching.entry
  split_ifs with h'
  · rw [sum_eq_single h'.choose]
    · simp [h'.choose_spec]
    · intro k _ hk
      have : M.src k ≠ some i := fun hki => hk (M.inj _ _ _ hki h'.choose_spec)
      simp [this]
    · simp
  · push Not at h'; simp [h']

omit x y in
lemma val_tG {X Y : ℕ → ℝ} {F : ℕ → List Gate} {v : Fin n → ℝ}
    (hF : ∀ j : Fin n, (rsem X Y).val (F j) = v j) (i : Fin n) :
    (rsem X Y).val (tG src F i) = M.applyT v i := by
  rw [applyT_eq]
  unfold tG
  by_cases he : ∃ j, M.src j = some i
  · have hpj := posOf_src_of h i he.choose he.choose_spec
    have hp : Number.posOf src (i.val + 1) < src.length := by rw [hpj, h.len]; exact he.choose.isLt
    rw [if_pos hp, dif_pos he, hpj]
    exact hF _
  · rw [if_neg (posOf_src_none h i (by push Not at he; exact he)), dif_neg he]; simp

lemma val_mtG (i : Fin n) :
    (rsem (extV x) (extV y)).val (mtG src i) = M.applyT (y - x) i :=
  val_tG h (fun j => by
    rw [val_sub _ _ (fm_inY _) (fm_inX _), val_inY, val_inX]; simp [extV, j.isLt]) i

omit h in
lemma sum_range_fin (g : ℕ → ℝ) : ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range g n, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- **Exact evaluation of the payoff circuit.** -/
theorem payG_val (γ : QEnt) :
    (rsem (extV x) (extV y)).val (payG γ src) = payoff (qval γ : ℝ) M x y := by
  have hts : ∀ t ∈ (List.range src.length).map (termG src), Fm t := by simp [fm_termG]
  rw [payG, val_mul _ _ (fm_cst _) (fm_sumG hts), val_cst, val_sumG _ _ hts, List.map_map,
    h.len, sum_range_fin, payoff, dot]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp, termG]
  rw [val_mul _ _ (fm_bin (by norm_num) (fm_inY _) (fm_inX _)) (fm_mxG _ _),
    val_sub _ _ (fm_inY _) (fm_inX _), val_mxG h x y, val_inY, val_inX]
  simp [extV, i.isLt]

lemma length_gradG (γ : QEnt) : (gradG γ src).length = 2 * n := by
  simp [gradG, h.len]; ring

/-- **Exact evaluation of the gradient circuit**: coordinate `i` is `(∇ₓf)_i`, coordinate
`n + i` is `(∇_y f)_i`. -/
theorem gradG_val (γ : QEnt) (i : Fin n) :
    (rsem (extV x) (extV y)).val ((gradG γ src).getD i.val []) = gradX (qval γ : ℝ) M x y i ∧
    (rsem (extV x) (extV y)).val ((gradG γ src).getD (n + i.val) []) = gradY (qval γ : ℝ) M x i := by
  have hl : i.val < src.length := h.len ▸ i.isLt
  constructor
  · rw [gradG, List.getD_append _ _ _ _ (by simpa using hl), List.getD_eq_getElem _ _ (by simpa using hl),
      List.getElem_map, List.getElem_range, gxG, val_mul _ _ (fm_cst _)
      (fm_bin (by norm_num) (fm_mtG _ _) (fm_mxG _ _)), val_cst,
      val_sub _ _ (fm_mtG _ _) (fm_mxG _ _), val_mtG h x y, val_mxG h x y]
    simp [gradX]
  · rw [gradG, List.getD_append_right _ _ _ _ (by simp [h.len]),
      List.getD_eq_getElem _ _ (by simp [h.len]), List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range, h.len, Nat.add_sub_cancel_left]
    rw [gyG, val_mul _ _ (fm_cst _) (fm_mxG _ _), val_cst, val_mxG h x y]
    simp [gradY]

end Eval

/-! ### Multiplication depth -/

lemma depth_mG (src : List ℕ) {F : ℕ → List Gate} {k : ℕ} (hF : ∀ j, DepthLE k (F j)) (i : ℕ) :
    DepthLE k (mG src F i) := by
  unfold mG; split_ifs; exacts [depth_cst _ _, hF _]

lemma depth_tG (src : List ℕ) {F : ℕ → List Gate} {k : ℕ} (hF : ∀ j, DepthLE k (F j)) (i : ℕ) :
    DepthLE k (tG src F i) := by
  unfold tG; split_ifs; exacts [hF _, depth_cst _ _]

lemma depth_mxG (src : List ℕ) (i k : ℕ) : DepthLE k (mxG src i) := depth_mG src (depth_inX · k) i

lemma depth_mtG (src : List ℕ) (i k : ℕ) : DepthLE k (mtG src i) :=
  depth_tG src (fun _ => depth_bin (by norm_num) (by norm_num) (fm_inY _) (fm_inX _)
    (depth_inY _ _) (depth_inX _ _)) i

/-- The payoff circuit has multiplication depth `2`. -/
theorem payG_depth (γ : QEnt) (src : List ℕ) : DepthLE 2 (payG γ src) := by
  have hts : ∀ t ∈ (List.range src.length).map (termG src), Fm t := by simp [fm_termG]
  refine depth_mul (fm_cst _) (fm_sumG hts) (depth_cst _ _) (depth_sumG hts ?_)
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro i _
  exact depth_mul (fm_bin (by norm_num) (fm_inY _) (fm_inX _)) (fm_mxG _ _)
    (depth_bin (by norm_num) (by norm_num) (fm_inY _) (fm_inX _) (depth_inY _ _) (depth_inX _ _))
    (depth_mxG _ _ _)

/-- Every coordinate circuit of the gradient has multiplication depth `1`. -/
theorem gradG_depth (γ : QEnt) (src : List ℕ) : ∀ C ∈ gradG γ src, DepthLE 1 C := by
  intro C hC
  simp only [gradG, List.mem_append, List.mem_map, List.mem_range] at hC
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact depth_mul (fm_cst _) (fm_bin (by norm_num) (fm_mtG _ _) (fm_mxG _ _)) (depth_cst _ _)
      (depth_bin (by norm_num) (by norm_num) (fm_mtG _ _) (fm_mxG _ _) (depth_mtG _ _ _)
        (depth_mxG _ _ _))
  · exact depth_mul (fm_cst _) (fm_mxG _ _) (depth_cst _ _) (depth_mxG _ _ _)

/-! ### The builders are polynomial time -/

theorem poly_mG {α : Type} [Coded α] {F : α × ℕ → List Gate} (hF : Poly F) :
    Poly (fun p : α × List ℕ × ℕ => mG p.2.1 (fun j => F (p.1, j)) p.2.2) := by
  unfold mG
  have hj : Poly (fun p : α × List ℕ × ℕ => F (p.1, p.2.1.getD p.2.2 0 - 1)) :=
    hF.comp (fst.pair (Superstring.BitCode.Poly.sub.comp
      ((Circ.getDFnL 0 (fst.comp snd) (snd.comp snd)).pair (Superstring.BitCode.Poly.const 1))))
  exact GraphData.iteP (eqFn (Circ.getDFnL 0 (fst.comp snd) (snd.comp snd)) (Superstring.BitCode.Poly.const 0))
    (Superstring.BitCode.Poly.const _) hj

theorem poly_tG {α : Type} [Coded α] {F : α × ℕ → List Gate} (hF : Poly F) :
    Poly (fun p : α × List ℕ × ℕ => tG p.2.1 (fun j => F (p.1, j)) p.2.2) := by
  have hp : Poly (fun p : α × List ℕ × ℕ => Number.posOf p.2.1 (p.2.2 + 1)) :=
    (poly_posOf 0).comp ((fst.comp snd).pair (Superstring.BitCode.Poly.succ.comp (snd.comp snd)))
  unfold tG
  exact GraphData.iteP (ltFn hp (Superstring.BitCode.Poly.length.comp (fst.comp snd))) (hF.comp (fst.pair hp))
    (Superstring.BitCode.Poly.const _)

theorem poly_mxG : Poly (fun p : List ℕ × ℕ => mxG p.1 p.2) := by
  have := poly_mG (α := Unit) (F := fun p => inX p.2) (poly_inXFn snd)
  exact this.comp ((Superstring.BitCode.Poly.const ()).pair Superstring.BitCode.Poly.id)

theorem poly_mtG : Poly (fun p : List ℕ × ℕ => mtG p.1 p.2) := by
  have := poly_tG (α := Unit) (F := fun p => bin 4 (inY p.2) (inX p.2))
    (poly_binFn (Superstring.BitCode.Poly.const 4) (poly_inYFn snd) (poly_inXFn snd))
  exact this.comp ((Superstring.BitCode.Poly.const ()).pair Superstring.BitCode.Poly.id)

theorem poly_payG : Poly (fun p : QEnt × List ℕ => payG p.1 p.2) := by
  have ht : Poly (fun c : (QEnt × List ℕ) × ℕ => termG c.1.2 c.2) := by
    unfold termG
    exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_binFn (Superstring.BitCode.Poly.const 4) (poly_inYFn snd) (poly_inXFn snd))
      (poly_mxG.comp ((snd.comp fst).pair snd))
  unfold payG
  exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn fst)
    (poly_sumGFn (mapFn ht (Superstring.BitCode.Poly.range.comp (Superstring.BitCode.Poly.length.comp snd))))

theorem poly_gradG : Poly (fun p : QEnt × List ℕ => gradG p.1 p.2) := by
  have hx : Poly (fun c : (QEnt × List ℕ) × ℕ => gxG c.1.1 c.1.2 c.2) := by
    unfold gxG
    exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn (fst.comp fst))
      (poly_binFn (Superstring.BitCode.Poly.const 4) (poly_mtG.comp ((snd.comp fst).pair snd))
        (poly_mxG.comp ((snd.comp fst).pair snd)))
  have hy : Poly (fun c : (QEnt × List ℕ) × ℕ => gyG c.1.1 c.1.2 c.2) := by
    unfold gyG
    exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn (fst.comp fst))
      (poly_mxG.comp ((snd.comp fst).pair snd))
  unfold gradG
  exact Superstring.BitCode.Poly.append.comp ((mapFn hx (Superstring.BitCode.Poly.range.comp (Superstring.BitCode.Poly.length.comp snd))).pair
    (mapFn hy (Superstring.BitCode.Poly.range.comp (Superstring.BitCode.Poly.length.comp snd))))

end Lemmata.PolyhedralPPAD.MinMax
