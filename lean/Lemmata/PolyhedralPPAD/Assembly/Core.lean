module

public import Lemmata.PolyhedralPPAD.Lookup.Rows
public import Lemmata.PolyhedralPPAD.Assembly.Lin
public import Lemmata.PolyhedralPPAD.Field.Logical

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The assembled row system: variables, equations, slot forms, directions

Manuscript: Section 8, "The logical comparison problem" and "Rows of arity three and
replicated ports".

The primary variables (`XV`) are the state blocks `x, y, t` (`x_i = 4 p − 2`, i.e. `x/2` is the
signed entry `2p − 1`), the free slots (`U = 2p − 1`), the variables of two lookup blocks and a
pinned one. The equations (`eqsT`) are those of the two lookups and `p₀ = 1`; the state and
free variables are constrained only by their bounds.

`Su`, `SU`, `T` are the slots and scalars of the field program as affine forms in the
variables; `inU_val` and `inS_val` identify their values with the inputs `inU`, `inS` of the
field calculation at the extracted logical point (`Xst`, `Ob`, `Uv`). `D` gives the direction
of every active entry (`eq:clipdir`): the program outputs for the state, `x/2` and `y/2` for the
primary lookup outputs, `L − U` for the free slots.
-/

open Finset Function

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Field Compiler
open Lemmata.PolyhedralPPAD (ndot dot)

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (nF : ℕ)

/-- The primary variables. -/
abbrev XV : Type :=
  (Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit) ⊕ (Fin nF × Fin 𝔈.m) ⊕ 𝔈.LkV ⊕ 𝔈.LkV ⊕ Unit

noncomputable instance instDecXV : DecidableEq (XV 𝔈 nF) :=
  @instDecidableEqSum _ _ inferInstance <| @instDecidableEqSum _ _ inferInstance <|
    @instDecidableEqSum _ _ (Enc.instDecLkV 𝔈) <|
      @instDecidableEqSum _ _ (Enc.instDecLkV 𝔈) inferInstance

noncomputable instance instFinXV : Fintype (XV 𝔈 nF) :=
  @instFintypeSum _ _ inferInstance <| @instFintypeSum _ _ inferInstance <|
    @instFintypeSum _ _ (Enc.instFinLkV 𝔈) <|
      @instFintypeSum _ _ (Enc.instFinLkV 𝔈) inferInstance

variable {𝔈 nF}

def xv (i : Fin 𝔈.m) : XV 𝔈 nF := Sum.inl (Sum.inl i)
def yv (i : Fin 𝔈.m) : XV 𝔈 nF := Sum.inl (Sum.inr (Sum.inl i))
def tv : XV 𝔈 nF := Sum.inl (Sum.inr (Sum.inr ()))
def uv (j : Fin nF) (i : Fin 𝔈.m) : XV 𝔈 nF := Sum.inr (Sum.inl (j, i))
def gp : XV 𝔈 nF := Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

variable (𝔈 nF)

/-- The two lookup blocks. -/
noncomputable def lk (b : Bool) : 𝔈.LkV ↪ XV 𝔈 nF :=
  if b then ⟨fun y => Sum.inr (Sum.inr (Sum.inr (Sum.inl y))), fun _ _ h => by simpa using h⟩
  else ⟨fun y => Sum.inr (Sum.inr (Sum.inl y)), fun _ _ h => by simpa using h⟩

/-- The pinned one. -/
noncomputable def pinF : EqFam (XV 𝔈 nF) where
  E := Unit
  lhs _ := {gp}
  rhs _ := none
  ne _ := singleton_nonempty _

/-- All equations. -/
noncomputable def eqsT : EqFam (XV 𝔈 nF) :=
  ((𝔈.eqs.map (lk 𝔈 nF false)).add (𝔈.eqs.map (lk 𝔈 nF true))).add (pinF 𝔈 nF)

variable {𝔈 nF}

lemma holds_eqsT (a : XV 𝔈 nF → ℝ) :
    (eqsT 𝔈 nF).Holds a ↔
      𝔈.eqs.Holds (a ∘ lk 𝔈 nF false) ∧ 𝔈.eqs.Holds (a ∘ lk 𝔈 nF true) ∧ a gp = 1 := by
  unfold eqsT
  rw [EqFam.holds_add, EqFam.holds_add, EqFam.holds_map, EqFam.holds_map, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h; simpa [pinF, EqFam.val] using h ()
  · intro h _; simpa [pinF, EqFam.val] using h

/-! ### The logical point carried by an assignment -/

/-- The state. -/
noncomputable def Xst (a : XV 𝔈 nF → ℝ) : St 𝔈.m :=
  mk (fun i => 4 * a (xv i) - 2) (fun i => 4 * a (yv i) - 2) (4 * a tv - 2)

/-- The point of lookup `b`. -/
noncomputable def Pb (a : XV 𝔈 nF → ℝ) (b : Bool) : 𝔈.Pt := Enc.toPt (a ∘ lk 𝔈 nF b)

/-- The outputs of lookup `b`. -/
noncomputable def Ob (a : XV 𝔈 nF → ℝ) (b : Bool) : LkOut 𝔈.m := (Pb a b).out

/-- The free slots. -/
def Uv (a : XV 𝔈 nF → ℝ) (j : Fin nF) (i : Fin 𝔈.m) : ℝ := 2 * a (uv j i) - 1

/-! ### Slot forms -/

/-- A sign as a rational. -/
noncomputable def sq (c : ℝ) : ℚ := if c = 1 then 1 else -1

lemma sq_cast {c : ℝ} (h : c = 1 ∨ c = -1) : ((sq c : ℚ) : ℝ) = c := by
  unfold sq; rcases h with h | h
  · simp [h]
  · rw [if_neg (by rw [h]; norm_num), h]; norm_num

/-- A primary output of lookup `b` as a form: `2p − 1`. -/
noncomputable def oF (b : Bool) (k : Fin 3) (i : Fin 𝔈.m) : LF (XV 𝔈 nF) :=
  LF.atom (lk 𝔈 nF b (Enc.vO (Sum.inl (k, i)) true)) 2 (-1)

/-- A flag of lookup `b` as a form. -/
noncomputable def fF (b s : Bool) : LF (XV 𝔈 nF) :=
  LF.atom (lk 𝔈 nF b (Enc.vO (Sum.inr s) true)) 1 0

variable (nF) in
/-- The array inputs as forms (`inU`). -/
noncomputable def Su (c₁ c₂ : Fin 𝔈.m → ℝ) : Fin NIN → Fin 𝔈.m → LF (XV 𝔈 nF) :=
  ![fun i => LF.atom (xv i) 4 (-2), fun i => LF.atom (yv i) 4 (-2), oF false 0, oF false 1,
    oF false 2, oF true 0, oF true 1, oF true 2, fun i => LF.cst (sq (c₁ i)),
    fun i => LF.cst (sq (c₂ i))]

variable (𝔈 nF) in
/-- The scalar inputs as forms (`inS`). -/
noncomputable def Ts : Fin NSC → LF (XV 𝔈 nF) :=
  ![fF false true, fF false false, fF true true, fF true false, LF.atom tv 4 (-2)]

variable (𝔈) in
/-- The free slots as forms. -/
noncomputable def SU (j : Fin nF) (i : Fin 𝔈.m) : LF (XV 𝔈 nF) := LF.atom (uv j i) 2 (-1)

lemma Ob_cb {a : XV 𝔈 nF → ℝ} {b : Bool} (h : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF b)) (k : Fin 3)
    (i : Fin 𝔈.m) : (oF b k i).val a =
      (if k = 0 then (Ob a b).cb i else if k = 1 then (Ob a b).cp i else (Ob a b).cm i) := by
  rw [oF, LF.val_atom]
  fin_cases k
  · simp only [Fin.zero_eta, if_true]; rw [Ob, Pb, Enc.out_cb h]; push_cast; simp only [Function.comp]; ring
  · simp only [Fin.mk_one, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    rw [Ob, Pb, Enc.out_cp h]; push_cast; simp only [Function.comp]; ring
  · simp only [show (⟨2, by norm_num⟩ : Fin 3) ≠ 0 by decide,
      show (⟨2, by norm_num⟩ : Fin 3) ≠ 1 by decide, if_false]
    rw [Ob, Pb, Enc.out_cm h]; push_cast; simp only [Function.comp]; ring

lemma Ob_f {a : XV 𝔈 nF → ℝ} {b : Bool} (h : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF b)) (s : Bool) :
    (fF b s).val a = (if s then (Ob a b).fp else (Ob a b).fm) := by
  rw [fF, LF.val_atom]
  cases s
  · simp only [Bool.false_eq_true, if_false]; rw [Ob, Pb, Enc.out_fm h]; push_cast; simp only [Function.comp]; ring
  · simp only [if_true]; rw [Ob, Pb, Enc.out_fp h]; push_cast; simp only [Function.comp]; ring

variable {vs : Γ.Label} (H : Γ.Recip vs)

/-- The code word of the source and of its successor. -/
noncomputable def cvs : Fin 𝔈.m → ℝ := (𝔈.toCode H).c (LocalGraph.toGraph H).vs
noncomputable def cws : Fin 𝔈.m → ℝ := (𝔈.toCode H).c (ws (LocalGraph.toGraph H))

theorem inU_val {a : XV 𝔈 nF → ℝ} (h1 : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF false))
    (h2 : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF true)) :
    (fun s i => (Su nF (cvs H) (cws H) s i).val a) =
      inU (𝔈.toCode H) (Ob a false) (Ob a true) (Xst a) := by
  have hs : ∀ v i, (𝔈.toCode H).c v i = 1 ∨ (𝔈.toCode H).c v i = -1 :=
    (𝔈.toCode H).sign
  funext s i
  fin_cases s
  · simp [Su, inU, Xst, LF.val_atom]; ring
  · simp [Su, inU, Xst, LF.val_atom]; ring
  · simpa [Su, inU] using Ob_cb h1 0 i
  · simpa [Su, inU] using Ob_cb h1 1 i
  · simpa [Su, inU] using Ob_cb h1 2 i
  · simpa [Su, inU] using Ob_cb h2 0 i
  · simpa [Su, inU] using Ob_cb h2 1 i
  · simpa [Su, inU] using Ob_cb h2 2 i
  · change (LF.cst (sq (cvs H i)) : LF (XV 𝔈 nF)).val a = cvs H i
    rw [LF.val_cst]; exact sq_cast (hs _ i)
  · change (LF.cst (sq (cws H i)) : LF (XV 𝔈 nF)).val a = cws H i
    rw [LF.val_cst]; exact sq_cast (hs _ i)

theorem inS_val {a : XV 𝔈 nF → ℝ} (h1 : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF false))
    (h2 : 𝔈.eqs.Holds (a ∘ lk 𝔈 nF true)) :
    (fun k => (Ts 𝔈 nF k).val a) = inS (Ob a false) (Ob a true) (Xst a) := by
  funext k
  fin_cases k
  · simpa [Ts, inS] using Ob_f h1 true
  · simpa [Ts, inS] using Ob_f h1 false
  · simpa [Ts, inS] using Ob_f h2 true
  · simpa [Ts, inS] using Ob_f h2 false
  · simp [Ts, inS, Xst, LF.val_atom]; ring

lemma SU_val (a : XV 𝔈 nF → ℝ) : (fun j i => (SU 𝔈 j i).val a) = Uv a := by
  funext j i; simp [SU, Uv, LF.val_atom]; ring

end Lemmata.PolyhedralPPAD.Asm
