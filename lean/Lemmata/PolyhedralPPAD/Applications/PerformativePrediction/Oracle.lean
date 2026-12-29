module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.CutRun

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rational vector codes and a residual oracle for the integer cut run

A vector is a list of signed binary numerators over a common positive binary denominator.
`Project` and `Eval` describe supplied programs at a fixed instance. The adapter computes
the difference *before* rounding. It normalizes the dyadic input, so an evaluator may depend
on the encoding of its rational arguments and need not be extensional on redundant codes.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace

abbrev Vec := List Word × List Bool
abbrev Frac := List Bool × List Bool

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ}
variable {β : Type}

/-- Meaning of a rational point in the chart. -/
structure Represents (b : OrthonormalBasis (Fin d) ℝ W) (u : Vec) (x : W) : Prop where
  len : u.1.length = d
  pos : 0 < bv u.2
  coord : ∀ i : Fin d, ⟪b i, x⟫ = (val (vAt u.1 i) : ℝ) / bv u.2

/-- Nonnegative rational parameters, without a lowest-terms requirement. -/
def Scalar (a : Frac) (r : ℝ) : Prop := 0 < bv a.2 ∧ r = (bv a.1 : ℝ) / bv a.2

lemma Scalar.nonneg {a : Frac} {r : ℝ} (h : Scalar a r) : 0 ≤ r := by
  rw [h.2]; positivity

def minus (u v : Vec) : Vec :=
  ((List.range u.1.length).map (fun i =>
    wadd (wmul (vAt u.1 i) (v.2, [])) (wneg (wmul (vAt v.1 i) (u.2, [])))),
    mulB u.2 v.2)

def scale (a : Frac) (u : Vec) : Vec :=
  ((List.range u.1.length).map (fun i => wmul (a.1, []) (vAt u.1 i)), mulB a.2 u.2)

def opposite (v : Vec) : Vec :=
  ((List.range v.1.length).map fun i => wneg (vAt v.1 i), v.2)

def plus (u v : Vec) : Vec := minus u (opposite v)

/-- Binary numerators over the dyadic grid, rounded towards minus infinity. -/
def roundDown (m : ℕ) (u : Vec) : List Word :=
  (List.range u.1.length).map fun i => wdivN (wmul (powBits m, []) (vAt u.1 i)) u.2

/-- Normalize the signed words before the first oracle call. -/
def point (n : ℕ) (Y : List Word) : Vec :=
  ((List.range Y.length).map fun i => wnorm (vAt Y i), powBits n)

section Poly
variable {α : Type} [Coded α]

@[fun_prop] theorem poly_minus {u v : α → Vec} (hu : Poly u) (hv : Poly v) :
    Poly (fun t => minus (u t) (v t)) := by
  unfold minus
  exact (poly_rangeMap (by fun_prop) (by fun_prop)).pair (by fun_prop)

@[fun_prop] theorem poly_opposite {u : α → Vec} (hu : Poly u) :
    Poly (fun t => opposite (u t)) := by
  unfold opposite
  exact (poly_rangeMap (by fun_prop) (by fun_prop)).pair (by fun_prop)

@[fun_prop] theorem poly_plus {u v : α → Vec} (hu : Poly u) (hv : Poly v) :
    Poly (fun t => plus (u t) (v t)) := by
  unfold plus; fun_prop

@[fun_prop] theorem poly_scale {a : α → Frac} {u : α → Vec} (ha : Poly a) (hu : Poly u) :
    Poly (fun t => scale (a t) (u t)) := by
  unfold scale
  exact (poly_rangeMap (by fun_prop) (by fun_prop)).pair (by fun_prop)

@[fun_prop] theorem poly_roundDown {m : α → ℕ} {u : α → Vec} (hm : Poly m) (hu : Poly u) :
    Poly (fun t => roundDown (m t) (u t)) := by
  unfold roundDown
  exact poly_rangeMap (by fun_prop) (by fun_prop)

@[fun_prop] theorem poly_point {n : α → ℕ} {Y : α → List Word} (hn : Poly n) (hY : Poly Y) :
    Poly (fun t => point (n t) (Y t)) := by
  unfold point
  exact (poly_rangeMap (by fun_prop) (by fun_prop)).pair (by fun_prop)

end Poly

variable {b : OrthonormalBasis (Fin d) ℝ W} {u v : Vec} {x y : W}

lemma Represents.sub (hu : Represents b u x) (hv : Represents b v y) :
    Represents b (minus u v) (x - y) := by
  have hp := hu.pos
  have hq := hv.pos
  refine ⟨by simp [minus, hu.len], by simp only [minus, bv_mulB]; positivity, fun i => ?_⟩
  rw [inner_sub_right, hu.coord i, hv.coord i]
  simp only [minus, hu.len, vAt_range i.2, val_add, val_neg, val_mul, val_Wnil, bv_mulB]
  push_cast
  field_simp
  ring

lemma Represents.add (hu : Represents b u x) (hv : Represents b v y) :
    Represents b (plus u v) (x + y) := by
  have hn : Represents b (opposite v) (-y) := by
    refine ⟨by simp [opposite, hv.len], hv.pos, fun i => ?_⟩
    simp [opposite, hv.len, vAt_range i.2, val_neg, hv.coord i, neg_div]
  simpa [plus] using hu.sub hn

lemma Represents.smul {a : Frac} {r : ℝ} (hu : Represents b u x) (ha : Scalar a r) :
    Represents b (scale a u) (r • x) := by
  have hp := hu.pos
  have hq := ha.1
  refine ⟨by simp [scale, hu.len], by simp only [scale, bv_mulB]; positivity, fun i => ?_⟩
  rw [inner_smul_right, hu.coord i, ha.2]
  simp only [scale, hu.len, vAt_range i.2, val_mul, val_Wnil, bv_mulB]
  push_cast
  rw [div_mul_div_comm]

noncomputable def grid (b : OrthonormalBasis (Fin d) ℝ W) (n : ℕ) (v : Fin d → ℤ) : W :=
  toW b (fun i => (v i : ℚ) / 2 ^ n)

lemma point_rep {Y : List Word} {z : Fin d → ℤ} (hz : RepV Y z) (n : ℕ) :
    Represents b (point n Y) (grid b n z) := by
  refine ⟨by simp [point, hz.1], by simp only [point, bv_powBits]; positivity, fun i => ?_⟩
  simp only [point, hz.1, vAt_range i.2, val_wnorm, hz.2 i, bv_powBits, grid, inner_toW]
  push_cast
  rfl

lemma roundDown_rep (hu : Represents b u x) (m : ℕ) :
    RepV (roundDown m u) (fun i => ⌊(2 : ℝ) ^ m * ⟪b i, x⟫⌋) := by
  refine ⟨by simp [roundDown, hu.len], fun i => ?_⟩
  simp only [hu.coord i, roundDown, hu.len, vAt_range i.2, val_wdivN, val_mul, val_Wnil, bv_powBits]
  rw [← Rat.floor_intCast_div_natCast, ← Rat.floor_cast (α := ℝ)]
  push_cast
  rw [mul_div_assoc]

lemma roundDown_err (hu : Represents b u x) (m : ℕ) {z : Fin d → ℤ}
    (hz : RepV (roundDown m u) z) : ‖grid b m z - x‖ ≤ d / 2 ^ m := by
  have he : dyad b m x = grid b m z := by
    refine eq_toW b fun i => ?_
    have hi := (hz.2 i).symm.trans ((roundDown_rep hu m).2 i)
    rw [inner_dyad, hi]
    push_cast
    rfl
  simpa only [he, Fintype.card_fin] using dyad_sub_le b m x

lemma wnorm_congr {x y : Word} (h : val x = val y) : wnorm x = wnorm y := by
  have aux {a b : Word} (he : val a = val b) (ha : 0 ≤ val a) :
      Circ.normB (lowBits a) = Circ.normB (lowBits b) := by
    have e : bv (lowBits a) = bv (lowBits b) := by
      exact_mod_cast (lowBits_ok a ha).trans (he.trans (lowBits_ok b (he ▸ ha)).symm)
    rw [← Circ.bitsL_NB, ← Circ.bitsL_NB, Circ.NB_eq, Circ.NB_eq, e]
  unfold wnorm
  simp only [wpos_iff, val_neg, h]
  split
  · exact Prod.ext rfl (aux (by rw [val_neg, val_neg, h]) (by rw [val_neg]; omega))
  · exact Prod.ext (aux h (by omega)) rfl

/-- A fixed reference encoding, used only in the mathematical specification. -/
def encode (z : Fin d → ℤ) : List Word := List.ofFn fun i => intW (z i)

lemma encode_rep (z : Fin d → ℤ) : RepV (encode z) z :=
  ⟨by simp [encode], fun i => by simp [vAt, encode, i.2]⟩

lemma point_eq {Y : List Word} {z : Fin d → ℤ} (hz : RepV Y z) (n : ℕ) :
    point n Y = point n (encode z) := by
  simp only [point, hz.1, (encode_rep z).1]
  refine Prod.ext (List.map_congr_left ?_) rfl
  intro i hi
  let j : Fin d := ⟨i, List.mem_range.mp hi⟩
  exact wnorm_congr ((hz.2 j).trans ((encode_rep z).2 j).symm)


/-- Specification of a supplied exact rational projection program. -/
def Project (b : OrthonormalBasis (Fin d) ℝ W) (Pc : β × Vec → Vec) (I : β) (P : W → W) :
    Prop := ∀ u x, Represents b u x → Represents b (Pc (I, u)) (P x)

/-- A rational approximation to a map, required only at feasible rational points. -/
def Eval (b : OrthonormalBasis (Fin d) ℝ W) (Sc : β × ℕ × Vec → Vec) (I : β)
    (X : Set W) (S : W → W) : Prop :=
  ∀ m u x, Represents b u x → x ∈ X →
    ∃ y, Represents b (Sc (I, m, u)) y ∧ ‖y - S x‖ ≤ 1 / 2 ^ m

abbrev Query (β : Type) := (β × ℕ × ℕ) × List Word

def residual (Pc : β × Vec → Vec) (Sc : β × ℕ × Vec → Vec) (t : Query β) : List Word :=
  let q := point t.1.2.1 t.2
  roundDown t.1.2.2 (minus q (Sc (t.1.1, t.1.2.2, Pc (t.1.1, q))))

theorem poly_residual [Coded β] {Pc : β × Vec → Vec} {Sc : β × ℕ × Vec → Vec}
    (hp : Poly Pc) (hs : Poly Sc) : Poly (residual Pc Sc) := by
  unfold residual; simp only; fun_prop

/-- The integer oracle determined by an arbitrary code program on reference inputs. -/
def answer (Gc : Query β → List Word) (I : β) (n m : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℤ :=
  val (vAt (Gc ((I, n, m), encode z)) i)

variable {Pc : β × Vec → Vec} {Sc : β × ℕ × Vec → Vec} {I : β} {X : Set W} {P S : W → W}

/-- The two premises of the code-level nonexpansive solver, with a single integer oracle
for all encodings. Projection is exact, evaluation costs one unit and rounding costs
`d` units of `2⁻ᵐ` in Euclidean norm. -/
theorem residual_spec (hp : Project b Pc I P) (hX : ∀ q, P q ∈ X) (hs : Eval b Sc I X S) :
    (∀ n m Y (z : Fin d → ℤ), RepV Y z →
      RepV (residual Pc Sc ((I, n, m), Y)) (answer (residual Pc Sc) I n m z)) ∧
    (∀ n m (z : Fin d → ℤ),
      ‖toW b (fun j => (answer (residual Pc Sc) I n m z j : ℚ) / 2 ^ m) -
        (toW b (fun i => (z i : ℚ) / 2 ^ n) -
          S (P (toW b (fun i => (z i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) := by
  have repY (n m : ℕ) (z : Fin d → ℤ) :
      RepV (residual Pc Sc ((I, n, m), encode z)) (answer (residual Pc Sc) I n m z) :=
    ⟨by simp [residual, roundDown, minus, point, (encode_rep z).1], fun _ => rfl⟩
  constructor
  · intro n m Y z hz
    unfold residual
    simp only [point_eq hz n]
    exact repY n m z
  · intro n m z
    have hq := point_rep (b := b) (encode_rep z) n
    obtain ⟨y, hy, he⟩ := hs m _ _ (hp _ _ hq) (hX _)
    have hr := roundDown_err (hq.sub hy) m (repY n m z)
    change ‖grid b m (answer (residual Pc Sc) I n m z) -
      (grid b n z - S (P (grid b n z)))‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (grid b n z - y) _).trans ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev (S _), add_div]
    exact add_le_add hr he

/-- Exact feasible output from the dyadic center returned by the solver. -/
def output (Pc : β × Vec → Vec) (t : β × ℕ × List Word) : Vec :=
  Pc (t.1, point t.2.1 t.2.2)

theorem poly_output [Coded β] (hp : Poly Pc) : Poly (output Pc) := by
  unfold output; fun_prop

theorem output_rep (hp : Project b Pc I P) {Y : List Word} {z : Fin d → ℤ} (hz : RepV Y z)
    (n : ℕ) : Represents b (output Pc (I, n, Y)) (P (grid b n z)) :=
  hp _ _ (point_rep hz n)

end Lemmata.PolyhedralPPAD.Performative.Oracle
