module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleBounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Integer cuts, objective values and row tests for the projection program

For query `u/v` and center `Y/2^n`, the subgradient is multiplied by `v 2^n`
and the cost by its square. Thus cuts, comparisons and active-row tests are exact.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace
noncomputable section

abbrev Data := Input × ℕ × ℕ

def unitW (n : ℕ) : Word := (powBits n, [])
def denom (u : Vec) : Word := (u.2, [])

def residualRow (R : Rows) (n : ℕ) (Y : List Word) (j : ℕ) :=
  wadd (dotW Y.length (row R j) Y) (wneg (wmul (unitW n) (rhs R j)))

def offset (u : Vec) (n : ℕ) (Y : List Word) (i : ℕ) :=
  wadd (wmul (denom u) (vAt Y i)) (wneg (wmul (unitW n) (vAt u.1 i)))

def penaltyW (R : Rows) (n : ℕ) (Y : List Word) :=
  wsumR R.length fun j =>
    if wpos (residualRow R n Y j) then residualRow R n Y j else zw

def score (t : Data) (Y : List Word) : Word :=
  let u := t.1.2
  let n := t.2.2
  wadd (wsumR Y.length fun i => wmul (offset u n Y i) (offset u n Y i))
    (wmul (wmul (unitW (1 + t.2.1 + n)) (wmul (denom u) (denom u))) (penaltyW t.1.1 n Y))

def normalW (R : Rows) (n : ℕ) (Y : List Word) (i : ℕ) :=
  wsumR R.length fun j =>
    if wpos (residualRow R n Y j) then vAt (row R j) i else zw

def cutW (t : Data) (Y : List Word) (i : ℕ) :=
  wadd (offset t.1.2 t.2.2 Y i)
    (wmul (wmul (unitW (t.2.1 + t.2.2)) (denom t.1.2)) (normalW t.1.1 t.2.2 Y i))

def cutter (z : Data × List Word) := (List.range z.2.length).map (cutW z.1 z.2)

/-- Test absolute row residual against `1/B²` by cross multiplication. -/
def tight (t : Data) (Y : List Word) (j : ℕ) : Bool :=
  !(wpos (wadd (wmul (unitW (2 * t.2.1)) (wabs (residualRow t.1.1 t.2.2 Y j)))
    (wneg (unitW t.2.2))))

def finish (t : Data) (Y : List Word) := recover t.1.1 t.1.2 (tight t Y)

section Poly
set_option maxHeartbeats 500000

variable {α : Type} [Coded α] {t : α → Data} {Y : α → List Word} {u : α → Vec}
variable {R : α → Rows} {n i j : α → ℕ}

@[fun_prop] theorem poly_unitW (hn : Poly n) : Poly (fun t => unitW (n t)) := by
  unfold unitW; fun_prop

@[fun_prop] theorem poly_denom (hu : Poly u) : Poly (fun t => denom (u t)) := by
  unfold denom; fun_prop

@[fun_prop] theorem poly_residualRow (hr : Poly R) (hn : Poly n) (hy : Poly Y) (hj : Poly j) :
    Poly (fun t => residualRow (R t) (n t) (Y t) (j t)) := by
  unfold residualRow; fun_prop

@[fun_prop] theorem poly_offset (hu : Poly u) (hn : Poly n) (hy : Poly Y) (hi : Poly i) :
    Poly (fun t => offset (u t) (n t) (Y t) (i t)) := by
  unfold offset; fun_prop

attribute [local irreducible] unitW denom residualRow offset

@[fun_prop] theorem poly_penaltyW (hr : Poly R) (hn : Poly n) (hy : Poly Y) :
    Poly (fun t => penaltyW (R t) (n t) (Y t)) := by
  unfold penaltyW
  refine poly_wsumR ?_ (Poly.length.comp hr)
  exact Poly.ite (poly_pos (poly_residualRow (hr.comp fst) (hn.comp fst) (hy.comp fst) snd))
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem poly_score (ht : Poly t) (hy : Poly Y) :
    Poly (fun s => score (t s) (Y s)) := by
  unfold score; simp only
  exact poly_add (poly_wsumR (by fun_prop) (by fun_prop)) (by fun_prop)

@[fun_prop] theorem poly_normalW (hr : Poly R) (hn : Poly n) (hy : Poly Y) (hi : Poly i) :
    Poly (fun t => normalW (R t) (n t) (Y t) (i t)) := by
  unfold normalW
  refine poly_wsumR ?_ (Poly.length.comp hr)
  exact Poly.ite (poly_pos (poly_residualRow (hr.comp fst) (hn.comp fst) (hy.comp fst) snd))
    (by fun_prop) (by fun_prop)

theorem poly_cutter : Poly cutter := by
  unfold cutter
  refine poly_rangeMap ?_ (by fun_prop)
  unfold cutW; fun_prop

@[fun_prop] theorem poly_finish (ht : Poly t) (hy : Poly Y) :
    Poly (fun s => finish (t s) (Y s)) := by
  unfold finish
  refine poly_recover (by fun_prop) (by fun_prop) ?_
  unfold tight
  have hr := poly_residualRow ((fst.comp (fst.comp ht)).comp fst)
    ((snd.comp (snd.comp ht)).comp fst) (hy.comp fst) (snd (α := α) (β := ℕ))
  exact Poly.not.comp (poly_pos (poly_add
    (poly_mul (poly_unitW (by fun_prop)) (poly_wabs hr)) (poly_neg (poly_unitW (by fun_prop)))))

end Poly

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {m d n k : ℕ} {R : Rows} {u : Vec} {Y : List Word} {z : Fin d → ℤ}
variable {b : OrthonormalBasis (Fin d) ℝ W} {q : W}

lemma grid_coord (b : OrthonormalBasis (Fin d) ℝ W) (n : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    ⟪b i, grid b n z⟫ = (z i : ℝ) / 2 ^ n := by
  rw [grid, inner_toW]; push_cast; rfl

lemma val_residualRow (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (n : ℕ)
    (hy : RepV Y z) (j : Fin m) : (val (residualRow R n Y j) : ℝ) =
      2 ^ n * slack (normals b R) (bound R) (grid b n z) j := by
  simp only [residualRow, hy.1, val_add, val_neg, val_mul, unitW, val_Wnil, bv_powBits,
    Int.cast_add, Int.cast_neg, Int.cast_mul, dotW_eq, slack_eq, bound]
  push_cast
  rw [mul_sub, sub_eq_add_neg, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy.2 i]
  simp only [normal, coords, grid_coord]
  field_simp

lemma active_test (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (n : ℕ)
    (hy : RepV Y z) (j : Fin m) :
    wpos (residualRow R n Y j) = true ↔ 0 < slack (normals b R) (bound R) (grid b n z) j := by
  rw [wpos_iff, ← Int.cast_pos (R := ℝ), val_residualRow b R n hy j, mul_pos_iff_of_pos_left
    (by positivity)]

lemma val_offset (hu : Represents b u q) (n : ℕ) (hy : RepV Y z) (i : Fin d) :
    (val (offset u n Y i) : ℝ) = bv u.2 * (2 : ℝ) ^ n * ⟪b i, grid b n z - q⟫ := by
  have := hu.pos
  simp only [offset, val_add, val_neg, val_mul, denom, unitW, val_Wnil, bv_powBits, hy.2 i,
    inner_sub_right, grid_coord, hu.coord i]
  push_cast; field_simp; ring

lemma val_penaltyW (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (n : ℕ) (hy : RepV Y z) :
    (val (penaltyW R n Y) : ℝ) =
      2 ^ n * ∑ j : Fin R.length, max (slack (normals b R) (bound R) (grid b n z) j) 0 := by
  rw [penaltyW, val_wsumR, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [val_residualRow b R n hy j, max_eq_left ((active_test b R n hy j).mp h).le]
  · rename_i h
    rw [max_eq_right (not_lt.mp (mt (active_test b R n hy j).mpr h))]
    simp

lemma val_score (hu : Represents b u q) (R : Rows) (k n : ℕ) (hy : RepV Y z) :
    (val (score ((R,u), k, n) Y) : ℝ) =
      (bv u.2 * (2 : ℝ)^n)^2 *
        cost (normals (m := R.length) b R) (bound R) q (2^k) (grid b n z) := by
  have he : ((val (wsumR Y.length fun i => wmul (offset u n Y i) (offset u n Y i))) : ℝ) =
      (bv u.2 * (2 : ℝ)^n)^2 * ‖grid b n z - q‖ ^ 2 := by
    rw [val_wsumR, hy.1, Int.cast_sum, ← real_inner_self_eq_norm_sq, ← coords_inner b,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_mul, Int.cast_mul, val_offset hu n hy i]
    unfold coords; ring
  simp only [score, val_add, Int.cast_add, he, val_mul, unitW, denom, val_Wnil, bv_powBits,
    Int.cast_mul, Int.cast_natCast, val_penaltyW b R n hy, cost]
  push_cast
  simp only [pow_add, pow_one]
  ring

lemma val_normalW (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (n : ℕ)
    (hy : RepV Y z) (i : Fin d) :
    (val (normalW R n Y i) : ℝ) =
    ⟪b i, ∑ j : Fin R.length, slope (normals b R) (bound R) (grid b n z) j⟫ := by
  rw [normalW, val_wsumR, Int.cast_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold slope
  by_cases h : wpos (residualRow R n Y j) = true
  · simp only [h, (active_test b R n hy j).mp h, ↓reduceIte]
    exact (congrFun (coords_sum b (normal R j)) i).symm
  · simp [h, mt (active_test b R n hy j).mpr h]

lemma val_cutW (hu : Represents b u q) (R : Rows) (k n : ℕ) (hy : RepV Y z) (i : Fin d) :
    (val (cutW ((R,u), k, n) Y i) : ℝ) =
      ⟪b i, (bv u.2 * (2 : ℝ)^n) •
        direction (normals (m := R.length) b R) (bound R) q (2^k) (grid b n z)⟫ := by
  simp only [cutW, val_add, Int.cast_add, val_offset hu n hy i, val_mul, unitW, denom,
    val_Wnil, bv_powBits, Int.cast_mul, Int.cast_natCast,
    val_normalW b R n hy i, direction, inner_smul_right, inner_add_right]
  push_cast
  rw [pow_add]
  ring

def integerCut (t : Data) (z : Fin d → ℤ) (i : Fin d) :=
  val (cutW t (encode z) i)

theorem cutter_rep (hu : Represents b u q) (R : Rows) (k n : ℕ) (Y : List Word)
    (z : Fin d → ℤ) (hy : RepV Y z) :
    RepV (cutter (((R,u), k, n), Y)) (integerCut ((R,u), k, n) z) := by
  refine ⟨by simp [cutter, hy.1], fun i => ?_⟩
  simp only [cutter, hy.1, vAt_range i.isLt, integerCut]
  exact_mod_cast (val_cutW hu R k n hy i).trans (val_cutW hu R k n (encode_rep z) i).symm

theorem integerCut_spec (hu : Represents b u q) (R : Rows) (k n : ℕ) (z : Fin d → ℤ) :
    (bv u.2 * (2 : ℝ)^n) •
      direction (normals (m := R.length) b R) (bound R) q (2^k) (grid b n z) =
    toW b (fun i => (integerCut ((R,u), k, n) z i : ℚ) / 2 ^ 0) := by
  refine eq_toW b fun i => ?_
  simpa [integerCut] using (val_cutW hu R k n (encode_rep z) i).symm

theorem tight_iff (b : OrthonormalBasis (Fin d) ℝ W) (R : Rows) (u : Vec)
    (k n : ℕ) (hy : RepV Y z) (j : Fin R.length) :
    tight ((R,u), k, n) Y j = true ↔
      |slack (normals b R) (bound R) (grid b n z) j| ≤ 1 / ((2 : ℝ)^k)^2 := by
  simp only [tight, Bool.not_eq_true', ← Bool.not_eq_true, wpos_iff, not_lt, val_add, val_mul,
    val_wabs, val_neg, unitW, val_Wnil, bv_powBits]
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  rw [val_residualRow b R n hy j, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^n),
    Nat.mul_comm 2 k, pow_mul]
  rw [le_div_iff₀ (by positivity)]
  have he (x : ℝ) : ((2 : ℝ)^k)^2 * (2^n * x) + -(2^n) =
      2^n * (x * (2^k)^2 - 1) := by ring
  rw [he, ← mul_zero ((2 : ℝ)^n), mul_le_mul_iff_right₀ (by positivity), sub_nonpos]

/-- Every low-cost center gives the exact answer after row tests and kernel projection. -/
theorem finish_spec {X : Set W} {P : W → W} (hr : Description b R X)
    (hp : ∀ x, P x ∈ X ∧ ∀ w ∈ X, ⟪x - P x, w - P x⟫ ≤ 0)
    (hu : Represents b u q) (hk : k = exponent (R,u)) (hy : RepV Y z)
    (hc : cost (normals (m := R.length) b R) (bound R) q (2^k) (grid b n z) ≤
      ‖P q - q‖ ^ 2 + 1 / ((2 : ℝ)^k)^6) :
    Represents b (finish ((R,u), k, n) Y) (P q) := by
  subst k
  obtain ⟨hb, ha⟩ := input_bounds hr hp hu
  exact ha _ fun j => (tight_iff b R u _ n hy j).trans (hb.identify hc j)

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
