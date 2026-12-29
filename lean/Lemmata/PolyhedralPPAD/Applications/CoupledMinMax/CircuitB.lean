module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Circuit

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: circuits for the saturated payoff of `thm:bounded`

Manuscript: `thm:bounded`, `f'(x,y) = (1/(2q²)) ∑_{i←j} (h(qyᵢ) − h(qxᵢ)) h(qxⱼ)` with the
saturation `h(t) = t − ½(t−1)₊² + ½(t−2)₊²` and its clipped derivative
`h'(t) = max(0, min(1, 2 − t))`.

The scale `q` enters as a binary number `qb` (constants `q`, `1/(2q²)`, `1/(2q)` as `QEnt`).
`satG qb e`, `dsatG qb e`: formulas for `h(q·e)`, `h'(q·e)` (**`val_satG`**, **`val_dsatG`**).
From a source list: **`bpayG qb src`**, **`bgradG qb src`** with exact evaluation to
`bpayoff`, `bgradX`, `bgradY` (**`bpayG_val`**, **`bgradG_val`**), multiplication depth `≤ 5`
(**`bpayG_depth`**, **`bgradG_depth`**) and `Poly` builders (**`poly_bpayG`**,
**`poly_bgradG`**).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB)
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Constants -/

/-- The integer `bv qb`. -/
def qE (qb : List Bool) : QEnt := ((false, qb), [true])
/-- `1/2`, `1`, `2`. -/
def hlfE : QEnt := ((false, [true]), [false, true])
def oneE : QEnt := ((false, [true]), [true])
def twoE : QEnt := ((false, [false, true]), [true])
/-- `1/(2q²)` and `1/(2q)`. -/
def c1E (qb : List Bool) : QEnt := ((false, [true]), mulB [false, true] (mulB qb qb))
def c2E (qb : List Bool) : QEnt := ((false, [true]), mulB [false, true] qb)

@[simp] lemma qval_qE (qb : List Bool) : (qval (qE qb) : ℝ) = bv qb := by simp [qE, qval]
@[simp] lemma qval_hlfE : (qval hlfE : ℝ) = 1 / 2 := by simp [hlfE, qval]
@[simp] lemma qval_oneE : (qval oneE : ℝ) = 1 := by simp [oneE, qval]
@[simp] lemma qval_twoE : (qval twoE : ℝ) = 2 := by simp [twoE, qval]
@[simp] lemma qval_c1E (qb : List Bool) : (qval (c1E qb) : ℝ) = 1 / (2 * (bv qb : ℝ) ^ 2) := by
  simp [c1E, qval, bv_mulB]; ring
@[simp] lemma qval_c2E (qb : List Bool) : (qval (c2E qb) : ℝ) = 1 / (2 * (bv qb : ℝ)) := by
  simp [c2E, qval, bv_mulB]

/-! ### Saturation formulas -/

/-- `q · e`. -/
def tqG (qb : List Bool) (e : List Gate) : List Gate := bin 5 (cst (qE qb)) e

/-- `u²`. -/
def sqG (u : List Gate) : List Gate := bin 5 u u

/-- `½ (t − c)₊²` for `t = q·e`. -/
def hingeG (qb : List Bool) (c : QEnt) (e : List Gate) : List Gate :=
  bin 5 (cst hlfE) (sqG (bin 6 (bin 4 (tqG qb e) (cst c)) (cst zq)))

/-- **`h(q·e)`**. -/
def satG (qb : List Bool) (e : List Gate) : List Gate :=
  bin 3 (bin 4 (tqG qb e) (hingeG qb oneE e)) (hingeG qb twoE e)

/-- **`h'(q·e)`**. -/
def dsatG (qb : List Bool) (e : List Gate) : List Gate :=
  bin 6 (cst zq) (bin 7 (cst oneE) (bin 4 (cst twoE) (tqG qb e)))

section Fm

variable {qb : List Bool} {e : List Gate}

lemma fm_tqG (he : Fm e) : Fm (tqG qb e) := fm_bin (by norm_num) (fm_cst _) he
lemma fm_sqG {u : List Gate} (hu : Fm u) : Fm (sqG u) := fm_bin (by norm_num) hu hu
lemma fm_hingeG (c : QEnt) (he : Fm e) : Fm (hingeG qb c e) :=
  fm_bin (by norm_num) (fm_cst _) (fm_sqG (fm_bin (by norm_num)
    (fm_bin (by norm_num) (fm_tqG he) (fm_cst _)) (fm_cst _)))
lemma fm_satG (he : Fm e) : Fm (satG qb e) :=
  fm_bin (by norm_num) (fm_bin (by norm_num) (fm_tqG he) (fm_hingeG _ he)) (fm_hingeG _ he)
lemma fm_dsatG (he : Fm e) : Fm (dsatG qb e) :=
  fm_bin (by norm_num) (fm_cst _) (fm_bin (by norm_num) (fm_cst _)
    (fm_bin (by norm_num) (fm_cst _) (fm_tqG he)))

variable (X Y : ℕ → ℝ)

lemma val_tqG (he : Fm e) : (rsem X Y).val (tqG qb e) = bv qb * (rsem X Y).val e := by
  rw [tqG, val_mul _ _ (fm_cst _) he, val_cst, qval_qE]

lemma val_hingeG (c : QEnt) (he : Fm e) :
    (rsem X Y).val (hingeG qb c e) = max (bv qb * (rsem X Y).val e - qval c) 0 ^ 2 / 2 := by
  have h1 : Fm (bin 4 (tqG qb e) (cst c)) := fm_bin (by norm_num) (fm_tqG he) (fm_cst c)
  rw [hingeG, val_mul _ _ (fm_cst _) (fm_sqG (fm_bin (by norm_num) h1 (fm_cst _))), sqG,
    val_mul _ _ (fm_bin (by norm_num) h1 (fm_cst _)) (fm_bin (by norm_num) h1 (fm_cst _)),
    val_max _ _ h1 (fm_cst _), val_sub _ _ (fm_tqG he) (fm_cst _), val_tqG _ _ he]
  simp; ring

/-- **The saturation formula evaluates to `h(q·e)`.** -/
theorem val_satG (he : Fm e) : (rsem X Y).val (satG qb e) = sat (bv qb * (rsem X Y).val e) := by
  rw [satG, val_add _ _ (fm_bin (by norm_num) (fm_tqG he) (fm_hingeG _ he)) (fm_hingeG _ he),
    val_sub _ _ (fm_tqG he) (fm_hingeG _ he), val_tqG _ _ he, val_hingeG _ _ _ he,
    val_hingeG _ _ _ he, sat]
  simp

/-- **The derivative formula evaluates to `h'(q·e)`.** -/
theorem val_dsatG (he : Fm e) : (rsem X Y).val (dsatG qb e) = dsat (bv qb * (rsem X Y).val e) := by
  rw [dsatG, val_max _ _ (fm_cst _) (fm_bin (by norm_num) (fm_cst _)
      (fm_bin (by norm_num) (fm_cst _) (fm_tqG he))),
    val_min _ _ (fm_cst _) (fm_bin (by norm_num) (fm_cst _) (fm_tqG he)),
    val_sub _ _ (fm_cst _) (fm_tqG he), val_tqG _ _ he, dsat]
  simp

lemma depth_tqG (he : DepthLE 0 e) (hf : Fm e) : DepthLE 1 (tqG qb e) :=
  depth_mul (fm_cst _) hf (depth_cst _ _) he

lemma depth_hingeG (c : QEnt) (he : DepthLE 0 e) (hf : Fm e) : DepthLE 3 (hingeG qb c e) := by
  have h1 : Fm (bin 6 (bin 4 (tqG qb e) (cst c)) (cst zq)) :=
    fm_bin (by norm_num) (fm_bin (by norm_num) (fm_tqG hf) (fm_cst _)) (fm_cst _)
  have d1 : DepthLE 1 (bin 6 (bin 4 (tqG qb e) (cst c)) (cst zq)) :=
    depth_bin (by norm_num) (by norm_num) (fm_bin (by norm_num) (fm_tqG hf) (fm_cst _)) (fm_cst _)
      (depth_bin (by norm_num) (by norm_num) (fm_tqG hf) (fm_cst _) (depth_tqG he hf)
        (depth_cst _ _)) (depth_cst _ _)
  exact depth_mul (fm_cst _) (fm_sqG h1) (depth_cst _ _) (depth_mul h1 h1 d1 d1)

/-- `h(q·e)` has multiplication depth `3` for an input or constant `e`. -/
lemma depth_satG (he : DepthLE 0 e) (hf : Fm e) : DepthLE 3 (satG qb e) :=
  depth_bin (by norm_num) (by norm_num) (fm_bin (by norm_num) (fm_tqG hf) (fm_hingeG _ hf))
    (fm_hingeG _ hf) (depth_bin (by norm_num) (by norm_num) (fm_tqG hf) (fm_hingeG _ hf)
      ((depth_tqG he hf).mono (by norm_num)) (depth_hingeG _ he hf)) (depth_hingeG _ he hf)

/-- `h'(q·e)` has multiplication depth `1` for an input or constant `e`. -/
lemma depth_dsatG (he : DepthLE 0 e) (hf : Fm e) : DepthLE 1 (dsatG qb e) :=
  depth_bin (by norm_num) (by norm_num) (fm_cst _) (fm_bin (by norm_num) (fm_cst _)
      (fm_bin (by norm_num) (fm_cst _) (fm_tqG hf))) (depth_cst _ _)
    (depth_bin (by norm_num) (by norm_num) (fm_cst _) (fm_bin (by norm_num) (fm_cst _) (fm_tqG hf))
      (depth_cst _ _) (depth_bin (by norm_num) (by norm_num) (fm_cst _) (fm_tqG hf) (depth_cst _ _)
        (depth_tqG he hf)))

end Fm

/-! ### The circuits of `thm:bounded` -/

/-- `h(q xⱼ)`, `h(q yⱼ)`. -/
def sxG (qb : List Bool) (j : ℕ) : List Gate := satG qb (inX j)
def syG (qb : List Bool) (j : ℕ) : List Gate := satG qb (inY j)

/-- The summand `(h(q yᵢ) − h(q xᵢ)) (M h(qx))ᵢ`. -/
def btermG (qb : List Bool) (src : List ℕ) (i : ℕ) : List Gate :=
  bin 5 (bin 4 (syG qb i) (sxG qb i)) (mG src (sxG qb) i)

/-- **The saturated payoff circuit.** -/
def bpayG (qb : List Bool) (src : List ℕ) : List Gate :=
  bin 5 (cst (c1E qb)) (sumG ((List.range src.length).map (btermG qb src)))

/-- `x`-block: `(1/(2q)) (h'(qxᵢ) (Mᵀ(h(qy) − h(qx)))ᵢ − h'(qxᵢ) (M h(qx))ᵢ)`. -/
def bgxG (qb : List Bool) (src : List ℕ) (i : ℕ) : List Gate :=
  bin 5 (cst (c2E qb))
    (bin 4 (bin 5 (dsatG qb (inX i)) (tG src (fun p => bin 4 (syG qb p) (sxG qb p)) i))
      (bin 5 (dsatG qb (inX i)) (mG src (sxG qb) i)))

/-- `y`-block: `(1/(2q)) h'(qyᵢ) (M h(qx))ᵢ`. -/
def bgyG (qb : List Bool) (src : List ℕ) (i : ℕ) : List Gate :=
  bin 5 (cst (c2E qb)) (bin 5 (dsatG qb (inY i)) (mG src (sxG qb) i))

/-- **The gradient circuit of the saturated payoff**, `x`-block first. -/
def bgradG (qb : List Bool) (src : List ℕ) : List (List Gate) :=
  (List.range src.length).map (bgxG qb src) ++ (List.range src.length).map (bgyG qb src)

section FmB

variable (qb : List Bool) (src : List ℕ)

lemma fm_sxG (j : ℕ) : Fm (sxG qb j) := fm_satG (fm_inX _)
lemma fm_syG (j : ℕ) : Fm (syG qb j) := fm_satG (fm_inY _)
lemma fm_dsub (j : ℕ) : Fm (bin 4 (syG qb j) (sxG qb j)) :=
  fm_bin (by norm_num) (fm_syG _ _) (fm_sxG _ _)
lemma fm_msx (i : ℕ) : Fm (mG src (sxG qb) i) := fm_mG src (fm_sxG qb) i
lemma fm_tsx (i : ℕ) : Fm (tG src (fun p => bin 4 (syG qb p) (sxG qb p)) i) :=
  fm_tG src (fm_dsub qb) i
lemma fm_btermG (i : ℕ) : Fm (btermG qb src i) := fm_bin (by norm_num) (fm_dsub _ _) (fm_msx _ _ _)
lemma fm_bpayG : Fm (bpayG qb src) := fm_bin (by norm_num) (fm_cst _) (fm_sumG (by simp [fm_btermG]))
lemma fm_bgx1 (i : ℕ) :
    Fm (bin 5 (dsatG qb (inX i)) (tG src (fun p => bin 4 (syG qb p) (sxG qb p)) i)) :=
  fm_bin (by norm_num) (fm_dsatG (fm_inX _)) (fm_tsx _ _ _)
lemma fm_bgx2 (i : ℕ) : Fm (bin 5 (dsatG qb (inX i)) (mG src (sxG qb) i)) :=
  fm_bin (by norm_num) (fm_dsatG (fm_inX _)) (fm_msx _ _ _)
lemma fm_bgy1 (i : ℕ) : Fm (bin 5 (dsatG qb (inY i)) (mG src (sxG qb) i)) :=
  fm_bin (by norm_num) (fm_dsatG (fm_inY _)) (fm_msx _ _ _)

end FmB

section EvalB

variable {n : ℕ} {src : List ℕ} {M : Matching (Fin n)} (h : SrcOK src M) (qb : List Bool)
  (x y : Fin n → ℝ)
include h

omit h in
lemma val_sxG (j : Fin n) :
    (rsem (extV x) (extV y)).val (sxG qb j) = satV (bv qb : ℝ) x j := by
  rw [sxG, val_satG _ _ (fm_inX _), val_inX]; simp [extV, satV]

omit h in
lemma val_syG (j : Fin n) :
    (rsem (extV x) (extV y)).val (syG qb j) = satV (bv qb : ℝ) y j := by
  rw [syG, val_satG _ _ (fm_inY _), val_inY]; simp [extV, satV]

lemma val_msx (i : Fin n) :
    (rsem (extV x) (extV y)).val (mG src (sxG qb) i) = M.apply (satV (bv qb : ℝ) x) i :=
  val_mG h (fun j => val_sxG qb x y j) i

lemma val_tsx (i : Fin n) :
    (rsem (extV x) (extV y)).val (tG src (fun p => bin 4 (syG qb p) (sxG qb p)) i) =
      M.applyT (satV (bv qb : ℝ) y - satV (bv qb : ℝ) x) i :=
  val_tG h (fun j => by
    rw [val_sub _ _ (fm_syG _ _) (fm_sxG _ _), val_syG, val_sxG]; rfl) i

/-- **Exact evaluation of the saturated payoff circuit.** -/
theorem bpayG_val :
    (rsem (extV x) (extV y)).val (bpayG qb src) = bpayoff (bv qb : ℝ) M x y := by
  have hts : ∀ t ∈ (List.range src.length).map (btermG qb src), Fm t := by simp [fm_btermG]
  rw [bpayG, val_mul _ _ (fm_cst _) (fm_sumG hts), val_cst, qval_c1E, val_sumG _ _ hts,
    List.map_map, h.len, sum_range_fin, bpayoff, dot]
  refine congrArg (fun t => 1 / (2 * (bv qb : ℝ) ^ 2) * t) (sum_congr rfl fun i _ => ?_)
  rw [Function.comp_apply, btermG, val_mul _ _ (fm_dsub _ _) (fm_msx _ _ _),
    val_sub _ _ (fm_syG _ _) (fm_sxG _ _), val_msx h, val_syG, val_sxG, Pi.sub_apply]

omit h in
lemma val_dsx (i : Fin n) :
    (rsem (extV x) (extV y)).val (dsatG qb (inX i)) = dsatV (bv qb : ℝ) x i := by
  rw [val_dsatG _ _ (fm_inX _), val_inX]; simp [extV, dsatV]

omit h in
lemma val_dsy (i : Fin n) :
    (rsem (extV x) (extV y)).val (dsatG qb (inY i)) = dsatV (bv qb : ℝ) y i := by
  rw [val_dsatG _ _ (fm_inY _), val_inY]; simp [extV, dsatV]

lemma length_bgradG : (bgradG qb src).length = 2 * n := by
  simp [bgradG, h.len]; ring

/-- **Exact evaluation of the saturated gradient circuit**: coordinate `i` is `(∇ₓf')_i`,
coordinate `n + i` is `(∇_y f')_i`. -/
theorem bgradG_val (i : Fin n) :
    (rsem (extV x) (extV y)).val ((bgradG qb src).getD i.val []) = bgradX (bv qb : ℝ) M x y i ∧
    (rsem (extV x) (extV y)).val ((bgradG qb src).getD (n + i.val) []) =
      bgradY (bv qb : ℝ) M x y i := by
  have hl : i.val < src.length := h.len ▸ i.isLt
  constructor
  · rw [bgradG, List.getD_append _ _ _ _ (by simpa using hl),
      List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range, bgxG,
      val_mul _ _ (fm_cst _) (fm_bin (by norm_num) (fm_bgx1 _ _ _) (fm_bgx2 _ _ _)), val_cst,
      val_sub _ _ (fm_bgx1 _ _ _) (fm_bgx2 _ _ _),
      val_mul _ _ (fm_dsatG (fm_inX _)) (fm_tsx _ _ _),
      val_mul _ _ (fm_dsatG (fm_inX _)) (fm_msx _ _ _), val_tsx h, val_msx h, val_dsx]
    simp [bgradX]
  · rw [bgradG, List.getD_append_right _ _ _ _ (by simp [h.len]),
      List.getD_eq_getElem _ _ (by simp [h.len]), List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range, h.len, Nat.add_sub_cancel_left]
    rw [bgyG, val_mul _ _ (fm_cst _) (fm_bgy1 _ _ _), val_cst,
      val_mul _ _ (fm_dsatG (fm_inY _)) (fm_msx _ _ _), val_msx h, val_dsy]
    simp [bgradY]

end EvalB

/-! ### Multiplication depth -/

lemma depth_sxG (qb : List Bool) (j : ℕ) : DepthLE 3 (sxG qb j) := depth_satG (depth_inX _ _) (fm_inX _)
lemma depth_syG (qb : List Bool) (j : ℕ) : DepthLE 3 (syG qb j) := depth_satG (depth_inY _ _) (fm_inY _)
lemma depth_dsub (qb : List Bool) (j : ℕ) : DepthLE 3 (bin 4 (syG qb j) (sxG qb j)) :=
  depth_bin (by norm_num) (by norm_num) (fm_syG _ _) (fm_sxG _ _) (depth_syG _ _) (depth_sxG _ _)

/-- The saturated payoff circuit has multiplication depth `5`. -/
theorem bpayG_depth (qb : List Bool) (src : List ℕ) : DepthLE 5 (bpayG qb src) := by
  have hts : ∀ t ∈ (List.range src.length).map (btermG qb src), Fm t := by simp [fm_btermG]
  refine depth_mul (fm_cst _) (fm_sumG hts) (depth_cst _ _) (depth_sumG hts ?_)
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro i _
  exact depth_mul (fm_dsub _ _) (fm_msx _ _ _) (depth_dsub _ _) (depth_mG src (depth_sxG qb) i)

/-- Every coordinate circuit of the saturated gradient has multiplication depth `5`. -/
theorem bgradG_depth (qb : List Bool) (src : List ℕ) : ∀ C ∈ bgradG qb src, DepthLE 5 C := by
  intro C hC
  simp only [bgradG, List.mem_append, List.mem_map, List.mem_range] at hC
  have hd : ∀ e, DepthLE 0 e → Fm e → DepthLE 3 (dsatG qb e) := fun e he hf =>
    (depth_dsatG he hf).mono (by norm_num)
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · refine depth_mul (fm_cst _) (fm_bin (by norm_num) (fm_bgx1 _ _ _) (fm_bgx2 _ _ _))
      (depth_cst _ _) (depth_bin (by norm_num) (by norm_num) (fm_bgx1 _ _ _) (fm_bgx2 _ _ _) ?_ ?_)
    · exact depth_mul (fm_dsatG (fm_inX _)) (fm_tsx _ _ _) (hd _ (depth_inX _ _) (fm_inX _))
        (depth_tG src (depth_dsub qb) i)
    · exact depth_mul (fm_dsatG (fm_inX _)) (fm_msx _ _ _) (hd _ (depth_inX _ _) (fm_inX _))
        (depth_mG src (depth_sxG qb) i)
  · exact depth_mul (fm_cst _) (fm_bgy1 _ _ _) (depth_cst _ _)
      (depth_mul (fm_dsatG (fm_inY _)) (fm_msx _ _ _) (hd _ (depth_inY _ _) (fm_inY _))
        (depth_mG src (depth_sxG qb) i))

/-! ### The builders are polynomial time -/

section PolyB

variable {α : Type} [Coded α]

@[fun_prop] theorem poly_qEFn {f : α → List Bool} (hf : Poly f) : Poly (fun a => qE (f a)) := by
  unfold qE; fun_prop
@[fun_prop] theorem poly_c1EFn {f : α → List Bool} (hf : Poly f) : Poly (fun a => c1E (f a)) := by
  unfold c1E; fun_prop
@[fun_prop] theorem poly_c2EFn {f : α → List Bool} (hf : Poly f) : Poly (fun a => c2E (f a)) := by
  unfold c2E; fun_prop

@[fun_prop] theorem poly_satGFn {q : α → List Bool} {e : α → List Gate} (hq : Poly q)
    (he : Poly e) : Poly (fun a => satG (q a) (e a)) := by
  unfold satG hingeG sqG tqG; fun_prop

@[fun_prop] theorem poly_dsatGFn {q : α → List Bool} {e : α → List Gate} (hq : Poly q)
    (he : Poly e) : Poly (fun a => dsatG (q a) (e a)) := by
  unfold dsatG tqG; fun_prop

end PolyB

theorem poly_bpayG : Poly (fun p : List Bool × List ℕ => bpayG p.1 p.2) := by
  have hm := poly_mG (α := List Bool) (F := fun p => sxG p.1 p.2) (by unfold sxG; fun_prop)
  have ht : Poly (fun c : (List Bool × List ℕ) × ℕ => btermG c.1.1 c.1.2 c.2) := by
    unfold btermG
    refine poly_binFn (Superstring.BitCode.Poly.const 5) ?_
      (hm.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))
    unfold syG sxG; fun_prop
  unfold bpayG
  exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn (poly_c1EFn fst))
    (poly_sumGFn (mapFn ht (Superstring.BitCode.Poly.range.comp
      (Superstring.BitCode.Poly.length.comp snd))))

theorem poly_bgradG : Poly (fun p : List Bool × List ℕ => bgradG p.1 p.2) := by
  have hm := poly_mG (α := List Bool) (F := fun p => sxG p.1 p.2) (by unfold sxG; fun_prop)
  have htt := poly_tG (α := List Bool) (F := fun p => bin 4 (syG p.1 p.2) (sxG p.1 p.2))
    (by unfold syG sxG; fun_prop)
  have hx : Poly (fun c : (List Bool × List ℕ) × ℕ => bgxG c.1.1 c.1.2 c.2) := by
    unfold bgxG
    refine poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn (poly_c2EFn (fst.comp fst)))
      (poly_binFn (Superstring.BitCode.Poly.const 4)
        (poly_binFn (Superstring.BitCode.Poly.const 5) (by fun_prop)
          (htt.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))))
        (poly_binFn (Superstring.BitCode.Poly.const 5) (by fun_prop)
          (hm.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))))
  have hy : Poly (fun c : (List Bool × List ℕ) × ℕ => bgyG c.1.1 c.1.2 c.2) := by
    unfold bgyG
    exact poly_binFn (Superstring.BitCode.Poly.const 5) (poly_cstFn (poly_c2EFn (fst.comp fst)))
      (poly_binFn (Superstring.BitCode.Poly.const 5) (by fun_prop)
        (hm.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))))
  unfold bgradG
  exact Superstring.BitCode.Poly.append.comp
    ((mapFn hx (Superstring.BitCode.Poly.range.comp (Superstring.BitCode.Poly.length.comp snd))).pair
      (mapFn hy (Superstring.BitCode.Poly.range.comp (Superstring.BitCode.Poly.length.comp snd))))

end Lemmata.PolyhedralPPAD.MinMax
