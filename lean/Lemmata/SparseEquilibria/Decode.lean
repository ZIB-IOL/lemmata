module

public import Lemmata.SparseEquilibria.Histories

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The posterior bound and the good history (`app:exchange`, soundness and decoding)

For legal joint strategies (row `Legal P id`, column `Legal P Jm`, `Jm` linear with
`‖u‖_n ≤ 2‖Jm u‖_n`, `P` convex with a projection `Π`), every history `v = (ι, k, s, o)` gives a
`Score.Visit` (`histVisit`): joint weights `c_v μ(x,y) a^x_v b^y_v`, row vectors `x^x_v`, column
vectors `y^y_v`, the posteriors `x^{[y]}_v` (the field of `a^{[y]}`) and
`y^{[x]}_v = Σ_y μ(x,y) b^y_v y^y_v / Σ_y μ(x,y) b^y_v`, the prior `y^0_v` (same with `p_Y`), the
opposing fields `J y^{[x]}_v` of `b^{[x]}` and `J y^0_v` of `b^0`, and `r = Π_P(J y^0_v)`.

* `xp_mean`, `z0_eq`, `zX_eq`: the mixture fields are the weighted means, and `J` commutes with
  them (`b^0` has field `J y^0_v`, `b^{[x]}` has field `J y^{[x]}_v`).
* `mass_sum`: the masses sum to `H`; `cost_sum`: the costs sum to the left side of `eq:loss`;
  `info_sum`: the information terms sum to the left side of `eq:info`.
* `good_history`: if `9(6 C_L + 18·128 L) < H ρ²` there is a history with `y = y^0_v ∈ P`,
  `J y` the field of `b^0` there, and `‖y − Π_P(J y)‖_n ≤ ρ/3` (`Score.Visit.exists_good`);
  `good_history_legal` combines it with `eq_loss_legal`.
* `field_of_law`: the field of a law at a history is `16(q − 1/2)` for the branch ratio `q`
  (the decoder reads `J y^0_v` off the law of `b^0`); `decode_vi`: at the good history
  `⟨w − y, M y⟩_n ≤ 2ρ/3` for `w ∈ P` (`J = I + M`, `‖M y‖_n ≤ 1`).
* **`tables_sound`**: soundness and decoding of `thm:tables` for legal strategies: the candidate
  `Jinv(z)`, `z` the field of `b^0` at some history, is in `P` and solves the VI up to `2ρ/3`.
-/

open Real Finset
open scoped Classical RealInnerProductSpace
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

lemma wsum_pos {Z : Type*} [Fintype Z] {w f : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (hs : 0 < ∑ z, w z)
    (hf : ∀ z, 0 < f z) : 0 < ∑ z, w z * f z := by
  obtain ⟨z0, -, hz0⟩ := exists_pos_of_sum_zero_lt hs
  exact sum_pos' (fun z _ => mul_nonneg (hw z) (hf z).le) ⟨z0, mem_univ _, mul_pos hz0 (hf z0)⟩
where
  exists_pos_of_sum_zero_lt {w : Z → ℝ} (hs : 0 < ∑ z, w z) : ∃ z ∈ univ, 0 < w z := by
    by_contra h
    push Not at h
    have : ∑ z, w z ≤ 0 := sum_nonpos fun z _ => h z (mem_univ z)
    linarith

/-- A weighted mean, as a vector. -/
def wmean {Z : Type*} [Fintype Z] (w : Z → ℝ) (v : Z → Fin n → ℝ) : Fin n → ℝ :=
  (∑ z, w z)⁻¹ • ∑ z, w z • v z

lemma wmean_apply {Z : Type*} [Fintype Z] (w : Z → ℝ) (v : Z → Fin n → ℝ) (i : Fin n) :
    wmean w v i = (∑ z, w z * v z i) / ∑ z, w z := by
  unfold wmean
  simp [Finset.sum_apply, div_eq_inv_mul]

lemma wmean_scale {Z : Type*} [Fintype Z] {c : ℝ} (hc : c ≠ 0) (w : Z → ℝ) (v : Z → Fin n → ℝ) :
    wmean (fun z => c * w z) v = wmean w v := by
  funext i
  rw [wmean_apply, wmean_apply]
  simp_rw [mul_assoc]
  rw [← mul_sum, ← mul_sum, mul_div_mul_left _ _ hc]

lemma wmean_mul {Z : Type*} [Fintype Z] (w : Z → ℝ) (v : Z → Fin n → ℝ) (hs : ∑ z, w z ≠ 0) :
    (∑ z, w z) • wmean w v = ∑ z, w z • v z := by
  unfold wmean; rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

lemma wmean_mem {Z : Type*} [Fintype Z] {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) {w : Z → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hs : 0 < ∑ z, w z) {v : Z → Fin n → ℝ} (hv : ∀ z, v z ∈ P) :
    wmean w v ∈ P := by
  unfold wmean
  rw [smul_sum]
  simp_rw [smul_smul]
  exact hP.sum_mem (fun z _ => mul_nonneg (inv_nonneg.mpr hs.le) (hw z))
    (by rw [← mul_sum, inv_mul_cancel₀ hs.ne']) (fun z _ => hv z)

lemma wmean_map {Z : Type*} [Fintype Z] (Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (w : Z → ℝ)
    (v : Z → Fin n → ℝ) : Jm (wmean w v) = wmean w (fun z => Jm (v z)) := by
  unfold wmean; simp [map_sum, map_smul]

/-- The mixture field at a history is the weighted mean, as a vector. -/
lemma mix_z_wmean (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1)
    (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) :
    (ActionLaw.mix b w hw hs).z k (pre ι k) (pre mine k) (pre theirs k) =
      wmean (fun y => w y * reach ((b y).law ι) mine theirs k.val)
        (fun y => (b y).z k (pre ι k) (pre mine k) (pre theirs k)) := by
  funext i; rw [mix_z_hist, wmean_apply]

/-- `ipn` against the projection inequality. -/
lemma ipn_proj {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ} (hpr : IsProj P pr)
    {w : Fin n → ℝ} (hw : w ∈ P) (z : Fin n → ℝ) :
    ipn (w - pr z) (z - pr z) ≤ 0 := by
  have := (hpr z).2 w hw
  unfold ipn
  unfold dot at this
  exact div_nonpos_of_nonpos_of_nonneg (by simpa using this) (Nat.cast_nonneg n)

section Visit
variable {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ} {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
  (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)

/-- The data at the history `(ι, k, s, o)` (row-view signs). -/
def rα (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) : ℝ := reach ((row x).a.law ι) s o k.val
def cβ (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) : ℝ := reach ((col y).a.law ι) o s k.val
def Xv (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) : Fin n → ℝ :=
  (row x).S.x k (pre ι k) (pre s k) (pre o k)
def Yv (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) : Fin n → ℝ :=
  (col y).S.x k (pre ι k) (pre o k) (pre s k)
/-- `y^{[x]}_v`. -/
def ypv (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) : Fin n → ℝ :=
  wmean (fun y => J.μ x y * cβ col ι k s o y) (Yv col ι k s o)
/-- `y^0_v`. -/
def y0v (ι : Addr n H) (k : Fin H) (s o : Signs H) : Fin n → ℝ :=
  wmean (fun y => J.pY y * cβ col ι k s o y) (Yv col ι k s o)
/-- The field `x^{[y]}_v` of `a^{[y]}`. -/
def xpv (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) : Fin n → ℝ :=
  (condRow J (fun x => (row x).a) y).z k (pre ι k) (pre s k) (pre o k)
/-- The field of `b^{[x]}`. -/
def zXv (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) : Fin n → ℝ :=
  (condCol J (fun y => (col y).a) x).z k (pre ι k) (pre o k) (pre s k)
/-- The field of `b^0`. -/
def z0v (ι : Addr n H) (k : Fin H) (s o : Signs H) : Fin n → ℝ :=
  (avgCol J (fun y => (col y).a)).z k (pre ι k) (pre o k) (pre s k)

variable {J row col}

lemma rα_pos (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) : 0 < rα row ι k s o x :=
  (row x).a.reach_pos _ _ _ _ k.isLt.le
lemma cβ_pos (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) : 0 < cβ col ι k s o y :=
  (col y).a.reach_pos _ _ _ _ k.isLt.le

lemma muα_pos (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) :
    0 < ∑ x, J.μ x y * rα row ι k s o x :=
  wsum_pos (fun x => J.nonneg x y) (J.posY y) (rα_pos ι k s o)
lemma muβ_pos (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) :
    0 < ∑ y, J.μ x y * cβ col ι k s o y :=
  wsum_pos (fun y => J.nonneg x y) (J.posX x) (cβ_pos ι k s o)
lemma pYβ_pos (ι : Addr n H) (k : Fin H) (s o : Signs H) :
    0 < ∑ y, J.pY y * cβ col ι k s o y :=
  wsum_pos J.pY_nonneg (by rw [J.sum_pY]; norm_num) (cβ_pos ι k s o)

/-- The row posterior `x^{[y]}_v` is the weighted mean of the row vectors. -/
lemma xpv_eq (hrow : ∀ x, Legal P id (row x)) (ι : Addr n H) (k : Fin H) (s o : Signs H) (y : Y) :
    xpv J row ι k s o y = wmean (fun x => J.μ x y * rα row ι k s o x) (Xv row ι k s o) := by
  unfold xpv condRow condCol
  rw [mix_z_wmean]
  have e : (fun x => (row x).a.z k (pre ι k) (pre s k) (pre o k)) = Xv row ι k s o := by
    funext x; rw [(hrow x).field]; rfl
  simp only [e]
  have hp : J.swap.pX y ≠ 0 := (J.swap.posX y).ne'
  rw [← wmean_scale (inv_ne_zero hp) (fun x => J.μ x y * rα row ι k s o x)]
  congr 1
  funext x
  simp only [rα, Joint.swap]
  rw [div_eq_inv_mul]; ring

lemma z0v_eq (hcol : ∀ y, Legal P Jm (col y)) (ι : Addr n H) (k : Fin H) (s o : Signs H) :
    z0v J col ι k s o = Jm (y0v J col ι k s o) := by
  unfold z0v avgCol y0v
  rw [mix_z_wmean, wmean_map]
  congr 1
  funext y; rw [(hcol y).field]; rfl

lemma zXv_eq (hcol : ∀ y, Legal P Jm (col y)) (ι : Addr n H) (k : Fin H) (s o : Signs H) (x : X) :
    zXv J col ι k s o x = Jm (ypv J col ι k s o x) := by
  unfold zXv condCol ypv
  rw [mix_z_wmean, wmean_map]
  have hp : J.pX x ≠ 0 := (J.posX x).ne'
  rw [← wmean_scale (inv_ne_zero hp) (fun y => J.μ x y * cβ col ι k s o y)]
  congr 1
  · funext y; simp only [cβ]; rw [div_eq_inv_mul]; ring
  · funext y; rw [(hcol y).field]; rfl

variable (hPc : Convex ℝ P) (hpr : IsProj P pr) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
  (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y))
include hPc hpr hJ hrow hcol

variable (J) in
/-- The `Score.Visit` at a history. -/
def histVisit (ι : Addr n H) (k : Fin H) (s o : Signs H) :
    Score.Visit X Y (EuclideanSpace ℝ (Fin n)) where
  p := J.μ
  a := rα row ι k s o
  b := cβ col ι k s o
  s := cw n H k s o
  nn x y := mul_nonneg (mul_nonneg (mul_nonneg (cw_nonneg k s o) (J.nonneg x y))
    (rα_pos ι k s o x).le) (cβ_pos ι k s o y).le
  x x := eu (Xv row ι k s o x)
  y y := eu (Yv col ι k s o y)
  xp y := eu (xpv J row ι k s o y)
  yp x := eu (ypv J col ι k s o x)
  meanX y := by
    simp_rw [eu_smul, eu_sum]
    rw [xpv_eq hrow, wmean_mul _ _ (muα_pos ι k s o y).ne']
  meanY x := by
    simp_rw [eu_smul, eu_sum]
    unfold ypv
    rw [wmean_mul _ _ (muβ_pos ι k s o x).ne']
  u x := eu ((row x).S.t k (pre ι k) (pre s k) (pre o k))
  h x := (row x).S.h k (pre ι k) (pre s k) (pre o k)
  t y := eu ((col y).S.t k (pre ι k) (pre o k) (pre s k))
  g y := (col y).S.h k (pre ι k) (pre o k) (pre s k)
  y₀ := eu (y0v J col ι k s o)
  z₀ := eu (z0v J col ι k s o)
  z x := eu (zXv J col ι k s o x)
  r := eu (pr (z0v J col ι k s o))
  invertible x := by
    rw [norm_sub_rev (eu (zXv J col ι k s o x)), eu_sub, eu_sub, z0v_eq hcol, zXv_eq hcol,
      ← map_sub]
    exact hJ _
  proj x := by
    rw [eu_sub, eu_sub, inner_eu]
    exact ipn_proj hpr ((hrow x).mem _ _ _ _) _
  supportX x := by
    rw [inner_eu]; exact (hrow x).support _ _ _ _ _ ((hrow x).mem _ _ _ _)
  supportR x := by
    rw [inner_eu]; exact (hrow x).support _ _ _ _ _ (hpr _).1
  supportY y := by
    rw [inner_eu]
    refine (hcol y).support _ _ _ _ _ ?_
    rw [xpv_eq hrow]
    exact wmean_mem hPc (fun x => mul_nonneg (J.nonneg x y) (rα_pos ι k s o x).le)
      (muα_pos ι k s o y) (fun x => (hrow x).mem _ _ _ _)

/-- The histories. -/
abbrev Hist (n H : ℕ) := Addr n H × Fin H × Signs H × Signs H

variable (J) in
/-- The visit at a history, indexed by `Hist`. -/
def HV (v : Hist n H) : Score.Visit X Y (EuclideanSpace ℝ (Fin n)) :=
  histVisit J hPc hpr hJ hrow hcol v.1 v.2.1 v.2.2.1 v.2.2.2

end Visit

lemma sum_hist (f : Addr n H → Fin H → Signs H → Signs H → ℝ) :
    ∑ v : Hist n H, f v.1 v.2.1 v.2.2.1 v.2.2.2 = ∑ ι, ∑ k, ∑ s, ∑ o, f ι k s o := by
  simp only [Fintype.sum_prod_type]

lemma sum_hist_xy (g : Hist n H → X → Y → ℝ) :
    ∑ v, ∑ x, ∑ y, g v x y = ∑ x, ∑ y, ∑ v, g v x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `E_{a,b} Σ_v 1 = H`. -/
lemma visits_one (a b : ActionLaw n H) (hn : 0 < n) : visits a b (fun _ _ _ _ _ => 1) = H := by
  unfold visits avg HField.at
  have e (ι : Addr n H) : ∑ θ, ∑ φ, a.law ι θ * b.law ι φ * ∑ _k : Fin H, (1 : ℝ) = H := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show (∑ θ, ∑ φ, a.law ι θ * b.law ι φ * (H : ℝ)) =
        (∑ θ, a.law ι θ) * (∑ φ, b.law ι φ) * H by rw [sum_mul_sum, sum_mul]; simp_rw [sum_mul],
      a.sum_one, b.sum_one]
    ring
  simp_rw [e]
  rw [sum_const, card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have : (0 : ℝ) < (n : ℝ) ^ H := by positivity
  field_simp

/-- Play of a fixed row strategy against the column mixture given `X = x`. -/
lemma row_play (J : Joint X Y) (a : ActionLaw n H) (b : Y → ActionLaw n H) (x : X)
    (F : HField n H) :
    ∑ y, J.μ x y * visits a (b y) F = J.pX x * visits a (condCol J b x) F := by
  rw [condCol, visits_mix, mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := (J.posX x).ne'
  unfold Joint.pX at this ⊢
  field_simp

section Sums
variable {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ} {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
  {J : Joint X Y} {row : X → Strat n H} {col : Y → Strat n H}
  (hPc : Convex ℝ P) (hpr : IsProj P pr) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
  (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y))
include hPc hpr hJ hrow hcol

lemma wt_eq (v : Hist n H) (x : X) (y : Y) :
    (HV J hPc hpr hJ hrow hcol v).wt x y = J.μ x y * (cw n H v.2.1 v.2.2.1 v.2.2.2 *
      (reach ((row x).a.law v.1) v.2.2.1 v.2.2.2 v.2.1.val *
        reach ((col y).a.law v.1) v.2.2.2 v.2.2.1 v.2.1.val)) := by
  simp only [Score.Visit.wt, HV, histVisit, rα, cβ]; ring

/-- The masses sum to `H`. -/
theorem mass_sum (hn : 0 < n) : ∑ v, (HV J hPc hpr hJ hrow hcol v).mass = H := by
  simp only [Score.Visit.mass]
  simp_rw [wt_eq hPc hpr hJ hrow hcol]
  rw [sum_hist_xy]
  have e (x : X) (y : Y) : ∑ v : Hist n H, J.μ x y * (cw n H v.2.1 v.2.2.1 v.2.2.2 *
      (reach ((row x).a.law v.1) v.2.2.1 v.2.2.2 v.2.1.val *
        reach ((col y).a.law v.1) v.2.2.2 v.2.2.1 v.2.1.val)) = J.μ x y * H := by
    rw [← mul_sum, ← visits_one (row x).a (col y).a hn, visits_hist, sum_hist
      (fun ι k s o => cw n H k s o * (reach ((row x).a.law ι) s o k.val *
        reach ((col y).a.law ι) o s k.val))]
    simp only [HField.at, mul_one]
  simp_rw [e]
  simp_rw [← sum_mul]
  rw [J.total, one_mul]

/-- The costs sum to the left side of `eq:loss`. -/
theorem cost_sum :
    ∑ v, (HV J hPc hpr hJ hrow hcol v).cost =
      (∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y)) := by
  set B := fun y => (col y).a
  set A := fun x => (row x).a
  simp only [Score.Visit.cost]
  simp_rw [wt_eq hPc hpr hJ hrow hcol]
  rw [sum_hist_xy]
  have hl (v : Hist n H) (x : X) (y : Y) : (HV J hPc hpr hJ hrow hcol v).losses x y =
      (lossField (row x).S (condCol J B x)).at v.1 v.2.2.1 v.2.2.2 v.2.1 +
        (lossField (col y).S (condRow J A y)).at v.1 v.2.2.2 v.2.2.1 v.2.1 := by
    simp only [Score.Visit.losses, HV, histVisit, loss_eu]
    rfl
  simp_rw [hl]
  have e (x : X) (y : Y) : ∑ v : Hist n H, J.μ x y * (cw n H v.2.1 v.2.2.1 v.2.2.2 *
      (reach ((row x).a.law v.1) v.2.2.1 v.2.2.2 v.2.1.val *
        reach ((col y).a.law v.1) v.2.2.2 v.2.2.1 v.2.1.val)) *
      ((lossField (row x).S (condCol J B x)).at v.1 v.2.2.1 v.2.2.2 v.2.1 +
        (lossField (col y).S (condRow J A y)).at v.1 v.2.2.2 v.2.2.1 v.2.1) =
      J.μ x y * visits (A x) (B y) (lossField (row x).S (condCol J B x)) +
        J.μ x y * visits (B y) (A x) (lossField (col y).S (condRow J A y)) := by
    rw [visits_hist, visits_hist_swap, ← sum_hist, ← sum_hist, mul_sum, mul_sum, ← sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [e, sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => row_play J (A x) B x _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => row_play J.swap (B y) A y _

/-- The information terms sum to the left side of `eq:info`. -/
theorem info_sum :
    ∑ v, (HV J hPc hpr hJ hrow hcol v).info =
      ∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (sqField (condCol J (fun y => (col y).a) x) (avgCol J (fun y => (col y).a))) := by
  set B := fun y => (col y).a
  simp only [Score.Visit.info]
  simp_rw [wt_eq hPc hpr hJ hrow hcol]
  rw [sum_hist_xy]
  have hl (v : Hist n H) (x : X) : (HV J hPc hpr hJ hrow hcol v).err x =
      (sqField (condCol J B x) (avgCol J B)).at v.1 v.2.2.1 v.2.2.2 v.2.1 := by
    simp only [Score.Visit.err, HV, histVisit, norm_eu_sub_sq]
    rfl
  simp_rw [hl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← row_play J (row x).a B x]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [visits_hist, ← sum_hist, mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

end Sums

/-- `y^0_v ∈ P`. -/
lemma y0v_mem {P : Set (Fin n → ℝ)} {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hPc : Convex ℝ P)
    {J : Joint X Y} {col : Y → Strat n H} (hcol : ∀ y, Legal P Jm (col y))
    (ι : Addr n H) (k : Fin H) (s o : Signs H) : y0v J col ι k s o ∈ P :=
  wmean_mem hPc (fun y => mul_nonneg (J.pY_nonneg y) (cβ_pos ι k s o y).le) (pYβ_pos ι k s o)
    (fun y => (hcol y).mem _ _ _ _)

/-- The good history: a loss budget `C` with `9(6C + 18·128 L) < H ρ²` forces a history where
`y = y^0_v ∈ P`, whose image `J y` is the field of `b^0` there, satisfies
`‖y − Π_P(J y)‖_n ≤ ρ/3`. -/
theorem good_history {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {J : Joint X Y} {row : X → Strat n H}
    {col : Y → Strat n H} (hPc : Convex ℝ P) (hpr : IsProj P pr)
    (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖) (hrow : ∀ x, Legal P id (row x))
    (hcol : ∀ y, Legal P Jm (col y)) (hn : 0 < n) {C L ρ : ℝ} (hρ : 0 < ρ)
    (hC : (∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y)) ≤ C)
    (hL : J.mutualInfo ≤ L) (hH : 9 * (6 * C + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, y0v J col ι k s o ∈ P ∧ Jm (y0v J col ι k s o) = z0v J col ι k s o ∧
      ‖eu (y0v J col ι k s o) - eu (pr (Jm (y0v J col ι k s o)))‖ ≤ ρ / 3 := by
  have hi : ∑ v, (HV J hPc hpr hJ hrow hcol v).info ≤ 128 * L := by
    rw [info_sum]
    exact (eq_info J (fun x => (row x).a) (fun y => (col y).a) hn).trans (by linarith)
  obtain ⟨v, hv⟩ := Score.Visit.exists_good (HV J hPc hpr hJ hrow hcol) hρ
    (mass_sum hPc hpr hJ hrow hcol hn) (by rw [cost_sum]; exact hC) hi hH
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, y0v_mem hPc hcol _ _ _ _, (z0v_eq hcol _ _ _ _).symm, ?_⟩
  rw [← z0v_eq hcol]
  exact hv

/-- Soundness of `thm:tables` up to decoding: legal joint strategies with `gap ≤ 1` against all
legal deviations and `I(X;Y) ≤ L`, with `H ρ² > 9(6 C_L + 18·128 L)`, `C_L = (2L+1+2η₀)/c`,
have a history where `y = y^0_v ∈ P` (with `J y` the field of `b^0`) satisfies
`‖y − Π_P(J y)‖_n ≤ ρ/3`. -/
theorem good_history_legal {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hPc : Convex ℝ P) (hpr : IsProj P pr) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
    (hJP : ∀ x ∈ P, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)
    (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y)) {L ρ : ℝ} (hρ : 0 < ρ)
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ σ τ : Strat n H, Legal P id σ → Legal P Jm τ →
      (∑ y, J.pY y * payoff σ (col y)) + (∑ x, J.pX x * payoff τ (row x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, y0v J col ι k s o ∈ P ∧ Jm (y0v J col ι k s o) = z0v J col ι k s o ∧
      ‖eu (y0v J col ι k s o) - eu (pr (Jm (y0v J col ι k s o)))‖ ≤ ρ / 3 :=
  good_history hPc hpr hJ hrow hcol hn hρ
    (eq_loss_legal (Jm := Jm) hP hpr hJP hn J row col hrow hcol hL hgap) hL hH

/-! Decoding. -/

/-- The decoder's read-out: the field of an action law at a history is determined by the law,
as `16 (q − 1/2)` for the branch ratio `q = P(prefix ∧ plus) / P(prefix)`. -/
theorem field_of_law (b : ActionLaw n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) :
    b.z.at ι mine theirs k = 16 * ((∑ θ, if Agrees θ mine theirs k.val ∧
      θ k (pre theirs k) = true then b.law ι θ else 0) / reach (b.law ι) mine theirs k.val -
        1 / 2) := by
  have hr := b.reach_pos ι mine theirs k.val k.isLt.le
  rw [b.plus, mul_div_cancel_left₀ _ hr.ne']
  unfold prob; ring

/-- The VI bound at a good history: if `y ∈ P`, `J y = y + M y`, `‖M y‖_n ≤ 1` and
`‖y − Π_P(J y)‖_n ≤ ρ/3`, then `⟨w − y, M y⟩_n ≤ 2ρ/3` for every `w ∈ P ⊆ [0,1]^n`. -/
theorem decode_vi {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj P pr) {y My : Fin n → ℝ} {ρ : ℝ}
    (hM : ‖eu My‖ ≤ 1) (hnear : ‖eu y - eu (pr (y + My))‖ ≤ ρ / 3)
    {w : Fin n → ℝ} (hw : w ∈ P) : ipn (w - y) My ≤ 2 * ρ / 3 := by
  set r := pr (y + My)
  have hr : r ∈ P := (hpr _).1
  have hproj := ipn_proj hpr hw (y + My)
  -- `‖w − r‖_n ≤ 1`
  have hwr : ‖eu w - eu r‖ ≤ 1 := by
    have h2 : ‖eu w - eu r‖ ^ 2 ≤ 1 := by
      rw [norm_eu_sub_sq]
      unfold sqn
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      rw [div_le_one (by positivity)]
      calc ∑ i, (w i - r i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by
            have := hP w hw i; have := hP r hr i
            nlinarith
        _ = n := by simp
    nlinarith [norm_nonneg (eu w - eu r)]
  have e1 : ipn (w - y) My = ⟪eu w - eu r, eu My⟫ + ⟪eu r - eu y, eu My⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel, eu_sub, inner_eu]
  have e2 : ipn (w - r) (y + My - r) = ⟪eu w - eu r, eu My⟫ - ⟪eu w - eu r, eu r - eu y⟫ := by
    rw [← inner_sub_right, eu_sub, eu_sub, eu_sub, inner_eu]
    congr 1; abel
  rw [e2] at hproj
  have c1 := real_inner_le_norm (eu w - eu r) (eu r - eu y)
  have c2 := real_inner_le_norm (eu r - eu y) (eu My)
  rw [norm_sub_rev (eu r)] at c1 c2
  have hd := norm_nonneg (eu y - eu r)
  have m1 := mul_le_mul_of_nonneg_right hwr hd
  have m2 := mul_le_mul_of_nonneg_right hM hd
  rw [e1]
  linarith

/-- **Soundness and decoding of `thm:tables`.** Legal joint strategies with `gap ≤ 1` against all
legal deviations and `I(X;Y) ≤ L`, `H ρ² > 9(6 C_L + 18·128 L)`: at some history the decoder's
candidate `y = Jinv(z)`, `z` the field of `b^0` there (read off the law of `b^0` by
`field_of_law`), lies in `P` and solves the VI up to `2ρ/3`: `⟨w − y, M y⟩_n ≤ 2ρ/3` for `w ∈ P`.
Here `J = I + M` is linear with `‖u‖_n ≤ 2‖J u‖_n`, `Jinv ∘ J = id` (the manuscript's `I − M`),
`J(P) ⊆ [0,2]^n`, `‖M y‖_n ≤ 1` on `P`. -/
theorem tables_sound {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {M Jinv : (Fin n → ℝ) → Fin n → ℝ}
    (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hPc : Convex ℝ P) (hpr : IsProj P pr)
    (hJM : ∀ u, Jm u = u + M u) (hJ : ∀ u, ‖eu u‖ ≤ 2 * ‖eu (Jm u)‖)
    (hinv : ∀ u, Jinv (Jm u) = u) (hM : ∀ y ∈ P, ‖eu (M y)‖ ≤ 1)
    (hJP : ∀ x ∈ P, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)
    (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y)) {L ρ : ℝ} (hρ : 0 < ρ)
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ σ τ : Strat n H, Legal P id σ → Legal P Jm τ →
      (∑ y, J.pY y * payoff σ (col y)) + (∑ x, J.pX x * payoff τ (row x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, Jinv (z0v J col ι k s o) ∈ P ∧
      ∀ w ∈ P, ipn (w - Jinv (z0v J col ι k s o)) (M (Jinv (z0v J col ι k s o))) ≤ 2 * ρ / 3 := by
  obtain ⟨ι, k, s, o, hmem, hz, hnear⟩ := good_history_legal hP hPc hpr hJ hJP hn J row col
    hrow hcol hρ hL hgap hH
  refine ⟨ι, k, s, o, ?_⟩
  rw [← hz, hinv]
  refine ⟨hmem, fun w hw => decode_vi hP hpr (hM _ hmem) ?_ hw⟩
  rw [← hJM]; exact hnear

end Lemmata.SparseEquilibria.Exchange
