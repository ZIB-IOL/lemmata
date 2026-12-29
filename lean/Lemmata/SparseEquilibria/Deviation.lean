module

public import Lemmata.SparseEquilibria.Loss
public import Lemmata.PolyhedralPPAD.Basic.Membership

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Legal strategies and the deviations of `eq:loss`

`Legal P A σ`: the constraints of `app:exchange` and `app:score` on a strategy bundle, for a
player whose sign field is `A` of its score vector (`A = id` for the row player, `A = J` for the
column player):
* density `2^{k_H}·law ≥ 2^{-k_H-1}`, i.e. `law ≥ 2^{-2k_H-1}` (the upper bound `2^{k_H}` is
  automatic for a law);
* sign field `a.z_v = A(x_v)` with `x_v ∈ P` at every history;
* boxes `t_v ∈ [−3,3]^n`, `h_v ≤ 4`, and `eq:support` `h_v ≥ ⟨w, t_v⟩_n` for `w ∈ P`;
* `d_w ≥ 2^{-2k_H-2}` on the cell `F_w`.
The implemented scores are only required to be at most the exact scores (`Impl`); the line
bounds and the LP form of `eq:support` are the representation.

`deviation`: against an opposing law `b` with `law ≥ 2^{-2k_H-1}` and field in `[0,2]^n`, for
`P ⊆ [0,1]^n` with a projection `Π` and `A` mapping `P` into `[0,2]^n`, there is a legal
strategy attaining `eq:lower`, `⟨U_impl, b⟩ ≥ Ent(b) − η₀`: realize the field `A(Π_P(z_v))`,
take the tight scorer with score vector `Π_P(z_v)` and the rational lines.

`mix_lower`, `mix_z_mem`: mixtures keep the density lower bound and a box for the field, so the
averages `b^0`, `a^0` of legal strategies qualify (`avg_ok`). `eq_loss_legal`: `eq:loss` for
legal strategies with `gap ≤ 1` against legal deviations.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- The density lower bound `2^{-k_H-1}` as a bound on the law: `2^{-2k_H-1}`. -/
def lawLow (H : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1) + 1)

/-- The lower bound `2^{-2k_H-2}` on the entries of `d_w`. -/
def dLow (H : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1) + 2)

lemma lawLow_pos : 0 < lawLow H := by unfold lawLow; positivity
lemma lawLow_le_one : lawLow H ≤ 1 := by unfold lawLow; exact pow_le_one₀ (by norm_num) (by norm_num)
lemma dLow_le_lawLow : dLow H ≤ lawLow H := by
  unfold dLow lawLow; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
lemma dLow_pos : 0 < dLow H := by unfold dLow; positivity
lemma dLow_le_one : dLow H ≤ 1 := dLow_le_lawLow.trans lawLow_le_one

/-- The constraints on a strategy bundle (sign field `A(x_v)`). -/
structure Legal (P : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Fin n → ℝ) (σ : Strat n H) : Prop where
  density : ∀ ι θ, lawLow H ≤ σ.a.law ι θ
  field : ∀ k ι s o, σ.a.z k ι s o = A (σ.S.x k ι s o)
  mem : ∀ k ι s o, σ.S.x k ι s o ∈ P
  tbox : ∀ k ι s o i, |σ.S.t k ι s o i| ≤ 3
  hbox : ∀ k ι s o, σ.S.h k ι s o ≤ 4
  support : ∀ k ι s o, ∀ w ∈ P, ipn w (σ.S.t k ι s o) ≤ σ.S.h k ι s o
  dlow : ∀ ι w φ, chi w φ = 1 → dLow H ≤ σ.S.d ι w φ

/-- The rational line families used by the deviations (fixed by `H`); the remaining logarithm is
approximated on `[2^{-2k_H-2}, N+1]`, which contains `|F_w| d_w(Θ)` for every legal `d_w`. -/
def devLines (H : ℕ) : ScoreLines (eta0 / (2 * H + 1)) (dLow H) (Fintype.card (Table H) + 1) :=
  Classical.choice (exists_paper_lines dLow_pos dLow_le_one)

section Dev
variable (P : Set (Fin n → ℝ)) (pr : (Fin n → ℝ) → Fin n → ℝ) (A : (Fin n → ℝ) → Fin n → ℝ)

/-- The projected field `r_v = Π_P(z_v)` of the opposing law. -/
def projField (b : ActionLaw n H) : HField n H := fun k ι s o i => pr (b.z k ι o s) i

variable {P pr A}

lemma abs_le_four {u : ℝ} (h : 0 ≤ u ∧ u ≤ 2) : |u| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩

variable (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj P pr)
  (hA : ∀ x ∈ P, ∀ i, 0 ≤ A x i ∧ A x i ≤ 2)
include hP hpr hA

lemma proj_mem01 (b : ActionLaw n H) (k : Fin H) (ι : Fin k → Fin n) (s o : Fin k → Bool) (i : Fin n) :
    0 ≤ projField pr b k ι s o i ∧ projField pr b k ι s o i ≤ 1 :=
  hP _ (hpr _).1 i

lemma devField_mem (b : ActionLaw n H) (k : Fin H) (ι : Fin k → Fin n) (s o : Fin k → Bool)
    (i : Fin n) : 0 ≤ A (pr (b.z k ι o s)) i ∧ A (pr (b.z k ι o s)) i ≤ 2 :=
  hA _ (hpr _).1 i

lemma proj_abs (b : ActionLaw n H) (k : Fin H) (ι : Fin k → Fin n) (s o : Fin k → Bool) (i : Fin n) :
    |projField pr b k ι s o i| ≤ 4 := by
  have := proj_mem01 hP hpr hA b k ι s o i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The deviation against `b`. -/
def devStrat (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ) : Strat n H :=
  let a := realize (fun k ι s o i => A (pr (b.z k ι o s)) i)
    (fun k ι s o i => abs_le_four (devField_mem hP hpr hA b k ι s o i))
  { a := a
    S := tightScorer a b (projField pr b)
    I := lineImpl (devLines H) a b (projField pr b) (proj_abs hP hpr hA b)
      (fun ι φ => dLow_le_lawLow.trans (hb ι φ)) }

/-- `eq:lower` at the deviation. -/
theorem dev_lower (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ) :
    KLlaw b (uniformLaw n H) - eta0 ≤ pairing (Uimpl (devStrat hP hpr hA b hb).I) b :=
  eq_lower_lines (devLines H) _ b (projField pr b) (proj_abs hP hpr hA b)
    (fun ι φ => dLow_le_lawLow.trans (hb ι φ))

/-- The deviation is legal when the opposing field lies in `[0,2]^n`. -/
theorem dev_legal (b : ActionLaw n H) (hb : ∀ ι φ, lawLow H ≤ b.law ι φ)
    (hz : ∀ k ι s o i, 0 ≤ b.z k ι s o i ∧ b.z k ι s o i ≤ 2) :
    Legal P A (devStrat hP hpr hA b hb) where
  density ι θ := by
    have h := (realize_bounds (fun k ι s o i => A (pr (b.z k ι o s)) i)
      (fun k ι s o i => abs_le_four (devField_mem hP hpr hA b k ι s o i))
      (fun k ι s o i => devField_mem hP hpr hA b k ι s o i) ι θ).1
    refine le_trans ?_ h
    unfold lawLow
    calc (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1) + 1) ≤ (2 : ℝ)⁻¹ ^ (2 * (2 ^ H - 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 4 : ℝ) ^ (2 ^ H - 1) := by rw [pow_mul]; norm_num
      _ ≤ (3 / 8 : ℝ) ^ (2 ^ H - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  field k ι s o := rfl
  mem k ι s o := (hpr _).1
  tbox k ι s o i := by
    have h := ((tight_boxes (b.z k ι o s) (pr (b.z k ι o s))
      (fun i => hP _ (hpr _).1 i) (fun i => hz k ι o s i)).1 i)
    exact abs_le.mpr h
  hbox k ι s o :=
    (tight_boxes (b.z k ι o s) (pr (b.z k ι o s))
      (fun i => hP _ (hpr _).1 i) (fun i => hz k ι o s i)).2
  support k ι s o w hw := by
    have h := tight_support P (b.z k ι o s) (pr (b.z k ι o s)) (fun w hw => by
      have := ((hpr (b.z k ι o s)).2 w hw)
      unfold ipn
      unfold dot at this
      apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg n)
      refine le_of_eq_of_le ?_ this
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply]; ring) w hw
    exact h
  dlow ι w φ _ := le_trans dLow_le_lawLow (tight_d_lower b ι w φ (hb ι φ))

end Dev

/-! Mixtures keep the bounds. -/

theorem mix_lower (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1)
    {m : ℝ} (hb : ∀ y ι φ, m ≤ (b y).law ι φ) (ι : Addr n H) (φ : Table H) :
    m ≤ (ActionLaw.mix b w hw hs).law ι φ := by
  change m ≤ ∑ y, w y * (b y).law ι φ
  calc m = ∑ y, w y * m := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y ι φ) (hw y)

theorem mix_z_mem (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1)
    {lo hi : ℝ} (hb : ∀ y k ι s o i, lo ≤ (b y).z k ι s o i ∧ (b y).z k ι s o i ≤ hi)
    (k : Fin H) (ι : Fin k → Fin n) (s o : Fin k → Bool) (i : Fin n) :
    lo ≤ (ActionLaw.mix b w hw hs).z k ι s o i ∧ (ActionLaw.mix b w hw hs).z k ι s o i ≤ hi := by
  change lo ≤ (∑ y, w y * ActionLaw.mixR b k ι s o i y * (b y).z k ι s o i) /
      ∑ y, w y * ActionLaw.mixR b k ι s o i y ∧ (∑ y, w y * ActionLaw.mixR b k ι s o i y *
      (b y).z k ι s o i) / ∑ y, w y * ActionLaw.mixR b k ι s o i y ≤ hi
  obtain ⟨y0, hy0⟩ := exists_pos_of_sum hw hs
  have hR (y : Y) : 0 < ActionLaw.mixR b k ι s o i y := (b y).reach_pos _ _ _ _ k.isLt.le
  have hD : 0 < ∑ y, w y * ActionLaw.mixR b k ι s o i y :=
    sum_pos' (fun y _ => mul_nonneg (hw y) (hR y).le) ⟨y0, mem_univ _, mul_pos hy0 (hR y0)⟩
  rw [le_div_iff₀ hD, div_le_iff₀ hD, mul_sum, mul_sum]
  constructor
  · exact sum_le_sum fun y _ => by
      have := mul_nonneg (hw y) (hR y).le
      nlinarith [(hb y k ι s o i).1]
  · exact sum_le_sum fun y _ => by
      have := mul_nonneg (hw y) (hR y).le
      nlinarith [(hb y k ι s o i).2]

/-- `eq:loss` for legal strategies: if the joint strategies have `gap ≤ 1` against every pair
of legal deviations, then `E Σ_v (ℓ_{1v} + ℓ_{2v}) ≤ (2L + 1 + 2η₀)/c` for `I(X;Y) ≤ L`. The row
player's sign field is its vector (`A = id`), the column player's is `Jm` of its vector, with
`Jm(P) ⊆ [0,2]^n`. -/
theorem eq_loss_legal {P : Set (Fin n → ℝ)} {pr : (Fin n → ℝ) → Fin n → ℝ}
    {Jm : (Fin n → ℝ) → Fin n → ℝ} (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hpr : IsProj P pr)
    (hJ : ∀ x ∈ P, ∀ i, 0 ≤ Jm x i ∧ Jm x i ≤ 2) (hn : 0 < n)
    (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H)
    (hrow : ∀ x, Legal P id (row x)) (hcol : ∀ y, Legal P Jm (col y)) {L : ℝ}
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ σ τ : Strat n H, Legal P id σ → Legal P Jm τ →
      (∑ y, J.pY y * payoff σ (col y)) + (∑ x, J.pX x * payoff τ (row x)) -
        ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1) :
    (∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y)) ≤
      (2 * L + 1 + 2 * eta0) / cS := by
  have hid : ∀ x ∈ P, ∀ i, 0 ≤ id x i ∧ id x i ≤ 2 := fun x hx i =>
    ⟨(hP x hx i).1, by simp only [id]; linarith [(hP x hx i).2]⟩
  set b0 := avgCol J (fun y => (col y).a)
  set a0 := avgRow J (fun x => (row x).a)
  have hb0 : ∀ ι φ, lawLow H ≤ b0.law ι φ :=
    mix_lower (fun y => (col y).a) J.pY J.pY_nonneg J.sum_pY fun y ι φ => (hcol y).density ι φ
  have ha0 : ∀ ι φ, lawLow H ≤ a0.law ι φ :=
    mix_lower (fun x => (row x).a) J.swap.pY J.swap.pY_nonneg J.swap.sum_pY
      fun x ι φ => (hrow x).density ι φ
  have hzb : ∀ k ι s o i, 0 ≤ b0.z k ι s o i ∧ b0.z k ι s o i ≤ 2 :=
    mix_z_mem (fun y => (col y).a) J.pY J.pY_nonneg J.sum_pY fun y k ι s o i => by
      rw [(hcol y).field]; exact hJ _ ((hcol y).mem k ι s o) i
  have hza : ∀ k ι s o i, 0 ≤ a0.z k ι s o i ∧ a0.z k ι s o i ≤ 2 :=
    mix_z_mem (fun x => (row x).a) J.swap.pY J.swap.pY_nonneg J.swap.sum_pY fun x k ι s o i => by
      rw [(hrow x).field]; exact hid _ ((hrow x).mem k ι s o) i
  set σ := devStrat hP hpr hid b0 hb0
  set τ := devStrat hP hpr hJ a0 ha0
  exact eq_loss_paper J row col hn σ τ hL (dev_lower hP hpr hid b0 hb0)
    (dev_lower hP hpr hJ a0 ha0)
    (hgap σ τ (dev_legal hP hpr hid b0 hb0 hzb) (dev_legal hP hpr hJ a0 ha0 hza))

end Lemmata.SparseEquilibria.Exchange
