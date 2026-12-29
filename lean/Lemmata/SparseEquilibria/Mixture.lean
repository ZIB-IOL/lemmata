module

public import Lemmata.SparseEquilibria.Experiment

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Mixtures of action laws and the information step (`eq:info`)

`ActionLaw.mix b w`: the mixture `Σ_y w_y b_y` of action laws is an action law ("legal by
convexity"); its field at a history is the reach-weighted mean
`z_v = Σ_y w_y b^y_v z^y_v / Σ_y w_y b^y_v` (the manuscript's `E[z^Y_v | X, v]`), well defined
because the reach depends only on the history (`reach_prefix`).

For finite random strategies `X`, `Y` with joint law `μ` (`Joint`), `condCol x = b^{[x]}` and
`avgCol = b^0`. `info_budget`: `E_X KL(b^{[X]} ‖ b^0) ≤ I(X;Y)`, from `Info.conditional_budget`
(the column table with its list is the output of a channel applied to `Y`). `eq_info`:
`E_X E_{a^X, b^{[X]}} Σ_v ‖z^{[X]}_v − z^0_v‖_n² ≤ 128 I(X;Y)` (`eq:info` with `z = J y`), by
`read_lower`. `visits_mix`: play of `a^x` against `b^{[x]}` is the joint play given `X = x`.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- Complete a prefix of length `k` by a constant. -/
def extend {α : Type*} {k : Fin H} (p : Fin k → α) (c : α) : Fin H → α :=
  fun j => if h : j.val < k.val then p ⟨j.val, h⟩ else c

lemma pre_extend {α : Type*} {k : Fin H} (p : Fin k → α) (c : α) : pre (extend p c) k = p := by
  funext j
  simp [pre, extend, j.isLt]

lemma extend_pre {α : Type*} (s : Fin H → α) (k : Fin H) (c : α) (j : Fin H) (hj : j.val < k.val) :
    extend (pre s k) c j = s j := by
  simp [extend, pre, hj]

lemma reach_congr (law : Table H → ℝ) {s s' o o' : Signs H} {m : ℕ}
    (hs : ∀ j : Fin H, j.val < m → s j = s' j) (ho : ∀ j : Fin H, j.val < m → o j = o' j) :
    reach law s o m = reach law s' o' m := by
  unfold reach
  exact Finset.sum_congr rfl fun θ _ => by rw [agrees_congr hs ho]

lemma exists_pos_of_sum {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) : ∃ y, 0 < w y := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have : ∑ y, w y ≤ 0 := sum_nonpos fun y _ => h y
  linarith

namespace ActionLaw

/-- The reach of the history under the component `y`, read off the history alone. -/
def mixR (b : Y → ActionLaw n H) (k : Fin H) (ιp : Fin k → Fin n) (sp op : Fin k → Bool)
    (i : Fin n) (y : Y) : ℝ :=
  reach ((b y).law (extend ιp i)) (extend sp false) (extend op false) k.val

lemma mixR_eq (b : Y → ActionLaw n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) (y : Y) :
    mixR b k (pre ι k) (pre mine k) (pre theirs k) (ι k) y = reach ((b y).law ι) mine theirs k.val := by
  unfold mixR
  rw [(b y).reach_prefix _ _ k.val k.isLt.le (extend (pre ι k) (ι k)) ι
    (fun j hj => extend_pre ι k _ j hj)]
  exact reach_congr _ (fun j hj => extend_pre mine k _ j hj) (fun j hj => extend_pre theirs k _ j hj)

/-- The mixture `Σ_y w_y b_y` of action laws. -/
def mix (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) :
    ActionLaw n H where
  law ι θ := ∑ y, w y * (b y).law ι θ
  pos ι θ := by
    obtain ⟨y, hy⟩ := exists_pos_of_sum hw hs
    exact sum_pos' (fun y _ => mul_nonneg (hw y) ((b y).pos ι θ).le)
      ⟨y, mem_univ _, mul_pos hy ((b y).pos ι θ)⟩
  sum_one ι := by
    rw [Finset.sum_comm]
    simp [← mul_sum, (b _).sum_one, hs]
  z k ιp sp op i := (∑ y, w y * mixR b k ιp sp op i y * (b y).z k ιp sp op i) /
    ∑ y, w y * mixR b k ιp sp op i y
  bound k ιp sp op i := by
    obtain ⟨y0, hy0⟩ := exists_pos_of_sum hw hs
    have hR (y : Y) : 0 < mixR b k ιp sp op i y := (b y).reach_pos _ _ _ _ k.isLt.le
    have hD : 0 < ∑ y, w y * mixR b k ιp sp op i y :=
      sum_pos' (fun y _ => mul_nonneg (hw y) (hR y).le) ⟨y0, mem_univ _, mul_pos hy0 (hR y0)⟩
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hw y) (hR y).le)]
    have := (b y).bound k ιp sp op i
    nlinarith [mul_nonneg (hw y) (hR y).le]
  plus ι mine theirs k := by
    obtain ⟨y0, hy0⟩ := exists_pos_of_sum hw hs
    have hlin (P : Table H → Prop) [DecidablePred P] :
        (∑ θ, if P θ then ∑ y, w y * (b y).law ι θ else 0) =
          ∑ y, w y * ∑ θ, if P θ then (b y).law ι θ else 0 := by
      rw [show (∑ y, w y * ∑ θ, if P θ then (b y).law ι θ else 0) =
          ∑ θ, ∑ y, w y * (if P θ then (b y).law ι θ else 0) by
        simp_rw [mul_sum]; exact Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases h : P θ <;> simp [h]
    rw [hlin, show reach (fun θ => ∑ y, w y * (b y).law ι θ) mine theirs k.val =
      ∑ y, w y * reach ((b y).law ι) mine theirs k.val from hlin _]
    simp_rw [(b _).plus]
    simp only [HField.at, mixR_eq]
    have hR (y : Y) : 0 < reach ((b y).law ι) mine theirs k.val :=
      (b y).reach_pos _ _ _ _ k.isLt.le
    have hD : 0 < ∑ y, w y * reach ((b y).law ι) mine theirs k.val :=
      sum_pos' (fun y _ => mul_nonneg (hw y) (hR y).le) ⟨y0, mem_univ _, mul_pos hy0 (hR y0)⟩
    simp only [prob, HField.at]
    have e : ∀ N : ℝ, (∑ y, w y * reach ((b y).law ι) mine theirs k.val) *
        (N / ∑ y, w y * reach ((b y).law ι) mine theirs k.val) = N := fun N => by field_simp
    rw [mul_add, mul_div_assoc', mul_div_assoc', e, sum_mul, sum_div, sum_div, ← sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

end ActionLaw

/-- Play against a mixture is the mixture of plays (for a fixed history field). -/
theorem visits_mix (a : ActionLaw n H) (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hs : ∑ y, w y = 1) (F : HField n H) :
    visits a (ActionLaw.mix b w hw hs) F = ∑ y, w y * visits a (b y) F := by
  unfold visits avg
  simp only [ActionLaw.mix]
  have e (ι : Addr n H) (θ φ : Table H) : a.law ι θ * (∑ y, w y * (b y).law ι φ) *
      (∑ k, F.at ι (own θ φ) (opp θ φ) k) =
      ∑ y, w y * (a.law ι θ * (b y).law ι φ * ∑ k, F.at ι (own θ φ) (opp θ φ) k) := by
    simp only [mul_sum, sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [sum_swap4', sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_div_assoc']
  congr 1
  simp_rw [mul_sum]

/-- Finite random strategies with a joint law; only supported strategies occur. -/
structure Joint (X Y : Type*) [Fintype X] [Fintype Y] where
  μ : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ μ x y
  total : ∑ x, ∑ y, μ x y = 1
  posX : ∀ x, 0 < ∑ y, μ x y
  posY : ∀ y, 0 < ∑ x, μ x y

namespace Joint
variable (J : Joint X Y)

def pX (x : X) : ℝ := ∑ y, J.μ x y
def pY (y : Y) : ℝ := ∑ x, J.μ x y
/-- `I(X;Y)`. -/
def mutualInfo : ℝ := ∑ x, ∑ y, rel (J.μ x y) (J.pX x * J.pY y)

lemma sum_pY : ∑ y, J.pY y = 1 := by unfold pY; rw [Finset.sum_comm]; exact J.total
lemma sum_pX : ∑ x, J.pX x = 1 := J.total
lemma pY_nonneg (y : Y) : 0 ≤ J.pY y := (J.posY y).le
lemma cond_nonneg (x : X) (y : Y) : 0 ≤ J.μ x y / J.pX x := div_nonneg (J.nonneg x y) (J.posX x).le
lemma cond_sum (x : X) : ∑ y, J.μ x y / J.pX x = 1 := by
  rw [← sum_div]; exact div_self (J.posX x).ne'

end Joint

/-- `b^{[x]} = E[b^Y | X = x]`. -/
def condCol (J : Joint X Y) (b : Y → ActionLaw n H) (x : X) : ActionLaw n H :=
  ActionLaw.mix b (fun y => J.μ x y / J.pX x) (J.cond_nonneg x) (J.cond_sum x)

/-- `b^0 = E b^Y`. -/
def avgCol (J : Joint X Y) (b : Y → ActionLaw n H) : ActionLaw n H :=
  ActionLaw.mix b J.pY J.pY_nonneg J.sum_pY

/-- The actual joint play, given `X = x`, is play of `a^x` against `b^{[x]}`. -/
theorem joint_play (J : Joint X Y) (a : X → ActionLaw n H) (b : Y → ActionLaw n H)
    (F : HField n H) :
    ∑ x, ∑ y, J.μ x y * visits (a x) (b y) F = ∑ x, J.pX x * visits (a x) (condCol J b x) F := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [condCol, visits_mix, mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := (J.posX x).ne'
  unfold Joint.pX at this ⊢
  field_simp

lemma kl_scaled (A B : Addr n H → Table H → ℝ) (hA : ∀ ι θ, 0 < A ι θ) (hB : ∀ ι θ, 0 < B ι θ)
    {N : ℝ} (hN : 0 < N) :
    kl (fun s : Addr n H × Table H => A s.1 s.2 / N) (fun s => B s.1 s.2 / N) =
      (∑ ι, kl (A ι) (B ι)) / N := by
  unfold kl rel
  rw [Fintype.sum_prod_type, sum_div]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [sum_div]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [log_div (hA ι θ).ne' hN.ne', log_div (hB ι θ).ne' hN.ne']
  ring

/-- `E_X KL(b^{[X]} ‖ b^0) ≤ I(X;Y)`. -/
theorem info_budget (J : Joint X Y) (b : Y → ActionLaw n H) (hn : 0 < n) :
    ∑ x, J.pX x * KLlaw (condCol J b x) (avgCol J b) ≤ J.mutualInfo := by
  have hN : (0 : ℝ) < (n : ℝ) ^ H := by positivity
  set r : Y → Addr n H × Table H → ℝ := fun y s => (b y).law s.1 s.2 / (n : ℝ) ^ H
  have hpush (w : Y → ℝ) (s : Addr n H × Table H) :
      push w r s = (∑ y, w y * (b y).law s.1 s.2) / (n : ℝ) ^ H := by
    unfold push; simp only [r]; rw [sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hcard : (Fintype.card (Addr n H) : ℝ) = (n : ℝ) ^ H := by
    simp
  have hc := conditional_budget (p := J.pX) (q := J.pY) (u := fun x y => J.μ x y / J.pX x)
    (r := r) (base := push J.pY r) J.posX J.posY J.cond_nonneg
    (fun y => by
      unfold Joint.pY
      exact Finset.sum_congr rfl fun x _ => by
        have : J.pX x ≠ 0 := (J.posX x).ne'
        field_simp)
    (fun y s => div_nonneg ((b y).pos _ _).le hN.le)
    (fun y => by
      simp only [r]
      rw [Fintype.sum_prod_type]
      simp_rw [← sum_div, (b y).sum_one]
      rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_one, div_self hN.ne'])
    (fun x s => by rw [hpush]; exact div_pos ((condCol J b x).pos _ _) hN)
    (fun s => by rw [hpush]; exact div_pos ((avgCol J b).pos _ _) hN)
  have h0 : kl (push J.pY r) (push J.pY r) = 0 := by simp [kl, rel]
  have hl (x : X) : kl (push (fun y => J.μ x y / J.pX x) r) (push J.pY r) =
      KLlaw (condCol J b x) (avgCol J b) := by
    have e1 : push (fun y => J.μ x y / J.pX x) r =
        fun s : Addr n H × Table H => (condCol J b x).law s.1 s.2 / (n : ℝ) ^ H :=
      funext fun s => hpush _ s
    have e2 : push J.pY r = fun s : Addr n H × Table H => (avgCol J b).law s.1 s.2 / (n : ℝ) ^ H :=
      funext fun s => hpush _ s
    rw [e1, e2, kl_scaled _ _ (condCol J b x).pos (avgCol J b).pos hN]
    rfl
  simp_rw [hl, h0, sub_zero] at hc
  refine hc.trans (le_of_eq ?_)
  unfold Joint.mutualInfo
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : J.pX x ≠ 0 := (J.posX x).ne'
  congr 1
  field_simp

/-- `eq:info`: `E Σ_v ‖z^{[X]}_v − z^0_v‖_n² ≤ 128 I(X;Y)` along the actual visits. -/
theorem eq_info (J : Joint X Y) (a : X → ActionLaw n H) (b : Y → ActionLaw n H) (hn : 0 < n) :
    ∑ x, J.pX x * visits (a x) (condCol J b x) (sqField (condCol J b x) (avgCol J b)) ≤
      128 * J.mutualInfo := by
  have h := info_budget J b hn
  have hs : ∑ x, J.pX x * ((1 / 128) * visits (a x) (condCol J b x)
      (sqField (condCol J b x) (avgCol J b))) ≤ ∑ x, J.pX x * KLlaw (condCol J b x) (avgCol J b) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (read_lower _ _ _) (J.posX x).le
  have e : ∑ x, J.pX x * ((1 / 128) * visits (a x) (condCol J b x)
      (sqField (condCol J b x) (avgCol J b))) = (1 / 128) * ∑ x, J.pX x * visits (a x)
      (condCol J b x) (sqField (condCol J b x) (avgCol J b)) := by
    rw [mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  linarith

end Lemmata.SparseEquilibria.Exchange
