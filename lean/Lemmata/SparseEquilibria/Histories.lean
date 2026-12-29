module

public import Lemmata.SparseEquilibria.Deviation
public import Lemmata.SparseEquilibria.LossCoord
public import Lemmata.SparseEquilibria.Posterior
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Histories: the visit measure as a sum over histories, and the normalized Euclidean norm

* `visits_hist`: `E_{a,b} Σ_v F_v = Σ_{ι,k,s,o} c_{ι,k,s,o} a_v b_v F_v` with
  `c = n^{-H}` on canonical histories (`canon k s = s`, `canon k o = o`) and `0` otherwise, `a_v`,
  `b_v` the two reaches; `visits_hist_swap`: the same from the other player's side.
* `mixR_hist`, `mix_z_hist`: the field of a mixture at a history, at every fresh address, is the
  reach-weighted mean `Σ_y w_y b^y_v z^y_v / Σ_y w_y b^y_v` with the reaches of the history.
* `eu u = n^{-1/2} u` in `EuclideanSpace ℝ (Fin n)`: `⟪eu u, eu v⟫ = ⟨u,v⟩_n` (`inner_eu`),
  `‖eu u − eu v‖² = ‖u − v‖_n²` (`norm_eu_sub_sq`) and `Score.loss` at `eu` is `lossC` (`loss_eu`).
-/

open Real Finset
open scoped Classical RealInnerProductSpace
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- The weight `n^{-H}` of a canonical history (`0` off the canonical representatives). -/
def cw (n H : ℕ) (k : Fin H) (s o : Signs H) : ℝ :=
  if canon k.val s = s ∧ canon k.val o = o then ((n : ℝ) ^ H)⁻¹ else 0

lemma cw_nonneg (k : Fin H) (s o : Signs H) : 0 ≤ cw n H k s o := by
  unfold cw; split_ifs <;> positivity

lemma cw_symm (k : Fin H) (s o : Signs H) : cw n H k s o = cw n H k o s := by
  unfold cw; simp only [and_comm]

/-- The visit measure as a sum over histories. -/
theorem visits_hist (a b : ActionLaw n H) (F : HField n H) :
    visits a b F = ∑ ι, ∑ k, ∑ s, ∑ o, cw n H k s o *
      (reach (a.law ι) s o k.val * reach (b.law ι) o s k.val) * F.at ι s o k := by
  unfold visits avg
  rw [sum_div]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have e : ∑ θ, ∑ φ, a.law ι θ * b.law ι φ * ∑ k, F.at ι (own θ φ) (opp θ φ) k =
      ∑ k, ∑ θ, ∑ φ, a.law ι θ * b.law ι φ * F.at ι (own θ φ) (opp θ φ) k := by
    simp_rw [mul_sum]
    rw [sum_swap3]
  rw [e, sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [decomp k.val (fun θ φ => a.law ι θ * b.law ι φ) (fun s o => F.at ι s o k)
    (fun s o => by simp only [HField.at, pre_canon])]
  rw [sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold cw
  split_ifs with hc
  · have hw := weight_prefix (a.law ι) (b.law ι) s o k.val
    have e2 : (∑ θ, ∑ φ, if Agrees θ s o k.val ∧ Agrees φ o s k.val then
        a.law ι θ * b.law ι φ else 0) = reach (a.law ι) s o k.val * reach (b.law ι) o s k.val := hw
    rw [e2]
    field_simp
  · simp

/-- The visit measure of `b` against `a`, in the histories of `a`. -/
theorem visits_hist_swap (a b : ActionLaw n H) (F : HField n H) :
    visits b a F = ∑ ι, ∑ k, ∑ s, ∑ o, cw n H k s o *
      (reach (a.law ι) s o k.val * reach (b.law ι) o s k.val) * F.at ι o s k := by
  rw [visits_hist]
  refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
  rw [cw_symm]; ring

/-- The reach factor of a mixture's field at a history, at any fresh address. -/
lemma mixR_hist (b : Y → ActionLaw n H) (ι : Addr n H) (mine theirs : Signs H) (k : Fin H)
    (i : Fin n) (y : Y) :
    ActionLaw.mixR b k (pre ι k) (pre mine k) (pre theirs k) i y =
      reach ((b y).law ι) mine theirs k.val := by
  unfold ActionLaw.mixR
  rw [(b y).reach_prefix _ _ k.val k.isLt.le (extend (pre ι k) i) ι
    (fun j hj => extend_pre ι k _ j hj)]
  exact reach_congr _ (fun j hj => extend_pre mine k _ j hj) (fun j hj => extend_pre theirs k _ j hj)

/-- The field of a mixture at a history is the reach-weighted mean of the fields. -/
theorem mix_z_hist (b : Y → ActionLaw n H) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1)
    (ι : Addr n H) (mine theirs : Signs H) (k : Fin H) (i : Fin n) :
    (ActionLaw.mix b w hw hs).z k (pre ι k) (pre mine k) (pre theirs k) i =
      (∑ y, w y * reach ((b y).law ι) mine theirs k.val *
          (b y).z k (pre ι k) (pre mine k) (pre theirs k) i) /
        ∑ y, w y * reach ((b y).law ι) mine theirs k.val := by
  change (∑ y, w y * ActionLaw.mixR b k (pre ι k) (pre mine k) (pre theirs k) i y *
      (b y).z k (pre ι k) (pre mine k) (pre theirs k) i) /
      ∑ y, w y * ActionLaw.mixR b k (pre ι k) (pre mine k) (pre theirs k) i y = _
  simp_rw [mixR_hist]

/-! The normalized Euclidean norm. -/

/-- `u ↦ n^{-1/2} u` into `EuclideanSpace ℝ (Fin n)`. -/
def eu (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm u

lemma eu_sub (u v : Fin n → ℝ) : eu u - eu v = eu (u - v) := by
  unfold eu; rw [← smul_sub, ← map_sub]

lemma eu_add (u v : Fin n → ℝ) : eu u + eu v = eu (u + v) := by
  unfold eu; rw [← smul_add, ← map_add]

lemma eu_smul (c : ℝ) (u : Fin n → ℝ) : c • eu u = eu (c • u) := by
  unfold eu; rw [smul_comm, ← map_smul]

lemma eu_sum {ι : Type*} (S : Finset ι) (f : ι → Fin n → ℝ) : ∑ j ∈ S, eu (f j) = eu (∑ j ∈ S, f j) := by
  unfold eu; rw [← smul_sum, ← map_sum]

theorem inner_eu (u v : Fin n → ℝ) : ⟪eu u, eu v⟫ = ipn u v := by
  unfold eu ipn
  rw [real_inner_smul_left, real_inner_smul_right]
  have hi : ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm u, (EuclideanSpace.equiv (Fin n) ℝ).symm v⟫ =
      ∑ i, u i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hi, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]

theorem norm_eu_sq (u : Fin n → ℝ) : ‖eu u‖ ^ 2 = sqn u 0 := by
  rw [← real_inner_self_eq_norm_sq, inner_eu]
  unfold ipn sqn
  simp [sq]

theorem norm_eu_sub_sq (u v : Fin n → ℝ) : ‖eu u - eu v‖ ^ 2 = sqn u v := by
  rw [eu_sub, norm_eu_sq]
  unfold sqn
  simp

theorem loss_eu (x t z : Fin n → ℝ) (h : ℝ) :
    Score.loss (eu x) (eu t) h (eu z) = lossC x t h z := by
  unfold Score.loss lossC
  rw [eu_add, eu_sub, norm_eu_sq, inner_eu]
  unfold sqn
  simp

end Lemmata.SparseEquilibria.Exchange
