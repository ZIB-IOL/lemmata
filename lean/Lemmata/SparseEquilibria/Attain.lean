module

public import Lemmata.SparseEquilibria.OnePlayer
public import Lemmata.SparseEquilibria.Realize

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Attainment in `app:score` (the exact scores)

Against a fixed opposing law `b` (field `z = b.z`, own-first `z_v = b.z k ι o s`), the *tight*
scorer next to any own law `a`, with any score vector `x` (the row player: `x = a.z`), uses `t_v = z_v − x_v`, `h_v = ⟨x_v,t_v⟩_n` and
`d_w = b_{|w}` (`tightScorer`). Then every shortfall vanishes and `⟨U, b⟩_{m̄} = Ent(b)` exactly
(`attain`), so `eq:upper` is attained; the loss field is `0` (`tight_loss`).

The identity holds for every own law. The projection enters only through the constraints of
`app:score`: with `x_v = r_v = Π_P(z_v)` (any `r_v ∈ P` with the projection inequality
`⟨z_v − r_v, w − r_v⟩_n ≤ 0` on `P`), the support inequality `eq:support`
`h_v ≥ max_{w ∈ P} ⟨w, t_v⟩_n` holds and, for `P ⊆ [0,1]^n` and `z ∈ [0,2]^n`, `t_v ∈ [−1,2]^n`
and `h_v ≤ 2` are within the boxes `[−3,3]^n`, `h ≤ 4` (`tight_support`, `tight_boxes`). The
conditional law `d_w = b_{|w}` has entries `≥ law ≥ 2^{-2k_H-1}` when the density of `b` is
`≥ 2^{-k_H-1}` (`tight_d_lower`), above the box `2^{-2k_H-2}` of the manuscript. Realizing the
own law with field `r` is `realize` (`Realize.lean`).
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ}

/-- The conditional law `b_{|w}` (on the cell `F_w`; the same formula off it). -/
def condLaw (b : ActionLaw n H) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) : ℝ :=
  b.law ι φ / reach (b.law ι) w.2 w.1 H

lemma condLaw_pos (b : ActionLaw n H) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H) :
    0 < condLaw b ι w φ := div_pos (b.pos ι φ) (b.reach_pos ι w.2 w.1 H le_rfl)

lemma condLaw_sum (b : ActionLaw n H) (ι : Addr n H) (w : Signs H × Signs H) :
    ∑ φ, chi w φ * condLaw b ι w φ = 1 := by
  have hb := b.reach_pos ι w.2 w.1 H le_rfl
  simp only [condLaw]
  simp_rw [mul_div_assoc', ← sum_div]
  rw [div_eq_one_iff_eq hb.ne']
  unfold chi reach
  exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp

/-- The tight scorer against `b` with score vector `x`: `t = z − x`, `h = ⟨x, t⟩_n`,
`d_w = b_{|w}` (the row player takes `x = a.z`). -/
def tightScorer (a b : ActionLaw n H) (x : HField n H) : Scorer a where
  x := x
  t k ι s o i := b.z k ι o s i - x k ι s o i
  h k ι s o := (∑ i, x k ι s o i * (b.z k ι o s i - x k ι s o i)) / n
  d := condLaw b
  d_pos := condLaw_pos b
  d_sum := condLaw_sum b
  bound k ι s o i := by simpa using b.bound k ι o s i

/-- `⟨U, b⟩_{m̄}` splits into the sign scores and the remaining entries. -/
theorem pairing_split {a : ActionLaw n H} (S : Scorer a) (b : ActionLaw n H) :
    pairing (U S) b =
      avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        ∑ k, signScore S ι (own θ φ) (opp θ φ) k (opp θ φ k)) +
      avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * S.d ι (own θ φ, opp θ φ) φ)) := by
  unfold pairing avg U
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  beta_reduce
  simp_rw [← sum_add_distrib, ← mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- With `d_w = b_{|w}` the remaining entries score exactly the hidden term against the
uniform reference. -/
theorem rest_tight (a b : ActionLaw n H) :
    avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * condLaw b ι (own θ φ, opp θ φ) φ)) =
      hidden a b (uniformLaw n H) := by
  unfold hidden avg
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  beta_reduce
  have hre : (∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * condLaw b ι (own θ φ, opp θ φ) φ)) =
      ∑ w : Signs H × Signs H, reach (a.law ι) w.1 w.2 H *
        ∑ φ, chi w φ * (b.law ι φ * log (cardF w * condLaw b ι w φ)) := by
    have hw (θ φ : Table H) : a.law ι θ * b.law ι φ *
        log (cardF (own θ φ, opp θ φ) * condLaw b ι (own θ φ, opp θ φ) φ) =
        ∑ w : Signs H × Signs H, if Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H then
          a.law ι θ * (b.law ι φ * log (cardF w * condLaw b ι w φ)) else 0 := by
      have e : ∀ w : Signs H × Signs H,
          (Agrees θ w.1 w.2 H ∧ Agrees φ w.2 w.1 H) ↔ w = (own θ φ, opp θ φ) := fun w => by
        rw [both_iff, Prod.ext_iff]
      simp_rw [e]
      rw [Fintype.sum_ite_eq']
      ring
    simp_rw [hw]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold reach chi
    rw [sum_mul_sum]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => ?_
    by_cases h1 : Agrees θ w.1 w.2 H <;> by_cases h2 : Agrees φ w.2 w.1 H <;> simp [h1, h2]
  rw [hre]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hb := b.reach_pos ι w.2 w.1 H le_rfl
  have hN : (0 : ℝ) < Fintype.card (Table H) := Nat.cast_pos.mpr card_table_pos
  have hu : reach ((uniformLaw n H).law ι) w.2 w.1 H = cardF w / Fintype.card (Table H) := by
    unfold reach cardF chi uniformLaw
    rw [sum_div]
    exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp
  have hF : 0 < cardF w := by
    have := (uniformLaw n H).reach_pos ι w.2 w.1 H le_rfl
    rw [hu] at this
    exact (div_pos_iff_of_pos_right hN).mp this
  rw [mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hq := condLaw_pos b ι w φ
  have hbq : b.law ι φ = reach (b.law ι) w.2 w.1 H * condLaw b ι w φ := by
    unfold condLaw; field_simp
  have hun : (uniformLaw n H).law ι φ / reach ((uniformLaw n H).law ι) w.2 w.1 H =
      (cardF w)⁻¹ := by
    rw [hu]; simp only [uniformLaw]; field_simp
  rw [hun]
  change chi w φ * (b.law ι φ * log (cardF w * condLaw b ι w φ)) =
    reach (b.law ι) w.2 w.1 H * (chi w φ * rel (condLaw b ι w φ) (cardF w)⁻¹)
  rw [hbq]
  unfold rel
  rw [log_mul hF.ne' hq.ne', log_inv]
  ring

/-- The fresh-address average of `x_i t_i − h` vanishes at `h = ⟨x, t⟩_n`. -/
lemma visits_inner_sub (a b : ActionLaw n H) (x t : HField n H) :
    visits a b (fun k ι s o i => x k ι s o i * t k ι s o i -
      (∑ j, x k ι s o j * t k ι s o j) / n) = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact visits_zero a b hn _
  rw [visits_fresh]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 : avgF (fun k ι s o i => x k ι s o i * t k ι s o i -
      (∑ j, x k ι s o j * t k ι s o j) / n) = fun _ _ _ _ _ => 0 := by
    funext k ι s o i
    simp only [avgF]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [h0]
  have := visits_smul a b 0 (fun _ _ _ _ _ => 0)
  simpa using this

/-- Attainment: against `b`, the tight scorer makes all shortfalls vanish,
`⟨U, b⟩_{m̄} = Ent(b)`, for every own law `a` and every score vector `x`. -/
theorem attain (a b : ActionLaw n H) (x : HField n H) :
    pairing (U (tightScorer a b x)) b = KLlaw b (uniformLaw n H) := by
  rw [pairing_split, sign_part, read_uniform a b]
  have hr : avg (fun ι => ∑ θ, ∑ φ, a.law ι θ * b.law ι φ *
      log (cardF (own θ φ, opp θ φ) * (tightScorer a b x).d ι (own θ φ, opp θ φ) φ)) =
      hidden a b (uniformLaw n H) := rest_tight a b
  rw [hr]
  have hs : visits a b (fun k ι s o i => localScore (b.z k ι o s i) ((tightScorer a b x).x k ι s o i)
      ((tightScorer a b x).t k ι s o i) ((tightScorer a b x).h k ι s o)) =
      visits a b (fun k ι s o i => binaryKL (prob (b.z k ι o s i)) (1 / 2) +
        (2 / 256) * (x k ι s o i * (b.z k ι o s i - x k ι s o i) -
          (∑ j, x k ι s o j * (b.z k ι o s j - x k ι s o j)) / n)) := by
    congr 1
    funext k ι s o i
    simp only [localScore, tightScorer]
    rw [show x k ι s o i + (b.z k ι o s i - x k ι s o i) = b.z k ι o s i by ring,
      logHit_self (b.bound _ _ _ _ _)]
  rw [hs, visits_add, visits_smul,
    visits_inner_sub a b x (fun k ι s o i => b.z k ι o s i - x k ι s o i)]
  ring

/-- The loss field of the tight scorer vanishes. -/
theorem tight_loss (a b : ActionLaw n H) (x : HField n H) :
    lossField (tightScorer a b x) b = fun _ _ _ _ _ => 0 := by
  funext k ι s o i
  simp [lossField, tightScorer]

/-! The constraints of `app:score` at the projection. -/

/-- `⟨u, v⟩_n`. -/
def ipn (u v : Fin n → ℝ) : ℝ := (∑ i, u i * v i) / n

/-- `eq:support` at the projection: if `r ∈ P` satisfies the projection inequality
`⟨z − r, w − r⟩_n ≤ 0` for `w ∈ P`, then `t = z − r`, `h = ⟨r, t⟩_n` satisfy
`h ≥ ⟨w, t⟩_n` for every `w ∈ P`. -/
theorem tight_support (P : Set (Fin n → ℝ)) (z r : Fin n → ℝ)
    (hproj : ∀ w ∈ P, ipn (fun i => z i - r i) (fun i => w i - r i) ≤ 0) :
    ∀ w ∈ P, ipn w (fun i => z i - r i) ≤ ipn r (fun i => z i - r i) := by
  intro w hw
  have := hproj w hw
  unfold ipn at this ⊢
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (0 : ℝ) < n := by positivity
  rw [div_le_div_iff_of_pos_right hn']
  rw [div_nonpos_iff] at this
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · have : ∑ i, (z i - r i) * (w i - r i) = ∑ i, w i * (z i - r i) - ∑ i, r i * (z i - r i) := by
      rw [← sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith [hn'.le]
  · have : ∑ i, (z i - r i) * (w i - r i) = ∑ i, w i * (z i - r i) - ∑ i, r i * (z i - r i) := by
      rw [← sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith

/-- The boxes of `app:score` at the projection: `r ∈ [0,1]^n`, `z ∈ [0,2]^n` give
`t = z − r ∈ [−1,2]^n ⊆ [−3,3]^n` and `h = ⟨r, t⟩_n ∈ [−1, 2]`, so `h ≤ 4`. -/
theorem tight_boxes (z r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2) :
    (∀ i, -3 ≤ z i - r i ∧ z i - r i ≤ 3) ∧ ipn r (fun i => z i - r i) ≤ 4 := by
  refine ⟨fun i => ⟨by linarith [(hr i).2, (hz i).1], by linarith [(hr i).1, (hz i).2]⟩, ?_⟩
  unfold ipn
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (0 : ℝ) < n := by positivity
  rw [div_le_iff₀ hn']
  calc ∑ i, r i * (z i - r i) ≤ ∑ _i : Fin n, (2 : ℝ) := sum_le_sum fun i _ => by
        nlinarith [hr i, hz i]
    _ = 2 * n := by simp [mul_comm]
    _ ≤ 4 * n := by linarith

/-- The conditional law at the tight point is at least the law itself, hence
`≥ 2^{-2k_H-1}` when the density `2^{k_H}·law` is `≥ 2^{-k_H-1}`. -/
theorem tight_d_lower (b : ActionLaw n H) (ι : Addr n H) (w : Signs H × Signs H) (φ : Table H)
    {m : ℝ} (hm : m ≤ b.law ι φ) : m ≤ condLaw b ι w φ := by
  have hr := b.reach_pos ι w.2 w.1 H le_rfl
  have hr1 : reach (b.law ι) w.2 w.1 H ≤ 1 := by
    rw [← b.sum_one ι]
    unfold reach
    exact sum_le_sum fun φ _ => by split_ifs <;> [exact le_rfl; exact (b.pos ι φ).le]
  unfold condLaw
  rw [le_div_iff₀ hr]
  calc m * reach (b.law ι) w.2 w.1 H ≤ b.law ι φ * 1 := by
        rcases le_or_gt 0 m with h0 | h0
        · exact mul_le_mul hm hr1 hr.le (b.pos ι φ).le
        · nlinarith [b.pos ι φ]
    _ = b.law ι φ := mul_one _

end Lemmata.SparseEquilibria.Exchange
