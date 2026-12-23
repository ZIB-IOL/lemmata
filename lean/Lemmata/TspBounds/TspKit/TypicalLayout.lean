module

public import Lemmata.TspBounds.TspKit.TypicalBudget

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Simultaneous selection of the contact assignment, the independent
short permutations, and a translated hard code avoiding every tilted
bad event. Only one layout is needed for all hard and clean inputs. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit Filter
open scoped BigOperators
open FixedHost.Rank (Cube UniformTo)
open Weave (Color Name name_card)
variable {k n d t K m : ℕ} {w : Wiring k n}

structure Layout (k n d K : ℕ) where
  w : Wiring k n
  σ : Route k n
  noMap : Cube (Name n) → Twists k n
  linked : ∀ S, boundary w S = ∅ → S = ∅ ∨ S = univ
  few : Packet.small 3 (names w) K ≤ Packet.allowance 3 (4*k) K
  clean : Nonempty (Clean w)
  yes : UniformTo (fun y : Clean w => twist y.val) (2*d)
  no : UniformTo noMap (2*d)
  typical : ∀ x, standard w (noMap x)
  hard : ∀ x, threshold k n * Z w σ (noMap x) < 1

def expenses (w : Wiring k n) (σ : Route k n) :=
  2 * (2^(3*n) * threshold k n * (𝔼 y, Z w σ y))

lemma threshold_pos (k n : ℕ) : 0 < threshold k n := exp_pos _

lemma expenses_nn (w : Wiring k n) (σ : Route k n) : 0 ≤ expenses w σ :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (threshold_pos _ _).le)
    (expect_nonneg fun _ _ => Z_nn _ _ _))

lemma select [NeZero k] [NeZero n] (hk : Large k)
    (hd : 2*d ≤ m) (hm : m ≤ 2*t) (ht : factor k * (2*t) ≤ n)
    (r : Regular w m t K) {σ : Route k n} (hs : expenses w σ < 1) :
    Nonempty (Layout k n d K) := by
  let f y := threshold k n * Z w σ y + flag w y
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : d ≤ n := le_trans (by omega : d ≤ 2*t)
    ((Nat.le_mul_of_pos_left _ (factor_pos k)).trans ht)
  have hC : TspCount.multiplier (6*k)*d ≤ n :=
    (Nat.mul_le_mul (by unfold factor; omega : TspCount.multiplier (6*k) ≤ factor k)
      (by omega : d ≤ 2*t)).trans ht
  obtain ⟨S,hS⟩ := TspKit.codes hn (switch_card k n) hC hc
  have hp (y) := mul_nonneg (threshold_pos k n).le (Z_nn w σ y)
  have hf : 2^(3*n)*(𝔼 y, f y) < 1 := by
    have hu := (mul_le_mul_of_nonneg_left r.alert (by positivity : 0 ≤ (2:ℝ)^(3*n))).trans_lt
      (alert_decay hk hn)
    unfold f
    rw [expect_add_distrib,← mul_expect,mul_add,← mul_assoc]
    unfold expenses at hs
    linarith
  obtain ⟨φ,hφ,hx⟩ := hard_translate S hS f (fun y => add_nonneg (hp y) (flag_nn _ _)) hf
  obtain ⟨h₁,h₂⟩ := r.uniform
  refine ⟨w,σ,φ,fun _ => r.linked,r.few,h₁,fun A ha h => h₂ A ha (h.trans hd),hφ,?_,?_⟩
  · intro x
    exact below ((le_add_of_nonneg_left (hp (φ x))).trans_lt (hx x))
  intro x
  exact (le_add_of_nonneg_right (flag_nn w (φ x))).trans_lt (hx x)

lemma layout [NeZero k] [NeZero n] (hk : Large k)
    (hd : 2*d ≤ m) (hm : m ≤ 2*t) (ht : factor k * (2*t) ≤ n)
    (he : (𝔼 w : Wiring k n, exposure w m t) < 1/8)
    (hb : 2 * (2^(3*n) * threshold k n * budget k n) < 1/8)
    (K : ℕ) : Nonempty (Layout k n d K) := by
  have hp : (𝔼 w : Wiring k n, 𝔼 σ, expenses w σ) < 1/8 := by
    simp only [expenses,← mul_expect]
    have := threshold_pos k n
    exact lt_of_le_of_lt (by gcongr; exact average_up) hb
  obtain ⟨w,hw,hr⟩ := supply hk.1 (Nat.pos_of_ne_zero (NeZero.ne n)) ht
    (fun _ => expect_nonneg fun _ _ => expenses_nn _ _) hp he K
  obtain ⟨σ,hσ⟩ := have_small hw
  exact select hk hd hm ht hr hσ

theorem layouts (hk : Large k) (ht : 0 < t)
    (hs : 2*(48*k*sheets k t) ≤ 2^t) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ d, 2*d ≤ m → Nonempty (Layout k (sheets k t*m) d K) := by
  have hl : 0 < sheets k t := Nat.mul_pos (factor_pos k) (by positivity)
  have hh : Tendsto (fun m => sheets k t * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hl) tendsto_id
  filter_upwards [hh.eventually (volume_decay hk),exposure_eventually hk.1 hl hs,
    eventually_gt_atTop (0:ℕ)] with m hb he hm d hd
  have : NeZero k := ⟨hk.1.ne'⟩
  have : NeZero (sheets k t*m) := ⟨(Nat.mul_pos hl hm).ne'⟩
  exact layout hk hd ((Nat.le_mul_of_pos_left m ht).trans (by omega : t*m ≤ 2*(t*m)))
    (by unfold sheets; exact le_of_eq (by ring)) he hb K

end Typical
