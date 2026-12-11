module

public import Lemmata.RiemannianMinMax.WeakCouplingDefs
public import Lemmata.RiemannianMinMax.Proof.BestResponse
public import Lemmata.RiemannianAcceleration.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {X : Set M} {Y : Set N} {f : M → N → ℝ}

variable {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

private theorem relative_gap_to_distance {a b μ gap : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : μ / 2 * a ^ 2 ≤ gap) (h₂ : gap ≤ μ / 512 * b ^ 2) : a ≤ b / 16 := by
  apply (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp
  apply le_of_mul_le_mul_left _ hμ
  nlinarith only [h₁, h₂]

private theorem rabr_weighted_algebra {A B C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h₁ : C ≤ A / 16 + 17 * B / 32) (h₂ : E ≤ B / 16 + 17 * C / 32) :
    C ^ 2 + E ^ 2 ≤ (A ^ 2 + B ^ 2) / 2 := by
  have h₃ : E ≤ 17 * A / 512 + 353 * B / 1024 := by linarith only [h₁, h₂]
  have h₄ := pow_le_pow_left₀ hC h₁ 2
  have h₅ := pow_le_pow_left₀ hE h₃ 2
  nlinarith only [h₄, h₅, sq_nonneg (17 * A / 32 - B / 16),
    sq_nonneg (353 * A / 1024 - 17 * B / 512), sq_nonneg A, sq_nonneg B]

/-- One pair of relative-accuracy best responses halves the weighted squared distance. -/
theorem rabr_step_energy (hX : GConvexSet X) (hY : GConvexSet Y) {μx μy w : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hw : 0 < w)
    (hcx : ∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) μx)
    (hcy : ∀ x ∈ X, StronglyGeodesicallyConvexOn Y (fun y => -f x y) μy)
    {p x x' : M} {q y y' : N} (hresp : RABRSensitivity X Y f w p q)
    (hstep : IsRABRStep X Y f μx μy x x' y y') :
    dist x' p ^ 2 + w ^ 2 * dist y' q ^ 2 ≤ (dist x p ^ 2 + w ^ 2 * dist y q ^ 2) / 2 := by
  obtain ⟨_, hy, hx', hy', a, b, ha, hb, hga, hgb⟩ := hstep
  have ha₁ := (hcx y hy).add_le_of_isMinOn hX ha.1 ha.2 hx'
  have hb₁ := (hcy x' hx').add_le_of_isMinOn hY hb.1 (fun v hv => neg_le_neg (hb.2 v hv)) hy'
  rw [dist_comm a x'] at ha₁
  rw [dist_comm b y'] at hb₁
  have ha₂ := relative_gap_to_distance hμx dist_nonneg dist_nonneg
    (show μx / 2 * dist x' a ^ 2 ≤ f x' y - f a y by linarith only [ha₁]) hga
  have hb₂ := relative_gap_to_distance hμy dist_nonneg dist_nonneg
    (show μy / 2 * dist y' b ^ 2 ≤ f x' b - f x' y' by linarith only [hb₁]) hgb
  have hx : dist x' p ≤ dist x p / 16 + 17 * (w * dist y q) / 32 := by
    linarith only [dist_triangle x' a p, ha₂, dist_triangle x p a, dist_comm p a, hresp.1 y hy a ha]
  have hy : w * dist y' q ≤ (w * dist y q) / 16 + 17 * dist x' p / 32 := by
    have ht₁ := mul_le_mul_of_nonneg_left (dist_triangle y' b q) hw.le
    have ht₂ := mul_le_mul_of_nonneg_left (dist_triangle y q b) hw.le
    have ht₃ := mul_le_mul_of_nonneg_left hb₂ hw.le
    rw [dist_comm q b] at ht₂
    linarith only [ht₁, ht₂, ht₃, hresp.2 x' hx' b hb]
  have h := rabr_weighted_algebra dist_nonneg (mul_nonneg hw.le dist_nonneg) hx hy
  simpa only [mul_pow] using h

/-- The cross smoothness condition of Theorem 9 supplies the normalized response bounds. -/
theorem rabr_sensitivity (hX : GConvexSet X) (hY : GConvexSet Y) {μx μy Lxy Lx Ly : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hL : 0 ≤ Lxy) (hweak : 4 * Lxy ^ 2 ≤ μx * μy)
    {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {p : M} {q : N}
    (hs : IsSaddlePointOn X Y f p q)
    (hcx : ∀ y ∈ Y, StronglyGConvexOn X (fun x => f x y) (fun x => gx x y) μx)
    (hcy : ∀ x ∈ X, StronglyGConvexOn Y (fun y => -f x y) (fun y => -gy x y) μy)
    (hsx : ∀ y ∈ Y, GSmoothOn X (fun x => f x y) (fun x => gx x y) Lx)
    (hsy : ∀ x ∈ X, GSmoothOn Y (fun y => -f x y) (fun y => -gy x y) Ly)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, ‖gx x y - gx x z‖ ≤ Lxy * dist y z)
    (hyx : ∀ y ∈ Y, ∀ x ∈ X, ∀ z ∈ X, ‖gy x y - gy z y‖ ≤ Lxy * dist x z) :
    RABRSensitivity X Y f (Real.sqrt (μy / μx)) p q := by
  let w := Real.sqrt (μy / μx)
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hwk : w ^ 2 = μy / μx := Real.sq_sqrt (by positivity)
  have hxK : Lxy / μx ≤ w / 2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [div_pow, div_pow, hwk]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hweak hμx.le]
  have hyK : w * (Lxy / μy) ≤ 1 / 2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp
    rw [mul_pow, hwk, div_pow, div_pow, div_mul_div_comm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hweak hμy.le]
  constructor
  · intro y hy a ha
    have h := Proof.min_response_dist X f gx μx Lxy Lx Lx y q a p hX hμx (hcx y hy)
      (hsx y hy) (hsx q hs.2.1) (hxy p hs.1 y hy q hs.2.1) ha ⟨hs.1, hs.2.2.1⟩
    exact h.trans (mul_le_mul_of_nonneg_right hxK dist_nonneg)
  · intro x hx b hb
    have h := Proof.max_response_dist Y f (fun y x => gy x y) μy Lxy Ly Ly x p b q hY hμy (hcy x hx)
      (hsy x hx) (hsy p hs.1) (hyx q hs.2.1 x hx p hs.1) hb ⟨hs.2.1, hs.2.2.2⟩
    calc
      w * dist b q ≤ w * (Lxy / μy * dist x p) := mul_le_mul_of_nonneg_left h hw.le
      _ = (w * (Lxy / μy)) * dist x p := by ring
      _ ≤ (1 / 2) * dist x p := mul_le_mul_of_nonneg_right hyK dist_nonneg
      _ = dist x p / 2 := by ring

/-- Checked finite-horizon form of the alternating best-response contraction. -/
theorem rabr_run_rate (hX : GConvexSet X) (hY : GConvexSet Y) {μx μy w : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hw : 0 < w)
    (hcx : ∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) μx)
    (hcy : ∀ x ∈ X, StronglyGeodesicallyConvexOn Y (fun y => -f x y) μy)
    {p : M} {q : N} (hresp : RABRSensitivity X Y f w p q)
    {K : ℕ} {x : ℕ → M} {y : ℕ → N} (hrun : IsRABRRun X Y f μx μy K x y) :
    ∀ k ≤ K, dist (x k) p ^ 2 + w ^ 2 * dist (y k) q ^ 2 ≤
      (1 / 2 : ℝ) ^ k * (dist (x 0) p ^ 2 + w ^ 2 * dist (y 0) q ^ 2) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have he := rabr_step_energy hX hY hμx hμy hw hcx hcy hresp (hrun k (Nat.lt_of_succ_le hk))
    refine he.trans ((div_le_div_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by norm_num)).trans_eq ?_)
    rw [pow_succ']
    ring

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] in
/-- The factor for converting the weighted energy bound to unweighted squared distance. -/
theorem rabr_unweighted {w : ℝ} (hw : 0 < w) {p x₀ x : M} {q y₀ y : N} {k : ℕ}
    (h : dist x p ^ 2 + w ^ 2 * dist y q ^ 2 ≤
      (1 / 2 : ℝ) ^ k * (dist x₀ p ^ 2 + w ^ 2 * dist y₀ q ^ 2)) :
    dist x p ^ 2 + dist y q ^ 2 ≤ (1 / 2 : ℝ) ^ k * (max (w ^ 2) (w ^ 2)⁻¹) *
      (dist x₀ p ^ 2 + dist y₀ q ^ 2) := by
  have hw2 : 0 < w ^ 2 := by positivity
  have hθ : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  rcases le_or_gt 1 (w ^ 2) with hw' | hw'
  · have hx : dist x p ^ 2 + dist y q ^ 2 ≤ dist x p ^ 2 + w ^ 2 * dist y q ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hw' (sq_nonneg (dist y q))]
    have he : dist x₀ p ^ 2 + w ^ 2 * dist y₀ q ^ 2 ≤ w ^ 2 * (dist x₀ p ^ 2 + dist y₀ q ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_right hw' (sq_nonneg (dist x₀ p))]
    have hm := (inv_le_one_of_one_le₀ hw').trans hw'
    rw [max_eq_left hm, mul_assoc]
    exact hx.trans (h.trans (mul_le_mul_of_nonneg_left he hθ))
  · have hwi := one_le_inv₀ hw2 |>.mpr hw'.le
    have he : (w ^ 2)⁻¹ * (dist x p ^ 2 + w ^ 2 * dist y q ^ 2) =
        (w ^ 2)⁻¹ * dist x p ^ 2 + dist y q ^ 2 := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hw2.ne', one_mul]
    have hx : dist x p ^ 2 + dist y q ^ 2 ≤ (w ^ 2)⁻¹ * (dist x p ^ 2 + w ^ 2 * dist y q ^ 2) := by
      rw [he]
      linarith only [mul_le_mul_of_nonneg_right hwi (sq_nonneg (dist x p))]
    have hy : dist x₀ p ^ 2 + w ^ 2 * dist y₀ q ^ 2 ≤ dist x₀ p ^ 2 + dist y₀ q ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hw'.le (sq_nonneg (dist y₀ q))]
    have hz := hx.trans (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hy hθ)) (inv_nonneg.mpr hw2.le))
    rw [max_eq_right (hw'.le.trans hwi)]
    exact hz.trans_eq (by ring)

omit [MetricSpace N] [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] in
/-- Four relative-accuracy Riemacon blocks meet the slice certificate. The hypotheses
supply the restart run (including its accurate proximal outputs), not an oracle cost. -/
theorem rabr_relative_restart {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) {h : M → ℝ} {μ γ D ξ : ℝ}
    (hX : GConvexSet X) (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hξ : riemaconPenalty κmin D ≤ ξ) (hμ : 0 < μ) (hc : StronglyGeodesicallyConvexOn X h μ)
    {p : M} (hp : p ∈ X) (hmin : ∀ a ∈ X, h p ≤ h a) {m : ℕ} (hm : 0 < m)
    (hbudget : 8320 * ξ ^ 2 ≤ γ * μ * (m : ℝ) ^ 2) {x q y : ℕ → ℕ → M} {z : ∀ j k, T (y j k)}
    (hrun : IsRiemaconRestartRun X h γ D ξ m x q y z) :
    y 3 m ∈ X ∧ h (y 3 m) - h p ≤ μ / 512 * dist (x 0 0) p ^ 2 := by
  have hrate := (riemacon_restart κmin κmax hU hL hH hκ X h γ D ξ μ p m x q y z hX hdiam hγ hD hξ
    hμ hc hp hmin hm hbudget hrun 3).2
  refine ⟨(hrun.1 3).mem m, hrate.trans_eq ?_⟩
  ring

omit [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
  [∀ y, NormedAddCommGroup (S y)] [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] in
/-- On compact domains the relation is realized by choosing exact responses. -/
theorem rabr_exact_exists (hX : IsCompact X) (hY : IsCompact Y)
    (hcx : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X) (hcy : ∀ x ∈ X, ContinuousOn (f x) Y)
    {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) {x₀ : M} {y₀ : N} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (K : ℕ) :
    ∃ (x : ℕ → M) (y : ℕ → N), x 0 = x₀ ∧ y 0 = y₀ ∧ IsRABRRun X Y f μx μy K x y := by
  have hmin (y : Y) : ∃ a : X, IsMinResponse X f y a := by
    obtain ⟨a, ha, hm⟩ := hX.exists_isMinOn ⟨x₀, hx₀⟩ (hcx y y.2)
    exact ⟨⟨a, ha⟩, ha, fun _ hz => hm hz⟩
  have hmax (x : X) : ∃ b : Y, IsMaxResponse Y f x b := by
    obtain ⟨b, hb, hm⟩ := hY.exists_isMaxOn ⟨y₀, hy₀⟩ (hcy x x.2)
    exact ⟨⟨b, hb⟩, hb, fun _ hz => hm hz⟩
  choose a ha using hmin
  choose b hb using hmax
  let r : ℕ → X × Y := Nat.rec (⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩) fun _ s => (a s.2, b (a s.2))
  refine ⟨fun k => (r k).1, fun k => (r k).2, rfl, rfl, fun k _ => ?_⟩
  refine ⟨(r k).1.2, (r k).2.2, (a (r k).2).2, (b (a (r k).2)).2,
    a (r k).2, b (a (r k).2), ha (r k).2, hb (a (r k).2), ?_, ?_⟩ <;>
    rw [sub_self] <;> positivity

/-- A binary-logarithm budget for the last ordinary squared distance. `A` is the
initial squared distance multiplied by the weight conversion factor. -/
theorem rabr_distance_budget {A d ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) {k : ℕ}
    (hd : d ≤ (1 / 2 : ℝ) ^ k * A) (hbudget : Real.logb 2 (A / ε) ≤ k) : d ≤ ε := by
  by_cases h : A = 0
  · rw [h, mul_zero] at hd
    exact hd.trans hε.le
  have he := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos (lt_of_le_of_ne hA (Ne.symm h)) hε)).mp hbudget
  rw [Real.rpow_natCast, div_le_iff₀ hε] at he
  apply hd.trans
  rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact he.trans_eq (mul_comm _ _)

end Lemmata.RiemannianMinMax
