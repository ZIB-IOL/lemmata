module

public import Lemmata.RollingBallRegret.Unknown.Scheduled
public import Lemmata.RollingBallRegret.Unknown.Prefix
public import Mathlib.Tactic

/-! Translating replies and comparators. Even at an invalid guess the
actual component of a coupled mixture uses only observed replies. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Real Grid Refresh
open scoped RealInnerProductSpace
variable {n T m : ℕ} {D b r L : ℝ} {a o v y x Y : Space n} {U : Units T m}

/-- Relations computed from public parameters alone. -/
structure Fits (U : Units T m) (D b : ℝ) : Prop where
  nonneg : 0 ≤ b
  width : 0 < D - 2 * b
  radius : U.a = max (b / (D - 2 * b)) (1 / fourthRoot T m)
  convert : (D - 2 * b) * (U.J / U.a) ≤ 3 * penalty D (fourthRoot T m) b
  raise : T * (U.a - b / (D - 2 * b)) ≤ U.goal

theorem fits_exists (hm : 0 < m) (hc : m ≤ T) (hL : 0 < L)
    (hb : Eligible D L T m b) : ∃ U : Units T m, Fits U D b := by
  obtain ⟨U,he,hc',hr⟩ := units_of_guess hm hc hL hb
  exact ⟨U,hb.1,by linarith [hb.2.1],he,hc',hr⟩

theorem Fits.le (h : Fits U D b) : b / (D - 2 * b) ≤ U.a :=
  h.radius.symm ▸ le_max_left _ _

noncomputable def localPoint (D b : ℝ) (o y : Space n) :=
  (D - 2 * b)⁻¹ • (y - o)

/-- A virtual reply attached to actual reply y with outward direction v. -/
noncomputable def virtualPoint (D b A : ℝ) (o y v : Space n) :=
  localPoint D b o (y - b • v) + A • v

/-- Pair the actual and virtual lists *before* taking the convex hull.
This enforces common weights. The set S records the available replies. -/
def coupled (S : Set (Space n)) (D b A : ℝ) (o : Space n) :=
  convexHull ℝ {p : Space n × Space n |
    p.1 ∈ S ∧ ∃ v, ‖v‖ = 1 ∧ p.2 = virtualPoint D b A o p.1 v}

theorem coupled_actual {A : ℝ} {S : Set (Space n)} (h : (x,Y) ∈ coupled S D b A o) :
    x ∈ convexHull ℝ S := by
  refine convexHull_min (t := {p : Space n × Space n | p.1 ∈ convexHull ℝ S})
    (fun p hp => subset_convexHull ℝ S hp.1) ?_ h
  exact fun _ hp _ hq _ _ hs ht he => convex_convexHull ℝ S hp hq hs ht he

theorem coupled_gap {S : Set (Space n)} (f : Fits U D b) (h : (x,Y) ∈ coupled S D b U.a o) :
    ‖localPoint D b o x - Y‖ ≤ U.a - b / (D - 2 * b) := by
  let e := U.a - b / (D - 2 * b)
  let B := {p : Space n × Space n | ‖localPoint D b o p.1 - p.2‖ ≤ e}
  change (x,Y) ∈ B
  unfold coupled at h
  refine convexHull_min (t := B) ?_ ?_ h
  · rintro ⟨x,Y⟩ ⟨_,v,hv,heq⟩
    change Y = virtualPoint D b U.a o x v at heq
    subst Y
    change ‖localPoint D b o x - virtualPoint D b U.a o x v‖ ≤ e
    rw [norm_sub_rev]
    have he : virtualPoint D b U.a o x v - localPoint D b o x = e • v := by
      unfold e virtualPoint localPoint
      rw [div_eq_mul_inv]
      module
    rw [he, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr f.le)]
  · intro p hp q hq s t hs ht he
    change ‖localPoint D b o (s • p.1 + t • q.1) - (s • p.2 + t • q.2)‖ ≤ e
    have hh : localPoint D b o (s • p.1 + t • q.1) - (s • p.2 + t • q.2) =
        s • (localPoint D b o p.1 - p.2) + t • (localPoint D b o q.1 - q.2) := by
      unfold localPoint
      rw [show s • p.1 + t • q.1 - o = s • (p.1 - o) + t • (q.1 - o) by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, he, one_smul]]
      module
    rw [hh]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)).trans
      (by rw [← add_mul, he, one_mul])

theorem local_norm (hd : 0 < D - 2 * b) (o x : Space n) :
    ‖localPoint D b o x‖ = ‖x - o‖ / (D - 2 * b) := by
  rw [localPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]

/-- Diameter alone controls deconvolution at an invalid guess. -/
theorem wrong_guess {C : Body a D r} {w z : Space n} (f : Fits U D b)
    (hy : y ∈ C.carrier) (hz : z ∈ C.carrier) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖localPoint D b (z - b • w) (y - b • v)‖ ≤ 1 + 4 * U.a := by
  rw [local_norm f.width, div_le_iff₀ f.width, sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  have hn := norm_sub_le (b • v) (b • w)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg f.nonneg, hv, hw] at hn
  linarith [C.diameter _ hy _ hz, (div_le_iff₀ f.width).mp f.le]

theorem safe_tilt (G : Grid U) {i : ℕ} (hi : i ≤ G.d)
    (hv : ‖v‖ = 1) (hx : ‖x‖ ≤ 1 + 4 * U.a) :
    v + G.coeff i • x ≠ 0 := by
  have ha := U.pos
  have hk : (0 : ℝ) < G.calls i := by exact_mod_cast G.calls_pos _
  obtain ⟨h₁,h₂⟩ := G.sweep_bounds i hi
  apply tilt_ne_zero hv (by unfold coeff; positivity)
  rw [coeff, div_mul_eq_mul_div, div_lt_one (by positivity)]
  have he : 4096 ≤ U.a * G.calls i := by
    rcases le_total U.a 1 with h | h
    · exact h₂.trans (mul_le_mul_of_nonneg_right (by nlinarith) hk.le)
    · exact h₁.trans (le_mul_of_one_le_left hk.le h)
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le]

/-- A valid guess gives a normalized supporting halfspace and a core
of radius at most one about any valid initialization core. -/
theorem local_support {C : Body a D b} (O : Oracle C) (f : Fits U D b)
    (ho : o ∈ C.core) (hv : ‖v‖ = 1) :
    let k := O.answer (-v) - b • v
    k ∈ C.core ∧ ‖localPoint D b o k‖ ≤ 1 ∧
      ∀ p ∈ C.core, ⟪v,localPoint D b o p - localPoint D b o k⟫ ≤ 0 := by
  obtain ⟨hk, hs⟩ := O.core_reply C f.nonneg (q := -v) (by simpa using hv)
  rw [smul_neg, ← sub_eq_add_neg] at hk hs
  refine ⟨hk, ?_, ?_⟩
  · rw [local_norm f.width, div_le_one f.width]
    exact C.core_width f.nonneg (by linarith [f.width]) hk ho
  · intro p hp
    rw [localPoint, localPoint, ← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_right]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr f.width.le)
    rw [inner_sub_right, sub_nonpos]
    simpa using hs p hp

theorem local_comparator {C : Body a D b} (O : Oracle C) (f : Fits U D b)
    (hn : 0 < n) (ho : o ∈ C.core) (hx : x ∈ C.carrier) :
    ∃ k ∈ C.core, ∃ w : Space n, ‖localPoint D b o k‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      localPoint D b o x = localPoint D b o k + U.a • w := by
  obtain ⟨k,hk,h⟩ := C.exists_core_near O hn f.nonneg hx
  have ha := U.pos
  refine ⟨k,hk,U.a⁻¹ • localPoint D b k x,?_,?_,?_⟩
  · rw [local_norm f.width, div_le_one f.width]
    exact C.core_width f.nonneg (by linarith [f.width]) hk ho
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), local_norm f.width,
      inv_mul_le_iff₀ ha, mul_one]
    exact (div_le_div_of_nonneg_right h f.width.le).trans f.le
  · rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    unfold localPoint
    rw [← smul_add, sub_add_sub_cancel']

end Lemmata.RollingBallRegret.Unknown
