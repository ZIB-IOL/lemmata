module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Damping
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.MonotoneVI

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Performative prediction: retraining queries only (`cor:erm`)

Manuscript: Section 10, Corollary `cor:erm` and its proof.

`T` is any selection of retrained points (`∀ w ∈ X, IsRetrain w (T w)`), and
`S(w) = (T(w) + sc)/(1+s)` (`smap`). The statements hold in every normed space (the manuscript
states the corollary in Euclidean space, where the evaluation count of `lem:nonexp` applies).

* `smap_nonexp`: `S` is nonexpansive;
* `smap_sub_T`: `‖S(w) − T(w)‖ ≤ sR/(1+s)`;
* `res_le_of_smap`: `r(w) ≤ ‖S(w) − w‖ + sR/(1+s)`;
* `exists_small_res`: a nonexpansive self-map of a nonempty compact convex set has, for every
  `ν > 0`, a point of residual `‖S(w) − w‖ ≤ ν` (existence form of `lem:nonexp`, by the
  contractions `(1−t)c + tS`);
* `erm_slack`: for `0 ≤ s ≤ ε/D`, `ε − sD/(1+s) ≥ ε²/(D+ε)`;
* `erm_after`: for `x = T(w)`, `g(x) ≤ αρ_perf D r(w)`, `r(x) ≤ ρ_perf r(w)`,
  `reg(x) ≤ αρ_perf² r(w)²/2`;
* `cor_erm`: existence of `w` with `r(w) ≤ ν + sR/(1+s)` together with the three bounds at
  `T(w)`; `cor_erm_eps`: `ρ_perf ≤ 1 + ε/D` (and `R ≤ D`) gives `r(w) ≤ ε`.

`OracleQueries.lean` bounds the number of exact retraining queries.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Set

namespace Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : Model E} {α β L : ℝ}

/-- `S(w) = (T(w) + sc)/(1+s)`. -/
noncomputable def smap (T : E → E) (s : ℝ) (c w : E) : E := damp s c (T w)

lemma smap_mem (h : m.Assm α β L) {T : E → E} (hT : ∀ w ∈ m.X, m.IsRetrain w (T w)) {s : ℝ}
    (hs : 0 ≤ s) {c w : E} (hc : c ∈ m.X) (hw : w ∈ m.X) : smap T s c w ∈ m.X :=
  damp_mem h.convex hs hc (hT w hw).1

/-- `S` is nonexpansive. -/
theorem smap_nonexp (h : m.Assm α β L) {T : E → E} (hT : ∀ w ∈ m.X, m.IsRetrain w (T w))
    {s : ℝ} (hs : 0 ≤ s) (hk : β * L ≤ α * (1 + s)) {c w w' : E} (hw : w ∈ m.X)
    (hw' : w' ∈ m.X) : ‖smap T s c w - smap T s c w'‖ ≤ ‖w - w'‖ := by
  have h1 : 0 < 1 + s := by linarith
  have hl := retrain_lip h hw hw' (hT w hw) (hT w' hw')
  have hl' : α * ‖T w - T w'‖ ≤ α * ((1 + s) * ‖w - w'‖) := by
    have := mul_le_mul_of_nonneg_right hk (norm_nonneg (w - w')); nlinarith
  have := le_of_mul_le_mul_left hl' h.alpha_pos
  unfold smap
  rw [damp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_le_iff₀ h1]
  exact this

/-- `‖S(w) − T(w)‖ ≤ sR/(1+s)`. -/
theorem smap_sub_T {T : E → E} (hT : ∀ w ∈ m.X, m.IsRetrain w (T w))
    {s R : ℝ} (hs : 0 ≤ s) {c w : E} (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hw : w ∈ m.X) :
    ‖smap T s c w - T w‖ ≤ s * R / (1 + s) := by
  have h1 : 0 < 1 + s := by linarith
  unfold smap
  rw [damp_sub_self hs, norm_smul, Real.norm_of_nonneg (div_nonneg hs h1.le), norm_sub_rev,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hR _ (hT w hw).1) hs) h1.le

/-- `r(w) ≤ ‖S(w) − w‖ + sR/(1+s)`. -/
theorem res_le_of_smap {T : E → E} (hT : ∀ w ∈ m.X, m.IsRetrain w (T w))
    {s R : ℝ} (hs : 0 ≤ s) {c w : E} (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hw : w ∈ m.X) :
    ‖w - T w‖ ≤ ‖smap T s c w - w‖ + s * R / (1 + s) := by
  have := smap_sub_T hT hs hR hw
  calc ‖w - T w‖ = ‖(w - smap T s c w) + (smap T s c w - T w)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_sub_rev]; linarith)

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`lem:nonexp`, existence.** A nonexpansive self-map of a nonempty compact convex set has a
point of residual at most `ν`, for every `ν > 0`. -/
theorem exists_small_res {X : Set E} (hcpt : IsCompact X) (hX : Convex ℝ X) {c : E}
    (hc : c ∈ X) {R : ℝ} (hR : ∀ x ∈ X, ‖x - c‖ ≤ R) {S : E → E} (hS : MapsTo S X X)
    (hne : ∀ x ∈ X, ∀ y ∈ X, ‖S x - S y‖ ≤ ‖x - y‖) {ν : ℝ} (hν : 0 < ν) :
    ∃ w ∈ X, ‖S w - w‖ ≤ ν := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c hc)
  set t := R / (R + ν)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
  set St : E → E := fun w => (1 - t) • c + t • S w
  have hSt : MapsTo St X X := fun w hw => hX hc (hS hw) (by linarith) ht0 (by ring)
  have hcon : ∀ x ∈ X, ∀ y ∈ X, ‖St x - St y‖ ≤ t * ‖x - y‖ := by
    intro x hx y hy
    have e : St x - St y = t • (S x - S y) := by simp only [St, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (hne x hx y hy) ht0
  obtain ⟨w, hw, hfix⟩ := exists_fixed_of_contr ⟨c, hc⟩ hcpt.isComplete hSt ht0 ht1 hcon
  refine ⟨w, hw, ?_⟩
  have e : S w - w = (1 - t) • (S w - c) := by
    have e1 : S w - w = S w - St w := by rw [hfix]
    rw [e1]; simp only [St, smul_sub, sub_smul, one_smul]; abel
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1 : 1 - t = ν / (R + ν) := by
    simp only [t]; field_simp; ring
  rw [h1]
  calc ν / (R + ν) * ‖S w - c‖ ≤ ν / (R + ν) * R :=
        mul_le_mul_of_nonneg_left (hR _ (hS hw)) (by positivity)
    _ ≤ ν := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- The slack in `cor:erm`: for `0 ≤ s ≤ ε/D`, `ε − sD/(1+s) ≥ ε²/(D+ε)`. -/
lemma erm_slack {ε D s : ℝ} (hε : 0 < ε) (hD : 0 < D) (hs : 0 ≤ s) (hsε : s ≤ ε / D) :
    ε ^ 2 / (D + ε) ≤ ε - s * D / (1 + s) := by
  have h1 : 0 < 1 + s := by linarith
  have hsD : s * D ≤ ε := by rwa [le_div_iff₀ hD] at hsε
  have h2 : s * D / (1 + s) ≤ ε * D / (D + ε) := by
    rw [div_le_div_iff₀ h1 (by positivity)]; nlinarith
  have e : ε - ε * D / (D + ε) = ε ^ 2 / (D + ε) := by field_simp; ring
  linarith

namespace Model

variable {m : Model E} {α β L : ℝ}

/-- **After one more evaluation** (`cor:erm`): `x = T(w)` satisfies `g(x) ≤ αρ_perf D r(w)`,
`r(x) ≤ ρ_perf r(w)` and `reg(x) ≤ αρ_perf² r(w)²/2`. -/
theorem erm_after (h : m.Assm α β L) {T : E → E} (hT : ∀ w ∈ m.X, m.IsRetrain w (T w))
    {D : ℝ} (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) {w : E} (hw : w ∈ m.X) :
    m.FOLE (T w) (α * rperf α β L * D * ‖w - T w‖) ∧
      ‖T w - T (T w)‖ ≤ rperf α β L * ‖w - T w‖ ∧
      m.reg (T w) (T (T w)) ≤ α / 2 * rperf α β L ^ 2 * ‖w - T w‖ ^ 2 := by
  have hα := h.alpha_pos
  have hκ := alpha_rperf (β := β) (L := L) hα
  set x := T w
  have hx : x ∈ m.X := (hT w hw).1
  have hfl := h.flip x hx w hw x hx
  rw [norm_sub_rev x w] at hfl
  -- `⟨A_x(x), x − u⟩ ≤ βL r(w) ‖x − u‖`
  have key : ∀ u ∈ m.X, m.A x x (x - u) ≤ β * L * ‖w - x‖ * ‖x - u‖ := by
    intro u hu
    have f := foc h hw (hT w hw) hu
    have e : u - x = -(x - u) := by abel
    rw [e, map_neg] at f
    have hl := dual_le (m.A x x - m.A w x) (x - u)
    rw [sub_apply] at hl
    have := mul_le_mul_of_nonneg_right hfl (norm_nonneg (x - u))
    linarith
  have hκ0 : 0 ≤ β * L := mul_nonneg h.beta_nonneg h.L_nonneg
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · rw [hκ]
    have := mul_le_mul_of_nonneg_left (hD x hx u hu) (mul_nonneg hκ0 (norm_nonneg (w - x)))
    linarith [key u hu]
  · have hl := retrain_lip h hw hx (hT w hw) (hT x hx)
    rw [← hκ, mul_assoc] at hl
    exact le_of_mul_le_mul_left (by linarith) hα
  · have hp := hT x hx
    have hreg := reg_le h hx hp
    have := key _ hp.1
    have e : α / 2 * rperf α β L ^ 2 * ‖w - x‖ ^ 2 = (β * L) ^ 2 / (2 * α) * ‖w - x‖ ^ 2 := by
      rw [← hκ]; field_simp
    rw [e]
    have hsq : β * L * ‖w - x‖ * ‖x - T x‖ - α / 2 * ‖x - T x‖ ^ 2
        ≤ (β * L) ^ 2 / (2 * α) * ‖w - x‖ ^ 2 := by
      have : 0 ≤ (β * L * ‖w - x‖ - α * ‖x - T x‖) ^ 2 / (2 * α) := by positivity
      have e2 : (β * L * ‖w - x‖ - α * ‖x - T x‖) ^ 2 / (2 * α)
          = (β * L) ^ 2 / (2 * α) * ‖w - x‖ ^ 2
            - (β * L * ‖w - x‖ * ‖x - T x‖ - α / 2 * ‖x - T x‖ ^ 2) := by
        field_simp; ring
      linarith
    linarith

/-- **`cor:erm` (existence).** For every `ν > 0` there is `w ∈ X` with
`r(w) ≤ ν + sR/(1+s)`; after one more evaluation `x = T(w)` satisfies the three bounds. -/
theorem cor_erm (h : m.Assm α β L) (hcpt : IsCompact m.X) {T : E → E}
    (hT : ∀ w ∈ m.X, m.IsRetrain w (T w)) {s R D ν : ℝ} {c : E} (hs : 0 ≤ s)
    (hk : β * L ≤ α * (1 + s)) (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R)
    (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) (hν : 0 < ν) :
    ∃ w ∈ m.X, ‖w - T w‖ ≤ ν + s * R / (1 + s) ∧
      m.FOLE (T w) (α * rperf α β L * D * ‖w - T w‖) ∧
      ‖T w - T (T w)‖ ≤ rperf α β L * ‖w - T w‖ ∧
      m.reg (T w) (T (T w)) ≤ α / 2 * rperf α β L ^ 2 * ‖w - T w‖ ^ 2 := by
  obtain ⟨w, hw, hres⟩ := exists_small_res hcpt h.convex hc hR
    (fun w hw => smap_mem h hT hs hc hw) (fun x hx y hy => smap_nonexp h hT hs hk hx hy) hν
  refine ⟨w, hw, ?_, erm_after h hT hD hw⟩
  have := res_le_of_smap hT hs hR hw
  linarith

/-- **`cor:erm`, `ρ_perf ≤ 1 + ε/D`.** With `R ≤ D` there is `w` with `r(w) ≤ ε` (take
`ν = ε²/(D+ε)`), and `x = T(w)` satisfies the three bounds. -/
theorem cor_erm_eps (h : m.Assm α β L) (hcpt : IsCompact m.X) {T : E → E}
    (hT : ∀ w ∈ m.X, m.IsRetrain w (T w)) {R D ε : ℝ} {c : E} (hε : 0 < ε) (hD0 : 0 < D)
    (hρ : rperf α β L ≤ 1 + ε / D) (hc : c ∈ m.X) (hR : ∀ x ∈ m.X, ‖x - c‖ ≤ R) (hRD : R ≤ D)
    (hD : ∀ u ∈ m.X, ∀ v ∈ m.X, ‖u - v‖ ≤ D) :
    ∃ w ∈ m.X, ‖w - T w‖ ≤ ε ∧
      m.FOLE (T w) (α * rperf α β L * D * ‖w - T w‖) ∧
      ‖T w - T (T w)‖ ≤ rperf α β L * ‖w - T w‖ ∧
      m.reg (T w) (T (T w)) ≤ α / 2 * rperf α β L ^ 2 * ‖w - T w‖ ^ 2 := by
  obtain ⟨hs, hk⟩ := excess_spec (β := β) (L := L) h.alpha_pos
  set s := excess α β L
  have hsε : s ≤ ε / D := by
    simp only [s, excess]
    exact max_le (by linarith) (by positivity)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c hc)
  obtain ⟨w, hw, hres, hrest⟩ := cor_erm h hcpt hT hs hk hc hR hD
    (ν := ε ^ 2 / (D + ε)) (by positivity)
  refine ⟨w, hw, ?_, hrest⟩
  have hsl := erm_slack hε hD0 hs hsε
  have : s * R / (1 + s) ≤ s * D / (1 + s) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRD hs) (by linarith)
  linarith

end Model

end Lemmata.PolyhedralPPAD.Performative
