module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Bounded

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max with all parameters constant: rescaling and the transfer

Manuscript: proof of Theorem `thm:bounded`. With `q = ⌈√d⌉` the feasible set of
`thm:minmax` is scaled by `1/q`: `K' = K/q = {(x,y) : (qx, qy) ∈ K}`. On `K'` the saturated
payoff `f'` equals `(1/(2q²))(qy − qx)ᵀ M (qx)`, so an `(ε, δ)`-local min–max equilibrium of
`(f', K')` scales to an `(ε, qδ)`-local equilibrium of `thm:minmax` with `γ = 1/(2q²)`.
With `a = ρ/128`, `δ = a`, `ε = 2a²` this is `ε = 4aγq·(qa)`, and `transfer_ceil` gives
`gap_P(qx; M) ≤ (129/256) ρ`. We also record the remaining numerical promises:
`K' ⊆ [0,1/q]^{2d}` has squared diameter at most `2`, `B = G = 1`, `L = 2`,
`Gδ = C_* ε` with `C_* = 1/(2a)`, and the local regime `Lδ² < 2ε`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scaled band `K' = {(x,y) : (qx, qy) ∈ K}`. -/
def sband (P : Set (ι → ℝ)) (a q : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (q • p.1, q • p.2) ∈ band P a}

omit [Fintype ι] [DecidableEq ι] in
lemma sband_scaled_mem_cube {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) {a q : ℝ}
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ sband P a q) : q • p.1 ∈ cube ι ∧ q • p.2 ∈ cube ι :=
  ⟨hcube hp.1, hcube hp.2.1⟩

omit [Fintype ι] [DecidableEq ι] in
/-- For `q ≥ 1`, `K' ⊆ [0,1/q]^ι × [0,1/q]^ι ⊆ [0,1]^ι × [0,1]^ι`. -/
lemma sband_coord {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) {a q : ℝ} (hq : 0 < q)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ sband P a q) (k : ι) :
    0 ≤ p.1 k ∧ p.1 k ≤ 1 / q ∧ 0 ≤ p.2 k ∧ p.2 k ≤ 1 / q := by
  obtain ⟨h1, h2⟩ := sband_scaled_mem_cube hcube hp
  have a1 := h1 k; have a2 := h2 k
  simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right a1.1 hq
  · rw [le_div_iff₀ hq]; linarith
  · exact nonneg_of_mul_nonneg_right a2.1 hq
  · rw [le_div_iff₀ hq]; linarith

omit [Fintype ι] [DecidableEq ι] in
lemma sband_subset_cube {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) {a q : ℝ} (hq : 1 ≤ q)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ sband P a q) : p.1 ∈ cube ι ∧ p.2 ∈ cube ι := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> obtain ⟨b1, b2, b3, b4⟩ := sband_coord hcube hq0 hp k
  · exact ⟨b1, b2.trans h1⟩
  · exact ⟨b3, b4.trans h1⟩

omit [DecidableEq ι] in
/-- The squared diameter of `K'` is at most `2` when `|ι| ≤ q²`. -/
theorem sband_diam_sq {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) {a q : ℝ} (hq : 0 < q)
    (hd : (Fintype.card ι : ℝ) ≤ q ^ 2) {p p' : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ sband P a q) (hp' : p' ∈ sband P a q) :
    dot (p.1 - p'.1) (p.1 - p'.1) + dot (p.2 - p'.2) (p.2 - p'.2) ≤ 2 := by
  have hs : ∀ (u v : ι → ℝ), (∀ k, 0 ≤ u k ∧ u k ≤ 1 / q) → (∀ k, 0 ≤ v k ∧ v k ≤ 1 / q) →
      dot (u - v) (u - v) ≤ 1 := by
    intro u v hu hv
    have hsup : SupLE (u - v) (1 / q) := fun k => by
      have := hu k; have := hv k
      simp only [Pi.sub_apply]; rw [abs_le]; constructor <;> linarith
    refine (dot_self_le_of_supLE hsup).trans ?_
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    exact hd
  have c := fun k => sband_coord hcube hq hp k
  have c' := fun k => sband_coord hcube hq hp' k
  have := hs p.1 p'.1 (fun k => ⟨(c k).1, (c k).2.1⟩) (fun k => ⟨(c' k).1, (c' k).2.1⟩)
  have := hs p.2 p'.2 (fun k => ⟨(c k).2.2.1, (c k).2.2.2⟩)
    (fun k => ⟨(c' k).2.2.1, (c' k).2.2.2⟩)
  linarith

omit [DecidableEq ι] in
/-- Rescaling transfer: an `(ε, δ)`-local min–max equilibrium of the saturated instance
`(f', K')` scales by `q` to an `(ε, qδ)`-local equilibrium of the instance of `thm:minmax`
with `γ = 1/(2q²)` on `K`. -/
theorem rescale_transfer {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) (M : Matching ι)
    {a q ε δ : ℝ} (hq : 0 < q) {x y : ι → ℝ}
    (heq : IsLocalMinMax (bpayoff q M) (sband P a q) ε δ x y) :
    IsLocalMinMax (payoff (1 / (2 * q ^ 2)) M) (band P a) ε (q * δ) (q • x) (q • y) := by
  obtain ⟨hK, hmin, hmax⟩ := heq
  obtain ⟨hx, hy⟩ := sband_scaled_mem_cube hcube hK
  have hval : ∀ {u v : ι → ℝ}, (u, v) ∈ sband P a q →
      bpayoff q M u v = payoff (1 / (2 * q ^ 2)) M (q • u) (q • v) := fun h =>
    bpayoff_eq_scaled M (sband_scaled_mem_cube hcube h).1 (sband_scaled_mem_cube hcube h).2
  have hinv : ∀ U : ι → ℝ, q • (q⁻¹ • U) = U := fun U => smul_inv_smul₀ hq.ne' U
  have hlen : ∀ U z : ι → ℝ, l2 (U - q • z) ≤ q * δ → l2 (q⁻¹ • U - z) ≤ δ := by
    intro U z h
    have e : q⁻¹ • U - z = q⁻¹ • (U - q • z) := by
      rw [smul_sub, inv_smul_smul₀ hq.ne']
    rw [e, l2_smul, abs_of_pos (inv_pos.mpr hq)]
    calc q⁻¹ * l2 (U - q • z) ≤ q⁻¹ * (q * δ) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq.le)
      _ = δ := by field_simp
  refine ⟨hK, fun U hU hUl => ?_, fun V hV hVl => ?_⟩
  · have hu : (q⁻¹ • U, y) ∈ sband P a q := by
      show (q • (q⁻¹ • U), q • y) ∈ band P a; rw [hinv]; exact hU
    have := hmin _ hu (hlen U x hUl)
    rwa [hval hK, hval hu, hinv] at this
  · have hv : (x, q⁻¹ • V) ∈ sband P a q := by
      show (q • x, q • (q⁻¹ • V)) ∈ band P a; rw [hinv]; exact hV
    have := hmax _ hv (hlen V y hVl)
    rwa [hval hK, hval hv, hinv] at this

omit [DecidableEq ι] in
/-- Theorem `thm:bounded`, soundness: for `q = ⌈√d⌉`, `a = ρ/128`, every
`(2a², a)`-local min–max equilibrium `(x,y)` of the saturated instance `(f', K')` yields the
point `q x ∈ P` with `gap_P(qx; M) ≤ (129/256) ρ`. -/
theorem bounded_transfer {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hcube : P ⊆ cube ι)
    (M : Matching ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 128) (hd : 0 < Fintype.card ι)
    {x y : ι → ℝ}
    (heq : IsLocalMinMax (bpayoff (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ) M)
      (sband P (ρ / 128) (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ))
      (2 * (ρ / 128) ^ 2) (ρ / 128) x y) :
    (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ) • x ∈ P ∧
    GapLE P M ((⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ) • x) (129 / 256 * ρ) := by
  set q : ℝ := (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ) with hq_def
  have hq1 : 1 ≤ q := by
    rw [hq_def]
    have : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hd
    exact this.trans (Nat.le_ceil _)
  have hq : 0 < q := by linarith
  have h := rescale_transfer hcube M hq heq
  refine ⟨h.1.1, ?_⟩
  have e : 4 * (ρ / 128) * (1 / (2 * q ^ 2)) * q * (q * (ρ / 128)) = 2 * (ρ / 128) ^ 2 := by
    field_simp; norm_num
  rw [← e] at h
  exact transfer_ceil hconv hcube M hρ hρ1 (by positivity) (by positivity) hd
    (by nlinarith) h

/-- Theorem `thm:bounded`, the promises of the saturated instance with `q = ⌈√d⌉`,
`a = ρ/128`, `B = G = 1`, `L = 2`, `δ = a`, `ε = 2a²`, on the whole cube
`[0,1]^ι × [0,1]^ι`:
range `|f'| ≤ B`; `G`-Lipschitz; the explicit gradient with Taylor remainder at most
`(7/8)‖·‖² ≤ (L/2)‖·‖²`; `L`-Lipschitz gradient; concavity in the maximizer; agreement with
`½ (y−x)ᵀ M x` in value and gradient on `K'`; `K'` inside the cube with squared diameter at
most `2`; `Gδ = C_* ε` for `C_* = 1/(2a)`; and the local regime `Lδ² < 2ε`, i.e.
`δ < √(2ε/L)`. -/
theorem bounded_promises {P : Set (ι → ℝ)} (hcube : P ⊆ cube ι) (M : Matching ι)
    {ρ : ℝ} (hρ : 0 < ρ) (hd : 0 < Fintype.card ι) :
    let q : ℝ := (⌈Real.sqrt (Fintype.card ι)⌉₊ : ℝ)
    let a : ℝ := ρ / 128
    let B : ℝ := 1
    let G : ℝ := 1
    let L : ℝ := 2
    let δ : ℝ := a
    let ε : ℝ := 2 * a ^ 2
    (∀ x y, x ∈ cube ι → y ∈ cube ι → |bpayoff q M x y| ≤ B) ∧
    (∀ x y x' y', x ∈ cube ι → y ∈ cube ι → x' ∈ cube ι → y' ∈ cube ι →
      |bpayoff q M x y - bpayoff q M x' y'|
        ≤ G * Real.sqrt (dot (x - x') (x - x') + dot (y - y') (y - y'))) ∧
    (∀ x y x' y', x ∈ cube ι → y ∈ cube ι → x' ∈ cube ι → y' ∈ cube ι →
      |bpayoff q M x' y' - bpayoff q M x y
          - (dot (bgradX q M x y) (x' - x) + dot (bgradY q M x y) (y' - y))|
        ≤ L / 2 * (dot (x' - x) (x' - x) + dot (y' - y) (y' - y))) ∧
    (∀ x y x' y', x ∈ cube ι → y ∈ cube ι → x' ∈ cube ι → y' ∈ cube ι →
      dot (bgradX q M x y - bgradX q M x' y') (bgradX q M x y - bgradX q M x' y')
        + dot (bgradY q M x y - bgradY q M x' y') (bgradY q M x y - bgradY q M x' y')
        ≤ L ^ 2 * (dot (x - x') (x - x') + dot (y - y') (y - y'))) ∧
    (∀ x, x ∈ cube ι → ConcaveOn ℝ Set.univ (fun y => bpayoff q M x y)) ∧
    (∀ x y, (x, y) ∈ sband P a q →
      bpayoff q M x y = payoff (1 / 2) M x y ∧
      bgradX q M x y = gradX (1 / 2) M x y ∧ bgradY q M x y = gradY (1 / 2) M x) ∧
    (∀ p ∈ sband P a q, p.1 ∈ cube ι ∧ p.2 ∈ cube ι) ∧
    (∀ p ∈ sband P a q, ∀ p' ∈ sband P a q,
      dot (p.1 - p'.1) (p.1 - p'.1) + dot (p.2 - p'.2) (p.2 - p'.2) ≤ 2) ∧
    G * δ = 1 / (2 * a) * ε ∧ L * δ ^ 2 < 2 * ε ∧ δ < Real.sqrt (2 * ε / L) := by
  intro q a B G L δ ε
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hd
    exact this.trans (Nat.le_ceil _)
  have hq : 0 < q := by linarith
  have hdq : (Fintype.card ι : ℝ) ≤ q ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt (Fintype.card ι))) 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have ha : 0 < a := by positivity
  refine ⟨fun x y hx hy => bpayoff_abs_le hq hdq M hx hy,
    fun x y x' y' hx hy hx' _ => bpayoff_lipschitz hq hdq M hx hy hx',
    fun x y x' y' hx _ hx' hy' => (bpayoff_taylor hq M hx hx' hy').trans
      (mul_le_mul_of_nonneg_right (by norm_num)
        (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _))),
    fun x y x' y' hx _ hx' hy' => (bgrad_lipschitz_sq hq M hx hx' hy').trans (le_of_eq (by norm_num)),
    fun x hx => bpayoff_concave_y hq.le M fun k => (hx k).1,
    fun x y h => bpayoff_agree hq M (sband_scaled_mem_cube hcube h).1
      (sband_scaled_mem_cube hcube h).2,
    fun p hp => sband_subset_cube hcube hq1 hp,
    fun p hp p' hp' => sband_diam_sq hcube hq hdq hp hp',
    ?_, ?_, ?_⟩
  · simp only [G, δ, ε]; field_simp
  · simp only [L, δ, ε]; nlinarith [sq_pos_of_pos ha]
  · simp only [L, δ, ε]
    rw [Real.lt_sqrt ha.le]
    nlinarith [sq_pos_of_pos ha]

end Lemmata.PolyhedralPPAD.MinMax
