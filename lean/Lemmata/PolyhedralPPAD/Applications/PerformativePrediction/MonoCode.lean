module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.NonexpCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lem:monotone` end to end on binary codes

Manuscript: Appendix `app:algorithms`, `lem:monotone` ("computed in time polynomial in the
input and `log(2+1/η)`").

Input `(I, e, C, ηₙ, η_d, D, K, H) : MonoIn β`: oracle data, the center `c = C/2^e ∈ X`,
`η = ηₙ/η_d`, and binary naturals `D ≥ sup_X ‖x − c‖` (`D ≥ 1`), `K` (Lipschitz constant of
`F`) and `H ≥ ‖F(c)‖`. The program `monoC` calls `nonexpC` with
`ν = ηₙ/(η_d·Den)`, `Den = 2(H + (K+ηₙ)D + 2D(K+ηₙ)²(4D²+1)η_d)`, a rational lower bound of
`monoPrec η D K H` (`monoNu_le`). Its code oracle answers `q − S(P q)` for the projected step
`S = pstep P (vreg F μ c) λ` (`μ = monoMu η D`, `λ = monoStep η D K`) within `(d+1)2^{-m}`;
building it from field answers and the projection is the job of the oracle adapters.

* **`poly_monoC`**: `Poly` for a `Poly` oracle.
* **`monoC_spec`**: for the output center `q`, `x = P q ∈ X` and `⟨F x, x − u⟩ ≤ η` on `X`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Module
open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace

/-- `Den = 2(H + (K+ηₙ)D + 2D(K+ηₙ)²(4D²+1)η_d)` on binary naturals. -/
def monoDen (D K H ηn ηd : List Bool) : List Bool :=
  mulB (nB 2) (addB (addB H (mulB (addB K ηn) D))
    (mulB (mulB (nB 2) D) (mulB (mulB (addB K ηn) (addB K ηn))
      (mulB (addB (mulB (nB 4) (mulB D D)) (nB 1)) ηd))))

lemma bv_monoDen (D K H ηn ηd : List Bool) :
    bv (monoDen D K H ηn ηd) = 2 * (bv H + (bv K + bv ηn) * bv D
      + 2 * bv D * ((bv K + bv ηn) * (bv K + bv ηn) * ((4 * (bv D * bv D) + 1) * bv ηd))) := by
  simp only [monoDen, bv_mulB, bv_addB, bv_nB]

/-- Input `(I, e, C, ηₙ, η_d, D, K, H)`. -/
abbrev MonoIn (β : Type) :=
  β × ℕ × List Word × List Bool × List Bool × List Bool × List Bool × List Bool

variable {β : Type} [Coded β]

/-- **`lem:monotone` on codes.** -/
def monoC (Gc : (β × ℕ × ℕ) × List Word → List Word) (x : MonoIn β) : ℕ × List Word :=
  nonexpC Gc (x.1, x.2.1, x.2.2.1, x.2.2.2.1,
    mulB x.2.2.2.2.1 (monoDen x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 x.2.2.2.1
      x.2.2.2.2.1), x.2.2.2.2.2.1)

attribute [local irreducible] nonexpC mulB addB nB in
theorem poly_monoC {Gc : (β × ℕ × ℕ) × List Word → List Word} (hGc : Poly Gc) :
    Poly (monoC Gc) := by
  unfold monoC
  have h1 := poly_nonexpC hGc
  have h2 : Poly (fun p : List Bool × List Bool × List Bool × List Bool × List Bool =>
      monoDen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    unfold monoDen; fun_prop
  fun_prop

/-- **The selected `ν` is at most `monoPrec`.** -/
lemma monoNu_le {D K H ηn ηd : List Bool} (hD : 0 < bv D) (hn : 0 < bv ηn) (hd : 0 < bv ηd) :
    (bv ηn : ℝ) / (bv (mulB ηd (monoDen D K H ηn ηd)) : ℕ)
      ≤ monoPrec ((bv ηn : ℝ) / bv ηd) (bv D) (bv K) (bv H) := by
  rw [bv_mulB, bv_monoDen]
  set η : ℝ := (bv ηn : ℝ) / bv ηd
  have hn1 : (1 : ℝ) ≤ bv ηn := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ bv ηd := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ bv D := by exact_mod_cast hD
  have hK : (0 : ℝ) ≤ bv K := by positivity
  have hH : (0 : ℝ) ≤ bv H := by positivity
  have hη : 0 < η := by positivity
  set μ := monoMu η (bv D)
  have hμ : 0 < μ := monoMu_pos hη
  have hμle : μ ≤ bv ηn := by
    simp only [μ, monoMu, η]
    calc (bv ηn : ℝ) / bv ηd / (4 * (bv D : ℝ) ^ 2 + 1) ≤ (bv ηn : ℝ) / bv ηd :=
          div_le_self (by positivity) (by nlinarith)
      _ ≤ bv ηn := div_le_self (by positivity) hd1
  have hμinv : 1 / μ ≤ (4 * ((bv D : ℝ) * bv D) + 1) * bv ηd := by
    simp only [μ, monoMu, η]
    rw [one_div_div, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (4 * (bv D : ℝ) ^ 2 + 1) * bv ηd := by positivity
    nlinarith [sq (bv D : ℝ)]
  set Z := (bv H : ℝ) + (bv K + μ) * bv D + 2 * bv D / monoStep η (bv D) (bv K)
  have hstep : 2 * (bv D : ℝ) / monoStep η (bv D) (bv K) = 2 * bv D * (bv K + μ) ^ 2 * (1 / μ) := by
    have hm : monoStep η (bv D) (bv K) = μ / (bv K + μ) ^ 2 := rfl
    rw [hm]; field_simp
  have hKμ : (bv K : ℝ) + μ ≤ bv K + bv ηn := by linarith
  have hZ : 2 * Z ≤ 2 * ((bv H : ℝ) + (bv K + bv ηn) * bv D
      + 2 * bv D * ((bv K + bv ηn) * (bv K + bv ηn) * ((4 * (bv D * bv D) + 1) * bv ηd))) := by
    simp only [Z]; rw [hstep]
    have h1 : ((bv K : ℝ) + μ) * bv D ≤ (bv K + bv ηn) * bv D := by gcongr
    have h2 : ((bv K : ℝ) + μ) ^ 2 ≤ (bv K + bv ηn) * (bv K + bv ηn) := by
      rw [sq]; exact mul_le_mul hKμ hKμ (by positivity) (by positivity)
    have h3 : 2 * (bv D : ℝ) * (bv K + μ) ^ 2 * (1 / μ)
        ≤ 2 * bv D * ((bv K + bv ηn) * (bv K + bv ηn) * ((4 * (bv D * bv D) + 1) * bv ηd)) := by
      have := mul_le_mul h2 hμinv (by positivity) (by positivity)
      calc 2 * (bv D : ℝ) * (bv K + μ) ^ 2 * (1 / μ) = 2 * bv D * ((bv K + μ) ^ 2 * (1 / μ)) := by
            ring
        _ ≤ _ := by gcongr
    linarith
  have hZ0 : 0 < Z := by
    have : 0 < monoStep η (bv D) (bv K) := monoStep_pos hη hK
    positivity
  unfold monoPrec
  push_cast
  rw [show (bv ηn : ℝ) / ((bv ηd : ℝ) * (2 * ((bv H : ℝ) + (bv K + bv ηn) * bv D
      + 2 * bv D * ((bv K + bv ηn) * (bv K + bv ηn) * ((4 * (bv D * bv D) + 1) * bv ηd)))))
      = η / (2 * ((bv H : ℝ) + (bv K + bv ηn) * bv D
      + 2 * bv D * ((bv K + bv ηn) * (bv K + bv ηn) * ((4 * (bv D * bv D) + 1) * bv ηd)))) by
    simp only [η]; field_simp]
  exact div_le_div_of_nonneg_left hη.le (by positivity) hZ

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ}

/-- **`lem:monotone` end to end on codes.** For a monotone `K`-Lipschitz field `F` on `X`, a
center `c = C/2^e ∈ X` with `X ⊆ B̄(c, D)`, `‖F c‖ ≤ H`, and a code oracle for `q − S(P q)`
(`S` the projected step of the regularized field) within `(d+1)2^{-m}` at the requested
`(n, m)`, the output center `q` gives `x = P q ∈ X` with `⟨F x, x − u⟩ ≤ η` for all `u ∈ X`. -/
theorem monoC_spec [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W)
    (hd : 0 < finrank ℝ W) (hcard : d = finrank ℝ W) {X : Set W} (hcpt : IsCompact X)
    (hX : Convex ℝ X) {P : W → W} (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    (Gc : (β × ℕ × ℕ) × List Word → List Word) (I : β) (e : ℕ) {C : List Word}
    {c : Fin d → ℤ} (hC : RepV C c) {ηn ηd D Kb Hb : List Bool} (hηn : 0 < bv ηn)
    (hηd : 0 < bv ηd) (hD0 : 0 < bv D)
    (hc : toW b (fun i => (c i : ℚ) / 2 ^ e) ∈ X)
    (hD : ∀ x ∈ X, ‖x - toW b (fun i => (c i : ℚ) / 2 ^ e)‖ ≤ bv D) {F : W → W}
    (hmono : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪F x - F y, x - y⟫)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ bv Kb * ‖x - y‖)
    (hH : ‖F (toW b (fun i => (c i : ℚ) / 2 ^ e))‖ ≤ bv Hb)
    {G : ℕ → ℕ → (Fin d → ℤ) → Fin d → ℤ}
    (hGc : ∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v))
    (hacc : ∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - pstep P (vreg F (monoMu ((bv ηn : ℝ) / bv ηd) (bv D))
              (toW b (fun i => (c i : ℚ) / 2 ^ e)))
            (monoStep ((bv ηn : ℝ) / bv ηd) (bv D) (bv Kb))
            (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) :
    ∃ Y : Fin d → ℤ, RepV (monoC Gc (I, e, C, ηn, ηd, D, Kb, Hb)).2 Y ∧
      P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, e, C, ηn, ηd, D, Kb, Hb)).1)) ∈ X ∧
      ∀ u ∈ X, ⟪F (P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, e, C, ηn, ηd, D, Kb, Hb)).1))),
        P (toW b (fun i => (Y i : ℚ) / 2 ^ (monoC Gc (I, e, C, ηn, ηd, D, Kb, Hb)).1)) - u⟫
        ≤ (bv ηn : ℝ) / bv ηd := by
  set c' := toW b (fun i => (c i : ℚ) / 2 ^ e)
  set η : ℝ := (bv ηn : ℝ) / bv ηd
  have hη : 0 < η := by positivity
  have hK : (0 : ℝ) ≤ bv Kb := by positivity
  have hD₂ : (0 : ℝ) < bv D := by exact_mod_cast hD0
  obtain ⟨hS, hnx⟩ := pstep_nonexp (D₂ := (bv D : ℝ)) (c := c') hP hK hη hmono hlip
  set Den := mulB ηd (monoDen D Kb Hb ηn ηd)
  have hDen : 0 < bv Den := by
    simp only [Den, bv_mulB, bv_monoDen]; positivity
  obtain ⟨Y, hY, hres⟩ := nonexpC_spec b hd hcard hcpt hX hP hS hnx Gc I e hC hηn hDen hD hGc
    hacc
  refine ⟨Y, hY, (hP _).1, ?_⟩
  have hres' := hres.trans (monoNu_le hD0 hηn hηd)
  exact mono_gap hP hc hD₂ hD hK hlip hη (hP _).1 hH hres'

end Lemmata.PolyhedralPPAD.Performative
