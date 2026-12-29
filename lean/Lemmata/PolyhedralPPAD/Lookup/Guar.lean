module

public import Lemmata.PolyhedralPPAD.Field.Eval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The decoder and the guarantees of `lem:lookup` from part 1

Manuscript: `lem:lookup`, the decoder and part 2.

The decoder `dec` returns the label whose code word is within `1/4` of `c̄` in every
coordinate, if there is one (it is unique, since code words are `±1` arrays). `guar_of`
turns the closeness of part 1 into both guarantees `LookupGuar`, for any output whose first
array has entries in `[-1, 1]`: part 2 is algebra (`part2_alg`): an array `x` within `σ/16` of
`c_v` with `⟨x, c_v − c̄⟩_m ≤ σ/16` forces `1 − ‖c̄‖²_m ≤ 3σ/8` and `‖c̄ − c_v‖²_m ≤ 3σ/8`, so
part 1 applies and the decoded label is `v` (code words are `√(7/4)` apart).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Field

variable {m : ℕ} {G : Graph} (C : Code G m)

/-- The decoder: the label whose code word is within `1/4` of `c̄` in every coordinate. -/
noncomputable def dec (o : LkOut m) : Option G.Lb := by
  classical
  exact if h : ∃ v, ∀ i, |o.cb i - C.c v i| ≤ 1 / 4 then some (Classical.choose h) else none

variable {C}

lemma nd2_of_abs {b : Fin m → ℝ} {v : G.Lb} (h : ∀ i, |b i - C.c v i| ≤ 1 / 4) :
    Code.nd2 b (C.c v) ≤ (1 / 4) ^ 2 :=
  ndot_self_le_of_abs fun i => by simpa using h i

lemma close_uniq {b : Fin m → ℝ} {v w : G.Lb} (hv : ∀ i, |b i - C.c v i| ≤ 1 / 4)
    (hw : ∀ i, |b i - C.c w i| ≤ 1 / 4) : v = w := by
  by_contra hvw
  have h := nd2_tri (by norm_num) (by norm_num)
    ((nd2_comm _ _).le.trans (nd2_of_abs hv)) (nd2_of_abs hw)
  have := C.code_dist hvw
  norm_num at h; linarith

lemma dec_eq {o : LkOut m} {v : G.Lb} (hv : ∀ i, |o.cb i - C.c v i| ≤ 1 / 4) :
    dec C o = some v := by
  classical
  have h : ∃ v, ∀ i, |o.cb i - C.c v i| ≤ 1 / 4 := ⟨v, hv⟩
  unfold dec
  rw [dif_pos h]
  exact congrArg some (close_uniq (Classical.choose_spec h) hv)

lemma ndot_sub_left' (x x' y : Fin m → ℝ) : ndot (x - x') y = ndot x y - ndot x' y := by
  unfold ndot; rw [dot_sub_left, sub_div]

lemma amgm (k : ℝ) (u a : Fin m → ℝ) : 2 * k * ndot u a ≤ k ^ 2 * ndot u u + ndot a a := by
  unfold ndot dot
  have h : 2 * k * ∑ i, u i * a i ≤ k ^ 2 * ∑ i, u i * u i + ∑ i, a i * a i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (k * u i - a i)]
  have hm : (0 : ℝ) ≤ Fintype.card (Fin m) := Nat.cast_nonneg _
  calc 2 * k * ((∑ i, u i * a i) / Fintype.card (Fin m))
      = (2 * k * ∑ i, u i * a i) / Fintype.card (Fin m) := by ring
    _ ≤ (k ^ 2 * ∑ i, u i * u i + ∑ i, a i * a i) / Fintype.card (Fin m) :=
        div_le_div_of_nonneg_right h hm
    _ = _ := by ring

/-- Part 2 of `lem:lookup`, the algebra. -/
lemma part2_alg {b : Fin m → ℝ} (hb : ∀ i, |b i| ≤ 1) {σ : ℝ} (hσ : 0 < σ) (y : Fin m → ℝ)
    (v : G.Lb) (h1 : Code.nd2 y (C.c v) ≤ (σ / 16) ^ 2) (h2 : ndot y (C.c v - b) ≤ σ / 16) :
    1 - ndot b b ≤ 3 * σ / 8 ∧ Code.nd2 (C.c v) b ≤ 3 * σ / 8 := by
  set c := C.c v
  set ε := σ / 16 with hε
  have hε0 : 0 < ε := by positivity
  have hcc : ndot c c = 1 := C.ndot_self v
  have hbb : ndot b b ≤ 1 := by simpa using ndot_self_le_of_abs hb
  have hc1 : ∀ i, |c i| ≤ 1 := fun i => by rcases C.sign v i with h | h <;> simp [c, h]
  have haa : ndot (c - b) (c - b) ≤ 4 := by
    have := ndot_self_le_of_abs (x := c - b) (a := 2) fun i => by
      simp only [Pi.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hc1 i, hb i])
    norm_num at this; exact this
  have huu : ndot (c - y) (c - y) ≤ ε ^ 2 := by
    rw [← Code.nd2, nd2_comm]; exact h1
  have hua : ndot (c - y) (c - b) ≤ 2 * ε := by
    have := amgm (2 / ε) (c - y) (c - b)
    have e : (2 / ε) ^ 2 * ndot (c - y) (c - y) ≤ 4 := by
      calc (2 / ε) ^ 2 * ndot (c - y) (c - y) ≤ (2 / ε) ^ 2 * ε ^ 2 :=
            mul_le_mul_of_nonneg_left huu (by positivity)
        _ = 4 := by field_simp; norm_num
    have h8 : 2 * (2 / ε) * ndot (c - y) (c - b) ≤ 8 := by linarith
    rw [show 2 * (2 / ε) * ndot (c - y) (c - b) = (4 / ε) * ndot (c - y) (c - b) by ring] at h8
    rw [div_mul_eq_mul_div, div_le_iff₀ hε0] at h8
    linarith
  -- linear identities
  have hya : ndot y (c - b) = ndot c (c - b) - ndot (c - y) (c - b) := by
    rw [ndot_sub_left']; ring
  have hca : ndot c (c - b) = 1 - ndot c b := by rw [Code.ndot_sub_right, hcc]
  have hba : ndot b (c - b) = ndot c b - ndot b b := by rw [Code.ndot_sub_right, ndot_comm b c]
  have haa' : ndot (c - b) (c - b) = ndot c (c - b) - ndot b (c - b) := ndot_sub_left' _ _ _
  have hca3 : ndot c (c - b) ≤ 3 * ε := by linarith
  have h0 := ndot_self_nonneg (c - b)
  refine ⟨by linarith, ?_⟩
  show ndot (c - b) (c - b) ≤ 3 * σ / 8
  linarith

/-- Both guarantees of `lem:lookup` from the closeness of part 1. -/
theorem guar_of {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 1000) (o : LkOut m)
    (hb : ∀ i, |o.cb i| ≤ 1) (hp : 1 - ndot o.cb o.cb ≤ 2 * σ → ∃ v, CloseLift C o v) :
    LookupGuar C σ o (dec C o) := by
  refine ⟨fun h => ?_, fun y v h1 h2 => ?_⟩
  · obtain ⟨v, hv⟩ := hp h
    exact ⟨v, dec_eq hv.cb, hv⟩
  · obtain ⟨hn, hd⟩ := part2_alg hb hσ0 y v h1 h2
    refine ⟨by linarith, ?_⟩
    obtain ⟨w, hw⟩ := hp (by linarith)
    rw [dec_eq hw.cb]
    by_contra hvw
    have hvw' : v ≠ w := fun h => hvw (congrArg some h.symm)
    have hd' : Code.nd2 (C.c v) o.cb ≤ (1 / 4) ^ 2 := hd.trans (by nlinarith)
    have h := nd2_tri (by norm_num) (by norm_num) hd' (nd2_of_abs hw.cb)
    have := C.code_dist hvw'
    norm_num at h; linarith

end Lemmata.PolyhedralPPAD.Field
