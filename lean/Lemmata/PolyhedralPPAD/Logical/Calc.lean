module

public import Lemmata.PolyhedralPPAD.Logical.Ramp

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Calculations and their approximation by clip programs

Manuscript: Section 6 ("a calculation is a fixed finite sequence of layers…") and the first
paragraph of `lem:logical`.

A calculation is an array expression built from array inputs, broadcast scalar inputs,
rational constant arrays, sums, rational multiples, `clip`, averages (broadcast), and
`un f a b e = f ∘ clamp_[a,b] ∘ e` for a function `f` continuous on `[a, b]` with rational
endpoints. Products, squares, square roots and divisions with cutoffs are instances of `un`
(products through `xy = ((x+y)² − (x−y)²)/4` on a bounded range).

`asem N` replaces every `un` node by its ramp interpolant with `N` pieces and rational node
values `⌊f(s_k)N⌋/N`. `asem` is exactly what a clip program computes (`Logical/Compile`).
`approx` is the approximation theorem: for every `η > 0` and all large `N`, the
calculation and its resolution-`N` version differ by at most `η` in every entry, uniformly
over *all* inputs and *all* array lengths `m`: `N₀` is chosen before `m` is quantified.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

/-- Calculations with `nIn` array inputs and `nSc` scalar inputs. The syntax does **not**
depend on the array length `m`: one calculation is interpreted at every `m`, with array
constants (code words) supplied as array inputs. This is what makes the resolution of
`approx`, the program depth and the coefficients uniform in the ambient dimension. -/
inductive Calc (nIn nSc : ℕ) : Type
  | inp (k : Fin nIn)
  | sc (k : Fin nSc)
  | cst (c : ℚ)
  | add (e₁ e₂ : Calc nIn nSc)
  | smul (q : ℚ) (e : Calc nIn nSc)
  | clip (e : Calc nIn nSc)
  | avg (e : Calc nIn nSc)
  | un (f : ℝ → ℝ) (a b : ℚ) (e : Calc nIn nSc)

namespace Calc

variable {nIn nSc : ℕ}

/-- Well-formedness: every `un` node has `a < b` and `f` continuous on `[a, b]`. -/
def WF : Calc nIn nSc → Prop
  | inp _ => True
  | sc _ => True
  | cst _ => True
  | add e₁ e₂ => e₁.WF ∧ e₂.WF
  | smul _ e => e.WF
  | clip e => e.WF
  | avg e => e.WF
  | un f a b e => a < b ∧ ContinuousOn f (Set.Icc (a : ℝ) b) ∧ e.WF

/-- Exact semantics. -/
noncomputable def sem {m : ℕ} : Calc nIn nSc → (Fin nIn → Fin m → ℝ) → (Fin nSc → ℝ) → Fin m → ℝ
  | inp k, u, _ => u k
  | sc k, _, σ => fun _ => σ k
  | cst c, _, _ => fun _ => (c : ℝ)
  | add e₁ e₂, u, σ => fun i => e₁.sem u σ i + e₂.sem u σ i
  | smul q e, u, σ => fun i => (q : ℝ) * e.sem u σ i
  | clip e, u, σ => fun i => Logical.clip (e.sem u σ i)
  | avg e, u, σ => fun _ => Logical.avg (e.sem u σ)
  | un f a b e, u, σ => fun i => f (clampI a b (e.sem u σ i))

/-- Rational node values `⌊f(s_k) N⌋ / N`. -/
noncomputable def node (f : ℝ → ℝ) (a b : ℚ) (N k : ℕ) : ℚ :=
  (⌊f (a + k * ((b - a) / N)) * N⌋ : ℚ) / N

lemma node_err (f : ℝ → ℝ) (a b : ℚ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    |((node f a b N k : ℚ) : ℝ) - f (a + k * (((b : ℝ) - a) / N))| ≤ 1 / N := by
  unfold node
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set y := f (a + k * (((b : ℝ) - a) / N))
  push_cast
  have h1 := Int.floor_le (y * N)
  have h2 := Int.lt_floor_add_one (y * N)
  have e : ((⌊y * N⌋ : ℤ) : ℝ) / N - y = (((⌊y * N⌋ : ℤ) : ℝ) - y * N) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
  constructor <;> linarith

/-- Semantics at resolution `N`: `un` nodes by ramp interpolation. -/
noncomputable def asem {m : ℕ} (N : ℕ) : Calc nIn nSc → (Fin nIn → Fin m → ℝ) → (Fin nSc → ℝ) →
    Fin m → ℝ
  | inp k, u, _ => u k
  | sc k, _, σ => fun _ => σ k
  | cst c, _, _ => fun _ => (c : ℝ)
  | add e₁ e₂, u, σ => fun i => e₁.asem N u σ i + e₂.asem N u σ i
  | smul q e, u, σ => fun i => (q : ℝ) * e.asem N u σ i
  | clip e, u, σ => fun i => Logical.clip (e.asem N u σ i)
  | avg e, u, σ => fun _ => Logical.avg (e.asem N u σ)
  | un f a b e, u, σ => fun i =>
      interp a (((b : ℝ) - a) / N) N (fun k => (node f a b N k : ℝ)) (e.asem N u σ i)

lemma avg_close {m : ℕ} {x y : Fin m → ℝ} {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, |x i - y i| ≤ η) :
    |Logical.avg x - Logical.avg y| ≤ η := by
  rw [avg_sub]
  unfold Logical.avg
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [hη]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_div, abs_of_pos hm', div_le_iff₀ hm']
  calc |∑ i, (x - y) i| ≤ ∑ i, |(x - y) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, η := sum_le_sum fun i _ => h i
    _ = η * m := by simp [mul_comm]

/-- **Approximation**: uniform convergence of the resolution-`N` semantics. -/
theorem approx : ∀ (e : Calc nIn nSc), e.WF → ∀ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (m : ℕ) (u : Fin nIn → Fin m → ℝ) σ i, |e.asem N u σ i - e.sem u σ i| ≤ η
  | inp k, _, η, hη => ⟨0, fun N _ m u σ i => by simp [asem, sem, hη.le]⟩
  | sc k, _, η, hη => ⟨0, fun N _ m u σ i => by simp [asem, sem, hη.le]⟩
  | cst c, _, η, hη => ⟨0, fun N _ m u σ i => by simp [asem, sem, hη.le]⟩
  | add e₁ e₂, ⟨h₁, h₂⟩, η, hη => by
      obtain ⟨N₁, hN₁⟩ := approx e₁ h₁ (η / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := approx e₂ h₂ (η / 2) (by linarith)
      refine ⟨max N₁ N₂, fun N hN m u σ i => ?_⟩
      have a1 := hN₁ N (le_of_max_le_left hN) m u σ i
      have a2 := hN₂ N (le_of_max_le_right hN) m u σ i
      simp only [asem, sem]
      calc |e₁.asem N u σ i + e₂.asem N u σ i - (e₁.sem u σ i + e₂.sem u σ i)|
          = |(e₁.asem N u σ i - e₁.sem u σ i) + (e₂.asem N u σ i - e₂.sem u σ i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add a1 a2
        _ = η := by ring
  | smul q e, he, η, hη => by
      obtain ⟨N₁, hN₁⟩ := approx e he (η / (|(q : ℝ)| + 1)) (by positivity)
      refine ⟨N₁, fun N hN m u σ i => ?_⟩
      have a1 := hN₁ N hN m u σ i
      simp only [asem, sem]
      rw [← mul_sub, abs_mul]
      calc |(q : ℝ)| * |e.asem N u σ i - e.sem u σ i| ≤ |(q : ℝ)| * (η / (|(q : ℝ)| + 1)) :=
            mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
        _ ≤ (|(q : ℝ)| + 1) * (η / (|(q : ℝ)| + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η := by field_simp
  | clip e, he, η, hη => by
      obtain ⟨N₁, hN₁⟩ := approx e he η hη
      exact ⟨N₁, fun N hN m u σ i => (clip_lip _ _).trans (hN₁ N hN m u σ i)⟩
  | avg e, he, η, hη => by
      obtain ⟨N₁, hN₁⟩ := approx e he η hη
      exact ⟨N₁, fun N hN m u σ i => avg_close hη.le fun i => hN₁ N hN m u σ i⟩
  | un f a b e, ⟨hab, hf, he⟩, η, hη => by
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      obtain ⟨N₁, hN₁⟩ := ramp_interp hab' hf (η := η / 2) (by linarith)
      -- uniform continuity of `f ∘ clamp`
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
      rw [Metric.uniformContinuousOn_iff_le] at huc
      obtain ⟨δ, hδ, hδf⟩ := huc (η / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := approx e he δ hδ
      refine ⟨max 1 (max N₁ N₂), fun N hN m u σ i => ?_⟩
      have hN1 : 0 < N := lt_of_lt_of_le one_pos (le_of_max_le_left hN)
      have hq : ∀ k, |(node f a b N k : ℝ) - f (a + k * (((b : ℝ) - a) / N))| ≤ 1 / N :=
        node_err f a b hN1
      have r1 := hN₁ N (le_of_max_le_left (le_of_max_le_right hN)) _ hq (e.asem N u σ i)
      have c1 := hN₂ N (le_of_max_le_right (le_of_max_le_right hN)) m u σ i
      have r2 := hδf _ (clampI_mem hab'.le (e.asem N u σ i)) _ (clampI_mem hab'.le (e.sem u σ i))
        (by rw [Real.dist_eq]; exact (clampI_lip _ _ _ _).trans c1)
      rw [Real.dist_eq] at r2
      simp only [asem, sem]
      calc |interp a (((b : ℝ) - a) / N) N (fun k => (node f a b N k : ℝ)) (e.asem N u σ i) -
            f (clampI a b (e.sem u σ i))|
          ≤ |interp a (((b : ℝ) - a) / N) N (fun k => (node f a b N k : ℝ)) (e.asem N u σ i) -
              f (clampI a b (e.asem N u σ i))| +
            |f (clampI a b (e.asem N u σ i)) - f (clampI a b (e.sem u σ i))| := abs_sub_le _ _ _
        _ ≤ η / 2 + η / 2 := add_le_add r1 r2
        _ = η := by ring

end Calc

end Lemmata.PolyhedralPPAD.Logical
