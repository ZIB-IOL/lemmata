module

public import Lemmata.PolyhedralPPAD.Logical.Program
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Ramp interpolation of continuous functions

Manuscript: Section 8, first paragraph of "The logical comparison problem" (uniform
approximation of the calculation by clipped affine operations).

For `a < b`, `N ≥ 1`, nodes `s_k = a + k(b − a)/N` and values `q_k`, the *ramp
interpolant* is

  `q₀ + ∑_{k=1}^{N} (q_k − q_{k−1}) · ramp_k(s)`,   `ramp_k(s) = clip₀₁((s − s_{k−1})/h)`,

and each ramp is a single clip: `clip₀₁ z = (clip (2z − 1) + 1)/2`. It is the piecewise linear
interpolant of the values `q_k` composed with the clamp to `[a, b]`.

`ramp_interp` is the approximation property: if `f` is continuous on `[a, b]` and
`|q_k − f(s_k)| ≤ 1/N`, then for every `η > 0` and all large `N` the interpolant is within `η`
of `f ∘ clamp` everywhere. The proof writes the interpolant as a convex combination of the
`q_k` (Abel summation, `abel_ramp`) whose weights vanish away from the nodes near
`clamp s`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Logical

/-- Clamp to `[a, b]`. -/
noncomputable def clampI (a b s : ℝ) : ℝ := max a (min b s)

lemma clampI_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : a ≤ clampI a b s ∧ clampI a b s ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampI_lip (a b s t : ℝ) : |clampI a b s - clampI a b t| ≤ |s - t| := by
  unfold clampI
  have h1 := abs_max_sub_max_le_abs (min b s) (min b t) a
  have h2 := abs_min_sub_min_le_max b s b t
  simp only [sub_self, abs_zero] at h2
  rw [max_eq_right (abs_nonneg _)] at h2
  rw [max_comm a, max_comm a]
  exact h1.trans h2

/-- `clip₀₁`. -/
noncomputable def clip01 (z : ℝ) : ℝ := max 0 (min 1 z)

lemma clip01_eq (z : ℝ) : clip01 z = (clip (2 * z - 1) + 1) / 2 := by
  unfold clip01 clip
  rcases le_total z 0 with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, min_eq_right (by linarith),
      max_eq_left (by linarith)]; ring
  · rcases le_total z 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left h', max_eq_right (by norm_num), min_eq_left (by linarith),
        max_eq_right (by norm_num)]; ring

lemma clip01_mem (z : ℝ) : 0 ≤ clip01 z ∧ clip01 z ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip01_mono {z w : ℝ} (h : z ≤ w) : clip01 z ≤ clip01 w :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma clip01_of_le_zero {z : ℝ} (h : z ≤ 0) : clip01 z = 0 := by
  unfold clip01; rw [min_eq_right (by linarith), max_eq_left h]

lemma clip01_of_one_le {z : ℝ} (h : 1 ≤ z) : clip01 z = 1 := by
  unfold clip01; rw [min_eq_left h, max_eq_right (by norm_num)]

/-- Abel summation for the interpolant. -/
lemma abel_ramp (q r : ℕ → ℝ) (F : ℝ) (N : ℕ) :
    ∑ j ∈ range (N + 1), (q j - F) * (r j - r (j + 1)) =
      (q 0 - F) * r 0 + ∑ j ∈ range N, (q (j + 1) - q j) * r (j + 1) - (q N - F) * r (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- The `k`-th ramp, `k ≥ 1`. -/
noncomputable def ramp (a h : ℝ) (k : ℕ) (s : ℝ) : ℝ := clip01 ((s - (a + (k - 1) * h)) / h)

/-- The ramp interpolant. -/
noncomputable def interp (a h : ℝ) (N : ℕ) (q : ℕ → ℝ) (s : ℝ) : ℝ :=
  q 0 + ∑ j ∈ range N, (q (j + 1) - q j) * ramp a h (j + 1) s

/-- Ramps with the conventions `r 0 = 1`, `r (N+1) = 0`. -/
noncomputable def rr (a h : ℝ) (N : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if N < j then 0 else ramp a h j s

lemma rr_zero (a h : ℝ) (N : ℕ) (s : ℝ) : rr a h N s 0 = 1 := by simp [rr]

lemma rr_mid {a h : ℝ} {N : ℕ} {s : ℝ} {j : ℕ} (h0 : 0 < j) (hN : j ≤ N) :
    rr a h N s j = ramp a h j s := by
  unfold rr; rw [if_neg (by omega), if_neg (by omega)]

lemma rr_top {a h : ℝ} {N : ℕ} {s : ℝ} {j : ℕ} (hN : N < j) : rr a h N s j = 0 := by
  unfold rr; rw [if_neg (by omega), if_pos hN]

lemma ramp_mem (a h : ℝ) (k : ℕ) (s : ℝ) : 0 ≤ ramp a h k s ∧ ramp a h k s ≤ 1 := clip01_mem _

lemma rr_mem (a h : ℝ) (N : ℕ) (s : ℝ) (j : ℕ) : 0 ≤ rr a h N s j ∧ rr a h N s j ≤ 1 := by
  unfold rr
  split_ifs
  · norm_num
  · norm_num
  · exact ramp_mem _ _ _ _

lemma interp_eq_convex (a h : ℝ) (N : ℕ) (q : ℕ → ℝ) (s F : ℝ) :
    interp a h N q s - F =
      ∑ j ∈ range (N + 1), (q j - F) * (rr a h N s j - rr a h N s (j + 1)) := by
  rw [abel_ramp, rr_zero, rr_top (by omega : N < N + 1)]
  unfold interp
  have : ∑ j ∈ range N, (q (j + 1) - q j) * rr a h N s (j + 1) =
      ∑ j ∈ range N, (q (j + 1) - q j) * ramp a h (j + 1) s :=
    sum_congr rfl fun j hj => by rw [rr_mid (by omega) (by simp at hj; omega)]
  rw [this]; ring

section weights

variable {a h : ℝ} (hh : 0 < h) {N : ℕ} {s : ℝ}
include hh

lemma ramp_antitone (k : ℕ) : ramp a h (k + 1) s ≤ ramp a h k s := by
  unfold ramp
  apply clip01_mono
  apply div_le_div_of_nonneg_right _ hh.le
  push_cast; nlinarith

lemma rr_weight_nonneg (j : ℕ) : 0 ≤ rr a h N s j - rr a h N s (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [rr_zero]; linarith [(rr_mem a h N s 1).2]
  · rcases le_or_gt j N with hjN | hjN
    · rw [rr_mid hj hjN]
      rcases le_or_gt (j + 1) N with hj1 | hj1
      · rw [rr_mid (by omega) hj1]; linarith [ramp_antitone (a := a) (s := s) hh j]
      · rw [rr_top hj1]; linarith [(ramp_mem a h j s).1]
    · rw [rr_top hjN, rr_top (by omega)]; norm_num

omit hh in
lemma rr_sum (N : ℕ) : ∑ j ∈ range (N + 1), (rr a h N s j - rr a h N s (j + 1)) = 1 := by
  rw [sum_range_sub' (fun j => rr a h N s j), rr_zero, rr_top (by omega : N < N + 1)]
  norm_num

/-- A positive weight sits at a node within `h` of `clamp s`. -/
lemma rr_weight_pos {j : ℕ} (hj : j ≤ N)
    (hpos : 0 < rr a h N s j - rr a h N s (j + 1)) :
    |clampI a (a + N * h) s - (a + j * h)| ≤ h := by
  have hN : 0 ≤ (N : ℝ) * h := by positivity
  have hc := clampI_mem (show a ≤ a + N * h by linarith) s
  have hl : 0 < j → a + (j - 1) * h < s := by
    intro hj0
    by_contra hcon
    push_neg at hcon
    have : ramp a h j s = 0 := by
      unfold ramp; apply clip01_of_le_zero
      apply div_nonpos_of_nonpos_of_nonneg _ hh.le; linarith
    rw [rr_mid hj0 hj, this] at hpos
    linarith [(rr_mem a h N s (j + 1)).1]
  have hu : j < N → s < a + (j + 1) * h := by
    intro hjN
    by_contra hcon
    push_neg at hcon
    have : ramp a h (j + 1) s = 1 := by
      unfold ramp; apply clip01_of_one_le
      rw [le_div_iff₀ hh]; push_cast; linarith
    rw [rr_mid (by omega) (by omega : j + 1 ≤ N), this] at hpos
    linarith [(rr_mem a h N s j).2]
  have hjr : (j : ℝ) ≤ N := by exact_mod_cast hj
  rw [abs_le]
  constructor
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [CharP.cast_eq_zero, zero_mul, add_zero]; linarith [hc.1]
    · have h1 := hl hj0
      have h2 : a + (j - 1) * h ≤ clampI a (a + N * h) s := by
        unfold clampI
        apply le_max_of_le_right
        apply le_min (by nlinarith) h1.le
      linarith
  · rcases lt_or_eq_of_le hj with hjN | rfl
    · have h1 := hu hjN
      have h2 : clampI a (a + N * h) s ≤ a + (j + 1) * h := by
        unfold clampI
        apply max_le (by nlinarith)
        exact (min_le_right _ _).trans h1.le
      linarith
    · linarith [hc.2]

end weights

/-- **Ramp interpolation.** -/
theorem ramp_interp {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ → ℝ, (∀ k, |q k - f (a + k * ((b - a) / N))| ≤ 1 / N) →
      ∀ s, |interp a ((b - a) / N) N q s - f (clampI a b s)| ≤ η := by
  have huc := (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  rw [Metric.uniformContinuousOn_iff_le] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (η / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / η)
  refine ⟨max 1 (max N₁ N₂), fun N hN q hq s => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set h := (b - a) / N with hh_def
  have hh : 0 < h := div_pos (by linarith) hNpos
  have hbN : a + N * h = b := by rw [hh_def]; field_simp; ring
  have hhδ : h ≤ δ := by
    rw [hh_def, div_le_iff₀ hNpos]
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_of_max_le_left (le_of_max_le_right hN))
    have h1 : b - a < δ * N₁ := by rwa [div_lt_iff₀ hδ, mul_comm] at hN₁
    nlinarith
  have hinvN : 1 / (N : ℝ) ≤ η / 2 := by
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast (le_of_max_le_right (le_of_max_le_right hN))
    rw [div_le_iff₀ hNpos]
    have h2 : 2 / η < N := by linarith
    rw [div_lt_iff₀ hη] at h2
    linarith
  set c := clampI a b s
  have hc := clampI_mem hab.le s
  rw [interp_eq_convex a h N q s (f c)]
  calc |∑ j ∈ range (N + 1), (q j - f c) * (rr a h N s j - rr a h N s (j + 1))|
      ≤ ∑ j ∈ range (N + 1), |q j - f c| * (rr a h N s j - rr a h N s (j + 1)) := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
        rw [abs_mul, abs_of_nonneg (rr_weight_nonneg hh j)]
    _ ≤ ∑ j ∈ range (N + 1), η * (rr a h N s j - rr a h N s (j + 1)) := by
        refine sum_le_sum fun j hj => ?_
        rcases (rr_weight_nonneg (a := a) (N := N) (s := s) hh j).lt_or_eq with hpos | hzero
        · refine mul_le_mul_of_nonneg_right ?_ (rr_weight_nonneg hh j)
          have hjN : j ≤ N := by simp at hj; omega
          have hd := rr_weight_pos hh hjN hpos
          rw [hbN] at hd
          have hsj : a + j * h ∈ Set.Icc a b := by
            constructor
            · have : (0 : ℝ) ≤ j * h := by positivity
              linarith
            · have : (j : ℝ) * h ≤ N * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hh.le
              linarith
          have h1 := hq j
          have h2 := hδf (a + j * h) hsj c hc (by rw [Real.dist_eq, abs_sub_comm]; exact hd.trans hhδ)
          rw [Real.dist_eq] at h2
          calc |q j - f c| ≤ |q j - f (a + j * h)| + |f (a + j * h) - f c| := by
                rw [show q j - f c = (q j - f (a + j * h)) + (f (a + j * h) - f c) by ring]
                exact abs_add_le _ _
            _ ≤ η / 2 + η / 2 := add_le_add (h1.trans hinvN) h2
            _ = η := by ring
        · rw [← hzero]; simp
    _ = η := by rw [← mul_sum, rr_sum N, mul_one]

end Lemmata.PolyhedralPPAD.Logical
